"""A pool of lean-sdk processes serving sessions, with recovery by replay.

    async with LeanPool(project, size=8) as pool:
        async with pool.session(header="import Foo") as s:
            b1 = await s.run(code, axioms=True, timeout=10)
            b2 = await s.run(code2, parent=b1)
            step = await s.apply_tactic(b1.proof_states[0], "simp")

- Processes are warmed per header string: each builds its header env once, and serves only
  sessions with that header.
- A session holds one process for its whole life. Closing it deletes its envs and proof
  states; the process is then recycled if it served `recycle_after_sessions` sessions or its
  RSS is above `recycle_rss_bytes`.
- Every request has a client-side deadline: the request's `timeout` (also passed to the
  server as `timeoutMs`) plus `grace_s`. Past it the process group is killed. A process that
  dies (deadline, crash, RLIMIT_AS) is replaced, and before the session's next request the
  new process replays the session's history. Each replayed response must equal the recorded
  one (ids aside), or `ReplayMismatch` is raised. The request that was in flight is reported
  as a `timeout` (deadline) or `error` (crash) and is not replayed.
"""

from __future__ import annotations

import asyncio
import contextlib
import logging
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, AsyncIterator, Literal, Optional, Union

from .process import LeanProcess, LeanServerDied, LeanServerTimeout, get_lean_path
from .schema import CommandResponse, LeanError, MessageSeverity, TacticResponse

logger = logging.getLogger(__name__)

Status = Literal["ok", "sorry", "error", "timeout"]
SORRY_WARNING = "declaration uses `sorry`"


class HeaderError(RuntimeError):
    """The session header did not elaborate cleanly."""


class ReplayMismatch(RuntimeError):
    """Replaying a session on a fresh process gave a different response."""


class SessionBroken(RuntimeError):
    """The session could not be recovered; it accepts no more requests."""


@dataclass(eq=False)
class ProofState:
    """A proof state of a session: a block's `sorry`, or the result of a tactic step."""

    goal: str
    _id: int  # server id; changes on replay


@dataclass(eq=False)
class Block:
    """One command of a session."""

    code: str
    parent: Optional["Block"]
    response: Union[CommandResponse, LeanError]
    status: Status
    proof_states: list[ProofState]  # one per `response.sorries`, in order
    _options: dict[str, Any]
    _env: Optional[int]  # server id; None if the command left no env; changes on replay


@dataclass(eq=False)
class TacticStep:
    """One tactic run on a proof state of a session."""

    origin: ProofState
    tactic: str
    response: Union[TacticResponse, LeanError]
    proof_state: Optional[ProofState]  # the resulting state, if the tactic ran
    proof_states: list[ProofState]  # one per `response.sorries`, in order


def block_status(response: Union[CommandResponse, LeanError]) -> Status:
    """ok / sorry / error / timeout, from a command's response."""
    if isinstance(response, LeanError):
        return "timeout" if response.timeout else "error"
    if any(m.severity == MessageSeverity.error for m in response.messages):
        return "error"
    if response.sorries or any(m.data == SORRY_WARNING for m in response.messages):
        return "sorry"
    return "ok"


def _comparable(result: dict) -> dict:
    """A response with its server ids removed, for comparing a replay with the original."""
    out = {k: v for k, v in result.items() if k not in ("env", "proofState")}
    if "sorries" in out:
        out["sorries"] = [{k: v for k, v in s.items() if k != "proofState"} for s in out["sorries"]]
    return out


class _Worker:
    """A process warmed for one header."""

    def __init__(self, process: LeanProcess, header: str, header_env: int):
        self.process = process
        self.header = header
        self.header_env = header_env
        self.sessions_served = 0


class LeanPool:
    def __init__(
        self,
        project: Path | str,
        *,
        size: int = 8,
        max_address_space_bytes: Optional[int] = None,
        recycle_after_sessions: int = 100,
        recycle_rss_bytes: Optional[int] = None,
        default_timeout: Optional[float] = None,
        grace_s: float = 5.0,
        header_timeout: float = 600.0,
    ):
        """
        Args:
            project: a built Lake project; sessions can import its modules.
            size: the most processes alive at once.
            max_address_space_bytes: RLIMIT_AS per process. Lean reserves far more address
                space than it uses (about 7 GiB at startup), so this is a coarse cap.
            recycle_after_sessions: retire a process after this many sessions.
            recycle_rss_bytes: retire a process whose RSS is above this after a session.
            default_timeout: seconds, for requests that give none (None: no limit).
            grace_s: how long past a request's timeout the client waits before killing.
            header_timeout: seconds allowed for building a header env.
        """
        if size < 1:
            raise ValueError("size must be at least 1")
        self.project = Path(project)
        self.size = size
        self.max_address_space_bytes = max_address_space_bytes
        self.recycle_after_sessions = recycle_after_sessions
        self.recycle_rss_bytes = recycle_rss_bytes
        self.default_timeout = default_timeout
        self.grace_s = grace_s
        self.header_timeout = header_timeout
        self._lean_path: Optional[str] = None
        self._idle: dict[str, list[_Worker]] = {}
        self._busy: set[_Worker] = set()
        self._count = 0  # live processes plus ones being started
        self._cond = asyncio.Condition()
        self._closed = False
        self._retiring: set[asyncio.Task] = set()  # closes started in the background
        self.processes_started = 0

    async def __aenter__(self) -> "LeanPool":
        return self

    async def __aexit__(self, *exc) -> None:
        await self.close()

    @contextlib.asynccontextmanager
    async def session(self, header: str = "") -> AsyncIterator["Session"]:
        """A session on a process warmed for `header` (e.g. "import Foo")."""
        worker = await self._acquire(header)
        session = Session(self, worker)
        try:
            yield session
        finally:
            await self._release(await session._finish())

    async def close(self) -> None:
        """Stop every process, idle or in use."""
        async with self._cond:
            self._closed = True
            workers = [w for ws in self._idle.values() for w in ws] + list(self._busy)
            self._idle.clear()
            self._cond.notify_all()
        await asyncio.gather(*(w.process.close() for w in workers), *self._retiring)

    def pids(self) -> list[int]:
        """Pids of the live processes (idle and in use)."""
        return [w.process.pid for ws in self._idle.values() for w in ws] + [
            w.process.pid for w in self._busy
        ]

    async def _start_worker(self, header: str) -> _Worker:
        if self._lean_path is None:
            self._lean_path = await get_lean_path(self.project)
        process = await LeanProcess.start(
            self.project,
            max_address_space_bytes=self.max_address_space_bytes,
            lean_path=self._lean_path,
        )
        self.processes_started += 1
        try:
            res = await process.request(
                "runCommand", {"cmd": header}, timeout=self.header_timeout
            )
            if "message" in res:
                raise HeaderError(f"header failed: {res['message']}")
            errors = [m for m in res.get("messages", []) if m["severity"] == "error"]
            if errors:
                raise HeaderError(f"header has errors: {errors}")
        except BaseException:
            await process.close()
            raise
        return _Worker(process, header, res["env"])

    async def _acquire(self, header: str) -> _Worker:
        async with self._cond:
            while True:
                if self._closed:
                    raise RuntimeError("the pool is closed")
                if idle := self._idle.get(header):
                    worker = idle.pop()
                    self._busy.add(worker)
                    return worker
                if self._count < self.size:
                    self._count += 1
                    break
                # Full: retire an idle process warmed for another header, if any.
                other = next((ws for ws in self._idle.values() if ws), None)
                if other is not None:
                    victim = other.pop()
                    self._count -= 1
                    task = asyncio.create_task(victim.process.close())
                    self._retiring.add(task)
                    task.add_done_callback(self._retiring.discard)
                    continue
                await self._cond.wait()
        try:
            worker = await self._start_worker(header)
        except BaseException:
            async with self._cond:
                self._count -= 1
                self._cond.notify()
            raise
        async with self._cond:
            self._busy.add(worker)
        return worker

    async def _replace(self, worker: _Worker) -> _Worker:
        """A fresh process for the same header, taking over `worker`'s slot."""
        worker.process.kill()
        async with self._cond:
            self._busy.discard(worker)
        try:
            new = await self._start_worker(worker.header)
        except BaseException:
            async with self._cond:
                self._count -= 1
                self._cond.notify()
            raise
        async with self._cond:
            self._busy.add(new)
        return new

    async def _release(self, worker: Optional[_Worker]) -> None:
        if worker is None:  # the session gave its slot up already
            return
        worker.sessions_served += 1
        retire = (
            not worker.process.alive
            or self._closed
            or worker.sessions_served >= self.recycle_after_sessions
            or (
                self.recycle_rss_bytes is not None
                and worker.process.rss_bytes() > self.recycle_rss_bytes
            )
        )
        async with self._cond:
            self._busy.discard(worker)
            if retire:
                self._count -= 1
            else:
                self._idle.setdefault(worker.header, []).append(worker)
            self._cond.notify()
        if retire:
            await worker.process.close()


class Session:
    """Blocks and tactic steps on one process; see `LeanPool.session`."""

    def __init__(self, pool: LeanPool, worker: _Worker):
        self._pool = pool
        self._worker: Optional[_Worker] = worker
        self._history: list[Union[Block, TacticStep]] = []
        self._lock = asyncio.Lock()
        self._needs_replay = False
        self._broken: Optional[BaseException] = None
        self.replays = 0

    @property
    def blocks(self) -> list[Block]:
        return [h for h in self._history if isinstance(h, Block)]

    async def run(
        self,
        code: str,
        parent: Optional[Block] = None,
        *,
        axioms: bool = False,
        timeout: Optional[float] = None,
        max_heartbeats: Optional[int] = None,
    ) -> Block:
        """Run `code` on `parent`'s env (None: the header env) and return its block.

        `timeout` is in seconds (default: the pool's). A block whose command failed to
        produce an env (error result, timeout) cannot be a parent.
        """
        if parent is not None and parent._env is None:
            raise ValueError(f"parent block has no env (status {parent.status})")
        timeout = self._pool.default_timeout if timeout is None else timeout
        options: dict[str, Any] = {"axioms": axioms}
        if timeout is not None:
            options["timeoutMs"] = int(timeout * 1000)
        if max_heartbeats is not None:
            options["maxHeartbeats"] = max_heartbeats
        async with self._lock:
            await self._ready()
            block = Block(code, parent, None, "error", [], options, None)  # type: ignore[arg-type]
            result = await self._request("runCommand", self._run_params(block), timeout)
            self._apply_run(block, result)
            self._history.append(block)
            return block

    async def apply_tactic(
        self, proof_state: ProofState, tactic: str, *, timeout: Optional[float] = None
    ) -> TacticStep:
        """Run `tactic` on `proof_state` (upstream tactic mode)."""
        timeout = self._pool.default_timeout if timeout is None else timeout
        async with self._lock:
            await self._ready()
            step = TacticStep(proof_state, tactic, None, None, [])  # type: ignore[arg-type]
            result = await self._request("runProofStep", self._step_params(step), timeout)
            self._apply_step(step, result)
            self._history.append(step)
            return step

    # -- internals ---------------------------------------------------------------------

    def _run_params(self, block: Block) -> dict:
        assert self._worker is not None
        env = self._worker.header_env if block.parent is None else block.parent._env
        return {"cmd": block.code, "env": env, **block._options}

    def _step_params(self, step: TacticStep) -> dict:
        return {"tactic": step.tactic, "proofState": step.origin._id}

    @staticmethod
    def _apply_run(block: Block, result: dict) -> None:
        if "message" in result:
            block.response = LeanError(**result)
            block._env = None
            block.proof_states = []
        else:
            block.response = CommandResponse(**result)
            block._env = result["env"]
            block.proof_states = [ProofState(s.goal, s.proofState) for s in block.response.sorries]
        block.status = block_status(block.response)

    @staticmethod
    def _apply_step(step: TacticStep, result: dict) -> None:
        if "message" in result:
            step.response = LeanError(**result)
            step.proof_state, step.proof_states = None, []
        else:
            step.response = TacticResponse(**result)
            step.proof_state = ProofState("\n\n".join(step.response.goals), result["proofState"])
            step.proof_states = [ProofState(s.goal, s.proofState) for s in step.response.sorries]

    async def _request(self, method: str, params: dict, timeout: Optional[float]) -> dict:
        """Send a request; on the process's death, report it and schedule a replay."""
        assert self._worker is not None
        deadline = None if timeout is None else timeout + self._pool.grace_s
        try:
            return await self._worker.process.request(method, params, timeout=deadline)
        except LeanServerDied as e:
            self._needs_replay = True
            if isinstance(e, LeanServerTimeout):
                logger.info("killed lean-sdk after %.1fs; the session will be replayed", deadline)
                return {"message": f"Timed out (client deadline {deadline:.1f}s): {e}",
                        "timeout": True}
            logger.warning("lean-sdk died; the session will be replayed: %s", e)
            return {"message": f"lean-sdk crashed: {e}"}

    async def _ready(self) -> None:
        if self._broken is not None:
            raise SessionBroken("this session could not be recovered") from self._broken
        assert self._worker is not None
        if not self._worker.process.alive:
            self._needs_replay = True  # died between requests: recover before sending
        if not self._needs_replay:
            return
        try:
            assert self._worker is not None
            self._worker = await self._pool._replace(self._worker)
            await self._replay()
            self._needs_replay = False
            self.replays += 1
        except BaseException as e:
            self._broken = e
            raise SessionBroken("replaying the session failed") from e

    async def _replay(self) -> None:
        assert self._worker is not None
        for item in self._history:
            if isinstance(item, Block):
                if item._env is None:
                    continue  # left nothing behind; its children cannot exist
                recorded = item.response.model_dump(exclude_none=True)
                result = await self._worker.process.request(
                    "runCommand", self._run_params(item), timeout=self._replay_deadline(item._options)
                )
                again = Block(item.code, item.parent, None, "error", [], item._options, None)  # type: ignore[arg-type]
                self._apply_run(again, result)
                self._check_same(recorded, again.response.model_dump(exclude_none=True), item.code)
                item._env = again._env
                for old, new in zip(item.proof_states, again.proof_states):
                    old._id = new._id
            else:
                if item.proof_state is None:
                    continue
                recorded = item.response.model_dump(exclude_none=True)
                result = await self._worker.process.request(
                    "runProofStep", self._step_params(item), timeout=self._replay_deadline({})
                )
                again = TacticStep(item.origin, item.tactic, None, None, [])  # type: ignore[arg-type]
                self._apply_step(again, result)
                self._check_same(recorded, again.response.model_dump(exclude_none=True), item.tactic)
                assert again.proof_state is not None
                item.proof_state._id = again.proof_state._id
                for old, new in zip(item.proof_states, again.proof_states):
                    old._id = new._id

    def _replay_deadline(self, options: dict) -> Optional[float]:
        timeout_ms = options.get("timeoutMs")
        if timeout_ms is None:
            return None if self._pool.default_timeout is None else self._pool.default_timeout + self._pool.grace_s
        return timeout_ms / 1000 + self._pool.grace_s

    @staticmethod
    def _check_same(recorded: dict, replayed: dict, what: str) -> None:
        if _comparable(recorded) != _comparable(replayed):
            raise ReplayMismatch(
                f"replaying {what!r} gave a different response:\n"
                f"  recorded: {_comparable(recorded)}\n  replayed: {_comparable(replayed)}"
            )

    async def _finish(self) -> Optional[_Worker]:
        """Delete the session's envs and proof states; hand the worker back for release."""
        async with self._lock:
            worker, self._worker = self._worker, None
            if worker is None or self._needs_replay or not worker.process.alive:
                return worker  # nothing to delete on a dead process
            envs = {b._env for b in self.blocks if b._env is not None}
            proof_states = set()
            for item in self._history:
                states = item.proof_states + (
                    [item.proof_state] if isinstance(item, TacticStep) and item.proof_state else []
                )
                proof_states |= {p._id for p in states}
            try:
                for method, key, ids in [("deleteEnv", "env", envs),
                                         ("deleteProofState", "proofState", proof_states)]:
                    for i in ids:
                        res = await worker.process.request(method, {key: i}, timeout=60)
                        if "message" in res:
                            worker.process.kill()
                            raise RuntimeError(
                                f"{method} {i} failed ({res['message']}): the session's ids are "
                                "out of step with the server; its process was killed"
                            )
            except LeanServerDied:
                pass  # the worker is retired on release
            return worker
