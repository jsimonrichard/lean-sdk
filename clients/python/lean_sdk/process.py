"""One lean-sdk server process: JSON-RPC over its stdin/stdout, with request ids.

Several requests may be in flight; responses are matched to requests by id (the server
answers them in order today, but nothing here relies on that). The process runs in its own
process group, so killing it also kills anything it started.
"""

from __future__ import annotations

import asyncio
import collections
import itertools
import json
import logging
import os
import resource
import signal
from pathlib import Path
from typing import Any, Optional

from .sdk_bin_manager import SdkBinManager

logger = logging.getLogger(__name__)

STDERR_TAIL_LINES = 50


class LeanServerError(RuntimeError):
    """The server answered with a JSON-RPC error (bad method or params)."""

    def __init__(self, code: int, message: str):
        super().__init__(f"Error from the lean server: {message} (code {code})")
        self.code = code


class LeanServerDied(RuntimeError):
    """The process exited, or was killed, before answering."""


class LeanServerTimeout(LeanServerDied):
    """No answer before the client's deadline; the process was killed."""


async def get_lean_path(project_path: Path) -> str:
    """The LEAN_PATH of a Lake project, from `lake env`.

    Raises RuntimeError if `project_path` has no lakefile (outside a project, `lake env`
    succeeds with only the toolchain's path, and imports would fail later instead) or if
    `lake env` fails.
    """
    if not any((project_path / f).is_file() for f in ("lakefile.toml", "lakefile.lean")):
        raise RuntimeError(
            f"Failed to get LEAN_PATH: {project_path} is not a Lake project "
            "(no lakefile.toml or lakefile.lean)"
        )
    proc = await asyncio.create_subprocess_exec(
        "lake", "env", "printenv", "LEAN_PATH",
        cwd=project_path,
        stdout=asyncio.subprocess.PIPE,
        stderr=asyncio.subprocess.PIPE,
    )
    stdout, stderr = await proc.communicate()
    if proc.returncode != 0:
        raise RuntimeError(
            f"Failed to get LEAN_PATH from project {project_path}: return code "
            f"{proc.returncode}, stdout: {stdout.decode()}, stderr: {stderr.decode()}"
        )
    return stdout.decode().strip()


class LeanProcess:
    def __init__(self, proc: asyncio.subprocess.Process):
        self._proc = proc
        self._ids = itertools.count(1)
        self._pending: dict[int, asyncio.Future] = {}
        self._write_lock = asyncio.Lock()
        self._stderr_tail: collections.deque[str] = collections.deque(maxlen=STDERR_TAIL_LINES)
        self._dead: Optional[LeanServerDied] = None
        self._reader = asyncio.create_task(self._read_responses())
        self._stderr_reader = asyncio.create_task(self._read_stderr())

    @classmethod
    async def start(
        cls,
        project_path: Path | str,
        *,
        max_address_space_bytes: Optional[int] = None,
        lean_path: Optional[str] = None,
    ) -> "LeanProcess":
        """Start a server for a Lake project.

        `max_address_space_bytes` sets RLIMIT_AS. Note that Lean reserves far more address
        space than it uses: about 7 GiB at startup, 13 GiB after `import Mathlib`.
        `lean_path` skips the `lake env` lookup when the caller already has it.
        """
        project_path = Path(project_path)
        if lean_path is None:
            lean_path = await get_lean_path(project_path)
        logger.debug("LEAN_PATH for %s: %s", project_path, lean_path)

        def preexec() -> None:
            if max_address_space_bytes is not None:
                limit = (max_address_space_bytes, max_address_space_bytes)
                resource.setrlimit(resource.RLIMIT_AS, limit)

        proc = await asyncio.create_subprocess_exec(
            str(SdkBinManager().get_bin_path()),
            cwd=project_path,
            stdin=asyncio.subprocess.PIPE,
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.PIPE,
            env={**os.environ, "LEAN_PATH": lean_path},
            start_new_session=True,  # own process group, for kill()
            preexec_fn=preexec,
            limit=2**30,  # responses are single long lines of JSON
        )
        return cls(proc)

    @property
    def pid(self) -> int:
        return self._proc.pid

    @property
    def alive(self) -> bool:
        return self._dead is None and self._proc.returncode is None

    def rss_bytes(self) -> int:
        """Resident memory of the server process (Linux)."""
        for line in Path(f"/proc/{self.pid}/status").read_text().splitlines():
            if line.startswith("VmRSS:"):
                return int(line.split()[1]) * 1024
        raise RuntimeError(f"no VmRSS for pid {self.pid}")

    async def request(
        self, method: str, params: Optional[dict] = None, *, timeout: Optional[float] = None
    ) -> Any:
        """Send a request and return its `result`.

        Raises LeanServerError for a JSON-RPC error, LeanServerDied if the process is or
        goes away first, and LeanServerTimeout (after killing the process) if no answer
        comes within `timeout` seconds.
        """
        if self._dead is not None:
            raise self._dead
        request_id = next(self._ids)
        msg: dict[str, Any] = {"jsonrpc": "2.0", "id": request_id, "method": method}
        if params is not None:
            msg["params"] = params
        body = json.dumps(msg, ensure_ascii=False).encode()
        future = asyncio.get_running_loop().create_future()
        self._pending[request_id] = future
        try:
            async with self._write_lock:
                self._proc.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
                await self._proc.stdin.drain()
        except (BrokenPipeError, ConnectionResetError) as e:
            self._pending.pop(request_id, None)
            self._mark_dead(LeanServerDied(f"lean-sdk (pid {self.pid}) is gone: {e}"))
            raise self._dead from e
        try:
            response = await asyncio.wait_for(asyncio.shield(future), timeout)
        except asyncio.TimeoutError:
            self.kill(LeanServerTimeout(
                f"no answer to {method} within {timeout:.1f}s; killed lean-sdk (pid {self.pid})"
            ))
            if future.done():
                future.exception()  # kill() failed it; mark that as seen
            raise self._dead from None
        finally:
            self._pending.pop(request_id, None)
        if "error" in response:
            raise LeanServerError(response["error"]["code"], response["error"]["message"])
        return response["result"]

    def kill(self, reason: Optional[LeanServerDied] = None) -> None:
        """SIGKILL the server's process group. Pending requests fail with `reason`."""
        self._mark_dead(reason or LeanServerDied(f"lean-sdk (pid {self.pid}) was killed"))
        if self._proc.returncode is None:
            try:
                os.killpg(self._proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass

    async def close(self, timeout: float = 10.0) -> None:
        """Ask the server to exit (close its stdin); kill it if it has not within `timeout`."""
        if self._proc.returncode is None and self._dead is None:
            self._mark_dead(LeanServerDied(f"lean-sdk (pid {self.pid}) was closed"))
            self._proc.stdin.close()
            try:
                await asyncio.wait_for(self._proc.wait(), timeout)
            except asyncio.TimeoutError:
                self.kill()
        elif self._proc.returncode is None:
            self.kill()
        await self._proc.wait()
        for task in (self._reader, self._stderr_reader):
            task.cancel()
        await asyncio.gather(self._reader, self._stderr_reader, return_exceptions=True)

    def _mark_dead(self, reason: LeanServerDied) -> None:
        if self._dead is None:
            self._dead = reason
        for future in self._pending.values():
            if not future.done():
                future.set_exception(self._dead)

    async def _read_responses(self) -> None:
        stdout = self._proc.stdout
        try:
            while True:
                header = await stdout.readline()
                if not header:
                    break
                if not header.startswith(b"Content-Length: "):
                    raise LeanServerDied(f"bad header from lean-sdk: {header!r}")
                length = int(header.removeprefix(b"Content-Length: "))
                await stdout.readline()  # blank line
                response = json.loads(await stdout.readexactly(length))
                future = self._pending.get(response.get("id"))
                if future is None:
                    logger.warning("lean-sdk answered an unknown request: %s", response)
                elif not future.done():
                    future.set_result(response)
        except LeanServerDied as e:
            self.kill(e)
            return
        except (asyncio.IncompleteReadError, ConnectionResetError):
            pass
        code = await self._proc.wait()
        stderr = "".join(self._stderr_tail)
        self._mark_dead(LeanServerDied(
            f"lean-sdk (pid {self.pid}) exited with code {code}"
            + (f"; stderr:\n{stderr}" if stderr else "")
        ))

    async def _read_stderr(self) -> None:
        # Drained continuously so that a chatty server cannot block on a full pipe.
        while line := await self._proc.stderr.readline():
            self._stderr_tail.append(line.decode(errors="replace"))
