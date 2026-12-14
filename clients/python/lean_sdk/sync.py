"""Synchronous clients: thin wrappers that run the async clients on a private event loop."""

from __future__ import annotations

import asyncio
import threading
from pathlib import Path
from typing import Any, Coroutine, Dict, List, Optional, TypeVar, Union

from .async_ import LeanRpcClientAsync, LeanSessionAsync, LeanTacticSessionAsync
from .schema import CommandResponse, Diagnostics, LeanError, Sorry, TacticResponse

T = TypeVar("T")


class _EventLoopThread:
    """An event loop running on a daemon thread; `run` blocks until a coroutine is done."""

    def __init__(self) -> None:
        self.loop = asyncio.new_event_loop()
        self.thread = threading.Thread(target=self.loop.run_forever, daemon=True)
        self.thread.start()

    def run(self, coro: Coroutine[Any, Any, T]) -> T:
        return asyncio.run_coroutine_threadsafe(coro, self.loop).result()

    def stop(self) -> None:
        self.loop.call_soon_threadsafe(self.loop.stop)
        self.thread.join()
        self.loop.close()


class LeanRpcClient:
    """Synchronous `LeanRpcClientAsync`."""

    def __init__(self, lean_project_path: Path | str, **start_options):
        self._loop = _EventLoopThread()
        try:
            self._async = self._loop.run(
                LeanRpcClientAsync.create(lean_project_path, **start_options)
            )
        except BaseException:
            self._loop.stop()
            raise
        self.lean_project_path = self._async.lean_project_path

    def _run(self, coro: Coroutine[Any, Any, T]) -> T:
        return self._loop.run(coro)

    def _send_request(
        self, method: str, params: Optional[Dict[str, Any] | List[Any]] = None
    ) -> Any:
        return self._run(self._async._send_request(method, params))

    def delete_env(self, env: int) -> Optional[LeanError]:
        return self._run(self._async.delete_env(env))

    def delete_proof_state(self, proof_state: int) -> Optional[LeanError]:
        return self._run(self._async.delete_proof_state(proof_state))

    def get_diagnostics(self) -> Diagnostics:
        return self._run(self._async.get_diagnostics())

    def close(self) -> None:
        """Stop the server and the event loop."""
        if self._loop.loop.is_closed():
            return
        self._run(self._async.aclose())
        self._loop.stop()

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        self.close()


class LeanSession:
    """Synchronous `LeanSessionAsync`."""

    def __init__(
        self,
        client: LeanRpcClient,
        env: Optional[int] = None,
        imports: Optional[List[str]] = None,
        *,
        _async: Optional[LeanSessionAsync] = None,
    ):
        self.client = client
        self._async = _async or client._run(
            LeanSessionAsync.create(client._async, env=env, imports=imports)
        )

    @property
    def env(self) -> Optional[int]:
        return self._async.env

    @property
    def tactic_sessions(self) -> List["LeanTacticSession"]:
        return [LeanTacticSession(self.client, _async=t) for t in self._async.tactic_sessions]

    def run_command(
        self,
        command: str,
        axioms: bool = False,
        timeout_ms: Optional[int] = None,
        max_heartbeats: Optional[int] = None,
    ) -> Union[CommandResponse, LeanError]:
        """See `LeanSessionAsync.run_command`."""
        return self.client._run(
            self._async.run_command(command, axioms, timeout_ms, max_heartbeats)
        )

    def fork(self) -> "LeanSession":
        return LeanSession(self.client, _async=self._async.fork())


class LeanTacticSession:
    """Synchronous `LeanTacticSessionAsync`."""

    def __init__(
        self,
        client: LeanRpcClient,
        sorry: Optional[Sorry] = None,
        *,
        _async: Optional[LeanTacticSessionAsync] = None,
    ):
        if (sorry is None) == (_async is None):
            raise ValueError("give exactly one of sorry and _async")
        self.client = client
        self._async = _async or LeanTacticSessionAsync(client._async, sorry)

    @property
    def sorry(self) -> Sorry:
        return self._async.sorry

    @property
    def proof_state(self) -> int:
        return self._async.proof_state

    @property
    def goals(self) -> List[str]:
        return self._async.goals

    @property
    def tactic_sessions(self) -> List["LeanTacticSession"]:
        return [LeanTacticSession(self.client, _async=t) for t in self._async.tactic_sessions]

    def apply_tactic(self, tactic: str) -> Union[TacticResponse, LeanError]:
        return self.client._run(self._async.apply_tactic(tactic))

    def fork(self) -> "LeanTacticSession":
        return LeanTacticSession(self.client, _async=self._async.fork())
