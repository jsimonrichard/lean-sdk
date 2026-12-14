from typing import Any, Dict, List, Optional, Union
from pathlib import Path
import logging
from copy import deepcopy

from .process import LeanProcess, LeanServerError
from .schema import (
    CommandResponse,
    Diagnostics,
    LeanError,
    MessageSeverity,
    Sorry,
    TacticResponse,
)


logger = logging.getLogger(__name__)


def _run_params(
    command: str,
    env: Optional[int],
    axioms: bool,
    timeout_ms: Optional[int],
    max_heartbeats: Optional[int],
) -> Dict[str, Any]:
    params: Dict[str, Any] = {"cmd": command, "env": env, "axioms": axioms}
    if timeout_ms is not None:
        params["timeoutMs"] = timeout_ms
    if max_heartbeats is not None:
        params["maxHeartbeats"] = max_heartbeats
    return params


class LeanRpcClientAsync:
    """A lean-sdk server for one Lake project (see `LeanProcess` for the transport)."""

    def __init__(self, lean_project_path: Path | str, process: LeanProcess):
        self.lean_project_path = Path(lean_project_path)
        self.process = process

    @classmethod
    async def create(cls, lean_project_path: Path | str, **start_options):
        """Start a lean-sdk server for a Lean project.

        Args:
            lean_project_path: A built Lake project. The server gets its LEAN_PATH (from
                `lake env`), so it can import the project's modules and dependencies.
            start_options: passed to `LeanProcess.start` (e.g. `max_address_space_bytes`).

        Raises:
            RuntimeError: if the LEAN_PATH lookup fails, e.g. not a Lake project.
        """
        process = await LeanProcess.start(lean_project_path, **start_options)
        return cls(lean_project_path, process)

    async def _send_request(
        self, method: str, params: Optional[Dict[str, Any] | List[Any]] = None
    ) -> Any:
        """Send a request and return its result; JSON-RPC errors raise LeanServerError."""
        return await self.process.request(method, params)

    async def aclose(self) -> None:
        """Stop the server."""
        await self.process.close()

    def close(self) -> None:
        """Kill the server now (use `aclose` to let it exit)."""
        self.process.kill()

    async def __aenter__(self):
        return self

    async def __aexit__(self, exc_type, exc_val, exc_tb):
        await self.aclose()

    async def delete_env(self, env: int) -> Optional[LeanError]:
        """Free a stored environment. Its id stays unknown afterwards (ids are never reused).

        Proof states recorded from that environment are not deleted with it.
        """
        res = await self._send_request("deleteEnv", params={"env": env})
        return LeanError(**res) if "message" in res else None

    async def delete_proof_state(self, proof_state: int) -> Optional[LeanError]:
        """Free a stored proof state. Its id stays unknown afterwards."""
        res = await self._send_request(
            "deleteProofState", params={"proofState": proof_state}
        )
        return LeanError(**res) if "message" in res else None

    async def get_diagnostics(self) -> Diagnostics:
        """Get the server's search path, sysroot and number of stored states."""
        return Diagnostics(**await self._send_request("getDiagnostics", params=None))


class LeanSessionAsync:
    def __init__(
        self,
        client: LeanRpcClientAsync,
        env: Optional[int] = None,
        tactic_sessions: Optional[List["LeanTacticSessionAsync"]] = None,
    ):
        self.client = client
        self.env = env
        self.tactic_sessions = tactic_sessions or []

    @classmethod
    async def create(
        cls,
        client: LeanRpcClientAsync,
        env: Optional[int] = None,
        imports: Optional[List[str]] = None,
    ):
        session = cls(client, env)

        if env and imports:
            raise RuntimeError(
                "Cannot specify both env and imports because imports have to stated at the top of the file"
            )

        if imports:
            res = await session.run_command(
                "\n".join([f"import {import_}" for import_ in imports])
            )
            if res.messages:
                errors = [
                    msg for msg in res.messages if msg.severity == MessageSeverity.error
                ]
                if errors:
                    raise RuntimeError(
                        f"Errors in imports: {errors}. Please check your imports and try again."
                    )

        return session

    async def run_command(
        self,
        command: str,
        axioms: bool = False,
        timeout_ms: Optional[int] = None,
        max_heartbeats: Optional[int] = None,
    ) -> Union[CommandResponse, LeanError]:
        """Run `command` on this session's env.

        With `axioms`, the response lists each constant the command added with its axioms
        (`CommandResponse.axioms`). On `timeout_ms` expiry the server cancels the command and
        returns `LeanError(timeout=True)`; code run by `#eval` may ignore that and hang the
        server. `max_heartbeats` limits this command as `set_option maxHeartbeats` does.
        """
        res = await self.client._send_request(
            "runCommand", params=_run_params(command, self.env, axioms, timeout_ms, max_heartbeats)
        )
        if "message" in res:
            return LeanError(**res)

        res = CommandResponse(**res)
        self.env = res.env

        if res.sorries:
            self.tactic_sessions = [
                LeanTacticSessionAsync(self.client, sorry) for sorry in res.sorries
            ]

        return res

    def fork(self) -> "LeanSessionAsync":
        return LeanSessionAsync(self.client, self.env, deepcopy(self.tactic_sessions))


class LeanTacticSessionAsync:
    def __init__(
        self,
        client: LeanRpcClientAsync,
        sorry: Sorry,
        tactic_sessions: Optional[List["LeanTacticSessionAsync"]] = None,
    ):
        self.client = client
        self.sorry = sorry
        self.proof_state = self.sorry.proofState
        self.goals = [self.sorry.goal]
        self.tactic_sessions = tactic_sessions or []

    async def apply_tactic(self, tactic: str) -> Union[TacticResponse, LeanError]:
        res = await self.client._send_request(
            "runProofStep", params={"tactic": tactic, "proofState": self.proof_state}
        )

        if "message" in res:
            return LeanError(**res)

        res = TacticResponse(**res)
        self.proof_state = res.proofState
        self.goals = res.goals

        if res.sorries:
            self.tactic_sessions = [
                LeanTacticSessionAsync(self.client, sorry) for sorry in res.sorries
            ]

        return res

    def fork(self) -> "LeanTacticSessionAsync":
        return LeanTacticSessionAsync(
            self.client, self.sorry, deepcopy(self.tactic_sessions)
        )
