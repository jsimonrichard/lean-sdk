import asyncio
import json
import os
from typing import Any, Dict, List, Optional, Union
import jsonrpcclient
from pathlib import Path
import logging
from copy import deepcopy

from .schema import (
    CommandResponse,
    Diagnostics,
    LeanError,
    MessageSeverity,
    Sorry,
    TacticResponse,
)
from .sdk_bin_manager import SdkBinManager


logger = logging.getLogger(__name__)


async def get_lean_path_async(project_path: Path | str) -> str:
    """Extracts the LEAN_PATH variable from a project path using lake.

    Raises RuntimeError if `project_path` has no lakefile: outside a project, `lake env`
    succeeds with only the toolchain's path, and imports would fail later instead.
    """
    project_path = Path(project_path)
    if not any((project_path / f).is_file() for f in ("lakefile.toml", "lakefile.lean")):
        raise RuntimeError(
            f"Failed to get LEAN_PATH: {project_path} is not a Lake project "
            "(no lakefile.toml or lakefile.lean)"
        )
    proc = await asyncio.create_subprocess_exec(
        "lake",
        "env",
        "printenv",
        "LEAN_PATH",
        cwd=project_path,
        stdout=asyncio.subprocess.PIPE,
        stderr=asyncio.subprocess.PIPE,
    )
    stdout, stderr = await proc.communicate()
    stdout_str = stdout.decode().strip()

    if proc.returncode != 0:
        stderr_str = stderr.decode()
        raise RuntimeError(
            f"Failed to get LEAN_PATH from project {project_path}: "
            f"return code {proc.returncode}, stdout: {stdout_str}, stderr: {stderr_str}"
        )

    return stdout_str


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
    def __init__(
        self, lean_project_path: Path | str, process: asyncio.subprocess.Process
    ):
        self.lean_project_path = Path(lean_project_path)
        self.process = process
        self.proc_lock = asyncio.Lock()

    @classmethod
    async def create(cls, lean_project_path: Path | str):
        """Start a lean-sdk server for a Lean project.

        Args:
            lean_project_path: A built Lake project. The server gets its LEAN_PATH (from
                `lake env`), so it can import the project's modules and dependencies.

        Raises:
            RuntimeError: if `lake env printenv LEAN_PATH` fails in that project.
        """
        lean_project_path = Path(lean_project_path)
        lean_path = await get_lean_path_async(lean_project_path)
        logger.debug("LEAN_PATH for %s: %s", lean_project_path, lean_path)
        env = {**os.environ, "LEAN_PATH": lean_path}
        sdk_bin_manager = SdkBinManager()

        proc = await asyncio.create_subprocess_exec(
            str(sdk_bin_manager.get_bin_path()),
            cwd=lean_project_path,
            stdin=asyncio.subprocess.PIPE,
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.PIPE,
            bufsize=0,
            env=env,
        )
        return cls(lean_project_path, proc)

    def _to_message_bytes(
        self, method: str, params: Optional[Dict[str, Any] | List[Any]] = None
    ) -> bytes:
        """
        Convert request to a JSON-RPC message with the correct headers.

        Args:
            method: The RPC method to call
            params: Optional parameters for the method

        Returns:
            The JSON-RPC message as a bytes object (in UTF-8)
        """
        json_request = jsonrpcclient.request(method, params)
        request_str = json.dumps(json_request, ensure_ascii=False)
        request_bytes = request_str.encode("utf-8")
        content_length = len(request_bytes)
        return (
            f"Content-Length: {content_length}\r\n\r\n".encode("utf-8") + request_bytes
        )

    async def _write_message(
        self, method: str, params: Optional[Dict[str, Any] | List[Any]] = None
    ):
        """Write a JSON-RPC message to the LeanRPC server."""
        message = self._to_message_bytes(method, params)

        self.process.stdin.write(message)
        await self.process.stdin.drain()

    async def _read_response(self) -> Any:
        """Read the response from the LeanRPC server."""

        # Read the response header
        header = (await self.process.stdout.readline()).decode("utf-8").strip()
        if not header.startswith("Content-Length: "):
            raise RuntimeError(f"Invalid response header: {header}")

        # Parse content length
        content_length = int(header.split(": ")[1])

        # Skip the blank line
        await self.process.stdout.readline()

        # Read the response body
        response_bytes = await self.process.stdout.read(content_length)
        response_str = response_bytes.decode("utf-8")
        # Parse the response
        return jsonrpcclient.parse(json.loads(response_str))

    async def _send_request(
        self, method: str, params: Optional[Dict[str, Any] | List[Any]] = None
    ) -> Any:
        """Send a JSON-RPC request to the LeanRPC server.

        Args:
            method: The RPC method to call
            params: Optional parameters for the method

        Returns:
            The response from the server
        """
        logger.debug(f"Sending message: {method}: {json.dumps(params, indent=4)}")

        async with self.proc_lock:
            await self._write_message(method, params)
            response = await self._read_response()

        if isinstance(response, jsonrpcclient.Ok):
            logger.debug(f"Received response: {json.dumps(response.result, indent=4)}")
            return response.result
        else:
            raise RuntimeError(f"Error from the lean server: {response.message}")

    def close(self):
        """Close the connection to the LeanRPC server."""
        if self.process:
            self.process.stdin.close()
            self.process.stdout.close()
            self.process.stderr.close()
            self.process.terminate()
            self.process.wait()

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        self.close()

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
