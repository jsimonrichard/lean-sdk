import json
import subprocess
from typing import Any, Dict, List, Optional
import jsonrpcclient
from pathlib import Path
import logging
from copy import deepcopy
from .async_ import *  # noqa: F403
from .async_ import _run_params
from .pool import (  # noqa: F401
    Block,
    HeaderError,
    LeanPool,
    ProofState,
    ReplayMismatch,
    Session,
    SessionBroken,
    TacticStep,
    block_status,
)
from .process import LeanProcess, LeanServerDied, LeanServerError, LeanServerTimeout  # noqa: F401
from .sdk_bin_manager import SdkBinManager
from .schema import CommandResponse, LeanError, MessageSeverity, Sorry, TacticResponse

logger = logging.getLogger(__name__)


class LeanRpcClient:
    def __init__(self, lean_project_path: Path | str):
        """Initialize the LeanRPC client.

        Args:
            lean_project_path: Path to the Lean project, which must have the LeanSDK as a git dependency.
        """
        self.lean_project_path = Path(lean_project_path)
        # `lake env` gives the server the project's LEAN_PATH, so the project need not
        # depend on lean-sdk.
        self.process = subprocess.Popen(
            ["lake", "env", str(SdkBinManager().get_bin_path())],
            cwd=self.lean_project_path,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=0,
        )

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

    def _write_message(
        self, method: str, params: Optional[Dict[str, Any] | List[Any]] = None
    ):
        """Write a JSON-RPC message to the LeanRPC server."""
        message = self._to_message_bytes(method, params)

        self.process.stdin.write(message)
        self.process.stdin.flush()

    def _read_response(self) -> Any:
        """Read the response from the LeanRPC server."""

        # Read the response header
        header = self.process.stdout.readline().decode("utf-8").strip()
        if not header.startswith("Content-Length: "):
            raise RuntimeError(f"Invalid response header: {header}")

        # Parse content length
        content_length = int(header.split(": ")[1])

        # Skip the blank line
        self.process.stdout.readline()

        # Read the response body
        response_bytes = self.process.stdout.read(content_length)
        response_str = response_bytes.decode("utf-8")
        # Parse the response
        return jsonrpcclient.parse(json.loads(response_str))

    def _send_request(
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
        self._write_message(method, params)

        response = self._read_response()
        if isinstance(response, jsonrpcclient.Ok):
            logger.debug(f"Received response: {json.dumps(response.result, indent=4)}")
            return response.result
        else:
            raise RuntimeError(f"Error from the lean server: {response.message}")

    def delete_env(self, env: int) -> Optional[LeanError]:
        """Free a stored environment. Its id stays unknown afterwards (ids are never reused).

        Proof states recorded from that environment are not deleted with it.
        """
        res = self._send_request("deleteEnv", params={"env": env})
        return LeanError(**res) if "message" in res else None

    def delete_proof_state(self, proof_state: int) -> Optional[LeanError]:
        """Free a stored proof state. Its id stays unknown afterwards."""
        res = self._send_request("deleteProofState", params={"proofState": proof_state})
        return LeanError(**res) if "message" in res else None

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


class LeanSession:
    def __init__(
        self,
        client: LeanRpcClient,
        env: Optional[int] = None,
        tactic_sessions: Optional[List["LeanTacticSession"]] = None,
        imports: Optional[List[str]] = None,
    ):
        self.client = client
        self.env = env
        self.tactic_sessions = tactic_sessions or []

        if env and imports:
            raise RuntimeError(
                "Cannot specify both env and imports because imports have to stated at the top of the file"
            )

        if imports:
            res = self.run_command(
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

    def run_command(
        self,
        command: str,
        axioms: bool = False,
        timeout_ms: Optional[int] = None,
        max_heartbeats: Optional[int] = None,
    ):
        """Run `command` on this session's env; see `LeanSessionAsync.run_command`."""
        res = self.client._send_request(
            "runCommand", params=_run_params(command, self.env, axioms, timeout_ms, max_heartbeats)
        )

        if "message" in res:
            return LeanError(**res)

        res = CommandResponse(**res)
        self.env = res.env

        if res.sorries:
            self.tactic_sessions = [
                LeanTacticSession(self.client, sorry) for sorry in res.sorries
            ]

        return res

    def fork(self):
        return LeanSession(
            self.client,
            self.env,
            tactic_sessions=deepcopy(self.tactic_sessions),
        )


class LeanTacticSession:
    def __init__(
        self,
        client: LeanRpcClient,
        sorry: Sorry,
        tactic_sessions: Optional[List["LeanTacticSession"]] = None,
    ):
        self.client = client
        self.sorry = sorry
        self.proof_state = self.sorry.proofState
        self.goals = [self.sorry.goal]
        self.tactic_sessions = tactic_sessions or []

    def apply_tactic(self, tactic: str):
        res = self.client._send_request(
            "runProofStep", params={"tactic": tactic, "proofState": self.proof_state}
        )

        if "message" in res:
            return LeanError(**res)

        res = TacticResponse(**res)
        self.proof_state = res.proofState
        self.goals = res.goals

        if res.sorries:
            self.tactic_sessions = [
                LeanTacticSession(self.client, sorry) for sorry in res.sorries
            ]

        return res

    def fork(self):
        return LeanTacticSession(
            self.client,
            self.sorry,
            tactic_sessions=deepcopy(self.tactic_sessions),
        )
