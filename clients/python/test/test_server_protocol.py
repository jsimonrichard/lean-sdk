"""The server's JSON-RPC behaviour on bad input, tested on raw bytes (no client library)."""

import json
import subprocess

import pytest

from lean_sdk.sdk_bin_manager import SdkBinManager

TIMEOUT_S = 60


def frame(obj: dict) -> bytes:
    body = json.dumps(obj).encode()
    return b"Content-Length: %d\r\n\r\n" % len(body) + body


def request(request_id, method: str, params=None) -> bytes:
    msg = {"jsonrpc": "2.0", "id": request_id, "method": method}
    if params is not None:
        msg["params"] = params
    return frame(msg)


def exchange(stdin: bytes) -> list[dict]:
    """Send `stdin`, close it, and return every response; the server must exit cleanly.

    Runs in the LeanSDK project, so the elan proxy behind the server's sysroot lookup
    (`lean --print-prefix`) picks the toolchain the binary was built with, not elan's
    default (CI has none)."""
    sdk = SdkBinManager()
    proc = subprocess.run(
        [str(sdk.get_bin_path())],
        cwd=sdk.sdk_root,
        input=stdin,
        capture_output=True,
        timeout=TIMEOUT_S,
    )
    assert proc.returncode == 0, proc.stderr.decode()
    responses, out = [], proc.stdout
    while out:
        header, _, rest = out.partition(b"\r\n\r\n")
        assert header.startswith(b"Content-Length: "), out
        length = int(header.removeprefix(b"Content-Length: "))
        responses.append(json.loads(rest[:length]))
        out = rest[length:]
    return responses


def error_code(response: dict) -> int:
    assert "result" not in response, response
    return response["error"]["code"]


def test_empty_input_exits_cleanly():
    assert exchange(b"") == []


def test_unknown_method():
    [resp] = exchange(request(1, "noSuchMethod", {}))
    assert resp["id"] == 1
    assert error_code(resp) == -32601  # methodNotFound


def test_missing_params():
    [resp] = exchange(request(1, "runCommand"))
    assert resp["id"] == 1
    assert error_code(resp) == -32602  # invalidParams


@pytest.mark.parametrize(
    "method,params",
    [
        ("runCommand", {"cmd": 5}),
        ("runCommand", {"env": 0}),
        ("runProofStep", {"tactic": "rfl"}),
        ("pickleEnvironment", {"env": 0}),
    ],
)
def test_ill_typed_params(method, params):
    [resp] = exchange(request(1, method, params))
    assert resp["id"] == 1
    assert error_code(resp) == -32602  # invalidParams


def test_unknown_env_is_upstream_error_result():
    [resp] = exchange(request(1, "runCommand", {"cmd": "def x := 1", "env": 7}))
    assert resp == {"jsonrpc": "2.0", "id": 1, "result": {"message": "Unknown environment."}}


def test_notification_gets_no_response():
    notification = frame({"jsonrpc": "2.0", "method": "runCommand", "params": {"cmd": "#eval 1"}})
    responses = exchange(notification + request(2, "getDiagnostics"))
    assert [r["id"] for r in responses] == [2]


def test_response_sent_to_server_is_rejected():
    [resp] = exchange(frame({"jsonrpc": "2.0", "id": 3, "result": {}}))
    assert resp["id"] == 3
    assert error_code(resp) == -32600  # invalidRequest


def test_malformed_header_is_reported_and_server_continues():
    responses = exchange(b"not a header\r\n" + request(4, "getDiagnostics"))
    assert len(responses) == 2
    assert responses[0]["id"] is None
    assert error_code(responses[0]) == -32700  # parseError
    assert responses[1]["id"] == 4
    assert responses[1]["result"]["numCommandStates"] == 0


def test_requests_are_answered_in_order():
    stdin = b"".join(
        [
            request(1, "runCommand", {"cmd": "def x := 1"}),
            request(2, "runCommand", {"cmd": "#eval x", "env": 0}),
            request(3, "getDiagnostics"),
        ]
    )
    r1, r2, r3 = exchange(stdin)
    assert (r1["id"], r2["id"], r3["id"]) == (1, 2, 3)
    assert r1["result"] == {"env": 0}
    assert r2["result"]["env"] == 1
    assert r2["result"]["messages"][0]["data"] == "1"
    assert r3["result"]["numCommandStates"] == 2


def test_failed_import_is_reported():
    """The header's messages are part of the response: a failed import is not an
    empty, error-free environment."""
    [resp] = exchange(request(1, "runCommand", {"cmd": "import Does.Not.Exist"}))
    [msg] = resp["result"]["messages"]
    assert msg["severity"] == "error"
    assert "unknown module prefix 'Does'" in msg["data"]


def test_header_messages_are_not_repeated_for_children():
    stdin = request(1, "runCommand", {"cmd": "import Does.Not.Exist"}) + request(
        2, "runCommand", {"cmd": "def a : Prop := True", "env": 0}
    )
    _, child = exchange(stdin)
    assert not any("Does" in m["data"] for m in child["result"].get("messages", []))
