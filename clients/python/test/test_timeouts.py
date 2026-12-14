"""runCommand's timeoutMs and maxHeartbeats."""

import json
import select
import subprocess
import time
from pathlib import Path

import pytest
import pytest_asyncio

from lean_sdk import LeanRpcClientAsync, LeanSessionAsync
from lean_sdk.schema import CommandResponse, LeanError
from lean_sdk.sdk_bin_manager import SdkBinManager

PROJECT = Path(__file__).parent / "../../../test/Mathlib"
# Takes several seconds to elaborate; checks for cancellation as it goes.
SLOW = "set_option maxRecDepth 100000 in\nexample : ∀ n < 2000, n * n ≥ 0 := by decide"
# Needs more than 1000 heartbeats, finishes quickly under the default limit.
MEDIUM = "example : ∀ n < 50, n * n ≥ 0 := by decide"


@pytest_asyncio.fixture
async def client():
    client = await LeanRpcClientAsync.create(PROJECT)
    yield client
    await client.aclose()


async def run(client, cmd, env=None, **kwargs):
    return await LeanSessionAsync(client, env).run_command(cmd, **kwargs)


@pytest.mark.asyncio
async def test_slow_tactic_times_out(client):
    e0 = (await run(client, "def base : Nat := 1")).env
    start = time.monotonic()
    res = await run(client, "theorem a : base = 1 := rfl\n" + SLOW, env=e0, timeout_ms=300)
    elapsed = time.monotonic() - start
    assert isinstance(res, LeanError), res
    assert res.timeout
    assert "timed out after 300 ms" in res.message
    assert elapsed < 3, elapsed


@pytest.mark.asyncio
async def test_timed_out_command_leaves_nothing_behind(client):
    e0 = (await run(client, "def base : Nat := 1")).env
    res = await run(client, "example : base = 1 := by sorry\n" + SLOW, env=e0, timeout_ms=300)
    assert isinstance(res, LeanError) and res.timeout
    diag = await client.get_diagnostics()
    # Only the header env: the incomplete env and the sorry's proof state were deleted.
    assert (diag.numCommandStates, diag.numProofStates) == (1, 0)


@pytest.mark.asyncio
async def test_other_branches_survive_a_timeout(client):
    e0 = (await run(client, "def base : Nat := 1")).env
    e1 = (await run(client, "def left := base + 1", env=e0)).env
    res = await run(client, SLOW, env=e0, timeout_ms=300)
    assert isinstance(res, LeanError) and res.timeout
    for env, expected in [(e0, "1"), (e1, "2")]:
        out = await run(client, "#eval " + ("base" if env == e0 else "left"), env=env)
        assert [m.data for m in out.messages] == [expected]


@pytest.mark.asyncio
async def test_fast_command_is_unaffected_by_timeout(client):
    res = await run(client, "theorem t : 1 + 1 = 2 := rfl", timeout_ms=10_000)
    assert isinstance(res, CommandResponse)
    assert res.messages == []


@pytest.mark.asyncio
async def test_max_heartbeats(client):
    e0 = (await run(client, "def base : Nat := 1")).env
    res = await run(client, MEDIUM, env=e0, max_heartbeats=1)
    assert isinstance(res, CommandResponse)
    [msg] = res.messages
    assert msg.severity == "error"
    assert "maximum number of heartbeats (1)" in msg.data
    # The limit applied to that command only: its env and its parent are not limited.
    for env in (e0, res.env):
        ok = await run(client, MEDIUM, env=env)
        assert isinstance(ok, CommandResponse) and ok.messages == [], ok


def frame(request_id: int, method: str, params: dict) -> bytes:
    body = json.dumps(
        {"jsonrpc": "2.0", "id": request_id, "method": method, "params": params}
    ).encode()
    return b"Content-Length: %d\r\n\r\n" % len(body) + body


def test_runaway_eval_needs_a_process_kill():
    """Known limit: compiled code run by `#eval` never checks the cancel token, so the
    in-Lean timeout cannot stop it and the server does not answer. The client's timeout
    (kill the process, replay the session) is the real guarantee."""
    sdk = SdkBinManager()
    proc = subprocess.Popen(
        [str(sdk.get_bin_path())],
        cwd=sdk.sdk_root,  # toolchain for the sysroot lookup; see test_server_protocol
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )
    try:
        proc.stdin.write(
            frame(1, "runCommand", {"cmd": "partial def loop : Nat → Nat\n  | n => loop (n + 1)"})
            + frame(2, "runCommand", {"cmd": "#eval loop 0", "env": 0, "timeoutMs": 500})
        )
        proc.stdin.flush()
        # The first response arrives; the second never does, long after its timeout.
        header = proc.stdout.readline()
        length = int(header.removeprefix(b"Content-Length: "))
        proc.stdout.readline()
        assert json.loads(proc.stdout.read(length))["result"] == {"env": 0}
        ready, _, _ = select.select([proc.stdout], [], [], 5)
        assert ready == [], "the runaway #eval was stopped: update the docs and this test"
    finally:
        proc.kill()
        proc.wait()
