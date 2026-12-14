"""LeanProcess: request ids, deadlines, death, memory limits."""

import asyncio
import os
import signal
from pathlib import Path

import pytest
import pytest_asyncio

from lean_sdk.process import LeanProcess, LeanServerDied, LeanServerError, LeanServerTimeout

PROJECT = Path(__file__).parent / "../../../test/Mathlib"
RUNAWAY = [
    ("runCommand", {"cmd": "partial def loop : Nat → Nat\n  | n => loop (n + 1)"}),
    ("runCommand", {"cmd": "#eval loop 0", "env": 0}),
]


def gone(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return True
    # A zombie still answers kill(0); it no longer runs.
    return Path(f"/proc/{pid}/stat").read_text().split()[2] == "Z"


@pytest_asyncio.fixture
async def proc():
    p = await LeanProcess.start(PROJECT)
    yield p
    await p.close()


@pytest.mark.asyncio
async def test_concurrent_requests_are_matched_by_id(proc):
    e0 = (await proc.request("runCommand", {"cmd": "def a := 1"}))["env"]
    results = await asyncio.gather(
        *(proc.request("runCommand", {"cmd": f"#eval a + {i}", "env": e0}) for i in range(8))
    )
    assert [r["messages"][0]["data"] for r in results] == [str(1 + i) for i in range(8)]


@pytest.mark.asyncio
async def test_json_rpc_error_raises(proc):
    with pytest.raises(LeanServerError) as info:
        await proc.request("noSuchMethod", {})
    assert info.value.code == -32601
    assert proc.alive


@pytest.mark.asyncio
async def test_deadline_kills_the_process_group(proc):
    await proc.request(*RUNAWAY[0])
    with pytest.raises(LeanServerTimeout):
        await proc.request(*RUNAWAY[1], timeout=1.0)
    assert not proc.alive
    await asyncio.sleep(0.2)
    assert gone(proc.pid)
    with pytest.raises(LeanServerTimeout):
        await proc.request("getDiagnostics")


@pytest.mark.asyncio
async def test_external_death_fails_pending_requests(proc):
    await proc.request(*RUNAWAY[0])
    pending = asyncio.create_task(proc.request(*RUNAWAY[1]))
    await asyncio.sleep(0.5)
    os.kill(proc.pid, signal.SIGKILL)
    with pytest.raises(LeanServerDied, match="exited with code -9"):
        await pending
    assert not proc.alive


@pytest.mark.asyncio
async def test_rss(proc):
    await proc.request("runCommand", {"cmd": "def a := 1"})
    assert 50 * 2**20 < proc.rss_bytes() < 4 * 2**30


@pytest.mark.asyncio
async def test_too_small_address_space_fails_closed():
    p = await LeanProcess.start(PROJECT, max_address_space_bytes=512 * 2**20)
    try:
        with pytest.raises(LeanServerDied):
            await p.request("runCommand", {"cmd": "def a := 1"}, timeout=60)
    finally:
        await p.close()


@pytest.mark.asyncio
async def test_close_lets_the_server_exit(proc):
    await proc.request("runCommand", {"cmd": "def a := 1"})
    await proc.close()
    assert proc._proc.returncode == 0
    with pytest.raises(LeanServerDied, match="closed"):
        await proc.request("getDiagnostics")
