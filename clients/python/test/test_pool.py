"""LeanPool: sessions, warm headers, cleanup, recycling, and recovery by replay."""

import asyncio
import os
import signal
from pathlib import Path

import pytest
import pytest_asyncio

from lean_sdk import HeaderError, LeanPool, ReplayMismatch, SessionBroken
from lean_sdk.schema import CommandResponse, LeanError, TacticResponse

PROJECT = Path(__file__).parent / "../../../test/Mathlib"
HEADER = "import Lean.Data.Json"
LOOP = "partial def loop : Nat → Nat\n  | n => loop (n + 1)"
SLOW = "set_option maxRecDepth 100000 in\nexample : ∀ n < 2000, n * n ≥ 0 := by decide"


def alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return Path(f"/proc/{pid}/stat").read_text().split()[2] != "Z"


@pytest_asyncio.fixture
async def pool():
    p = LeanPool(PROJECT, size=2, grace_s=2.0)
    yield p
    pids = p.pids()
    await p.close()
    await asyncio.sleep(0.1)
    assert not any(alive(pid) for pid in pids)


async def diagnostics(pool: LeanPool, header: str) -> dict:
    [worker] = pool._idle[header]
    return await worker.process.request("getDiagnostics")


@pytest.mark.asyncio
async def test_session_blocks_branches_and_tactics(pool):
    async with pool.session(HEADER) as s:
        b1 = await s.run("def base : Nat := 1\ntheorem t : 1 = 1 := sorry", axioms=True)
        assert b1.status == "sorry"
        assert {d.decl: d.axioms for d in b1.response.axioms} == {"base": [], "t": ["sorryAx"]}
        left = await s.run("#eval base + 1", parent=b1)
        right = await s.run("#eval base + 2", parent=b1)
        assert [m.data for m in left.response.messages] == ["2"]
        assert [m.data for m in right.response.messages] == ["3"]
        # The header is in scope.
        b2 = await s.run("#check Lean.Json.compress")
        assert b2.status == "ok"
        bad = await s.run("theorem u : base = 2 := rfl", parent=b1)
        assert bad.status == "error"
        step = await s.apply_tactic(b1.proof_states[0], "rfl")
        assert isinstance(step.response, TacticResponse)
        assert step.response.proofStatus == "Completed"


@pytest.mark.asyncio
async def test_header_is_built_once_per_process_and_reused(pool):
    for i in range(3):
        async with pool.session(HEADER) as s:
            await s.run(f"def x{i} := {i}")
    assert pool.processes_started == 1


@pytest.mark.asyncio
async def test_closing_a_session_deletes_its_envs_and_proof_states(pool):
    async with pool.session(HEADER) as s:
        b = await s.run("theorem t : 1 = 1 := sorry\ntheorem u : 2 = 2 := sorry")
        await s.apply_tactic(b.proof_states[0], "rfl")
    diag = await diagnostics(pool, HEADER)
    assert (diag["numCommandStates"], diag["numProofStates"]) == (1, 0)  # the header env


@pytest.mark.asyncio
async def test_header_error_fails_closed(pool):
    with pytest.raises(HeaderError):
        async with pool.session("import Does.Not.Exist"):
            pass
    assert pool._count == 0


@pytest.mark.asyncio
async def test_a_block_without_env_cannot_be_a_parent(pool):
    async with pool.session(HEADER) as s:
        b = await s.run(SLOW, timeout=0.3)
        assert b.status == "timeout"
        with pytest.raises(ValueError, match="no env"):
            await s.run("#eval 1", parent=b)


@pytest.mark.asyncio
async def test_server_side_timeout_needs_no_kill(pool):
    async with pool.session(HEADER) as s:
        b0 = await s.run("def base : Nat := 1")
        pid = s._worker.process.pid
        b = await s.run(SLOW, parent=b0, timeout=0.3)
        assert b.status == "timeout" and b.response.timeout
        after = await s.run("#eval base", parent=b0)
        assert after.status == "ok"
        assert s._worker.process.pid == pid and s.replays == 0


@pytest.mark.asyncio
async def test_runaway_eval_is_killed_and_the_session_replayed(pool):
    async with pool.session(HEADER) as s:
        b0 = await s.run(LOOP + "\ntheorem t : 1 = 1 := sorry")
        b1 = await s.run("def base : Nat := 1", parent=b0)
        step = await s.apply_tactic(b0.proof_states[0], "skip")
        pid = s._worker.process.pid

        runaway = await s.run("#eval loop 0", parent=b1, timeout=0.5)
        assert runaway.status == "timeout"
        assert isinstance(runaway.response, LeanError) and runaway.response.timeout
        await asyncio.sleep(0.2)  # SIGKILL was sent; let the kernel finish
        assert not alive(pid)

        # The next request replays the session on a fresh process; old handles still work.
        after = await s.run("#eval base", parent=b1)
        assert [m.data for m in after.response.messages] == ["1"]
        assert s.replays == 1 and s._worker.process.pid != pid
        done = await s.apply_tactic(step.proof_state, "rfl")
        assert done.response.proofStatus == "Completed"


@pytest.mark.asyncio
async def test_replay_gives_the_same_responses(pool):
    async with pool.session(HEADER) as s:
        blocks = [await s.run("def a := 1\ntheorem t : a = 1 := sorry", axioms=True)]
        blocks.append(await s.run("#eval a\n#check t", parent=blocks[0]))
        blocks.append(await s.run("theorem bad : a = 2 := rfl", parent=blocks[0]))
        before = [b.response.model_dump() for b in blocks]
        s._worker.process.kill()
        await s.run("#eval 0")  # triggers the replay, which checks every response
        assert s.replays == 1
        # Responses are kept as first recorded; ids aside, the replay matched them.
        assert [b.response.model_dump() for b in blocks] == before


@pytest.mark.asyncio
async def test_replay_mismatch_breaks_the_session(pool):
    async with pool.session(HEADER) as s:
        b = await s.run("#eval 1")
        assert isinstance(b.response, CommandResponse)
        b.response.messages[0].data = "2"  # pretend the server said something else
        s._worker.process.kill()
        with pytest.raises(SessionBroken) as info:
            await s.run("#eval 0")
        assert isinstance(info.value.__cause__, ReplayMismatch)
        with pytest.raises(SessionBroken):
            await s.run("#eval 0")


@pytest.mark.asyncio
async def test_crash_mid_request_is_an_error_and_recovered(pool):
    async with pool.session(HEADER) as s:
        b0 = await s.run("def base : Nat := 1\n" + LOOP)
        pid = s._worker.process.pid
        task = asyncio.create_task(s.run("#eval loop 0", parent=b0))
        await asyncio.sleep(0.5)
        os.kill(pid, signal.SIGKILL)
        crashed = await task
        assert crashed.status == "error"
        assert "crashed" in crashed.response.message
        after = await s.run("#eval base", parent=b0)
        assert after.status == "ok" and s.replays == 1


@pytest.mark.asyncio
async def test_recycling_after_n_sessions():
    async with LeanPool(PROJECT, size=1, recycle_after_sessions=2) as pool:
        for _ in range(5):
            async with pool.session(HEADER) as s:
                await s.run("#eval 1")
        assert pool.processes_started == 3


@pytest.mark.asyncio
async def test_recycling_above_rss():
    async with LeanPool(PROJECT, size=1, recycle_rss_bytes=1) as pool:
        for _ in range(2):
            async with pool.session(HEADER) as s:
                await s.run("#eval 1")
        assert pool.processes_started == 2


@pytest.mark.asyncio
async def test_size_bounds_live_processes_across_headers():
    async with LeanPool(PROJECT, size=2) as pool:
        peak = 0

        async def one(header: str):
            nonlocal peak
            async with pool.session(header) as s:
                peak = max(peak, len(pool.pids()))
                await s.run("#eval 1")
                await asyncio.sleep(0.2)

        await asyncio.gather(*(one(h) for h in ["", HEADER, "", HEADER, "import Lean.Data.Json", ""]))
        assert peak <= 2
        # Switching headers on a full pool retires idle processes of the other header.
        async with pool.session("def h := 1") as s:
            await s.run("#eval h")
        assert len(pool.pids()) <= 2
        retiring = list(pool._retiring)
    # Closing the pool also waited for processes retired in the background.
    assert all(t.done() for t in retiring)
