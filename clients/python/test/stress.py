#!/usr/bin/env python3
"""Stress the pool: many sessions, branching, holes proved, runaway #evals.

Each session runs 5 blocks with branching, proves one hole in tactic mode, and every
`--runaway-every`-th session also runs a runaway `#eval` (killed by the client deadline,
then the session is replayed). Every response is checked against its expected value.
Afterwards no lean-sdk process may be left, and the peak RSS of any process is reported.

Usage: uv run python test/stress.py [--sessions N] [--pool-size K] [--concurrency C] ...
"""

from __future__ import annotations

import argparse
import asyncio
import os
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from lean_sdk import LeanPool  # noqa: E402
from lean_sdk.schema import CommandResponse, TacticResponse  # noqa: E402
from lean_sdk.sdk_bin_manager import SdkBinManager  # noqa: E402

PROJECT = Path(__file__).resolve().parent / "../../../test/Mathlib"
HEADER = "import Lean.Data.Json"
LOOP = "partial def loop : Nat → Nat\n  | n => loop (n + 1)"


@dataclass
class Stats:
    sessions: int = 0
    blocks: int = 0
    tactics: int = 0
    runaways: int = 0
    replays: int = 0
    failures: list[str] = field(default_factory=list)
    peak_rss: int = 0


def check(stats: Stats, ok: bool, what: str) -> None:
    if not ok:
        stats.failures.append(what)


def infos(block) -> list[str]:
    assert isinstance(block.response, CommandResponse), block.response
    return [m.data for m in block.response.messages if m.severity == "info"]


async def one_session(pool: LeanPool, i: int, runaway: bool, timeout: float, stats: Stats):
    async with pool.session(HEADER) as s:
        b1 = await s.run(f"def base : Nat := {i}" + (f"\n{LOOP}" if runaway else ""), timeout=timeout)
        check(stats, b1.status == "ok", f"s{i} b1 {b1.status} {b1.response}")
        b2 = await s.run(
            f"theorem h : base + 0 = {i} := by sorry", parent=b1, timeout=timeout
        )
        check(stats, b2.status == "sorry", f"s{i} b2 {b2.status}")
        goals = [p.goal for p in b2.proof_states]
        check(stats, goals == [f"⊢ base + 0 = {i}"], f"s{i} b2 goals {goals}")
        b3 = await s.run("#eval base * 2", parent=b1, timeout=timeout)
        check(stats, infos(b3) == [str(2 * i)], f"s{i} b3 {infos(b3)}")
        if runaway:
            r = await s.run("#eval loop 0", parent=b1, timeout=0.5)
            check(stats, r.status == "timeout", f"s{i} runaway {r.status}")
            stats.runaways += 1
        b4 = await s.run("#eval base + 1", parent=b1, timeout=timeout)
        check(stats, infos(b4) == [str(i + 1)], f"s{i} b4 {infos(b4)}")
        b5 = await s.run(f"theorem c : base = {i} := rfl", parent=b2, axioms=True, timeout=timeout)
        check(stats, b5.status == "ok", f"s{i} b5 {b5.status}")
        axioms = {d.decl: d.axioms for d in b5.response.axioms} if b5.status == "ok" else None
        check(stats, axioms == {"c": []}, f"s{i} b5 axioms {axioms}")
        step = await s.apply_tactic(b2.proof_states[0], "rfl", timeout=timeout)
        proved = isinstance(step.response, TacticResponse) and step.response.proofStatus == "Completed"
        check(stats, proved, f"s{i} hole {step.response}")
        stats.blocks += 5 + runaway
        stats.tactics += 1
        stats.replays += s.replays
        check(stats, s.replays == int(runaway), f"s{i} replays {s.replays}")
    stats.sessions += 1


def lean_sdk_pids() -> list[int]:
    """Live processes running the lean-sdk binary (zombies excluded)."""
    binary = str(SdkBinManager().get_bin_path().resolve())
    pids = []
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit():
            continue
        try:
            if os.readlink(entry / "exe") == binary and (entry / "stat").read_text().split()[2] != "Z":
                pids.append(int(entry.name))
        except OSError:
            continue
    return pids


async def sample_rss(pool: LeanPool, stats: Stats, stop: asyncio.Event) -> None:
    while not stop.is_set():
        for pid in pool.pids():
            try:
                for line in Path(f"/proc/{pid}/status").read_text().splitlines():
                    if line.startswith("VmRSS:"):
                        stats.peak_rss = max(stats.peak_rss, int(line.split()[1]) * 1024)
            except OSError:
                pass
        try:
            await asyncio.wait_for(stop.wait(), 0.5)
        except asyncio.TimeoutError:
            pass


async def stress(
    sessions: int = 1000,
    pool_size: int = 8,
    concurrency: int = 16,
    runaway_every: int = 50,
    timeout: float = 30.0,
    recycle_after_sessions: int = 100,
    recycle_rss_bytes: int = 2 * 2**30,
) -> Stats:
    assert not lean_sdk_pids(), "lean-sdk processes are already running; stop them first"
    stats = Stats()
    gate = asyncio.Semaphore(concurrency)
    stop = asyncio.Event()
    async with LeanPool(
        PROJECT,
        size=pool_size,
        grace_s=2.0,
        recycle_after_sessions=recycle_after_sessions,
        recycle_rss_bytes=recycle_rss_bytes,
    ) as pool:
        sampler = asyncio.create_task(sample_rss(pool, stats, stop))

        async def gated(i: int):
            async with gate:
                try:
                    await one_session(pool, i, i % runaway_every == runaway_every - 1, timeout, stats)
                except Exception as e:  # noqa: BLE001 - every failure is reported
                    stats.failures.append(f"s{i} raised {type(e).__name__}: {e}")

        await asyncio.gather(*(gated(i) for i in range(sessions)))
        stop.set()
        await sampler
        stats.processes_started = pool.processes_started  # type: ignore[attr-defined]
    await asyncio.sleep(0.2)
    leftover = lean_sdk_pids()
    if leftover:
        stats.failures.append(f"lean-sdk processes left behind: {leftover}")
    return stats


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--sessions", type=int, default=1000)
    parser.add_argument("--pool-size", type=int, default=8)
    parser.add_argument("--concurrency", type=int, default=16)
    parser.add_argument("--runaway-every", type=int, default=50)
    args = parser.parse_args()
    start = time.monotonic()
    stats = asyncio.run(stress(args.sessions, args.pool_size, args.concurrency, args.runaway_every))
    elapsed = time.monotonic() - start
    print(f"sessions: {stats.sessions}/{args.sessions} in {elapsed:.1f}s "
          f"({stats.sessions / elapsed:.1f}/s), pool size {args.pool_size}")
    print(f"blocks: {stats.blocks}, holes proved: {stats.tactics}, runaway #evals: {stats.runaways}, "
          f"replays: {stats.replays}, processes started: {stats.processes_started}")
    print(f"peak RSS of any process: {stats.peak_rss / 2**20:.0f} MiB")
    print(f"failures: {len(stats.failures)}")
    for f in stats.failures[:20]:
        print("  " + f)
    return 1 if stats.failures else 0


if __name__ == "__main__":
    sys.exit(main())
