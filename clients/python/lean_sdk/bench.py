"""Benchmark lean-sdk on a Lake project and a header.

    uv run python -m lean_sdk.bench --project path/to/lake/project --header "import Foo"

Reports:
- the time to build the header env (fresh process);
- memory per process: at startup, with the header env, per live env, after deleting them;
- p50 / p95 latency of `run` and of proving a hole (`apply_tactic` on a `sorry`);
- sessions per second per core, over a pool.

The workload uses only core Lean on top of the header: each session runs 5 blocks with
branching (one with a hole written as `(by trace_state; sorry)`) and proves the hole. Every
block must succeed as expected; a failure aborts the benchmark rather than skewing it.
"""

from __future__ import annotations

import argparse
import asyncio
import json
import os
import statistics
import time
from pathlib import Path
from typing import Optional

from .pool import LeanPool
from .process import LeanProcess
from .schema import TacticResponse

MiB = 2**20


def percentile(xs: list[float], p: float) -> float:
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(round(p / 100 * (len(xs) - 1))))]


async def header_and_memory(project: Path, header: str, live_envs: int) -> dict:
    """Header build time and memory figures, on one fresh process."""
    proc = await LeanProcess.start(project)
    try:
        await proc.request("getDiagnostics")  # the process is up
        rss_start = proc.rss_bytes()
        t = time.monotonic()
        res = await proc.request("runCommand", {"cmd": header})
        header_s = time.monotonic() - t
        if any(m["severity"] == "error" for m in res.get("messages", [])) or "message" in res:
            raise RuntimeError(f"header failed: {res}")
        header_env = res["env"]
        rss_header = proc.rss_bytes()
        envs = []
        for i in range(live_envs):
            r = await proc.request(
                "runCommand",
                {"cmd": f"def bench{i} (n : Nat) : Nat := n + {i}\n"
                        f"theorem bench{i}_spec : bench{i} 0 = {i} := by simp [bench{i}]",
                 "env": header_env},
            )
            envs.append(r["env"])
        rss_live = proc.rss_bytes()
        for e in envs:
            await proc.request("deleteEnv", {"env": e})
        rss_deleted = proc.rss_bytes()
    finally:
        await proc.close()
    return {
        "header_build_s": header_s,
        "rss_startup_mib": rss_start / MiB,
        "rss_with_header_mib": rss_header / MiB,
        "live_envs": live_envs,
        "rss_per_live_env_kib": (rss_live - rss_header) / max(live_envs, 1) / 1024,
        "rss_after_deletes_mib": rss_deleted / MiB,
    }


async def session_workload(pool: LeanPool, header: str, i: int, run_s: list, hole_s: list):
    async def timed(coro, into):
        t = time.monotonic()
        result = await coro
        into.append(time.monotonic() - t)
        return result

    async with pool.session(header) as s:
        b1 = await timed(s.run(f"def base : Nat := {i}"), run_s)
        b2 = await timed(s.run(
            f"theorem h : base + 0 = {i} := (by\n  trace_state\n  sorry)", parent=b1), run_s)
        b3 = await timed(s.run("#eval base * 2", parent=b1), run_s)
        b4 = await timed(s.run("#eval base + 1", parent=b1), run_s)
        b5 = await timed(s.run(f"theorem c : base = {i} := rfl", parent=b2, axioms=True), run_s)
        expected = [(b1, "ok"), (b2, "sorry"), (b3, "ok"), (b4, "ok"), (b5, "ok")]
        for n, (b, status) in enumerate(expected, 1):
            if b.status != status:
                raise RuntimeError(f"session {i} block {n}: {b.status}, expected {status}: {b.response}")
        step = await timed(s.apply_tactic(b2.proof_states[0], "rfl"), hole_s)
        if not (isinstance(step.response, TacticResponse) and step.response.proofStatus == "Completed"):
            raise RuntimeError(f"session {i}: hole not proved: {step.response}")


async def throughput(project: Path, header: str, sessions: int, pool_size: int) -> dict:
    run_s: list[float] = []
    hole_s: list[float] = []
    async with LeanPool(project, size=pool_size) as pool:
        # Warm every process first, so the timing covers serving, not header builds.
        async def warm():
            async with pool.session(header):
                await asyncio.sleep(0.1)
        await asyncio.gather(*(warm() for _ in range(pool_size)))
        started = pool.processes_started
        t = time.monotonic()
        gate = asyncio.Semaphore(pool_size)

        async def gated(i):
            async with gate:
                await session_workload(pool, header, i, run_s, hole_s)

        await asyncio.gather(*(gated(i) for i in range(sessions)))
        elapsed = time.monotonic() - t
        restarted = pool.processes_started - started
    return {
        "sessions": sessions,
        "pool_size": pool_size,
        "elapsed_s": elapsed,
        "sessions_per_s": sessions / elapsed,
        "sessions_per_s_per_core": sessions / elapsed / pool_size,
        "processes_started_while_timing": restarted,
        "run_p50_ms": percentile(run_s, 50) * 1000,
        "run_p95_ms": percentile(run_s, 95) * 1000,
        "run_mean_ms": statistics.fmean(run_s) * 1000,
        "prove_hole_p50_ms": percentile(hole_s, 50) * 1000,
        "prove_hole_p95_ms": percentile(hole_s, 95) * 1000,
    }


async def bench(project: Path, header: str, sessions: int, pool_size: int, live_envs: int) -> dict:
    return {
        "header": header,
        **(await header_and_memory(project, header, live_envs)),
        **(await throughput(project, header, sessions, pool_size)),
    }


def report(r: dict) -> str:
    return "\n".join([
        f"header: {r['header']!r}",
        f"  header env build (fresh process): {r['header_build_s']:.2f} s",
        "memory per process (RSS):",
        f"  at startup:            {r['rss_startup_mib']:8.0f} MiB",
        f"  with the header env:   {r['rss_with_header_mib']:8.0f} MiB",
        f"  per live env:          {r['rss_per_live_env_kib']:8.1f} KiB  ({r['live_envs']} envs)",
        f"  after deleting them:   {r['rss_after_deletes_mib']:8.0f} MiB",
        f"latency ({r['sessions']} sessions; 5 runs and 1 hole each):",
        f"  run:         p50 {r['run_p50_ms']:7.1f} ms   p95 {r['run_p95_ms']:7.1f} ms",
        f"  prove hole:  p50 {r['prove_hole_p50_ms']:7.1f} ms   p95 {r['prove_hole_p95_ms']:7.1f} ms",
        f"throughput (pool of {r['pool_size']}, warm):",
        f"  {r['sessions_per_s']:.1f} sessions/s = {r['sessions_per_s_per_core']:.1f} sessions/s per core"
        f" (processes started while timing: {r['processes_started_while_timing']})",
    ])


def main(argv: Optional[list[str]] = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--project", type=Path, required=True, help="a built Lake project")
    parser.add_argument("--header", default="", help='e.g. "import Foo" (default: none)')
    parser.add_argument("--header-file", type=Path, help="read the header from a file")
    parser.add_argument("--sessions", type=int, default=500)
    parser.add_argument("--pool-size", type=int, default=min(8, os.cpu_count() or 1))
    parser.add_argument("--live-envs", type=int, default=200)
    parser.add_argument("--json", action="store_true", help="print JSON instead of text")
    args = parser.parse_args(argv)
    header = args.header_file.read_text() if args.header_file else args.header
    result = asyncio.run(bench(args.project.resolve(), header, args.sessions, args.pool_size, args.live_envs))
    print(json.dumps(result, indent=2) if args.json else report(result))


if __name__ == "__main__":
    main()
