"""Smoke test for `python -m lean_sdk.bench` (tiny sizes)."""

from pathlib import Path

import pytest

from lean_sdk.bench import bench, report

PROJECT = Path(__file__).parent / "../../../test/Mathlib"


@pytest.mark.asyncio
async def test_bench_smoke():
    r = await bench(PROJECT.resolve(), "import Lean.Data.Json", sessions=8, pool_size=2, live_envs=5)
    assert r["header_build_s"] > 0
    assert r["rss_with_header_mib"] > r["rss_startup_mib"] > 0
    assert 0 < r["run_p50_ms"] <= r["run_p95_ms"]
    assert 0 < r["prove_hole_p50_ms"] <= r["prove_hole_p95_ms"]
    assert r["sessions_per_s_per_core"] > 0
    assert "sessions/s per core" in report(r)
