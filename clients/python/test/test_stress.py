"""A small run of test/stress.py (the full one: 1000 sessions over 8 processes)."""

import pytest

from test.stress import stress


@pytest.mark.asyncio
async def test_stress_small():
    stats = await stress(sessions=60, pool_size=4, concurrency=8, runaway_every=20)
    assert stats.failures == []
    assert stats.sessions == 60 and stats.runaways == 3 and stats.replays == 3
