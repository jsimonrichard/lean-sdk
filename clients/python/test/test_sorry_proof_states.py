"""Proof states from `sorry`, and filling them in tactic mode.

The server has nothing hole-specific: every `sorry` in a command comes back in `sorries`
with a proof state that `runProofStep` can work on. Clients that want named holes build
them in Lean and send ordinary commands; these tests pin down what they build on.
"""

from pathlib import Path

import pytest
import pytest_asyncio

from lean_sdk import LeanRpcClientAsync, LeanSessionAsync, LeanTacticSessionAsync
from lean_sdk.schema import CommandResponse, LeanError, TacticResponse

PROJECT = Path(__file__).parent / "../../../test/Mathlib"
SORRY = "by sorry"
GOAL = "x y : Nat\nh : x = g y\n⊢ x = y + 1"


@pytest_asyncio.fixture
async def client():
    client = await LeanRpcClientAsync.create(PROJECT)
    yield client
    await client.aclose()


async def run(client, cmd, env=None) -> CommandResponse:
    res = await LeanSessionAsync(client, env).run_command(cmd, axioms=True)
    assert isinstance(res, CommandResponse), res
    return res


@pytest.mark.asyncio
async def test_sorry_reports_goal_proof_state_and_axiom(client):
    e0 = (await run(client, "def g (y : Nat) := y + 1")).env
    res = await run(
        client, f"theorem t (x y : Nat) (h : x = g y) : x = y + 1 := {SORRY}\n#eval g 2", env=e0
    )
    infos = [(m.pos.line, m.data) for m in res.messages if m.severity == "info"]
    assert infos == [(2, "3")]  # the block's #eval output is unaffected
    [sorry] = res.sorries
    assert sorry.goal == GOAL
    assert {d.decl: d.axioms for d in res.axioms} == {"t": ["sorryAx"]}

    # A fill can be checked in tactic mode, without recompiling the block.
    ok = await LeanTacticSessionAsync(client, sorry).apply_tactic("simp [h, g]")
    assert isinstance(ok, TacticResponse)
    assert ok.goals == [] and ok.proofStatus == "Completed"
    # A wrong fill is upstream's "Lean error:" result.
    bad = await LeanTacticSessionAsync(client, sorry).apply_tactic("rfl")
    assert isinstance(bad, LeanError)
    assert bad.message.startswith("Lean error:\nTactic `rfl` failed")


@pytest.mark.asyncio
async def test_children_continue_a_block_with_an_unfilled_sorry(client):
    e0 = (await run(client, f"def g (y : Nat) := y + 1\ntheorem t (y : Nat) : g y = y + 1 := {SORRY}")).env
    res = await run(client, "theorem u : g 1 = 2 := t 1", env=e0)
    assert res.messages == []
    assert {d.decl: d.axioms for d in res.axioms} == {"u": ["sorryAx"]}


@pytest.mark.asyncio
async def test_sorry_proof_state_does_not_see_same_block_constants(client):
    """Upstream repl design: a sorry's proof state uses the env from before the command
    (to rule out self-reference), so constants declared earlier in the same block are
    unknown to a tactic-mode fill. Declare them in a parent block to use them."""
    res = await run(client, f"def g (y : Nat) := y + 1\ntheorem t (y : Nat) : g y = y + 1 := {SORRY}")
    [sorry] = res.sorries
    out = await LeanTacticSessionAsync(client, sorry).apply_tactic("simp [g]")
    assert isinstance(out, LeanError)
    assert "Unknown constant `g`" in out.message
