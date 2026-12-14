"""runCommand's `axioms: true`: each constant a command added, with its axioms."""

from pathlib import Path

import pytest
import pytest_asyncio

from lean_sdk import LeanRpcClient, LeanRpcClientAsync, LeanSession, LeanSessionAsync
from lean_sdk.schema import CommandResponse

PROJECT = Path(__file__).parent / "../../../test/Mathlib"
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}


@pytest_asyncio.fixture
async def client():
    client = await LeanRpcClientAsync.create(PROJECT)
    yield client
    await client.aclose()


async def run(client, cmd, env=None) -> CommandResponse:
    res = await LeanSessionAsync(client, env).run_command(cmd, axioms=True)
    assert isinstance(res, CommandResponse), res
    assert res.axioms is not None
    return res


def by_decl(res: CommandResponse) -> dict[str, tuple[set[str], int | None]]:
    return {d.decl: (set(d.axioms), d.line) for d in res.axioms}


@pytest.mark.asyncio
async def test_plain_and_classical_theorems(client):
    res = await run(
        client,
        "theorem plain : 1 + 1 = 2 := rfl\n"
        "theorem classical (p : Prop) : p ∨ ¬p := Classical.em p",
    )
    assert by_decl(res) == {"plain": (set(), 1), "classical": (TRUSTED, 2)}


@pytest.mark.asyncio
async def test_native_decide(client):
    res = await run(client, "theorem nd : 2 ^ 10 = 1024 := by native_decide")
    axioms, line = by_decl(res)["nd"]
    assert line == 1
    [native] = axioms
    assert native.startswith("nd._native")
    # The auxiliary axiom native_decide adds is itself a constant of the command.
    assert native in by_decl(res)


@pytest.mark.asyncio
async def test_declared_axiom(client):
    res = await run(client, "axiom bad : False\ntheorem usesBad : 1 = 2 := bad.elim")
    assert by_decl(res) == {"bad": ({"bad"}, 1), "usesBad": ({"bad"}, 2)}


@pytest.mark.asyncio
async def test_sorry(client):
    res = await run(client, "theorem s : 1 = 3 := sorry")
    assert by_decl(res) == {"s": ({"sorryAx"}, 1)}


@pytest.mark.asyncio
async def test_dependency_on_another_commands_constant(client):
    e0 = (await run(client, "theorem s : 1 = 3 := sorry")).env
    e1 = (await run(client, "axiom bad : False", env=e0)).env
    res = await run(client, "theorem dep : 1 = 3 ∧ False := ⟨s, bad⟩", env=e1)
    # Only the new constant is listed, with axioms reached through earlier commands.
    assert by_decl(res) == {"dep": ({"sorryAx", "bad"}, 1)}


@pytest.mark.asyncio
async def test_examples_are_not_listed(client):
    """`example`s are not kept in the environment, so they cannot be audited."""
    res = await run(client, "example : 1 = 3 := sorry\ndef f (n : Nat) := n + 1")
    assert by_decl(res) == {"f": (set(), 2)}


@pytest.mark.asyncio
async def test_generated_constants_are_listed(client):
    res = await run(client, "structure P where\n  x : Nat")
    decls = by_decl(res)
    assert decls["P"] == (set(), 1)
    assert {"P.mk", "P.x", "P.rec"} <= decls.keys()


@pytest.mark.asyncio
async def test_axioms_absent_unless_requested(client):
    res = await LeanSessionAsync(client).run_command("theorem plain : 1 + 1 = 2 := rfl")
    assert isinstance(res, CommandResponse)
    assert res.axioms is None


def test_axioms_sync():
    with LeanRpcClient(PROJECT) as client:
        res = LeanSession(client).run_command("theorem s : 1 = 3 := sorry", axioms=True)
        assert [(d.decl, d.axioms, d.line) for d in res.axioms] == [("s", ["sorryAx"], 1)]
