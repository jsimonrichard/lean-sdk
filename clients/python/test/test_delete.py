"""deleteEnv / deleteProofState: freed ids are errors afterwards and are never reused."""

from pathlib import Path

import pytest
import pytest_asyncio

from lean_sdk import LeanRpcClient, LeanRpcClientAsync, LeanSession, LeanSessionAsync
from lean_sdk import LeanTacticSessionAsync
from lean_sdk.schema import CommandResponse, LeanError, TacticResponse

PROJECT = Path(__file__).parent / "../../../test/Mathlib"
UNKNOWN_ENV = LeanError(message="Unknown environment.")
UNKNOWN_PROOF_STATE = LeanError(message="Unknown proof state.")


@pytest_asyncio.fixture
async def client():
    client = await LeanRpcClientAsync.create(PROJECT)
    yield client
    await client.aclose()


async def run(client, cmd, env=None) -> CommandResponse:
    res = await LeanSessionAsync(client, env).run_command(cmd)
    assert isinstance(res, CommandResponse), res
    return res


@pytest.mark.asyncio
async def test_deleted_env_is_unknown(client):
    e0 = (await run(client, "def a := 1")).env
    assert await client.delete_env(e0) is None
    assert await LeanSessionAsync(client, e0).run_command("#eval a") == UNKNOWN_ENV
    assert await client.delete_env(e0) == UNKNOWN_ENV


@pytest.mark.asyncio
async def test_unknown_ids(client):
    assert await client.delete_env(123) == UNKNOWN_ENV
    assert await client.delete_proof_state(123) == UNKNOWN_PROOF_STATE


@pytest.mark.asyncio
async def test_ids_are_not_reused(client):
    e0 = (await run(client, "def a := 1")).env
    e1 = (await run(client, "def b := a", env=e0)).env
    assert await client.delete_env(e1) is None
    e2 = (await run(client, "def c := a", env=e0)).env
    assert e2 not in (e0, e1)
    assert e2 > e1


@pytest.mark.asyncio
async def test_branches_survive_deleting_a_sibling_and_the_parent(client):
    e0 = (await run(client, "def a := 1")).env
    left = (await run(client, "def b := a + 1", env=e0)).env
    right = (await run(client, "def b := a + 2", env=e0)).env
    assert await client.delete_env(left) is None
    assert await client.delete_env(e0) is None
    res = await run(client, "#eval b", env=right)
    assert [m.data for m in res.messages] == ["3"]


@pytest.mark.asyncio
async def test_diagnostics_counts_drop(client):
    res = await run(client, "example : 1 = 1 := by sorry")
    [sorry] = res.sorries
    diag = await client.get_diagnostics()
    assert (diag.numCommandStates, diag.numProofStates) == (1, 1)
    assert await client.delete_env(res.env) is None
    assert await client.delete_proof_state(sorry.proofState) is None
    diag = await client.get_diagnostics()
    assert (diag.numCommandStates, diag.numProofStates) == (0, 0)


@pytest.mark.asyncio
async def test_deleted_proof_state_is_unknown(client):
    [sorry] = (await run(client, "example : 1 = 1 := by sorry")).sorries
    assert await client.delete_proof_state(sorry.proofState) is None
    ts = LeanTacticSessionAsync(client, sorry)
    assert await ts.apply_tactic("rfl") == UNKNOWN_PROOF_STATE
    assert await client.delete_proof_state(sorry.proofState) == UNKNOWN_PROOF_STATE


@pytest.mark.asyncio
async def test_proof_state_outlives_its_env(client):
    """Deleting an env does not delete the proof states recorded from it."""
    res = await run(client, "example : 1 = 1 := by sorry")
    assert await client.delete_env(res.env) is None
    res = await LeanTacticSessionAsync(client, res.sorries[0]).apply_tactic("rfl")
    assert isinstance(res, TacticResponse)
    assert res.goals == []
    assert res.proofStatus == "Completed"


def test_delete_sync():
    with LeanRpcClient(PROJECT) as client:
        session = LeanSession(client)
        res = session.run_command("def a := 1")
        assert client.delete_env(res.env) is None
        assert session.run_command("#eval a") == UNKNOWN_ENV
        assert client.delete_proof_state(0) == UNKNOWN_PROOF_STATE
