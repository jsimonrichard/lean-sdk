"""How the clients surface server errors, and getDiagnostics."""

from pathlib import Path

import pytest
import pytest_asyncio

from lean_sdk import (
    LeanRpcClient,
    LeanRpcClientAsync,
    LeanSession,
    LeanSessionAsync,
    LeanTacticSession,
    LeanTacticSessionAsync,
)
from lean_sdk.schema import CommandResponse, Diagnostics, LeanError, Sorry

PROJECT = Path(__file__).parent / "../../../test/Mathlib"


@pytest.fixture
def client():
    with LeanRpcClient(PROJECT) as client:
        yield client


@pytest_asyncio.fixture
async def client_async():
    client = await LeanRpcClientAsync.create(PROJECT)
    yield client
    await client.aclose()


def test_unknown_env(client):
    res = LeanSession(client, env=7).run_command("def x := 1")
    assert res == LeanError(message="Unknown environment.")


def test_unknown_proof_state(client):
    ts = LeanTacticSession(client, Sorry(goal="", proofState=99))
    assert ts.apply_tactic("rfl") == LeanError(message="Unknown proof state.")


def test_unknown_method_raises(client):
    with pytest.raises(RuntimeError, match="Unknown method"):
        client._send_request("noSuchMethod", {})


@pytest.mark.asyncio
async def test_unknown_env_async(client_async):
    session = await LeanSessionAsync.create(client_async, env=7)
    res = await session.run_command("def x := 1")
    assert res == LeanError(message="Unknown environment.")


@pytest.mark.asyncio
async def test_unknown_proof_state_async(client_async):
    ts = LeanTacticSessionAsync(client_async, Sorry(goal="", proofState=99))
    assert await ts.apply_tactic("rfl") == LeanError(message="Unknown proof state.")


@pytest.mark.asyncio
async def test_invalid_params_raises_async(client_async):
    with pytest.raises(RuntimeError, match="Error from the lean server"):
        await client_async._send_request("runCommand", {"cmd": 5})


@pytest.mark.asyncio
async def test_diagnostics_async(client_async):
    before = await client_async.get_diagnostics()
    assert isinstance(before, Diagnostics)
    assert (before.numCommandStates, before.numProofStates) == (0, 0)
    assert before.sysroot
    # The client passes the project's LEAN_PATH, which includes its Mathlib build.
    assert any("mathlib" in p for p in before.searchPath)

    session = await LeanSessionAsync.create(client_async)
    res = await session.run_command("example : 1 = 1 := by sorry")
    assert isinstance(res, CommandResponse)

    after = await client_async.get_diagnostics()
    assert (after.numCommandStates, after.numProofStates) == (1, 1)


@pytest.mark.asyncio
async def test_create_fails_without_a_lake_project(tmp_path):
    with pytest.raises(RuntimeError, match="Failed to get LEAN_PATH"):
        await LeanRpcClientAsync.create(tmp_path)
