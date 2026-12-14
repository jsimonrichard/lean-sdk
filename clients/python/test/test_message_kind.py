"""Messages carry Lean's `kind`, so that trace messages can be told from a command's output."""

from pathlib import Path

import pytest

from lean_sdk import LeanRpcClientAsync, LeanSessionAsync
from lean_sdk.schema import CommandResponse

PROJECT = Path(__file__).parent / "../../../test/Mathlib"


async def run(cmd: str) -> CommandResponse:
    client = await LeanRpcClientAsync.create(PROJECT)
    try:
        res = await LeanSessionAsync(client).run_command(cmd)
    finally:
        await client.aclose()
    assert isinstance(res, CommandResponse), res
    return res


@pytest.mark.asyncio
async def test_only_trace_messages_have_kind_trace():
    res = await run(
        "set_option trace.Meta.Tactic.simp.rewrite true in\n"
        "example : 0 + 2 = 2 := by simp\n"
        "#eval IO.println \"out\"\n"
        "#eval (dbg_trace \"dbg\"; (3 : Nat))"
    )
    got = [(m.pos.line, m.severity, m.kind, m.data.splitlines()[0]) for m in res.messages]
    assert got == [
        (2, "info", "trace", "[Meta.Tactic.simp.rewrite] Nat.zero_add:1000:"),
        (3, "info", None, "out"),
        (4, "info", None, "dbg"),
        (4, "info", None, "3"),
    ]


@pytest.mark.asyncio
async def test_tagged_warnings_have_their_kind():
    res = await run("theorem t (x : Nat) : True := trivial\ntheorem u : True := sorry")
    assert [(m.pos.line, m.kind) for m in res.messages] == [
        (1, "linter.unusedVariables"),
        (2, "hasSorry"),
    ]
