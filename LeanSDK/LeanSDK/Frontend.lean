/-
Copyright (c) 2023 Scott Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Morrison
-/
import REPL.Frontend

open Lean Elab

namespace LeanSDK

/--
Upstream `REPL.Frontend`'s `IO.processInput`, minus its per-call search-path setup.

Upstream runs `Lean.initSearchPath (← Lean.findSysroot)` on every call. Without
`LEAN_SYSROOT` set, `findSysroot` starts a `lean --print-prefix` process, which through
elan's `lean` proxy costs about 0.5 s per command. lean-sdk sets the search path once at
startup (`main`) instead; it does not change while the server runs.

`enableInitializersExecution` stays per import: `withImporting` turns initializer execution
off again after every import, so a later fresh header would otherwise import without it.
-/
def processInput (input : String) (cmdState? : Option Command.State)
    (opts : Options := {}) (fileName : Option String := none) :
    IO (Command.State × Command.State × List Message × List InfoTree) := unsafe do
  let fileName   := fileName.getD "<input>"
  let inputCtx   := Parser.mkInputContext input fileName
  match cmdState? with
  | none => do
    enableInitializersExecution
    -- Split the processing into two phases to prevent self-reference in proofs in tactic mode
    let (header, parserState, messages) ← Parser.parseHeader inputCtx
    let (env, messages) ← processHeader header opts messages inputCtx
    let headerOnlyState := Command.mkState env messages opts
    let (cmdState, messages, trees) ←
      IO.processCommandsWithInfoTrees inputCtx parserState headerOnlyState
    return (headerOnlyState, cmdState, messages, trees)
  | some cmdStateBefore => do
    let parserState : Parser.ModuleParserState := {}
    let (cmdStateAfter, messages, trees) ←
      IO.processCommandsWithInfoTrees inputCtx parserState cmdStateBefore
    return (cmdStateBefore, cmdStateAfter, messages, trees)

end LeanSDK
