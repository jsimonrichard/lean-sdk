/-
Copyright (c) 2023 Scott Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Morrison
-/
import REPL.Frontend

open Lean Elab

namespace LeanSDK

/-- Per-request frontend settings that upstream `repl` does not have. -/
structure FrontendOptions where
  /--
  Setting this token cancels the command: every command snapshot's own cancel token is set
  (`SnapshotTask.cancelRec`, as the language server does), so elaboration stops at its next
  `checkInterrupted`. Code compiled and run by `#eval` does not check it.
  -/
  cancelTk? : Option IO.CancelToken := none
  /--
  `maxHeartbeats` (in thousands, as `set_option maxHeartbeats`) for this command only. The
  resulting environment keeps the parent's setting, so a `set_option maxHeartbeats` inside the
  command does not persist when this is given.
  -/
  maxHeartbeats? : Option Nat := none

open Language in
/--
Wait for every command snapshot and assemble the final command state, with the messages of
all snapshots and the info trees of the top-level ones.

Copied from Lean core's `IO.processCommandsIncrementally.go` (v4.36.0, `Lean/Elab/Frontend.lean`),
which is not exported.
-/
partial def collectCommandState (initialSnap : Language.Lean.CommandParsedSnapshot)
    (t : Task Language.Lean.CommandParsedSnapshot) (commands : Array Language.Lean.CommandParsedSnapshot) :
    Command.State :=
  let snap := t.get
  let commands := commands.push snap
  if let some next := snap.nextCmdSnap? then
    collectCommandState initialSnap next.task commands
  else
    let messages := toSnapshotTree initialSnap
      |>.getAll.map (·.diagnostics.msgLog)
      |>.foldl (· ++ ·) {}
    let trees := commands.map (·.elabSnap.infoTreeSnap.get.infoTree?) |>.filterMap id |>.toPArray'
    { snap.elabSnap.resultSnap.get.cmdState with messages, infoState.trees := trees }

/--
Upstream `REPL.Frontend`'s `IO.processCommandsWithInfoTrees`, cancellable through
`cancelTk?`. `IO.processCommands` is `Language.Lean.processCommands` followed by waiting for
the snapshots; doing the two here gives access to the snapshot tree, whose cancel tokens are
what cancellation sets.
-/
def processCommandsWithInfoTrees
    (inputCtx : Parser.InputContext) (parserState : Parser.ModuleParserState)
    (commandState : Command.State) (cancelTk? : Option IO.CancelToken) :
    IO (Command.State × List Message × List InfoTree) := do
  let commandState := { commandState with infoState.enabled := true }
  let task ← Language.Lean.processCommands inputCtx parserState commandState
  if let some tk := cancelTk? then
    tk.onSet <| Language.SnapshotTask.cancelRec { stx? := none, cancelTk? := none, task }
  let s := collectCommandState task.get task #[]
  pure (s, s.messages.toList, s.infoState.trees.toList)

/-- Set (`some v`) or clear (`none`) `maxHeartbeats` in every scope of `s`. -/
private def setMaxHeartbeats (s : Command.State) (v? : Option DataValue) : Command.State :=
  { s with scopes := s.scopes.map fun sc => { sc with opts := match v? with
    | some v => sc.opts.insert `maxHeartbeats v
    | none => sc.opts.erase `maxHeartbeats } }

/--
Upstream `REPL.Frontend`'s `IO.processInput`, minus its per-call search-path setup, plus
`FrontendOptions`.

Upstream runs `Lean.initSearchPath (← Lean.findSysroot)` on every call. Without
`LEAN_SYSROOT` set, `findSysroot` starts a `lean --print-prefix` process, which through
elan's `lean` proxy costs about 0.5 s per command. lean-sdk sets the search path once at
startup (`main`) instead; it does not change while the server runs.

`enableInitializersExecution` stays per import: `withImporting` turns initializer execution
off again after every import, so a later fresh header would otherwise import without it.
-/
def processInput (input : String) (cmdState? : Option Command.State)
    (opts : Options := {}) (fileName : Option String := none) (frontend : FrontendOptions := {}) :
    IO (Command.State × Command.State × List Message × List InfoTree) := unsafe do
  let fileName   := fileName.getD "<input>"
  let inputCtx   := Parser.mkInputContext input fileName
  let (parserState, cmdStateBefore) ← match cmdState? with
  | none => do
    enableInitializersExecution
    -- Split the processing into two phases to prevent self-reference in proofs in tactic mode
    let (header, parserState, messages) ← Parser.parseHeader inputCtx
    let (env, messages) ← processHeader header opts messages inputCtx
    pure (parserState, Command.mkState env messages opts)
  | some cmdStateBefore => pure ({}, cmdStateBefore)
  let parentHeartbeats? := cmdStateBefore.scopes.head!.opts.find? `maxHeartbeats
  let cmdStateRun := match frontend.maxHeartbeats? with
    | some n => setMaxHeartbeats cmdStateBefore (some (.ofNat n))
    | none => cmdStateBefore
  let (cmdStateAfter, messages, trees) ←
    processCommandsWithInfoTrees inputCtx parserState cmdStateRun frontend.cancelTk?
  let cmdStateAfter := match frontend.maxHeartbeats? with
    | some _ => setMaxHeartbeats cmdStateAfter parentHeartbeats?
    | none => cmdStateAfter
  -- The header's messages (e.g. an import that failed) live in `cmdStateBefore`, but the
  -- language processor reports only each command's own messages, so they would be lost and
  -- a failed import would look like an empty, error-free environment.
  let headerMessages := if cmdState?.isNone then cmdStateBefore.messages.toList else []
  return (cmdStateBefore, cmdStateAfter, headerMessages ++ messages, trees)

end LeanSDK
