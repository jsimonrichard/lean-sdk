/-
Copyright (c) 2023 Scott Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Morrison
-/
import Lean.Data.Lsp.Communication
import LeanSDK.Commands

/-!
# lean-sdk server

Serves the upstream `repl` command handlers (see `LeanSDK.Commands`) over JSON-RPC 2.0 on
stdin/stdout, framed with `Content-Length` headers as in LSP.

Methods, and the upstream `repl` input each takes as `params`:

| method                | params                                             |
|-----------------------|----------------------------------------------------|
| `runCommand`          | `{"cmd", "env"?, "allTactics"?, "rootGoals"?, "infotree"?, "axioms"?, "timeoutMs"?, "maxHeartbeats"?}` |
| `processFile`         | `{"path", "env"?, ...}`                            |
| `runProofStep`        | `{"tactic", "proofState"}`                         |
| `pickleEnvironment`   | `{"pickleTo", "env"}`                              |
| `unpickleEnvironment` | `{"unpickleEnvFrom"}`                              |
| `pickleProofState`    | `{"pickleTo", "proofState"}`                       |
| `unpickleProofState`  | `{"unpickleProofStateFrom", "env"?}`               |
| `deleteEnv`           | `{"env"}`                                          |
| `deleteProofState`    | `{"proofState"}`                                   |
| `getDiagnostics`      | none                                               |

The `result` of each is exactly what upstream `repl` prints for that input, including
upstream's `{"message": ...}` error object for failures such as an unknown `env`. Two
deliberate differences: for a command without `env`, the header's messages (a failed or
deprecated import) are included; upstream drops them, so a failed import looks like an empty,
error-free environment there. And messages carry Lean's `kind` when Lean tagged them (`trace`
for trace messages; see `LeanSDK.Message`).

`runCommand`'s `axioms: true` is lean-sdk's own: the result gains
`"axioms": [{"decl", "axioms", "line"}]`, one entry per constant the command added (see
`LeanSDK.declAxioms`). Its `timeoutMs` cancels the command on expiry and returns
`{"timeout": true, "message", "messages"}` (see `LeanSDK.runCommandWithOptions`; code run by
`#eval` may ignore the cancellation and hang the server), and `maxHeartbeats` limits that
command alone. `deleteEnv` and `deleteProofState` are lean-sdk's own too: they echo their params, or return
the `{"message": ...}` error for an unknown id. Ids are never reused, so a deleted id stays
unknown. Deleting an env does not delete the proof states recorded from it.
Malformed requests (unknown method, missing or ill-typed `params`) get a JSON-RPC error.
-/

open Lean Lean.Json Lean.JsonRpc Lean.IO.FS.Stream REPL LeanSDK

namespace LeanSDK

/-- Session counters and search path, for checking the server's setup and its memory use. -/
structure Diagnostics where
  searchPath : System.SearchPath
  sysroot : String
  numCommandStates : Nat
  numProofStates : Nat
deriving ToJson, FromJson

def getDiagnostics : M IO Diagnostics := do
  let state ← get
  return {
    searchPath := ((← IO.getEnv "LEAN_PATH").map System.SearchPath.parse).getD []
    sysroot := toString (← Lean.findSysroot)
    numCommandStates := state.cmdStates.size
    numProofStates := state.proofStates.size }

end LeanSDK

instance [ToJson α] [ToJson β] : ToJson (α ⊕ β) where
  toJson x := match x with
  | .inl a => toJson a
  | .inr b => toJson b

abbrev E (m : Type → Type) := ExceptT JsonRpc.Message m

def toMethodInput [FromJson α] (id : RequestID) (params : Option Structured) : E (M IO) α := do
  match params with
  | none => throw <| .responseError id .invalidParams "No parameters" none
  | some p => match fromJson? (toJson p) with
    | .error e => throw <| .responseError id .invalidParams e none
    | .ok input => pure input

def handler (id : RequestID) (method : String) (params : Option Structured) :
    E (M IO) JsonRpc.Message := do
  let result : Json ← match method with
  | "runCommand" => do
    let r : LeanSDK.Command ← toMethodInput id params
    pure <| toJson (← runCommandWithOptions r)
  | "processFile" => do
    let r : REPL.File ← toMethodInput id params
    pure <| toJson (← processFile r)
  | "runProofStep" => do
    let r : REPL.ProofStep ← toMethodInput id params
    pure <| toJson (← runProofStep r)
  | "pickleEnvironment" => do
    let r : REPL.PickleEnvironment ← toMethodInput id params
    pure <| toJson (← (pickleCommandSnapshot r : M IO _))
  | "unpickleEnvironment" => do
    let r : REPL.UnpickleEnvironment ← toMethodInput id params
    pure <| toJson (← unpickleCommandSnapshot r)
  | "pickleProofState" => do
    let r : REPL.PickleProofState ← toMethodInput id params
    pure <| toJson (← (pickleProofSnapshot r : M IO _))
  | "unpickleProofState" => do
    let r : REPL.UnpickleProofState ← toMethodInput id params
    pure <| toJson (← unpickleProofSnapshot r)
  | "deleteEnv" => do
    let r : DeleteEnvironment ← toMethodInput id params
    pure <| toJson (← deleteEnv r)
  | "deleteProofState" => do
    let r : DeleteProofState ← toMethodInput id params
    pure <| toJson (← deleteProofState r)
  | "getDiagnostics" =>
    pure <| toJson (← getDiagnostics)
  | _ => throw <| .responseError id .methodNotFound s!"Unknown method: {method}" none
  return .response id result

def serverLoop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit :=
  StateT.run' loop {}
where loop : M IO Unit := do
  while true do
    try
      match ← stdin.readLspMessage with
      | .request id method params =>
        stdout.writeLspMessage <| match ← handler id method params with
          | .ok msg | .error msg => msg
      | .notification _ _ => pure ()
      | .response id _ =>
        stdout.writeLspMessage <|
          Message.responseError id .invalidRequest "You sent a response, but I'm the server!" none
      | .responseError id _ _ _ =>
        stdout.writeLspMessage <|
          Message.responseError id .invalidRequest "You sent a responseError, but I'm the server!" none
    catch e => match e with
      -- Lean core's `readLspMessage` reports end of input only through this message.
      | .userError "Cannot read LSP message: Stream was closed" =>
        break
      | e =>
        stdout.writeLspMessage (Message.responseError .null .parseError e.toString none)

/-- Main executable function, run as `lake exe lean-sdk`. -/
def main (args : List String) : IO Unit := do
  if args.any (· == "--help") || args.any (· == "-h") then
    IO.println "Usage: lean-sdk [--help | -h]

A Lean server that communicates via JSON-RPC on stdin and stdout.

Options:
  --help, -h    Display this help message and exit"
    return
  -- Once for the whole session; see `LeanSDK.processInput`.
  initSearchPath (← Lean.findSysroot)
  serverLoop (← IO.getStdin) (← IO.getStdout)
