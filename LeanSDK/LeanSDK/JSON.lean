/-
Request and response types that lean-sdk adds to upstream `REPL.JSON`, and the response types
it replaces there (`Message`, `CommandResponse`, `ProofStepResponse`; see "Vendored" below).
-/
import Lean.Data.Json
import REPL.JSON

open Lean

namespace LeanSDK

/-- Delete a stored environment. The response echoes the request. -/
structure DeleteEnvironment where
  env : Nat
deriving ToJson, FromJson

/-- Delete a stored proof state. The response echoes the request. -/
structure DeleteProofState where
  proofState : Nat
deriving ToJson, FromJson

end LeanSDK

namespace LeanSDK

/-- Upstream's `REPL.Command`, plus lean-sdk's options. -/
structure Command extends REPL.Command where
  /--
  List the constants this command added to the environment, each with the axioms it depends
  on (see `DeclAxioms`).
  -/
  axioms : Option Bool := none
  /--
  Wall-clock limit in milliseconds. On expiry the command is cancelled and the result says
  `"timeout": true`. Code run by `#eval` may not notice the cancellation; the client must then
  kill the process.
  -/
  timeoutMs : Option Nat := none
  /-- `maxHeartbeats` for this command (thousands of heartbeats, as `set_option`). -/
  maxHeartbeats : Option Nat := none
deriving ToJson, FromJson

/--
A constant a command added, with every axiom it depends on (`Lean.collectAxioms`): trusted
ones (`propext`, `Classical.choice`, `Quot.sound`) and untrusted ones (`sorryAx`, declared
`axiom`s, `Lean.ofReduceBool` from `native_decide`, ...) alike. Classifying them is up to the
client.
-/
structure DeclAxioms where
  decl : Name
  axioms : Array Name
  /-- The line of the declaration in the command, if Lean recorded a range for it. -/
  line : Option Nat
deriving ToJson, FromJson

end LeanSDK

/-! ## Vendored from upstream `REPL/JSON.lean` (`v4.36.0`)

Copies of upstream's types, which differ only in that a `Message` carries Lean's `kind`.
`CommandResponse` and `ProofStepResponse` are copied because they hold messages. -/

namespace LeanSDK

open REPL (Pos Severity Sorry Tactic)

/--
A Lean message. Unlike upstream's, it carries `kind`, `Lean.Message.kind`, as `lean --json`
does: the message's tag, omitted when it has none. Trace messages (`set_option trace.… true`)
have kind `trace`; they are logged with severity `info`, so this is how a client tells them
from a command's output (`#eval` output has no kind). Other tagged messages include
`hasSorry` ("declaration uses `sorry`"), linter warnings (`linter.unusedVariables`) and named
errors.
-/
structure Message where
  pos : Pos
  endPos : Option Pos
  severity : Severity
  data : String
  kind : Option Name := none
deriving FromJson

instance : ToJson Message where
  toJson m := Json.mkObj <|
    [("pos", toJson m.pos), ("endPos", toJson m.endPos), ("severity", toJson m.severity),
     ("data", toJson m.data)] ++
    match m.kind with | some k => [("kind", toJson k)] | none => []

/-- Construct the JSON representation of a Lean message. -/
def Message.of (m : Lean.Message) : IO Message := do pure <|
  { pos := ⟨m.pos.line, m.pos.column⟩,
    endPos := m.endPos.map fun p => ⟨p.line, p.column⟩,
    severity := match m.severity with
    | .information => .info
    | .warning => .warning
    | .error => .error,
    data := (← m.data.toString).trimAscii.toString
    kind := if m.kind.isAnonymous then none else some m.kind }

/--
A response to a Lean command.
`env` can be used in later calls, to build on the stored environment.
-/
structure CommandResponse where
  env : Nat
  messages : List Message := []
  sorries : List Sorry := []
  tactics : List Tactic := []
  infotree : Option Json := none
deriving FromJson

instance : ToJson CommandResponse where
  toJson r := Json.mkObj <| .flatten [
    [("env", r.env)],
    REPL.Json.nonemptyList "messages" r.messages,
    REPL.Json.nonemptyList "sorries" r.sorries,
    REPL.Json.nonemptyList "tactics" r.tactics,
    match r.infotree with | some j => [("infotree", j)] | none => []
  ]

/--
A response to a Lean tactic.
`proofState` can be used in later calls, to run further tactics.
-/
structure ProofStepResponse where
  proofState : Nat
  goals : List String
  messages : List Message := []
  sorries : List Sorry := []
  traces : List String
  proofStatus : String
deriving FromJson

instance : ToJson ProofStepResponse where
  toJson r := Json.mkObj <| .flatten [
    [("proofState", r.proofState)],
    [("goals", toJson r.goals)],
    REPL.Json.nonemptyList "messages" r.messages,
    REPL.Json.nonemptyList "sorries" r.sorries,
    REPL.Json.nonemptyList "traces" r.traces,
    [("proofStatus", r.proofStatus)]
  ]

end LeanSDK
