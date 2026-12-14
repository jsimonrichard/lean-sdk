/-
Request and response types that lean-sdk adds to upstream `REPL.JSON`.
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
