/-
Request and response types that lean-sdk adds to upstream `REPL.JSON`.
-/
import Lean.Data.Json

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
