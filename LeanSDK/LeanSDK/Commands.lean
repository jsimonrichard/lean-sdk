/-
Copyright (c) 2023 Scott Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Morrison
-/
import REPL.JSON
import REPL.Frontend
import REPL.Util.Path
import REPL.Lean.ContextInfo
import REPL.Lean.Environment
import REPL.Lean.InfoTree
import REPL.Lean.InfoTree.ToJson
import REPL.Snapshots
import LeanSDK.Frontend
import LeanSDK.JSON

/-!
# Command handlers

Vendored from upstream `repl` `v4.36.0` (`REPL/Main.lean`, the `namespace REPL` section), so
that the session state and handlers can diverge from upstream where lean-sdk needs it.
Everything else (JSON types, snapshots, frontend, info trees) is imported from the `REPL`
package unchanged, except the response types that hold messages (see `LeanSDK.Message`).

Keep the vendored part diffable against upstream; lean-sdk's own handlers go after the
"lean-sdk additions" marker:
`diff <(sed -n '/^namespace REPL/,/^end REPL/p' REPL/Main.lean) <(sed -n '/^namespace LeanSDK/,/lean-sdk additions/p' LeanSDK/Commands.lean)`.
-/

open Lean Elab
open REPL hiding Message CommandResponse ProofStepResponse

namespace LeanSDK

/-- The monadic state for the Lean REPL. -/
structure State where
  /--
  Environment snapshots after complete declarations.
  The user can run a declaration in a given environment using `{"cmd": "def f := 37", "env": 17}`.
  -/
  cmdStates : Std.HashMap Nat CommandSnapshot := {}
  /--
  Proof states after individual tactics.
  The user can run a tactic in a given proof state using `{"tactic": "exact 42", "proofState": 5}`.
  Declarations with containing `sorry` record a proof state at each sorry,
  and report the numerical index for the recorded state at each sorry.
  -/
  proofStates : Std.HashMap Nat ProofSnapshot := {}
  /-- The id the next recorded `CommandSnapshot` gets. Ids are never reused. -/
  nextEnvId : Nat := 0
  /-- The id the next recorded `ProofSnapshot` gets. Ids are never reused. -/
  nextProofStateId : Nat := 0

/--
The Lean REPL monad.

We only use this with `m := IO`, but it is set up as a monad transformer for flexibility.
-/
abbrev M (m : Type → Type) := StateT State m

variable [Monad m] [MonadLiftT IO m]

/-- Record an `CommandSnapshot` into the REPL state, returning its index for future use. -/
def recordCommandSnapshot (state : CommandSnapshot) : M m Nat := do
  let id := (← get).nextEnvId
  modify fun s => { s with cmdStates := s.cmdStates.insert id state, nextEnvId := id + 1 }
  return id

/-- Record a `ProofSnapshot` into the REPL state, returning its index for future use. -/
def recordProofSnapshot (proofState : ProofSnapshot) : M m Nat := do
  let id := (← get).nextProofStateId
  modify fun s =>
    { s with proofStates := s.proofStates.insert id proofState, nextProofStateId := id + 1 }
  return id

def sorries (trees : List InfoTree) (env? : Option Environment) (rootGoals? : Option (List MVarId))
: M m (List Sorry) :=
  trees.flatMap InfoTree.sorries |>.filter (fun t => match t.2.1 with
    | .term _ none => false
    | _ => true ) |>.mapM
      fun ⟨ctx, g, pos, endPos⟩ => do
        let (goal, proofState) ← match g with
        | .tactic g => do
          let lctx ← ctx.runMetaM {} do
              match ctx.mctx.findDecl? g with
              | some decl => return decl.lctx
              | none => throwError "unknown metavariable '{g}'"
          let s ← ProofSnapshot.create ctx lctx env? [g] rootGoals?
          pure ("\n".intercalate <| (← s.ppGoals).map fun s => s!"{s}", some s)
        | .term lctx (some t) => do
          let s ← ProofSnapshot.create ctx lctx env? [] rootGoals? [t]
          pure ("\n".intercalate <| (← s.ppGoals).map fun s => s!"{s}", some s)
        | .term _ none => unreachable!
        let proofStateId ← proofState.mapM recordProofSnapshot
        return Sorry.of goal pos endPos proofStateId

def ppTactic (ctx : ContextInfo) (stx : Syntax) : IO Format :=
  ctx.runMetaM {} try
    Lean.PrettyPrinter.ppTactic ⟨stx⟩
  catch _ =>
    pure "<failed to pretty print>"

def tactics (trees : List InfoTree) (env? : Option Environment) : M m (List Tactic) :=
  trees.flatMap InfoTree.tactics |>.mapM
    fun ⟨ctx, stx, rootGoals, goals, pos, endPos, ns⟩ => do
      let proofState := some (← ProofSnapshot.create ctx none env? goals rootGoals)
      let goals := s!"{(← ctx.ppGoals goals)}".trimAscii.toString
      let tactic := Format.pretty (← ppTactic ctx stx)
      let proofStateId ← proofState.mapM recordProofSnapshot
      return Tactic.of goals tactic pos endPos proofStateId ns

def collectRootGoalsAsSorries (trees : List InfoTree) (env? : Option Environment) : M m (List Sorry) := do
  trees.flatMap InfoTree.rootGoals |>.mapM
    fun ⟨ctx, goals, pos⟩ => do
      let proofState := some (← ProofSnapshot.create ctx none env? goals goals)
      let goals := s!"{(← ctx.ppGoals goals)}".trimAscii.toString
      let proofStateId ← proofState.mapM recordProofSnapshot
      return Sorry.of goals pos pos proofStateId


private def collectFVarsAux : Expr → NameSet
  | .fvar fvarId => NameSet.empty.insert fvarId.name
  | .app fm arg => (collectFVarsAux fm).merge $ collectFVarsAux arg
  | .lam _ binderType body _ => (collectFVarsAux binderType).merge $ collectFVarsAux body
  | .forallE _ binderType body _ => (collectFVarsAux binderType).merge $ collectFVarsAux body
  | .letE _ type value body _ => ((collectFVarsAux type).merge $ collectFVarsAux value).merge $ collectFVarsAux body
  | .mdata _ expr => collectFVarsAux expr
  | .proj _ _ struct => collectFVarsAux struct
  | _ => NameSet.empty

/-- Collect all fvars in the expression, and return their names. -/
private def collectFVars (e : Expr) : MetaM (Array Expr) := do
  let names := collectFVarsAux e
  let mut fvars := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then
      continue
    if names.contains ldecl.fvarId.name then
      fvars := fvars.push $ .fvar ldecl.fvarId
  return fvars


private def abstractAllLambdaFVars (e : Expr) : MetaM Expr := do
  let mut e' := e
  while e'.hasFVar do
    let fvars ← collectFVars e'
    if fvars.isEmpty then
      break
    e' ← Meta.mkLambdaFVars fvars e'
  return e'

/--
Evaluates the current status of a proof, returning a string description.
Main states include:
- "Completed": Proof is complete and type checks successfully
- "Incomplete": When goals remain, or proof contains sorry/metavariables
- "Error": When kernel type checking errors occur

Inspired by LeanDojo REPL's status tracking.
-/
def getProofStatus (proofState : ProofSnapshot) : M m String := do
  match proofState.tacticState.goals with
    | [] =>
      let res := proofState.runMetaM do
        match proofState.rootGoals with
        | [goalId] =>
          goalId.withContext do
          match proofState.metaState.mctx.getExprAssignmentCore? goalId with
          | none => return "Error: Goal not assigned"
          | some pf => do
            let pf ← instantiateMVars pf

            -- First check that the proof has the expected type
            let pft ← Meta.inferType pf >>= instantiateMVars
            let expectedType ← Meta.inferType (mkMVar goalId) >>= instantiateMVars
            unless (← Meta.isDefEq pft expectedType) do
              return s!"Error: proof has type {pft} but root goal has type {expectedType}"

            let pf ← abstractAllLambdaFVars pf
            let pft ← Meta.inferType pf >>= instantiateMVars

            if pf.hasExprMVar then
              return "Incomplete: contains metavariable(s)"

            -- Find all level parameters
            let usedLevels := collectLevelParams {} pft
            let usedLevels := collectLevelParams usedLevels pf

            let decl := Declaration.defnDecl {
              name := Name.anonymous,
              type := pft,
              value := pf,
              levelParams := usedLevels.params.toList,
              hints := ReducibilityHints.opaque,
              safety := DefinitionSafety.safe
            }

            try
              let _ ← addDecl decl
            catch ex =>
              return s!"Error: kernel type check failed: {← ex.toMessageData.toString}"

            if pf.hasSorry then
              return "Incomplete: contains sorry"
            return "Completed"

        | _ => return "Not verified: more than one initial goal"
      return (← res).fst

    | _ => return "Incomplete: open goals remain"

/-- Record a `ProofSnapshot` and generate a JSON response for it. -/
def createProofStepReponse (proofState : ProofSnapshot) (old? : Option ProofSnapshot := none) :
    M m ProofStepResponse := do
  let messages := proofState.newMessages old?
  let messages ← messages.mapM fun m => Message.of m
  let traces ← proofState.newTraces old?
  let trees := proofState.newInfoTrees old?
  let trees ← match old? with
  | some old => do
    let (ctx, _) ← old.runMetaM do return { ← CommandContextInfo.save with }
    let ctx := PartialContextInfo.commandCtx ctx
    pure <| trees.map fun t => InfoTree.context ctx t
  | none => pure trees
  -- For debugging purposes, sometimes we print out the trees here:
  -- trees.forM fun t => do IO.println (← t.format)
  let sorries ← sorries trees none (some proofState.rootGoals)
  let id ← recordProofSnapshot proofState
  return {
    proofState := id
    goals := (← proofState.ppGoals).map fun s => s!"{s}"
    messages
    sorries
    traces
    proofStatus := (← getProofStatus proofState) }

/-- Pickle a `CommandSnapshot`, generating a JSON response. -/
def pickleCommandSnapshot (n : PickleEnvironment) : M m (CommandResponse ⊕ Error) := do
  match (← get).cmdStates[n.env]? with
  | none => return .inr ⟨"Unknown environment."⟩
  | some env =>
    discard <| env.pickle n.pickleTo
    return .inl { env := n.env }

/-- Unpickle a `CommandSnapshot`, generating a JSON response. -/
def unpickleCommandSnapshot (n : UnpickleEnvironment) : M IO CommandResponse := do
  let (env, _) ← CommandSnapshot.unpickle n.unpickleEnvFrom
  let env ← recordCommandSnapshot env
  return { env }

/-- Pickle a `ProofSnapshot`, generating a JSON response. -/
-- This generates a new identifier, which perhaps is not what we want?
def pickleProofSnapshot (n : PickleProofState) : M m (ProofStepResponse ⊕ Error) := do
  match (← get).proofStates[n.proofState]? with
  | none => return .inr ⟨"Unknown proof State."⟩
  | some proofState =>
    discard <| proofState.pickle n.pickleTo
    return .inl (← createProofStepReponse proofState)

/-- Unpickle a `ProofSnapshot`, generating a JSON response. -/
def unpickleProofSnapshot (n : UnpickleProofState) : M IO (ProofStepResponse ⊕ Error) := do
  let (cmdSnapshot?, notFound) ← do match n.env with
  | none => pure (none, false)
  | some i => do match (← get).cmdStates[i]? with
    | some env => pure (some env, false)
    | none => pure (none, true)
  if notFound then
    return .inr ⟨"Unknown environment."⟩
  let (proofState, _) ← ProofSnapshot.unpickle n.unpickleProofStateFrom cmdSnapshot?
  Sum.inl <$> createProofStepReponse proofState

/--
Run a command, returning the id of the new environment, and any messages and sorries.
-/
def runCommand (s : REPL.Command) (frontend : FrontendOptions := {}) :
    M IO (CommandResponse ⊕ Error) := do
  let (cmdSnapshot?, notFound) ← do match s.env with
  | none => pure (none, false)
  | some i => do match (← get).cmdStates[i]? with
    | some env => pure (some env, false)
    | none => pure (none, true)
  if notFound then
    return .inr ⟨"Unknown environment."⟩
  let initialCmdState? := cmdSnapshot?.map fun c => c.cmdState
  let (initialCmdState, cmdState, messages, trees) ← try
    LeanSDK.processInput s.cmd initialCmdState? (frontend := frontend)
  catch ex =>
    return .inr ⟨ex.toString⟩
  let messages ← messages.mapM fun m => Message.of m
  -- For debugging purposes, sometimes we print out the trees here:
  -- trees.forM fun t => do IO.println (← t.format)
  let sorries ← sorries trees initialCmdState.env none
  let sorries ← match s.rootGoals with
  | some true => pure (sorries ++ (← collectRootGoalsAsSorries trees initialCmdState.env))
  | _ => pure sorries
  let tactics ← match s.allTactics with
  | some true => tactics trees initialCmdState.env
  | _ => pure []
  let cmdSnapshot :=
  { cmdState
    cmdContext := (cmdSnapshot?.map fun c => c.cmdContext).getD
      { fileName := "",
        fileMap := default,
        snap? := none,
        cancelTk? := none } }
  let env ← recordCommandSnapshot cmdSnapshot
  let jsonTrees := match s.infotree with
  | some "full" => trees
  | some "tactics" => trees.flatMap InfoTree.retainTacticInfo
  | some "original" => trees.flatMap InfoTree.retainTacticInfo |>.flatMap InfoTree.retainOriginal
  | some "substantive" => trees.flatMap InfoTree.retainTacticInfo |>.flatMap InfoTree.retainSubstantive
  | _ => []
  let infotree ← if jsonTrees.isEmpty then
    pure none
  else
    pure <| some <| Json.arr (← jsonTrees.toArray.mapM fun t => t.toJson none)
  return .inl
    { env,
      messages,
      sorries,
      tactics
      infotree }

def processFile (s : File) : M IO (CommandResponse ⊕ Error) := do
  try
    let cmd ← IO.FS.readFile s.path
    runCommand { s with env := s.env, cmd }
  catch e =>
    pure <| .inr ⟨e.toString⟩

/--
Run a single tactic, returning the id of the new proof statement, and the new goals.
-/
-- TODO detect sorries?
def runProofStep (s : ProofStep) : M IO (ProofStepResponse ⊕ Error) := do
  match (← get).proofStates[s.proofState]? with
  | none => return .inr ⟨"Unknown proof state."⟩
  | some proofState =>
    try
      let proofState' ← proofState.runString s.tactic
      return .inl (← createProofStepReponse proofState' proofState)
    catch ex =>
      return .inr ⟨"Lean error:\n" ++ ex.toString⟩

/-! ## lean-sdk additions (not in upstream) -/

/--
Forget a `CommandSnapshot`. Its memory is freed once nothing else refers to it: proof states
recorded from that command keep their own reference until they are deleted too.
-/
def deleteEnv (n : DeleteEnvironment) : M IO (DeleteEnvironment ⊕ Error) := do
  unless (← get).cmdStates.contains n.env do
    return .inr ⟨"Unknown environment."⟩
  modify fun s => { s with cmdStates := s.cmdStates.erase n.env }
  return .inl n

/-- Forget a `ProofSnapshot`. -/
def deleteProofState (n : DeleteProofState) : M IO (DeleteProofState ⊕ Error) := do
  unless (← get).proofStates.contains n.proofState do
    return .inr ⟨"Unknown proof state."⟩
  modify fun s => { s with proofStates := s.proofStates.erase n.proofState }
  return .inl n

/--
The constants that `snap` has and `parent?` does not, each with its axioms and line, sorted
by line and then name (constants without a recorded line, such as generated `P.mk.inj`, first). Without a parent (a fresh header), that is every constant the
command declared, not the imported ones.

Only constants in the environment are seen: an `example` is elaborated and then discarded,
so its axioms cannot be reported.
-/
def declAxioms (parent? : Option Environment) (snap : CommandSnapshot) :
    IO (Array DeclAxioms) := do
  -- The kernel-checked environments: the constants that actually made it in.
  let isNew (name : Name) := !parent?.any (·.checked.get.constants.contains name)
  let added := snap.cmdState.env.checked.get.constants.foldStage2
    (fun (acc : Array Name) name _ => if isNew name then acc.push name else acc) #[]
  let (decls, _) ← snap.runCommandElabM do
    added.mapM fun decl => do
      let axioms ← collectAxioms decl
      let line := (← findDeclarationRanges? decl).map (·.range.pos.line)
      return ({ decl, axioms, line } : DeclAxioms)
  return decls.qsort fun a b =>
    let (la, lb) := (a.line.getD 0, b.line.getD 0)
    la < lb || (la == lb && a.decl.toString < b.decl.toString)

/--
Arm a wall-clock timeout: after `ms` milliseconds, unless `finish` was called first, set
`tk`. Returns `finish`, which reports whether the timeout fired. Either way exactly one side
wins, so a command that completes just as the timer fires counts as timed out (fail closed).

The watchdog polls every 10 ms and exits once the command finishes, so finished commands
leave no sleeping thread behind.
-/
def armTimeout (ms : Nat) (tk : IO.CancelToken) : IO (IO Bool) := do
  -- 0: running, 1: finished in time, 2: timed out
  let state ← IO.mkRef (0 : Nat)
  let deadline := (← IO.monoMsNow) + ms
  discard <| IO.asTask (prio := .dedicated) do
    while (← state.get) == 0 do
      if (← IO.monoMsNow) ≥ deadline then
        if ← state.modifyGet fun s => if s == 0 then (true, 2) else (false, s) then
          tk.set
        break
      IO.sleep 10
  return state.modifyGet fun s => if s == 0 then (false, 1) else (s == 2, s)

/--
`runCommand` with lean-sdk's options (`LeanSDK.Command`). The result is upstream's
`CommandResponse` with, for `axioms: true`, an `axioms` field (see `declAxioms`).

When `timeoutMs` expires the command is cancelled, and the result is
`{"timeout": true, "message", "messages"}` with the messages Lean produced up to that point.
The env and proof states it recorded are deleted, since they come from an incomplete command.
-/
def runCommandWithOptions (s : LeanSDK.Command) : M IO (Json ⊕ Error) := do
  let cmdStates := (← get).cmdStates
  let parent? := s.env.bind fun i => cmdStates[i]?.map (·.cmdState.env)
  let firstProofState := (← get).nextProofStateId
  let cancelTk ← IO.CancelToken.new
  let finish? ← s.timeoutMs.mapM (armTimeout · cancelTk)
  let result ← runCommand s.toCommand { cancelTk? := cancelTk, maxHeartbeats? := s.maxHeartbeats }
  let timedOut ← match finish? with
    | some finish => finish
    | none => pure false
  match result with
  | .inr e => return .inr e
  | .inl r =>
    if timedOut then
      modify fun st => { st with
        cmdStates := st.cmdStates.erase r.env
        proofStates := (List.range' firstProofState (st.nextProofStateId - firstProofState)).foldl
          (·.erase ·) st.proofStates }
      return .inl <| Json.mkObj [
        ("timeout", true),
        ("message", s!"Command timed out after {s.timeoutMs.getD 0} ms."),
        ("messages", toJson r.messages)]
    let mut json := toJson r
    if s.axioms == some true then
      let some snap := (← get).cmdStates[r.env]?
        | throw <| IO.userError s!"runCommand recorded env {r.env} but it is missing"
      json := json.mergeObj <| Json.mkObj [("axioms", toJson (← declAxioms parent? snap))]
    return .inl json

end LeanSDK
