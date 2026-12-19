/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.GameHop
public meta import Lean.Elab.Tactic

/-!
# Shared metaprogramming helpers for `GameHop` companion tactics

Common goal parsing, `Game.succProbability` reduction, symmetry flipping, `congrArg`-based
endpoint rewriting, speculative elaboration, shared `PMF.bind` prefix peeling, and `using`-list
discharge shared by `until_bad`, `ro_reprogram`, and `hybrid_step`.
-/

public section

namespace Cslib.Tactic.GameHop.Common

/-- Bracketed list or single witness term for `... using ...` clauses in `GameHop` tactics. -/
syntax gameHopUsingArg := ("[" term,* "]") <|> term

end Cslib.Tactic.GameHop.Common

end

public meta section

namespace Cslib.Tactic.GameHop.Common

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability
open Cslib.Tactic.BindChain

/-- Target relation handled by `GameHop` companion tactics. -/
inductive GoalMode where
  /-- Exact `PMF` equality `L = R`. -/
  | eqPMF (T : Expr)
  /-- Nonnegative-real advantage bound `Game.advantage L R ≤ B`. -/
  | advNNReal
  /-- Real-coerced advantage bound `(Game.advantage L R : ℝ) ≤ B`. -/
  | advReal
  /-- All-events closeness bound `CloseTo L R B`. -/
  | closeTo (α : Expr)

/-- Decomposed relational or equality goal on two `PMF` / `Game` endpoints. -/
structure ParsedGoal where
  /-- Recognized goal relation. -/
  mode : GoalMode
  /-- Left-hand distribution or game. -/
  lhs : Expr
  /-- Right-hand distribution or game. -/
  rhs : Expr
  /-- Upper bound expression (`none` for `.eqPMF`). -/
  bound? : Option Expr

/-- Extract the bound expression of a non-equality `ParsedGoal`. -/
def ParsedGoal.bound! (info : ParsedGoal) : MetaM Expr :=
  match info.bound? with
  | some b => pure b
  | none => throwError "GameHop.Common: expected a bounded goal"

/-- Unfold reducible game/experiment advantage and success-probability abbreviations. -/
def expandGameAbbrevs (e : Expr) : MetaM Expr :=
  deltaExpand e fun n =>
    n == ``Cslib.Crypto.Encryption.advantage || n == ``Cslib.Crypto.Experiment.advantage ||
      n == ``Cslib.Crypto.Experiment.succProbability

/-- Check definitional equality at reducible + instance transparency without leaking mvars. -/
def defEqInst (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducibleAndInstances <| isDefEq a b

/-- Parse a `Game.advantage`, `(Game.advantage : ℝ)`, `CloseTo`, or (when `allowEqPMF := true`)
`PMF` equality proposition into a `ParsedGoal`. -/
def parseGoal? (prop : Expr) (allowEqPMF : Bool := false) : MetaM (Option ParsedGoal) := do
  let p := (← expandGameAbbrevs prop).cleanupAnnotations
  if allowEqPMF && p.isAppOfArity ``Eq 3 then
    let a := p.getAppArgs
    if (← whnfR a[0]!).isAppOf ``PMF then
      return some { mode := .eqPMF a[0]!, lhs := a[1]!, rhs := a[2]!, bound? := none }
  if p.isAppOfArity ``CloseTo 4 then
    let a := p.getAppArgs
    return some { mode := .closeTo a[0]!, lhs := a[1]!, rhs := a[2]!, bound? := some a[3]! }
  if p.isAppOfArity ``LE.le 4 then
    let a := p.getAppArgs
    let lhsLe := a[2]!.cleanupAnnotations; let rhsLe := a[3]!.cleanupAnnotations
    if lhsLe.isAppOfArity ``Game.advantage 2 then
      let g := lhsLe.getAppArgs
      return some { mode := .advNNReal, lhs := g[0]!, rhs := g[1]!, bound? := some rhsLe }
    if lhsLe.isAppOfArity ``NNReal.toReal 1 then
      let inn := lhsLe.getAppArgs[0]!.cleanupAnnotations
      if inn.isAppOfArity ``Game.advantage 2 then
        let g := inn.getAppArgs
        return some { mode := .advReal, lhs := g[0]!, rhs := g[1]!, bound? := some rhsLe }
  return none

/-- Reduce `Game.succProbability G₀ ≤ Game.succProbability G₁ + B` (and its `ℝ` coercion, in either
summand order) or unfold `Encryption.advantage` / `Experiment.advantage` into a `ParsedGoal`. -/
def prepareGoal (tacticName : String) (goal : MVarId) (allowEqPMF : Bool := false)
    (allowCloseTo : Bool := true) : MetaM (MVarId × ParsedGoal) := goal.withContext do
  let orig ← instantiateMVars (← goal.getType)
  let unfolded ← expandGameAbbrevs orig
  let curGoal ← if unfolded != orig then goal.replaceTargetDefEq unfolded else pure goal
  if let some info ← parseGoal? unfolded allowEqPMF then
    if allowCloseTo || !(match info.mode with | .closeTo _ => true | _ => false) then
      return (curGoal, info)
  let p := unfolded.cleanupAnnotations
  if p.isAppOfArity ``LE.le 4 then
    let a := p.getAppArgs
    let lhsLe := a[2]!.cleanupAnnotations; let rhsLe := a[3]!.cleanupAnnotations
    let unwrapSucc (e : Expr) (isReal : Bool) : Option Expr :=
      let c := if isReal && e.cleanupAnnotations.isAppOfArity ``NNReal.toReal 1 then
          e.cleanupAnnotations.getAppArgs[0]!.cleanupAnnotations
        else if !isReal then e.cleanupAnnotations else mkConst `Unit
      if c.isAppOfArity ``Game.succProbability 1 then some c.getAppArgs[0]! else none
    for isReal in [false, true] do
      if let some g₀ := unwrapSucc lhsLe isReal then
        if rhsLe.isAppOfArity ``HAdd.hAdd 6 then
          let ha := rhsLe.getAppArgs
          let lem := if isReal then ``Game.coe_succProbability_le_add_of_advantage_le
            else ``Game.succProbability_le_add_of_advantage_le
          let mode : GoalMode := if isReal then .advReal else .advNNReal
          for (s1, s2, needSwap) in [(ha[4]!, ha[5]!, false), (ha[5]!, ha[4]!, true)] do
            if let some g₁ := unwrapSucc s1 isReal then
              let gWork ← if !needSwap then pure curGoal else
                let hComm ← mkAppM ``add_comm #[s1, s2]
                let hEq ← mkCongrArg (mkApp3 p.getAppFn a[0]! a[1]! lhsLe) (← mkEqSymm hComm)
                curGoal.replaceTargetEq
                  (mkApp4 p.getAppFn a[0]! a[1]! lhsLe (← inferType hComm).getAppArgs[1]!) hEq
              let [g'] ← gWork.apply (← mkAppOptM lem #[some g₀, some g₁, some s2])
                | throwError "{tacticName}: unexpected subgoals reducing `Game.succProbability`"
              return (g', { mode, lhs := g₀, rhs := g₁, bound? := some s2 })
  let eqPart := if allowEqPMF then "`PMF` equality, " else ""
  let ctPart := if allowCloseTo then ", or `CloseTo`" else ""
  throwError "{tacticName}: expected a {eqPart}`Game.advantage`, `(Game.advantage : ℝ)`, \
    `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`{ctPart} goal\
    {indentExpr orig}"

/-- Rebuild the goal proposition for `(mode, L, R, B?)`. -/
def rebuildGoalProp (mode : GoalMode) (L R : Expr) (B? : Option Expr) : MetaM Expr :=
  match mode, B? with
  | .eqPMF T, _ => mkAppOptM ``Eq #[some T, some L, some R]
  | .advNNReal, some B => do mkAppM ``LE.le #[← mkAppM ``Game.advantage #[L, R], B]
  | .advReal, some B => do
    mkAppM ``LE.le #[mkApp (mkConst ``NNReal.toReal) (← mkAppM ``Game.advantage #[L, R]), B]
  | .closeTo α, some B => mkAppOptM ``CloseTo #[some α, some L, some R, some B]
  | _, _ => throwError "GameHop.Common: internal error rebuilding goal"

/-- Flip `L` and `R` in `goal` via `Eq.symm`, `Game.advantage_comm`, or `CloseTo.symm`. -/
def flipGoal (goal : MVarId) (info : ParsedGoal) : MetaM (MVarId × ParsedGoal) :=
  goal.withContext do
    let g' ← mkFreshExprSyntheticOpaqueMVar
      (← rebuildGoalProp info.mode info.rhs info.lhs info.bound?) (← goal.getTag)
    let prf ← match info.mode with
      | .eqPMF _ => mkEqSymm g'
      | .advNNReal =>
        mkAppM ``Eq.trans_le #[← mkAppM ``Game.advantage_comm #[info.lhs, info.rhs], g']
      | .advReal =>
        let hc ← mkCongrArg (mkConst ``NNReal.toReal)
          (← mkAppM ``Game.advantage_comm #[info.lhs, info.rhs])
        mkAppM ``Eq.trans_le #[hc, g']
      | .closeTo _ => mkAppM ``CloseTo.symm #[g']
    goal.assign prf
    return (g'.mvarId!, { info with lhs := info.rhs, rhs := info.lhs })

/-- Rewrite `(lhs, rhs)` of `goal` to `(L', R')` using optional equality proofs `hL?`, `hR?`. -/
def replaceGoalSides (goal : MVarId) (info : ParsedGoal) (L' R' : Expr)
    (hL? hR? : Option Expr) : MetaM (MVarId × ParsedGoal) := goal.withContext do
  if hL?.isNone && hR?.isNone then return (goal, info)
  let origProp ← instantiateMVars (← goal.getType)
  let curProp ← rebuildGoalProp info.mode info.lhs info.rhs info.bound?
  let newProp ← rebuildGoalProp info.mode L' R' info.bound?
  let mut hAcc? : Option Expr := none
  if origProp != curProp then
    hAcc? := some (← castEqProof origProp curProp (← mkEqRefl curProp))
  let mkSideStep (old new h : Expr) (isLeft : Bool) : MetaM Expr := do
    let ty ← inferType old; let u ← getLevel ty
    let ctx ← withLocalDeclD `_S ty fun x => do
      let (l, r) := if isLeft then (x, info.rhs) else (L', x)
      mkLambdaFVars #[x] (← rebuildGoalProp info.mode l r info.bound?)
    return mkApp6 (mkConst ``congrArg [u, .succ .zero])
      ty (mkSort .zero) old new ctx (← castEqProof old new h)
  if let some hL := hL? then
    let midProp ← rebuildGoalProp info.mode L' info.rhs info.bound?
    hAcc? ← chainEqOpt origProp midProp hAcc? (some (← mkSideStep info.lhs L' hL true))
  if let some hR := hR? then
    hAcc? ← chainEqOpt origProp newProp hAcc? (some (← mkSideStep info.rhs R' hR false))
  let hFinal := hAcc?.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkSort .zero) newProp)
  return (← goal.replaceTargetEq newProp (← castEqProof origProp newProp hFinal),
    { info with lhs := L', rhs := R' })

/-- Normalize `lhs` and `rhs` heads via `BindChain.normalizeBindHead`, updating `goal`. -/
def normalizeGoalHeads (goal : MVarId) (info : ParsedGoal) (preserveMap : Bool := false) :
    MetaM (MVarId × ParsedGoal) := goal.withContext do
  let (lNorm, hl?) ← normalizeBindHead info.lhs (preserveMap := preserveMap)
  let (rNorm, hr?) ← normalizeBindHead info.rhs (preserveMap := preserveMap)
  replaceGoalSides goal info lNorm rNorm hl? hr?

/-- Run a speculative `TacticM` action, restoring state and messages on failure or logged error. -/
def runCleanProbe? {α : Type} (check : α → MetaM Bool) (act : TacticM α) :
    TacticM (Option α) := do
  let saved ← saveState; let savedMsgs ← Core.getMessageLog; Core.resetMessageLog
  try
    let res ← Term.withoutErrToSorry act
    let probeMsgs ← Core.getMessageLog
    if probeMsgs.hasErrors || !(← check res) then
      saved.restore; Core.setMessageLog savedMsgs; return none
    Core.setMessageLog (savedMsgs ++ probeMsgs); return some res
  catch _ =>
    saved.restore; Core.setMessageLog savedMsgs; return none

/-- Speculatively elaborate `stx` against expected type `ty`, rejecting errors, `sorry`, or
dangling metavariables. -/
def tryElabExpected? (stx : Syntax) (ty : Expr) : TacticM (Option Expr) :=
  runCleanProbe?
    (fun e => do
      let tyI ← instantiateMVars ty
      return !e.hasSorry && !tyI.hasSorry && !e.hasExprMVar && !tyI.hasExprMVar)
    do
      let v ← Term.elabTermEnsuringType stx (some ty)
      Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars v

/-- Speculatively elaborate `stx` standalone, returning `(expr, type)` if complete and clean. -/
def tryElabStandalone? (stx : Syntax) : TacticM (Option (Expr × Expr)) :=
  runCleanProbe?
    (fun (e, ty) => pure (!e.hasSorry && !ty.hasSorry && !e.hasExprMVar && !ty.hasExprMVar))
    do
      let v ← Term.elabTerm stx none; Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars v; return (e, ← instantiateMVars (← inferType e))

/-- Apply `uExpr` to any type-matching variables in `peeledVars` in order. -/
def applyToPeeledVars (uExpr : Expr) (peeledVars : Array Expr) : MetaM Expr := do
  let mut cur := uExpr
  for v in peeledVars do
    let curTy ← whnf (← inferType cur)
    if curTy.isForall then
      if ← withNewMCtxDepth (isDefEq curTy.bindingDomain! (← inferType v)) then
        cur := mkApp cur v
  return cur

/-- Try closing any of `goals` using `usingStxs` (order-independent, also instantiating peeled
binder variables `peeledVars`). Returns the remaining unsolved goals. -/
def dischargeWithUsing (goals : List MVarId) (usingStxs : Array Syntax)
    (peeledVars : Array Expr := #[]) : TacticM (List MVarId) := do
  if usingStxs.isEmpty then return goals
  let mut rem := goals
  for uStx in usingStxs do
    let mut matched := false; let mut nextRem : List MVarId := []
    for g in rem do
      if matched then nextRem := nextRem ++ [g]; continue
      let ok ← g.withContext do
        let gTy ← instantiateMVars (← g.getType)
        if let some prf ← tryElabExpected? uStx gTy then g.assign prf; return true
        if !peeledVars.isEmpty then
          if let some (uExpr, _) ← tryElabStandalone? uStx then
            if let some pf ← runCleanProbe? (fun pf => do
                let pf ← instantiateMVars pf; return !pf.hasSorry && !pf.hasExprMVar) do
                let cur ← applyToPeeledVars uExpr peeledVars
                unless ← isDefEq (← inferType cur) gTy do failure
                instantiateMVars cur then
              g.assign pf; return true
        return false
      if ok then matched := true else nextRem := nextRem ++ [g]
    rem := nextRem
  return rem

/-- Try closing a simple side-condition or bound goal automatically (mvar RHS, definitional
equality, `assumption`, `le_rfl`, `rfl`, `zero_le`, `ring1`, `push_cast; ring1`, `ac_rfl`,
`decide`). -/
def tryAutoCloseBound (g : MVarId) : TacticM Bool := g.withContext do
  let p := (← instantiateMVars (← g.getType)).cleanupAnnotations
  if p.isAppOfArity ``LE.le 4 then
    let lhs := p.getAppArgs[2]!; let rhs := p.getAppArgs[3]!
    let rhsU := if rhs.isAppOfArity ``NNReal.toReal 1 then rhs.getAppArgs[0]! else rhs
    if rhs.isMVar && (← withReducibleAndInstances (isDefEq rhs lhs)) then
      g.assign (← mkAppM ``le_refl #[lhs]); return true
    if rhsU.isMVar && rhs != rhsU then return false
    if ← defEqInst lhs rhs then g.assign (← mkAppM ``le_refl #[lhs]); return true
  if let some (_, l, r) := p.eq? then
    if ← defEqInst l r then g.assign (← mkEqRefl l); return true
  let saved ← saveState
  try
    Term.withoutErrToSorry do
      setGoals [g]
      evalTactic (← `(tactic|
        first
        | assumption
        | exact le_rfl
        | exact rfl
        | exact zero_le _
        | (apply le_of_eq; first | ring1 | (push_cast; ring1) | ac_rfl)
        | decide))
      unless (← getUnsolvedGoals).isEmpty do failure
    return true
  catch _ => saved.restore; return false

/-- Peel one shared leading `PMF.bind` stage across any `GoalMode`. -/
def peelOneSharedBind? (goal : MVarId) (info : ParsedGoal) (preserveMap : Bool := false) :
    MetaM (Option (MVarId × ParsedGoal × Expr × Expr)) := goal.withContext do
  let (curGoal, curInfo) ← normalizeGoalHeads goal info (preserveMap := preserveMap)
  curGoal.withContext do
    if !curInfo.lhs.isAppOfArity ``PMF.bind 4 || !curInfo.rhs.isAppOfArity ``PMF.bind 4 then
      return none
    let lA := curInfo.lhs.getAppArgs; let rA := curInfo.rhs.getAppArgs
    let (αL, βL, μL, kL) := (lA[0]!, lA[1]!, lA[2]!, lA[3]!)
    unless (← defEqInst αL rA[0]!) && (← defEqInst μL rA[2]!) do return none
    let pickName (k : Expr) : Option Name := match k.cleanupAnnotations with
      | .lam n _ _ _ => if !n.isAnonymous && !n.isInternal then some n else none
      | _ => none
    let chosenName := (pickName kL).orElse (fun _ => pickName rA[3]!) |>.getD `x
    let lemmaApp ← match curInfo.mode, curInfo.bound? with
      | .eqPMF _, _ =>
        pure (mkAppN (mkConst ``Cslib.Probability.PMF.bind_congr_on_support
          [← getDecLevel αL, ← getDecLevel βL]) #[αL, βL, μL, kL, rA[3]!])
      | .advNNReal, some B =>
        pure (mkAppN (mkConst ``Game.advantage_bind_le_of_support [← getDecLevel αL])
          #[αL, μL, kL, rA[3]!, B])
      | .advReal, some B =>
        pure (mkAppN (mkConst ``Game.coe_advantage_bind_le_of_support [← getDecLevel αL])
          #[αL, μL, kL, rA[3]!, B])
      | .closeTo _, some B =>
        pure (mkAppN (mkConst ``CloseTo.bind_right [← getDecLevel αL, ← getDecLevel βL])
          #[αL, βL, μL, kL, rA[3]!, B])
      | _, _ => return none
    let .forallE _ premiseTy _ _ ← whnf (← inferType lemmaApp) | return none
    let g1 ← mkFreshExprSyntheticOpaqueMVar premiseTy (← curGoal.getTag)
    curGoal.assign (mkApp lemmaApp g1)
    let (xFV, g2) ← g1.mvarId!.intro chosenName
    let (memFV, g3) ← g2.intro (Name.appendAfter chosenName "_mem")
    g3.withContext do
      let isEq := match curInfo.mode with | .eqPMF _ => true | _ => false
      let some info3 ← parseGoal? (← instantiateMVars (← g3.getType)) isEq | return none
      let (L3, R3) := (info3.lhs.headBeta, info3.rhs.headBeta)
      let g4 ← if L3 != info3.lhs || R3 != info3.rhs then
          g3.replaceTargetDefEq (← rebuildGoalProp info3.mode L3 R3 info3.bound?)
        else pure g3
      return some (g4, { info3 with lhs := L3, rhs := R3 }, mkFVar xFV, mkFVar memFV)

/-- Extract the array of witness terms from an optional `gameHopUsingArg` syntax node. -/
def extractUsingArray (stx? : Option (TSyntax ``gameHopUsingArg)) :
    TacticM (Array Syntax) := do
  let some stx := stx? | return #[]
  match stx with
  | `(gameHopUsingArg| [$ts,*]) => return ts.getElems.map (·.raw)
  | `(gameHopUsingArg| $t:term) => return #[t.raw]
  | _ => throwUnsupportedSyntax

end Cslib.Tactic.GameHop.Common

end
