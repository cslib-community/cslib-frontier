/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Tactic.GameHop.Core
public meta import Lean.Elab.Tactic
public meta import CslibFrontier.Tactic.OptionMatch

/-!
# Hop-proof matching and trailing bound closure for `game_trans`

Matches elaborated and context-dependent `using [...]` hop proofs against `Game.advantage`,
`(Game.advantage : ℝ)`, `Game.succProbability`, `CloseTo`, and equality subgoals (without
unfolding `def` game bodies), and discharges ground trailing sum bounds. Depends only on
`GameHop.Core` and never on `BindChain`.
-/

public meta section

namespace Cslib.Tactic.GameHop

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability

/-- Try elaborating `stx` at expected type `ty` without committing on failure, logged errors,
`sorryAx`, or uninstantiated metavariables. -/
private def tryElabTyped? (stx : Syntax) (ty : Expr) : TacticM (Option Expr) :=
  Cslib.Tactic.runCleanProbe?
    (fun e => do
      let tyInst ← instantiateMVars ty
      return !e.hasSorry && !tyInst.hasSorry && !e.hasExprMVar && !tyInst.hasExprMVar)
    do
      let v ← Term.elabTermEnsuringType stx (some ty)
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v

/-- Assign a zero-error hop proof to `hopGoal` from `hEq : a = b`. -/
private def assignZeroEqHop (hopGoal : MVarId) (mode : HopMode)
    (a εMVar hEq : Expr) : MetaM Unit := do
  let a ← instantiateMVars a
  let zeroExpr ← mkNumeral mode.boundType 0
  let _ ← isDefEq εMVar zeroExpr
  let reflHop ← match mode with
    | .advNNReal =>
      let hSelf ← mkAppM ``Game.advantage_self #[a]
      mkAppM ``le_of_eq #[hSelf]
    | .advReal =>
      let hSelf ← mkAppM ``Game.advantage_self #[a]
      let hCoe ← mkCongrArg (mkConst ``NNReal.toReal) hSelf
      let hZero := mkConst ``NNReal.coe_zero
      mkAppM ``le_of_eq #[← mkEqTrans hCoe hZero]
    | .closeTo _ =>
      mkAppM ``CloseTo.refl #[a]
  let itemTy ← mode.itemType
  let motive ← withLocalDeclD `_X itemTy fun x => do
    mkLambdaFVars #[x] (← mode.mkHopProp a x zeroExpr)
  hopGoal.assign (← mkEqNDRec motive reflHop hEq)

/-- Assign an `ℝ≥0` advantage bound `hAdvLe : Game.advantage x y ≤ epsRhs` to `hopGoal` (in either
`advNNReal` or `advReal` mode, forward or reversed via `Game.advantage_comm`). -/
private def assignAdvNNRealHop (hopGoal : MVarId) (mode : HopMode)
    (a b εMVar x y epsRhs hAdvLe : Expr) : MetaM Bool := do
  let dir? ←
    if ← GameHop.matchHopEndpoints x y a b then pure (some false)
    else if ← GameHop.matchHopEndpoints x y b a then pure (some true)
    else pure none
  let some reversed := dir? | return false
  let aligned ←
    if reversed then
      let hComm ← mkAppM ``Game.advantage_comm #[a, b]
      mkAppM ``Eq.trans_le #[hComm, hAdvLe]
    else pure hAdvLe
  match mode with
  | .advNNReal =>
    let _ ← isDefEq εMVar epsRhs
    hopGoal.assign aligned
    return true
  | .advReal =>
    let _ ← isDefEq εMVar (mkApp (mkConst ``NNReal.toReal) epsRhs)
    let advAB ← mkAppM ``Game.advantage #[a, b]
    let hIff ← mkAppOptM ``NNReal.coe_le_coe #[some advAB, some epsRhs]
    hopGoal.assign (← mkAppM ``Iff.mpr #[hIff, aligned])
    return true
  | .closeTo _ => return false

/-- Assign an `ℝ` advantage bound `hCoeAdvLe : (Game.advantage x y : ℝ) ≤ epsRhs` to `hopGoal`
(forward or reversed via `Game.advantage_comm`). -/
private def assignAdvRealHop (hopGoal : MVarId)
    (a b εMVar x y epsRhs hCoeAdvLe : Expr) : MetaM Bool := do
  if ← GameHop.matchHopEndpoints x y a b then
    let _ ← isDefEq εMVar epsRhs
    hopGoal.assign hCoeAdvLe
    return true
  if ← GameHop.matchHopEndpoints x y b a then
    let _ ← isDefEq εMVar epsRhs
    let hComm ← mkAppM ``Game.advantage_comm #[a, b]
    let hCoeComm ← mkCongrArg (mkConst ``NNReal.toReal) hComm
    hopGoal.assign (← mkAppM ``Eq.trans_le #[hCoeComm, hCoeAdvLe])
    return true
  return false

/-- Match an already-elaborated hop proof `uExpr : uTy` against `(mode, a, b, εMVar)` without
unfolding `def` game bodies. -/
def tryAssignElaboratedHop (hopGoal : MVarId) (mode : HopMode)
    (a b εMVar uExpr uTy : Expr) : MetaM Bool := do
  let tc := (← whnfR (← GameHop.expandGameAbbrevs uTy)).cleanupAnnotations
  if tc.isAppOfArity ``Eq 3 then
    let args := tc.getAppArgs
    if ← withNewMCtxDepth (withReducibleAndInstances (isDefEq args[0]! (← mode.itemType))) then
      let x := args[1]!
      let y := args[2]!
      if ← GameHop.matchHopEndpoints x y a b then
        assignZeroEqHop hopGoal mode a εMVar uExpr
        return true
      if ← GameHop.matchHopEndpoints x y b a then
        assignZeroEqHop hopGoal mode a εMVar (← mkEqSymm uExpr)
        return true
    return false
  if tc.isAppOfArity ``CloseTo 4 then
    if let .closeTo α := mode then
      let args := tc.getAppArgs
      if ← withNewMCtxDepth (withReducibleAndInstances (isDefEq args[0]! α)) then
        let x := args[1]!
        let y := args[2]!
        let epsRhs := args[3]!
        if ← GameHop.matchHopEndpoints x y a b then
          let _ ← isDefEq εMVar epsRhs
          hopGoal.assign uExpr
          return true
        if ← GameHop.matchHopEndpoints x y b a then
          let _ ← isDefEq εMVar epsRhs
          hopGoal.assign (← mkAppM ``CloseTo.symm #[uExpr])
          return true
    return false
  if tc.isAppOfArity ``LE.le 4 then
    let args := tc.getAppArgs
    let leTy := (← whnfR args[0]!).cleanupAnnotations
    let lhsExpr := args[2]!.cleanupAnnotations
    let epsRhs := args[3]!
    if leTy.isConstOf ``NNReal then
      if lhsExpr.isAppOfArity ``Game.advantage 2 then
        let lArgs := lhsExpr.getAppArgs
        return ← assignAdvNNRealHop hopGoal mode a b εMVar lArgs[0]! lArgs[1]! epsRhs uExpr
      if lhsExpr.isAppOfArity ``Game.succProbability 1 then
        let x := lhsExpr.getAppArgs[0]!
        let pureFalse ← mkAppM ``PMF.pure #[mkConst ``Bool.false]
        let hAdvPure ← mkAppM ``Game.advantage_pure_false #[x]
        let hAdvLe ← mkAppM ``Eq.trans_le #[hAdvPure, uExpr]
        return ← assignAdvNNRealHop hopGoal mode a b εMVar x pureFalse epsRhs hAdvLe
    if let .advReal := mode then
      if leTy.isConstOf ``Real && lhsExpr.isAppOfArity ``NNReal.toReal 1 then
        let inner := lhsExpr.getAppArgs[0]!.cleanupAnnotations
        if inner.isAppOfArity ``Game.advantage 2 then
          let iArgs := inner.getAppArgs
          return ← assignAdvRealHop hopGoal a b εMVar iArgs[0]! iArgs[1]! epsRhs uExpr
        if inner.isAppOfArity ``Game.succProbability 1 then
          let x := inner.getAppArgs[0]!
          let pureFalse ← mkAppM ``PMF.pure #[mkConst ``Bool.false]
          let hCoeAdvPure ← mkCongrArg (mkConst ``NNReal.toReal)
            (← mkAppM ``Game.advantage_pure_false #[x])
          let hAdvLe ← mkAppM ``Eq.trans_le #[hCoeAdvPure, uExpr]
          return ← assignAdvRealHop hopGoal a b εMVar x pureFalse epsRhs hAdvLe
  return false

/-- Elaborate a standalone hop proof term without an expected type (fast path avoiding costly
`whnf` unfolding of `def` game bodies). -/
def elabStandaloneHop? (uStx : Syntax) : TacticM (Option (Expr × Expr)) :=
  Cslib.Tactic.runCleanProbe?
    (fun (e, ty) => pure (!e.hasSorry && !ty.hasSorry && !e.hasExprMVar && !ty.hasExprMVar))
    do
      let v ← Term.elabTerm uStx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars v
      let ty ← instantiateMVars (← inferType e)
      return (e, ty)

/-- Try elaborating `uStx` as a `Game.succProbability` (or `ℝ`-coerced) hop when one endpoint is
`PMF.pure false`. -/
private def trySolveSuccProbFallback (hopGoal : MVarId) (isReal : Bool)
    (a b εMVar : Expr) (uStx : Syntax) : TacticM Bool := do
  let pureFalse ← mkAppM ``PMF.pure #[mkConst ``Bool.false]
  let trySide (gSide : Expr) (reversed : Bool) : TacticM Bool := do
    let succG ← mkAppM ``Game.succProbability #[gSide]
    let lhs := if isReal then mkApp (mkConst ``NNReal.toReal) succG else succG
    let succTy ← mkAppM ``LE.le #[lhs, εMVar]
    let some prfSucc ← tryElabTyped? uStx succTy | return false
    let hAdvPure0 ← mkAppM ``Game.advantage_pure_false #[gSide]
    let hAdvPure ← if isReal then mkCongrArg (mkConst ``NNReal.toReal) hAdvPure0 else pure hAdvPure0
    let hAdv ← mkAppM ``Eq.trans_le #[hAdvPure, prfSucc]
    let finalPrf ←
      if reversed then
        let hComm0 ← mkAppM ``Game.advantage_comm #[a, b]
        let hComm ← if isReal then mkCongrArg (mkConst ``NNReal.toReal) hComm0 else pure hComm0
        mkAppM ``Eq.trans_le #[hComm, hAdv]
      else pure hAdv
    hopGoal.assign finalPrf
    return true
  if ← withNewMCtxDepth (withReducibleAndInstances (isDefEq b pureFalse)) then
    if ← trySide a false then return true
  if ← withNewMCtxDepth (withReducibleAndInstances (isDefEq a pureFalse)) then
    if ← trySide b true then return true
  return false

/-- Solve a single hop subgoal `hopGoal` (`A` to `B` with bound `?ε`) from `uStx`, unfolding
`Encryption.advantage`, `Experiment.advantage`, and `Experiment.succProbability`, and trying direct
orientation, symmetric orientation (`advantage_comm` / `CloseTo.symm`), `ℝ≥0 → ℝ` coercion, and
definitional/propositional equality (`A = B` or `B = A`). -/
def solveHopGoalWith (hopGoal : MVarId) (mode : HopMode)
    (a b εMVar : Expr) (uStx : Syntax) (preElab? : Option (Option (Expr × Expr)) := none) :
    TacticM Unit := hopGoal.withContext do
  let hopTy ← instantiateMVars (← hopGoal.getType)
  -- Fast path: elaborate `uStx` once standalone and match endpoints at `.instances` transparency
  -- so distinct `def` games never trigger costly `whnf` unfolding.
  let rawElab? ← match preElab? with
    | some cached => pure cached
    | none => GameHop.elabStandaloneHop? uStx
  if let some (uExpr, uTy) := rawElab? then
    if ← GameHop.tryAssignElaboratedHop hopGoal mode a b εMVar uExpr uTy then
      return
    throwErrorAt uStx "game_trans: hop proof has type{indentExpr uTy}\n\
      which does not match expected hop (up to symmetry or equality){indentExpr hopTy}"
  -- Expected-type fallback for context-dependent terms such as `le_rfl`, `rfl`, or `by ...`.
  if let some prf ← tryElabTyped? uStx hopTy then
    hopGoal.assign prf
    return
  let revTy ← mode.mkHopProp b a εMVar
  if let some prfRev ← tryElabTyped? uStx revTy then
    let prf ← match mode with
      | .advNNReal =>
        let hComm ← mkAppM ``Game.advantage_comm #[a, b]
        mkAppM ``Eq.trans_le #[hComm, prfRev]
      | .advReal =>
        let hComm ← mkAppM ``Game.advantage_comm #[a, b]
        let hCoeComm ← mkCongrArg (mkConst ``NNReal.toReal) hComm
        mkAppM ``Eq.trans_le #[hCoeComm, prfRev]
      | .closeTo _ =>
        mkAppM ``CloseTo.symm #[prfRev]
    hopGoal.assign prf
    return
  let eqAB ← mkEq a b
  let eqBA ← mkEq b a
  let hEq? ← match ← tryElabTyped? uStx eqAB with
    | some h => pure (some h)
    | none =>
      match ← tryElabTyped? uStx eqBA with
      | some hRev => pure (some (← mkEqSymm hRev))
      | none => pure none
  if let some hEq := hEq? then
    assignZeroEqHop hopGoal mode a εMVar hEq
    return
  match mode with
  | .advNNReal =>
    if ← trySolveSuccProbFallback hopGoal false a b εMVar uStx then return
  | .advReal =>
    if ← trySolveSuccProbFallback hopGoal true a b εMVar uStx then return
  | .closeTo _ => pure ()
  let prf ← Term.elabTermEnsuringType uStx (some hopTy)
  Term.synthesizeSyntheticMVarsNoPostponing
  hopGoal.assign prf

/-- Collect `(x, y)` argument pairs of `Game.advantage x y` occurrences in `e` without descending
into game bodies. -/
private partial def collectAdvPairs (e : Expr) : Array (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``Game.advantage 2 then
    let args := c.getAppArgs
    #[(args[0]!, args[1]!)]
  else if c.isApp then
    c.getAppArgs.foldl (fun acc a => acc ++ collectAdvPairs a) #[]
  else
    #[]

/-- Align `Game.advantage x y` summands in `e` to `Game.advantage y x` when `(y, x)` appears in
`bPairs` and `(x, y)` does not, returning `(e', h : e = e')`. -/
private partial def alignAdvSummands (bPairs : Array (Expr × Expr)) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``Game.advantage 2 then
    let args := c.getAppArgs
    let x := args[0]!
    let y := args[1]!
    if !(← bPairs.anyM fun (u, v) => GameHop.matchHopEndpoints x y u v) &&
        (← bPairs.anyM fun (u, v) => GameHop.matchHopEndpoints y x u v) then
      let e' ← mkAppM ``Game.advantage #[y, x]
      let h ← mkAppM ``Game.advantage_comm #[x, y]
      return some (e', h)
    return none
  if c.isAppOfArity ``NNReal.toReal 1 then
    let arg := c.getAppArgs[0]!
    if let some (arg', h) ← alignAdvSummands bPairs arg then
      let fn := c.getAppFn
      return some (mkApp fn arg', ← mkCongrArg fn h)
    return none
  if c.isAppOfArity ``HAdd.hAdd 6 then
    let args := c.getAppArgs
    let lhs := args[4]!
    let rhs := args[5]!
    let l? ← alignAdvSummands bPairs lhs
    let r? ← alignAdvSummands bPairs rhs
    match l?, r? with
    | none, none => return none
    | some (lhs', hl), none =>
      let pre := mkApp4 c.getAppFn args[0]! args[1]! args[2]! args[3]!
      let e' := mkApp2 pre lhs' rhs
      let h ← mkCongrFun (← mkCongrArg pre hl) rhs
      return some (e', h)
    | none, some (rhs', hr) =>
      let pre := mkApp5 c.getAppFn args[0]! args[1]! args[2]! args[3]! lhs
      let e' := mkApp pre rhs'
      let h ← mkCongrArg pre hr
      return some (e', h)
    | some (lhs', hl), some (rhs', hr) =>
      let pre := mkApp4 c.getAppFn args[0]! args[1]! args[2]! args[3]!
      let e' := mkApp2 pre lhs' rhs'
      let h ← mkCongr (← mkCongrArg pre hl) hr
      return some (e', h)
  return none

/-- Attempt to automatically discharge a ground bound goal `sumExpr ≤ B` via reducible `rfl`,
associativity/commutativity with zeros, `Pi.add_apply` normalization, `Game.advantage_comm`
alignment, or `ring1` (with `push_cast; ring1` fallback on `ℝ`), without unfolding `def`s. -/
def tryAutoCloseBound (boundGoal : MVarId) (mode : HopMode)
    (sumExpr B : Expr) : TacticM Bool := boundGoal.withContext do
  let s₀ ← instantiateMVars sumExpr
  let b₀ ← instantiateMVars B
  if s₀.hasExprMVar || b₀.hasExprMVar then
    return false
  let saved ← saveState
  try
    let mut goal0 := boundGoal
    let mut s₁ := s₀
    let mut b := b₀
    if (s₀.find? (·.isConstOf ``Pi.instAdd)).isSome ||
        (b₀.find? (·.isConstOf ``Pi.instAdd)).isSome then
      Term.withoutErrToSorry do
        setGoals [boundGoal]
        evalTactic (← `(tactic| try simp only [Pi.add_apply, Nat.cast_ofNat]))
      match ← getUnsolvedGoals with
      | [] => return true
      | [g'] =>
        goal0 := g'
        let t' ← instantiateMVars (← g'.getType)
        if t'.isAppOfArity ``LE.le 4 then
          s₁ := t'.getAppArgs[2]!
          b := t'.getAppArgs[3]!
      | _ => pure ()
    let aligned? ← match mode with
      | .advNNReal | .advReal => alignAdvSummands (collectAdvPairs b) s₁
      | .closeTo _ => pure none
    let (curGoal, s) ← match aligned? with
      | none => pure (goal0, s₁)
      | some (s', hsEq) =>
        let prop' ← mkAppM ``LE.le #[s', b]
        let g' ← mkFreshExprSyntheticOpaqueMVar prop'
        goal0.assign (← mkAppM ``Eq.trans_le #[hsEq, g'])
        pure (g'.mvarId!, s')
    if ← withNewMCtxDepth (withReducibleAndInstances (isDefEq s b)) then
      let _ ← withReducibleAndInstances (isDefEq s b)
      curGoal.assign (← mkAppM ``le_refl #[s])
      return true
    Term.withoutErrToSorry do
      let [eqGoal] ← curGoal.apply (← mkAppOptM ``le_of_eq #[none, none, some s, some b])
        | failure
      setGoals [eqGoal]
      match mode with
      | .advNNReal | .advReal =>
        let hasSubtypeVal := (s.find? (·.isConstOf ``Subtype.val)).isSome ||
          (b.find? (·.isConstOf ``Subtype.val)).isSome
        if hasSubtypeVal then
          evalTactic (← `(tactic| try simp only [NNReal.val_eq_coe]))
        if let .advReal := mode then
          evalTactic (← `(tactic| first | ring1 | (push_cast; ring1)))
        else
          evalTactic (← `(tactic| ring1))
      | .closeTo _ =>
        evalTactic (← `(tactic|
          ((try simp only [add_zero, zero_add]); with_reducible_and_instances ac_rfl)))
      unless (← getUnsolvedGoals).isEmpty do failure
    return true
  catch _ =>
    saved.restore
    return false

end Cslib.Tactic.GameHop

end
