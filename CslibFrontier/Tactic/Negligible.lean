/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.Negligible.ToNNReal
public meta import Lean.Elab.Tactic.Omega
public meta import Lean.Elab.Tactic.Simp
public meta import Mathlib.Tactic.FunProp
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Positivity
public meta import CslibFrontier.Tactic.OptionMatch

/-!
# Closing cryptographic negligibility bounds

`negligible` proves `Cslib.Crypto.Negligible f` by combining the `fun_prop` closure rules for
`Negligible`, `PolynomiallyBounded`, `PolynomiallyBoundedNNReal`, and
`PolynomiallyLowerBounded` with comparison against explicit pointwise or eventual upper bounds in
`ℝ≥0` or `ℝ`.

* `negligible` normalizes local `let` bindings, unary polynomial-time certificates
  (`ComputableInPolyTime f encUnary encUnary`), `Bool`-indexed `Negligible` hypotheses, pointwise
  `Pi` operations, and unit fractions `1 / x`, then runs `fun_prop` with arithmetic dischargers
  (`norm_num`, `positivity`, `omega`).
* `negligible [f, g]` (combinable with `using hle` or `eventually hle`) unfolds named wrapper
  definitions in the residual `Negligible` goal before normalization.
* `negligible using hle` reduces `Negligible f` along a pointwise bound `hle` proving either
  `∀ n, f n ≤ B n` in `ℝ≥0` or `∀ n, (f n : ℝ) ≤ B n` in `ℝ` (including `.toReal` bounds on
  `Game.succProbability`), pushing `Real.toNNReal` structurally through sums, products, quotients,
  powers, reciprocals, square roots, finite sums, and casts without manual `NNReal` mirror terms.
* `negligible eventually hle` performs the same reduction along an eventual bound
  `∀ᶠ n in Filter.atTop, …` in `ℝ≥0` or `ℝ`.

## Main definitions

* `negligible`: close `Cslib.Crypto.Negligible` goals directly or from a `using` / `eventually`
  upper bound.
-/

public section

namespace Cslib.Tactic.Negligible

open scoped NNReal

/-- Pull `Nat.cast` out across `+ 1` in `ℝ≥0`. -/
theorem natCast_add_one_eq (m : ℕ) : (m : ℝ≥0) + 1 = ((m + 1 : ℕ) : ℝ≥0) :=
  (Nat.cast_add_one m).symm

/-- Pull `Nat.cast` out across `1 +` in `ℝ≥0`. -/
theorem one_add_natCast_eq (m : ℕ) : 1 + (m : ℝ≥0) = ((1 + m : ℕ) : ℝ≥0) := by
  simpa only [Nat.cast_one] using (Nat.cast_add 1 m).symm

/-- Pull `Nat.cast` out across `+ ofNat(k)` in `ℝ≥0`. -/
theorem natCast_add_ofNat_eq (m k : ℕ) [k.AtLeastTwo] :
    (m : ℝ≥0) + ofNat(k) = ((m + ofNat(k) : ℕ) : ℝ≥0) :=
  (Nat.cast_add m ofNat(k)).symm

/-- Pull `Nat.cast` out across `ofNat(k) +` in `ℝ≥0`. -/
theorem ofNat_add_natCast_eq (k m : ℕ) [k.AtLeastTwo] :
    (ofNat(k) : ℝ≥0) + (m : ℝ≥0) = ((ofNat(k) + m : ℕ) : ℝ≥0) :=
  (Nat.cast_add ofNat(k) m).symm

/-- Pull `Nat.cast` out across `ofNat(k) *` in `ℝ≥0`. -/
theorem ofNat_mul_natCast_eq (k m : ℕ) [k.AtLeastTwo] :
    (ofNat(k) : ℝ≥0) * (m : ℝ≥0) = ((ofNat(k) * m : ℕ) : ℝ≥0) :=
  (Nat.cast_mul ofNat(k) m).symm

/-- Pull `Nat.cast` out across `* ofNat(k)` in `ℝ≥0`. -/
theorem natCast_mul_ofNat_eq (m k : ℕ) [k.AtLeastTwo] :
    (m : ℝ≥0) * ofNat(k) = ((m * ofNat(k) : ℕ) : ℝ≥0) :=
  (Nat.cast_mul m ofNat(k)).symm

end Cslib.Tactic.Negligible

end

public meta section

namespace Cslib.Tactic.Negligible

open Lean Meta Elab Tactic Cslib.Crypto

/-- Certificate lemmas deriving `Cslib.PolynomiallyBounded` from local unary polynomial-time
hypotheses when their module is imported. -/
private def unaryPolyCertificateLemmas : List Name :=
  [`Turing.MultiTapeTM.ComputableInPolyTime.polynomiallyBounded]

/-- Apply a unary polynomial-time certificate lemma `lem` to local hypothesis `h`, if it unifies. -/
private def applyUnaryCertificate? (lem : Name) (h : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  unless env.contains lem do return none
  let c ← mkConstWithFreshMVarLevels lem
  let (args, binders, _) ← forallMetaTelescopeReducing (← inferType c)
  let some i := (List.range args.size).reverse.find? (binders[·]!.isExplicit) | return none
  let saved ← saveState
  let ok ← withReducible (isDefEq (← inferType args[i]!) (← inferType h))
  unless ok do
    saved.restore
    return none
  args[i]!.mvarId!.assign h
  let pf ← instantiateMVars (mkAppN c args)
  if pf.hasExprMVar then
    saved.restore
    return none
  return some pf

/-- Whether `ty` is `ℕ`, `ℝ≥0`, `ℝ`, or `ℕ → ℕ` / `ℕ → ℝ≥0` / `ℕ → ℝ`. -/
private def isScalarOrParamFunType (ty : Expr) : MetaM Bool := do
  let ty ← whnfR ty
  if ty.isConstOf ``Nat || ty.isConstOf ``NNReal || ty.isConstOf ``Real then
    return true
  match ty with
  | .forallE _ d b _ =>
    if !d.isConstOf ``Nat || b.hasLooseBVars then return false
    let b ← whnfR b
    return b.isConstOf ``Nat || b.isConstOf ``NNReal || b.isConstOf ``Real
  | _ => return false

/-- Whether `ty` is `ℕ → ℕ` up to reducible unfolding. -/
private def isNatToNatType (ty : Expr) : MetaM Bool := do
  match ← whnfR ty with
  | .forallE _ d b _ => return d.isConstOf ``Nat && !b.hasLooseBVars && (← whnfR b).isConstOf ``Nat
  | _ => return false

/-- Prevent `isDefEq` inside `fun_prop` from unfolding `Negligible`,
`Asymptotics.SuperpolynomialDecay`, or `Polynomially*` into `Filter.Tendsto` / `nhds 0` when a
closure rule fails to unify, while keeping `.default` transparency for `NNReal`/`Real` arithmetic
instances and `disch` tactics. -/
private def withNoUnfoldNegligible {α : Type} (act : TacticM α) : TacticM α :=
  withCanUnfoldPred (fun cfg info => do
    if info.name == ``Cslib.Crypto.Negligible ||
        info.name == ``Asymptotics.SuperpolynomialDecay ||
        info.name == ``Cslib.PolynomiallyBounded ||
        info.name == ``Cslib.Crypto.PolynomiallyBoundedNNReal ||
        info.name == ``Cslib.Crypto.PolynomiallyLowerBounded then
      return false
    canUnfoldDefault cfg info) act

/-- Try proving `PolynomiallyBounded p` in `g`'s context via `fun_prop` without unfolding local
`let` bindings or `Negligible`/`Polynomially*` predicates, preserving the message log on failure. -/
private def provePolynomiallyBoundedOnGoal? (g : MVarId) (p : Expr) : MetaM (Option Expr) :=
  g.withContext do
    let saved ← saveState
    let savedMsgs ← Core.getMessageLog
    Core.resetMessageLog
    let goalTy := mkApp (mkConst ``Cslib.PolynomiallyBounded) p
    let mvar ← mkFreshExprSyntheticOpaqueMVar goalTy
    try
      let gs ← (Tactic.run mvar.mvarId! do
        withConfig (fun cfg => { cfg with zetaDelta := false }) <|
          withNoUnfoldNegligible <|
            evalTactic (← `(tactic| fun_prop))).run'
      let probeMsgs ← Core.getMessageLog
      unless gs.isEmpty && !probeMsgs.hasErrors do
        saved.restore
        Core.setMessageLog savedMsgs
        return none
      let pf ← instantiateMVars mvar
      if pf.hasExprMVar || pf.hasSorry then
        saved.restore
        Core.setMessageLog savedMsgs
        return none
      Core.setMessageLog (savedMsgs ++ probeMsgs)
      return some pf
    catch _ =>
      saved.restore
      Core.setMessageLog savedMsgs
      return none

/-- Collect all `FVarId`s transitively referenced from `e` through local `let` values. -/
private def collectTransitiveLetFVars (lctx : LocalContext) (e : Expr) :
    MetaM FVarIdSet := do
  let mut visited : FVarIdSet := {}
  let mut work : Array FVarId := (collectFVars {} (← instantiateMVars e)).fvarIds
  while !work.isEmpty do
    let id := work.back!
    work := work.pop
    if visited.contains id then continue
    visited := visited.insert id
    if let some decl := lctx.find? id then
      if let some val := decl.value? then
        let val ← instantiateMVars val
        for nextId in (collectFVars {} val).fvarIds do
          unless visited.contains nextId do
            work := work.push nextId
  return visited

/-- Harvest `PolynomiallyBounded` facts from local unary `ComputableInPolyTime` hypotheses and
target-referenced local `ℕ → ℕ` `let` bindings, then unfold remaining numeric `let`s not referenced
by local `Negligible` hypotheses. -/
private def prepareNegligibleContext : TacticM Unit := withMainContext do
  let mut g ← getMainGoal
  let lctx ← getLCtx
  let origTarget ← instantiateMVars (← g.getType)
  let targetFVars ← collectTransitiveLetFVars lctx origTarget
  let mut protectedFVars : FVarIdSet := {}
  let mut numericLetIds : FVarIdSet := {}
  let mut natToNatLetIds : Array FVarId := #[]
  let mut newHyps : Array Hypothesis := #[]
  let mut knownPolyFns : Array Expr := #[]
  let mut propDecls : Array (LocalDecl × Expr) := #[]
  -- Single pass over `lctx` to classify `let`s and `Prop` hypotheses (including `let` `Prop`s).
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if decl.isLet && targetFVars.contains decl.fvarId then
      if ← isScalarOrParamFunType ty then
        numericLetIds := numericLetIds.insert decl.fvarId
        if ← isNatToNatType ty then
          natToNatLetIds := natToNatLetIds.push decl.fvarId
    if ← isProp ty then
      let tyR ← whnfR ty
      if (tyR.find? (·.isConstOf ``Cslib.Crypto.Negligible)).isSome then
        for id in (collectFVars {} tyR).fvarIds do
          protectedFVars := protectedFVars.insert id
      if tyR.isAppOfArity ``Cslib.PolynomiallyBounded 1 then
        knownPolyFns := knownPolyFns.push tyR.appArg!
      if !decl.isLet then
        propDecls := propDecls.push (decl, tyR)

  for (decl, tyR) in propDecls do
    if let .forallE _ dom body _ := tyR then
      if (← whnfR dom).isConstOf ``Bool then
        let tyFalse := body.instantiate1 (mkConst ``Bool.false)
        if (← whnfR tyFalse).consumeMData.isAppOfArity ``Cslib.Crypto.Negligible 1 then
          let tyTrue := body.instantiate1 (mkConst ``Bool.true)
          newHyps := newHyps.push {
            userName := decl.userName.appendAfter "_false"
            type := tyFalse
            value := mkApp decl.toExpr (mkConst ``Bool.false)
          }
          newHyps := newHyps.push {
            userName := decl.userName.appendAfter "_true"
            type := tyTrue
            value := mkApp decl.toExpr (mkConst ``Bool.true)
          }
    let mut polyCandidates : Array Expr := #[]
    if tyR.isAppOf `Turing.MultiTapeTM.ComputableInPolyTime then
      polyCandidates := polyCandidates.push decl.toExpr
    else if tyR.isAppOfArity ``And 2 then
      if (← whnfR (tyR.getArg! 0)).isAppOf `Turing.MultiTapeTM.ComputableInPolyTime then
        polyCandidates := polyCandidates.push (← mkAppM ``And.left #[decl.toExpr])
      if (← whnfR (tyR.getArg! 1)).isAppOf `Turing.MultiTapeTM.ComputableInPolyTime then
        polyCandidates := polyCandidates.push (← mkAppM ``And.right #[decl.toExpr])
    for cand in polyCandidates do
      for lem in unaryPolyCertificateLemmas do
        if let some pf ← applyUnaryCertificate? lem cand then
          let pfTy ← instantiateMVars (← inferType pf)
          if pfTy.isAppOfArity ``Cslib.PolynomiallyBounded 1 then
            unless knownPolyFns.any (· == pfTy.appArg!) do
              newHyps := newHyps.push { userName := `hpoly_cert, type := pfTy, value := pf }
              knownPolyFns := knownPolyFns.push pfTy.appArg!

  if !newHyps.isEmpty then
    let (_, g') ← g.assertHypotheses newHyps
    g := g'

  -- Incrementally derive `PolynomiallyBounded` for target-referenced local `ℕ → ℕ` `let` bindings
  -- without transitively unfolding already-certified `let`s.
  for fvarId in natToNatLetIds do
    let fnExpr := mkFVar fvarId
    if knownPolyFns.any (· == fnExpr) then
      protectedFVars := protectedFVars.insert fvarId
    else
      let hyp? ← g.withContext do
        let some decl := (← getLCtx).find? fvarId | return none
        let some val := decl.value? | return none
        let expanded ← Negligible.expandSelectedLets
          (fun id => numericLetIds.contains id && !protectedFVars.contains id) val
        let some hp ← provePolynomiallyBoundedOnGoal? g expanded | return none
        let hypTy := mkApp (mkConst ``Cslib.PolynomiallyBounded) fnExpr
        unless ← isDefEq hypTy (← inferType hp) do return none
        let hinted ← mkExpectedTypeHint hp hypTy
        return some ({
          userName := decl.userName.appendAfter "_poly"
          type := hypTy
          value := hinted
        } : Hypothesis)
      if let some hyp := hyp? then
        let (_, g') ← g.assertHypotheses #[hyp]
        g := g'
        knownPolyFns := knownPolyFns.push fnExpr
        protectedFVars := protectedFVars.insert fvarId

  -- Unfold inline `let`s and unprotected local numeric `let`s in the target only when present.
  let shouldUnfold (id : FVarId) : Bool :=
    numericLetIds.contains id && !protectedFVars.contains id
  g ← g.withContext do
    let target ← instantiateMVars (← g.getType)
    let hasUnfoldable := (target.find? fun sub =>
      match sub with
      | .letE .. => true
      | .fvar id => shouldUnfold id
      | _ => false).isSome
    if !hasUnfoldable then pure g
    else
      let expanded ← Negligible.expandSelectedLets shouldUnfold target
      if expanded == target then pure g else g.replaceTargetDefEq expanded
  replaceMainGoal [g]

/-- Normalize pointwise `Pi` operations and `1 / x` in the main `Negligible` goal and any local
`Negligible` hypotheses that contain `/` or pointwise `+` / `*`, rewriting hypotheses directly by
`FVarId` so shadowed or inaccessible hypotheses are never skipped. -/
private def normalizeNegligibleForms : TacticM Unit := withMainContext do
  -- Eta-expand the argument of `Negligible` so `Pi.add_apply` / `Pi.mul_apply` fire.
  let g ← getMainGoal
  let target := (← instantiateMVars (← g.getType)).consumeMData
  if target.isAppOfArity ``Cslib.Crypto.Negligible 1 then
    let fn ← etaExpand target.appArg!
    if fn != target.appArg! then
      let g' ← g.replaceTargetDefEq (mkApp target.appFn! fn)
      replaceMainGoal [g']
  try
    evalTactic (← `(tactic|
      simp (config := { zetaDelta := false }) only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
        one_div, div_eq_mul_inv, one_mul, mul_inv, pow_add, ← inv_pow, ← Nat.cast_pow,
        ← Nat.cast_mul, ← Nat.cast_add, natCast_add_one_eq, one_add_natCast_eq,
        natCast_add_ofNat_eq, ofNat_add_natCast_eq, ofNat_mul_natCast_eq, natCast_mul_ofNat_eq]))
  catch _ => pure ()
  if (← getUnsolvedGoals).isEmpty then return
  let mut curGoal ← getMainGoal
  let (simpCtx, fvarIds) ← curGoal.withContext do
    let mut ids : Array FVarId := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      unless (ty.find? (·.isConstOf ``Cslib.Crypto.Negligible)).isSome do continue
      let needsNorm := (ty.find? fun e =>
        e.isConstOf ``HDiv.hDiv || e.isConstOf ``HAdd.hAdd || e.isConstOf ``HMul.hMul ||
        e.isConstOf ``Inv.inv).isSome
      if needsNorm then
        ids := ids.push decl.fvarId
    let mut thms : SimpTheorems := {}
    if !ids.isEmpty then
      for n in #[``Pi.add_apply, ``Pi.mul_apply, ``Pi.pow_apply, ``one_div,
          ``div_eq_mul_inv, ``one_mul, ``mul_inv] do
        thms ← thms.addConst n
      thms ← thms.addConst ``inv_pow (inv := true)
    let ctx ← Simp.mkContext (config := { zetaDelta := false })
      (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    return (ctx, ids)
  -- Rewrite from latest to earliest `FVarId` so earlier hypotheses never depend on rewritten ones.
  for fvarId in fvarIds.reverse do
    let res? ← curGoal.withContext do
      let some decl := (← getLCtx).find? fvarId | return none
      let ty ← instantiateMVars decl.type
      let (r, _) ← Meta.simp ty simpCtx
      if r.expr == ty then return none
      return some r
    if let some r := res? then
      let saved ← saveState
      try
        match ← applySimpResultToLocalDecl curGoal fvarId r (mayCloseGoal := true) with
        | none =>
          replaceMainGoal []
          return
        | some (_, g') => curGoal := g'
      catch _ =>
        saved.restore
  replaceMainGoal [curGoal]

/-- Traverse 6-argument binary arithmetic applications in `binOps` (visiting both operands
`args[4]!` and `args[5]!`) and `HPow.hPow` (visiting only the base `args[4]!` and leaving the
exponent `args[5]!` untouched), rebuilding modified nodes with `mkApp4`/`mkApp2`. -/
private def walkBinaryAndPow (binOps : Array Name)
    (recur : Expr → MetaM (Expr × Bool)) (c e : Expr) :
    MetaM (Option (Expr × Bool)) := do
  for opName in binOps do
    if c.isAppOfArity opName 6 then
      let args := c.getAppArgs
      let (l', ml) ← recur args[4]!
      let (r', mr) ← recur args[5]!
      if ml || mr then
        let pre := mkApp4 c.getAppFn args[0]! args[1]! args[2]! args[3]!
        return some (mkApp2 pre l' r', true)
      else
        return some (e, false)
  if c.isAppOfArity ``HPow.hPow 6 then
    let args := c.getAppArgs
    let (b', mb) ← recur args[4]!
    if mb then
      let pre := mkApp4 c.getAppFn args[0]! args[1]! args[2]! args[3]!
      return some (mkApp2 pre b' args[5]!, true)
    else
      return some (e, false)
  return none

/-- Replace occurrences in a `ℕ` expression `e` matching `pat` at `.instances` transparency
(without unfolding `let` bindings or `def`s) by `replacement`. -/
private partial def replaceNatAtInstances (pat replacement e : Expr) :
    MetaM (Expr × Bool) := do
  if !e.hasLooseBVars then
    let matched ← withConfig (fun cfg => { cfg with zetaDelta := false }) do
      withNewMCtxDepth (withReducibleAndInstances (isDefEq e pat))
    if matched then
      return (replacement, true)
  let c := e.cleanupAnnotations
  if let some res ←
      walkBinaryAndPow #[``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul]
        (replaceNatAtInstances pat replacement) c e then
    return res
  if c.isAppOfArity ``Nat.choose 2 then
    let (a', ma) ← replaceNatAtInstances pat replacement (c.getArg! 0)
    if ma then return (mkApp2 c.getAppFn a' (c.getArg! 1), true)
    return (e, false)
  if c.isApp && c.getAppNumArgs == 1 then
    if (← inferType c.appArg!).isConstOf ``Nat then
      let (a', ma) ← replaceNatAtInstances pat replacement c.appArg!
      if ma then return (mkApp c.appFn! a', true)
  return (e, false)

/-- Walk `NNReal` arithmetic combinators (`+`, `*`, `/`, `max`, `^`, `Inv.inv`, `NNReal.sqrt`,
`Finset.sum`), replacing any subterm where `onSubterm` returns `some replacement`. -/
private partial def walkNNRealCombinators (onSubterm : Expr → MetaM (Option Expr))
    (e : Expr) : MetaM (Expr × Bool) := do
  if let some e' ← onSubterm e then
    return (e', true)
  let c := e.cleanupAnnotations
  if let some res ← walkBinaryAndPow #[``HAdd.hAdd, ``HMul.hMul, ``HDiv.hDiv]
      (walkNNRealCombinators onSubterm) c e then
    return res
  if c.isAppOfArity ``Max.max 4 then
    let args := c.getAppArgs
    let (l', ml) ← walkNNRealCombinators onSubterm args[2]!
    let (r', mr) ← walkNNRealCombinators onSubterm args[3]!
    if ml || mr then
      return (mkApp2 (mkApp2 c.getAppFn args[0]! args[1]!) l' r', true)
    else
      return (e, false)
  if c.isAppOfArity ``Inv.inv 3 then
    let args := c.getAppArgs
    let (a', ma) ← walkNNRealCombinators onSubterm args[2]!
    if ma then
      return (mkApp (mkApp2 c.getAppFn args[0]! args[1]!) a', true)
    else
      return (e, false)
  if c.isAppOfArity ``DFunLike.coe 6 then
    let args := c.getAppArgs
    let (a', ma) ← walkNNRealCombinators onSubterm args[5]!
    if ma then
      return (mkApp c.appFn! a', true)
    else
      return (e, false)
  if c.isAppOfArity ``Finset.sum 5 then
    let args := c.getAppArgs
    let f := args[4]!
    if let .forallE idxName dom _ _ ← whnf (← inferType f) then
      let (f', mf) ← withLocalDeclD idxName dom fun i => do
        let (body', mb) ← walkNNRealCombinators onSubterm (mkApp f i).headBeta
        if mb then return (← mkLambdaFVars #[i] body', true) else return (f, false)
      if mf then
        return (mkApp (mkApp4 c.getAppFn args[0]! args[1]! args[2]! args[3]!) f', true)
  return (e, false)

/-- Abstract one local `predName fn` hypothesis whose pointwise value `fn n` occurs in `gGoal`
(rewritten by `replaceBody`) into fresh `(fn_var : Nat -> cod) (hfn : predName fn_var)`. -/
private def abstractHypothesisAt (gGoal : MVarId) (fvarId : FVarId) (predName : Name)
    (codTy : Expr) (noZetaCheck : Bool)
    (replaceBody : Expr → Expr → Expr → MetaM (Expr × Bool)) : MetaM MVarId :=
  gGoal.withContext do
    let some decl := (← getLCtx).find? fvarId | return gGoal
    let ty ← whnfR (← instantiateMVars decl.type)
    unless ty.consumeMData.isAppOfArity predName 1 do return gGoal
    let gFn := ty.consumeMData.appArg!
    let target := (← instantiateMVars (← gGoal.getType)).consumeMData
    unless target.isAppOfArity ``Cslib.Crypto.Negligible 1 do return gGoal
    let targetFn ← Core.betaReduce (← etaExpand target.appArg!)
    let .lam paramName paramDom curBody _ := targetFn | return gGoal
    let fnTy ← mkArrow (mkConst ``Nat) codTy
    let absRes? ← withLocalDeclD (decl.userName.appendAfter "_fn") fnTy fun fnFVar => do
      let (newLam, matched) ← withLocalDeclD paramName paramDom fun n => do
        let pat := (mkApp gFn n).headBeta
        let (body', m) ← replaceBody pat (mkApp fnFVar n) (curBody.instantiate1 n)
        return (← mkLambdaFVars #[n] body', m)
      if !matched then return none
      let newTarget := mkApp (mkConst ``Cslib.Crypto.Negligible) newLam
      let absPred ← mkLambdaFVars #[fnFVar] newTarget
      let predFnTy := mkApp (mkConst predName) fnFVar
      let forallProp ← withLocalDeclD decl.userName predFnTy fun hfn => do
        mkForallFVars #[fnFVar, hfn] newTarget
      return some (absPred, forallProp)
    let some (absPred, forallProp) := absRes? | return gGoal
    let instTarget := (mkApp absPred gFn).headBeta
    let checkDefEq := withNewMCtxDepth (withReducibleAndInstances (isDefEq target instTarget))
    let ok ← if noZetaCheck then
        withConfig (fun cfg => { cfg with zetaDelta := false }) checkDefEq
      else
        checkDefEq
    unless ok do return gGoal
    let gGoal' ← gGoal.replaceTargetDefEq instTarget
    let predGFnTy := mkApp (mkConst predName) gFn
    let hProof ← mkExpectedTypeHint decl.toExpr predGFnTy
    let mvar ← mkFreshExprSyntheticOpaqueMVar forallProp
    gGoal'.assign (mkApp2 mvar gFn hProof)
    let (_, gNext) ← mvar.mvarId!.introNP 2
    try gNext.clear fvarId catch _ => pure gNext

/-- Collect non-trivial local hypothesis IDs with head `predName` (skipping plain `cdecl` fvar
arguments unless `includeLetFVars` holds and the argument is a local `let`). -/
private def collectAbstractableHypIds (gGoal : MVarId) (predName : Name)
    (includeLetFVars : Bool) : MetaM (Array FVarId) :=
  gGoal.withContext do
    let mut ids : Array FVarId := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      let ty ← whnfR (← instantiateMVars decl.type)
      unless ty.consumeMData.isAppOfArity predName 1 do continue
      let arg := ty.consumeMData.appArg!.eta
      if arg.isFVar then
        if includeLetFVars then
          if let some argDecl := (← getLCtx).find? arg.fvarId! then
            if !argDecl.isLet then continue
        else
          continue
      ids := ids.push decl.fvarId
    return ids

/-- Abstract local `Negligible g` and composite/`let`-backed `PolynomiallyBounded p` hypotheses
whose pointwise values appear in the goal (up to `.instances` transparency) into fresh local `cdecl`
variables so `fun_prop` never unfolds distinct `def` games, composite projections, or chained local
`let` definitions. -/
private def abstractNegligibleHypotheses : TacticM Unit := withMainContext do
  let mut gGoal ← getMainGoal
  -- Abstract complete `Negligible` leaves first so the polynomial pass cannot rewrite inside them.
  let candIds ← collectAbstractableHypIds gGoal ``Cslib.Crypto.Negligible false
  let replaceNegl (pat replacement e : Expr) : MetaM (Expr × Bool) :=
    walkNNRealCombinators (fun sub => do
      if !sub.hasLooseBVars then
        if ← withNewMCtxDepth (withReducibleAndInstances (isDefEq sub pat)) then
          return some replacement
      return none) e
  for fvarId in candIds do
    gGoal ← abstractHypothesisAt gGoal fvarId ``Cslib.Crypto.Negligible (mkConst ``NNReal) false
      replaceNegl
  let polyCandIds ← collectAbstractableHypIds gGoal ``Cslib.PolynomiallyBounded true
  let replacePoly (pat replacement e : Expr) : MetaM (Expr × Bool) :=
    walkNNRealCombinators (fun sub => do
      let c := sub.cleanupAnnotations
      if c.isAppOfArity ``Nat.cast 3 then
        let (m', mm) ← replaceNatAtInstances pat replacement (c.getArg! 2)
        return if mm then some (mkApp c.appFn! m') else none
      return none) e
  for fvarId in polyCandIds do
    gGoal ← abstractHypothesisAt gGoal fvarId ``Cslib.PolynomiallyBounded (mkConst ``Nat) true
      replacePoly
  replaceMainGoal [gGoal]

/-- Apply a pointwise or eventual upper bound `hle` in `ℝ≥0` or `ℝ`. -/
private def applyBound (eventually : Bool) (hle : TSyntax `term) : TacticM Unit := do
  let nnrealTac ← if eventually then
      `(tactic| refine Cslib.Crypto.negligible_of_eventually_le ?_ $hle)
    else
      `(tactic| refine Cslib.Crypto.negligible_of_le ?_ $hle)
  if (← Cslib.Tactic.runCleanProbe? (fun _ => pure true)
      (withoutRecover <| evalTactic nnrealTac)).isSome then
    return
  let saved ← saveState
  let realTac ← if eventually then
      `(tactic| refine Cslib.Crypto.negligible_of_eventually_coe_le ?_ $hle)
    else
      `(tactic| refine Cslib.Crypto.negligible_of_coe_le ?_ $hle)
  try
    Term.withoutErrToSorry <| withoutRecover <| evalTactic realTac
    Negligible.pushGoalToNNReal
  catch ex =>
    saved.restore
    let g ← getMainGoal
    let target ← instantiateMVars (← g.getType)
    let mode :=
      if eventually then "eventually (`∀ᶠ n in Filter.atTop, …`)" else "pointwise (`∀ n, …`)"
    let detail := match ex with
      | .error _ msg => m!"\n{msg}"
      | .internal _ _ => m!""
    throwError "negligible: could not apply {mode} upper bound `{hle}` to goal:\
      {indentExpr target}\n\
      Expected a bound in `ℝ≥0` (`f n ≤ B n`) or `ℝ` (`(f n : ℝ) ≤ B n`).{detail}"

/-- Optional bracketed identifier list `[f₁, f₂, …]` for `negligible`. -/
syntax neglUnfolds := " [" ident,+ "]"

/-- Pointwise bound clause `using hle` for `negligible`. -/
syntax negligibleUsingClause := " using " term

/-- Eventual bound clause `eventually hle` for `negligible`. -/
syntax negligibleEventuallyClause := ppSpace &"eventually" ppSpace term

/-- `negligible` proves `Cslib.Crypto.Negligible f` using `fun_prop` closure rules for polynomial
losses, dyadic reciprocals `((2 : ℝ≥0) ^ n)⁻¹` and `1 / 2 ^ n`, birthday bounds, pointwise maxima,
square roots, geometric decay, parameter shifts/scalings, and finite range sums.

* `negligible [f, g]` unfolds named wrapper definitions in the `Negligible` goal before
  normalization (combinable with `using hle` or `eventually hle`).
* `negligible using hle` first reduces the goal along `hle`, where `hle` proves either
  `∀ n, f n ≤ B n` in `ℝ≥0` or `∀ n, (f n : ℝ) ≤ B n` in `ℝ`.
* `negligible eventually hle` first reduces the goal along `hle`, where `hle` proves either
  `∀ᶠ n in Filter.atTop, f n ≤ B n` in `ℝ≥0` or `∀ᶠ n in Filter.atTop, (f n : ℝ) ≤ B n` in `ℝ`. -/
syntax (name := negligibleTactic) "negligible" (neglUnfolds)?
  (negligibleUsingClause <|> negligibleEventuallyClause)? : tactic

/-- Elaborate `negligible`, `negligible [defs]`, `negligible using hle`, and
`negligible eventually hle`. -/
@[tactic negligibleTactic]
def evalNegligible : Tactic := fun stx => focus <| withMainContext do
  let g ← getMainGoal
  let rawTarget ← instantiateMVars (← g.getType)
  let whnfTarget ← whnfR rawTarget
  unless whnfTarget.consumeMData.isAppOfArity ``Cslib.Crypto.Negligible 1 do
    throwError "negligible: expected a goal `Cslib.Crypto.Negligible f`, got:{indentExpr rawTarget}"
  if whnfTarget != rawTarget then
    replaceMainGoal [← g.replaceTargetDefEq whnfTarget]
  let (unfolds?, bound?) ← match stx with
    | `(tactic| negligible $[$u:neglUnfolds]? $[using $hle]?) =>
      pure (u, hle.map (false, ·))
    | `(tactic| negligible $[$u:neglUnfolds]? eventually $hle) =>
      pure (u, some (true, hle))
    | _ => throwUnsupportedSyntax
  if let some (eventually, hle) := bound? then
    applyBound eventually hle
  if (← getUnsolvedGoals).isEmpty then return
  if let some u := unfolds? then
    let `(neglUnfolds| [$ids,*]) := u | throwUnsupportedSyntax
    let simpTerms ← ids.getElems.mapM fun id => `(Parser.Tactic.simpLemma| $id:ident)
    evalTactic (← `(tactic| simp only [$simpTerms,*]))
  if (← getUnsolvedGoals).isEmpty then return
  prepareNegligibleContext
  if (← getUnsolvedGoals).isEmpty then return
  normalizeNegligibleForms
  if (← getUnsolvedGoals).isEmpty then return
  abstractNegligibleHypotheses
  if (← getUnsolvedGoals).isEmpty then return
  let residualGoal ← getMainGoal
  try
    withNoUnfoldNegligible <|
      evalTactic (← `(tactic|
        solve | fun_prop (disch :=
          first
          | assumption
          | norm_num
          | positivity
          | omega
          | (intro n; first | assumption | omega | positivity | norm_num))))
  catch ex =>
    let residualTy ← residualGoal.withContext do instantiateMVars (← residualGoal.getType)
    throwError "negligible: `fun_prop` could not close the normalized goal:\
      {indentExpr residualTy}\n\
      Supply missing `Negligible` or `PolynomiallyBounded` hypotheses in context, or pass an \
      explicit upper bound with `negligible using hle` / `negligible eventually hle`.\n\
      {ex.toMessageData}"

end Cslib.Tactic.Negligible

end
