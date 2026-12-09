/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Inequality automation for `Finset.sum` bounds

`sum_bound` closes `≤` inequalities involving `Finset.sum` expressions over ordered semirings,
ordered rings, fields, and normed groups. Optional bracket arguments `sum_bound [a₁, …]` accept
rewrite lemmas, definitions to unfold, and local or polymorphic global inequality/nonnegativity
hints.

## Main definitions

* `sum_bound`: close a `Finset.sum` `≤` inequality, with optional `[a₁, …]` rewrites and hints.
-/

public meta section

namespace Cslib.Tactic.SumBound

open Lean Meta Elab Tactic

/-- `sum_bound` closes `≤` inequalities involving `Finset.sum` expressions.

* `sum_bound [a₁, …]` accepts rewrite lemmas, definitions to unfold, and inequality / nonnegativity
  / membership / subset hints (local terms or polymorphic global theorems). -/
syntax (name := sumBound) "sum_bound" (" [" term,* "]")? : tactic

private structure Ctx where
  simpElems : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  globalHints : Array Name := #[]
  hintFVars : Array FVarId := #[]

private def hasFinsetSum (e : Expr) : Bool :=
  (e.find? fun sub => sub.isAppOfArity ``Finset.sum 5).isSome

private def hasIte (e : Expr) : Bool :=
  (e.find? fun sub => sub.isAppOf ``ite).isSome

private def isUserDecl (d : LocalDecl) : Bool :=
  !d.isImplementationDetail && !d.isAuxDecl

private def mkMVar (ty : Expr) : MetaM Expr :=
  mkFreshExprSyntheticOpaqueMVar ty

private def defEqRed (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withTransparency .reducible (isDefEq a b)

private def noLeakedMVars (e : Expr) (innerDepth : Nat) : MetaM Bool := do
  for m in ← getMVars e do
    if (← m.getDecl).depth >= innerDepth then return false
  return true

private def mkNatLitOf (ty : Expr) (n : Nat) : MetaM (Option Expr) :=
  observing? (mkAppOptM ``OfNat.ofNat #[some ty, some (mkRawNatLit n), none])

private def sumBody (a : Array Expr) : Name × Expr × Expr × BinderInfo :=
  match a[4]! with
  | .lam nx dx body bix => (nx, dx, body, bix)
  | f => (`x, a[0]!, mkApp (f.liftLooseBVars 0 1) (.bvar 0), .default)

private def withSumBinder {α : Type} (a : Array Expr)
    (k : Name → BinderInfo → Expr → Expr → Expr → TacticM α) : TacticM α := do
  let (nx, dx, body, bix) := sumBody a
  withLocalDecl nx bix dx fun fvx => do
    withLocalDeclD `hx (← mkAppM ``Membership.mem #[a[3]!, fvx]) fun fvhx =>
      k nx bix fvx fvhx (body.instantiate1 fvx)

private def isUnivFinset (α s : Expr) : MetaM Bool :=
  return (← observing? do
    let u ← mkAppOptM ``Finset.univ #[some α, none]
    guard (← defEqRed s u)).isSome

private def goalLe? (g : MVarId) : MetaM (Option (Expr × Expr)) := g.withContext do
  let some (_, l, r) := (← whnfR (← instantiateMVars (← g.getType))).consumeMData.le?
    | return none
  return some (l, r)

private def isZeroExpr (e : Expr) : Bool :=
  match e.consumeMData with
  | .lit (.natVal 0) => true
  | e => match_expr e with
    | Zero.zero _ _ => true
    | OfNat.ofNat _ n _ => n.rawNatLit? == some 0
    | _ => false

private def mkSimpCtx (fwd inv : List Name) : MetaM Simp.Context := do
  let env ← getEnv; let mut thms : SimpTheorems := {}
  for nm in fwd do if env.contains nm then thms ← thms.addConst nm
  for nm in inv do if env.contains nm then thms ← thms.addConst nm (inv := true)
  Simp.mkContext
    (config := { Simp.neutralConfig with beta := true, dsimp := true, zetaHave := false })
    (simpTheorems := #[thms])

private def cardSimpNames : List Name :=
  [``Finset.sum_const, ``Finset.sum_const_zero, ``Finset.card_univ, ``Fintype.card_fin,
    ``Finset.card_range, `Nat.card_Ico, `Fintype.card_fun, `Fintype.card_bool, `Fintype.card_prod,
    `Fintype.card_pi, `Fintype.card_coe, `Finset.card_powerset, ``nsmul_eq_mul, ``smul_eq_mul,
    ``one_smul, ``mul_one, ``one_mul, ``Nat.cast_id, ``Nat.cast_add, ``Nat.cast_one,
    ``Nat.cast_mul, ``Nat.cast_pow, ``Nat.cast_ofNat]

private def pullInvNames : List Name :=
  [``Finset.mul_sum, ``Finset.sum_mul, ``Finset.sum_div, `Finset.smul_sum, `Finset.sum_smul]

/-- Head-guarded definitional equality at `.instances` transparency: handles `NatCast`, `OfNat`,
`AddCommMonoid`, and `Fintype` instance mismatches without unfolding `Norm.norm` (e.g.
`Matrix.l2OpNorm`) or non-instance definitions. -/
private partial def safeIsDefEq (a b : Expr) : MetaM Bool := do
  if ← withTransparency .reducible (isDefEq a b) then return true
  let aC := a.consumeMData; let bC := b.consumeMData
  match_expr aC with
  | Norm.norm _ _ x => match_expr bC with
    | Norm.norm _ _ y => return ← safeIsDefEq x y
    | _ => return (bC.isMVar || bC.isFVar) && (← withTransparency .instances (isDefEq a b))
  | _ => pure ()
  match_expr bC with
  | Norm.norm _ _ _ =>
    return (aC.isMVar || aC.isFVar) && (← withTransparency .instances (isDefEq a b))
  | _ => pure ()
  if !aC.isMVar && !bC.isMVar && !aC.isFVar && !bC.isFVar then
    if let (some ca, some cb) := (aC.getAppFn.constName?, bC.getAppFn.constName?) then
      if ca != cb then return false
  withTransparency .instances (isDefEq a b)

private def assignChecked (g : MVarId) (pf : Expr) : MetaM Bool := g.withContext do
  if ← withNewMCtxDepth (isDefEq (← inferType pf) (← g.getType)) then
    g.assign pf; return true
  return false

/-- Close `g` inside `withNewMCtxDepth` after clearing metavariable-bearing non-dependent `Prop`
hypotheses, ensuring outer metavariables are never assigned and no internal metavariable leaks. -/
private def tryCloseSafe (g : MVarId) (tac : MVarId → TacticM Bool) : TacticM Bool := do
  let saved ← getGoals
  let pf? ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    withNewMCtxDepth do
      let innerDepth := (← getMCtx).depth
      let s0 ← saveState
      try
        let mv ← mkMVar ty
        let m0 ← (← mv.mvarId!.getNondepPropHyps).foldlM (init := mv.mvarId!) fun cur id => do
          if (← instantiateMVars (← id.getType)).hasMVar then cur.tryClear id else pure cur
        if ← tac m0 then
          let pf ← instantiateMVars mv
          if ← noLeakedMVars pf innerDepth then return some pf
      catch _ => pure ()
      restoreState s0; return none
  setGoals saved
  if let some pf := pf? then g.assign pf; return true
  return false

private def proveSafe (ty : Expr) (tac : MVarId → TacticM Bool) : TacticM (Option Expr) := do
  let mv ← mkMVar (← instantiateMVars ty)
  if ← tryCloseSafe mv.mvarId! tac then return some (← instantiateMVars mv)
  return none

private def evalClose (m : MVarId) (stx : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  try
    setGoals [m]; withoutRecover (evalTactic stx)
    if (← getUnsolvedGoals).isEmpty then return true
    restoreState s; return false
  catch _ => restoreState s; return false

private def simpTargetWith (g : MVarId) (fwd inv : List Name) : TacticM (MVarId × Bool) :=
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let (res, _) ← Simp.main target (← mkSimpCtx fwd inv) (methods := Simp.mkDefaultMethodsCore #[])
    if res.proof?.isNone then return (g, false)
    return (← applySimpResultToTarget g target res, true)

private def runUserSimp (ctx : Ctx) (g : MVarId) : TacticM MVarId := do
  if ctx.simpElems.isEmpty then return g
  let saved ← getGoals; let s ← saveState
  try
    setGoals [g]; let elems := ctx.simpElems
    withoutRecover (evalTactic (← `(tactic| try simp only [$elems,*])))
    match ← getUnsolvedGoals with
    | [g'] => setGoals saved; return g'
    | [] => setGoals saved; return g
    | _ => restoreState s; setGoals saved; return g
  catch _ => restoreState s; setGoals saved; return g

private def tryTacs (g : MVarId) (tacs : List (TacticM (TSyntax `tactic))) : TacticM Bool := do
  for stx in tacs do if ← tryCloseSafe g fun m => do evalClose m (← stx) then return true
  return false

private def closeTrivial (g : MVarId) : TacticM Bool :=
  tryTacs g [`(tactic| first
    | exact le_rfl | rfl | assumption | exact Nat.zero_le _ | exact Finset.mem_univ _)]

private def closeMemHyps (g : MVarId) : TacticM Bool :=
  tryCloseSafe g fun m => m.withContext do
    let mut fvars : Array FVarId := #[]
    for d in ← getLCtx do
      if isUserDecl d && (← instantiateMVars d.type).consumeMData.isAppOf ``Membership.mem then
        fvars := fvars.push d.fvarId
    if fvars.isEmpty && !(← instantiateMVars (← m.getType)).consumeMData.isAppOf ``Membership.mem
      then return false
    let sc ← mkSimpCtx
      [``Finset.mem_filter, ``Finset.mem_range, ``Finset.mem_Ico, ``Finset.mem_inter,
        ``Finset.mem_sdiff, ``Finset.mem_univ, ``true_and] []
    let (some (_, m'), _) ← simpGoal m sc (fvarIdsToSimp := fvars) | return true
    evalClose m' (← `(tactic| first | assumption | omega | linarith | tauto))

private def closeArithFast (g : MVarId) : TacticM Bool := do
  if ← closeTrivial g then return true
  if ← g.withContext (return hasFinsetSum (← instantiateMVars (← g.getType))) then return false
  if ← tryTacs g [`(tactic| omega), `(tactic| linarith)] then return true
  closeMemHyps g

private def closeArith (g : MVarId) : TacticM Bool := do
  if ← g.withContext (return hasFinsetSum (← instantiateMVars (← g.getType))) then
    return (← closeTrivial g) ||
      (← tryTacs g [`(tactic| (apply le_of_eq; ring1)), `(tactic| linarith)])
  if ← closeArithFast g then return true
  tryTacs g [
    `(tactic| (apply le_of_eq; ring1)),
    `(tactic| nlinarith),
    `(tactic| (gcongr <;> first | assumption | positivity | omega | linarith)),
    `(tactic| (field_simp <;> first
      | exact le_rfl | rfl | ring1 | (apply le_of_eq; ring1) | positivity | linarith | nlinarith)),
    `(tactic| (push_cast <;> first
      | exact le_rfl | rfl | ring1 | (apply le_of_eq; ring1) | omega | linarith | nlinarith))]

private def closeSubset (g : MVarId) : TacticM Bool :=
  tryTacs g [`(tactic| first
    | assumption | exact Finset.subset_univ _ | exact Finset.filter_subset _ _)]

/-- Match a local hypothesis or global hint proving `e ≤ rhs`, discharging side-condition
hypotheses safely without assigning outer metavariables. -/
private def matchBound (ctx : Ctx) (e : Expr) (wantRhs? : Option Expr := none) :
    TacticM (Option (Expr × Expr)) := do
  let lctx ← getLCtx
  let mut cands : Array (Sum (Expr × Expr × Bool) Name) := #[]
  for decl? in lctx.decls.toArray.reverse do
    let some d := decl? | continue
    if !isUserDecl d then continue
    let dty ← instantiateMVars d.type
    if ← isProp dty then
      cands := cands.push (.inl (d.toExpr, dty,
        d.userName.getRoot == `hsb || ctx.hintFVars.contains d.fvarId))
  for nm in ctx.globalHints do cands := cands.push (.inr nm)
  let mut best : Option (Expr × Expr) := none
  for cand in cands do
    let res? ← observing? (withNewMCtxDepth do
      let innerDepth := (← getMCtx).depth
      let (val, ty, isHint) ← match cand with
        | .inl x => pure x
        | .inr nm => let c ← mkConstWithFreshMVarLevels nm; pure (c, ← inferType c, true)
      let (mvs, _, body) ← (if isHint then id else withTransparency .reducible)
        (forallMetaTelescopeReducing ty)
      let some (_, lhs, rhs) := body.consumeMData.le? | failure
      guard (← safeIsDefEq lhs e)
      if let some wr := wantRhs? then guard (← safeIsDefEq rhs wr)
      for mv in mvs do
        if ← mv.mvarId!.isAssigned then continue
        let mty ← instantiateMVars (← mv.mvarId!.getType)
        if (← isClass? mty).isSome then
          let .some inst ← trySynthInstance mty | failure
          guard (← isDefEq mv inst)
        else
          guard (← isProp mty)
          let mut ok := false
          for h in lctx do
            if !isUserDecl h then continue
            if (← observing? do
              guard (← safeIsDefEq (← instantiateMVars h.type) mty)
              guard (← isDefEq mv h.toExpr)).isSome then ok := true; break
          if !ok then
            let some pf ← proveSafe mty closeArithFast | failure
            guard (← isDefEq mv pf)
      let rhs' ← instantiateMVars rhs; let pf ← instantiateMVars (mkAppN val mvs)
      guard (← noLeakedMVars rhs' innerDepth)
      guard (← noLeakedMVars pf innerDepth)
      guard !(← safeIsDefEq rhs' e)
      return (rhs', pf))
    if let some res := res? then
      if wantRhs?.isSome || !hasFinsetSum res.1 then return some res
      if best.isNone then best := some res
  return best

/-- Prove `0 ≤ e` recursively through sums, `if`, `*`, `positivity`, and local/global hints. -/
private partial def proveNonneg (ctx : Ctx) (e : Expr) (depth : Nat := 0) :
    TacticM (Option Expr) := do
  if depth > 10 then return none
  let e := (← instantiateMVars e).consumeMData
  let some zero ← mkNatLitOf (← inferType e) 0 | return none
  let some goalTy ← observing? (mkAppM ``LE.le #[zero, e]) | return none
  if let some pf ← proveSafe goalTy fun m => do
      evalClose m (← `(tactic| first | assumption | exact Nat.zero_le _)) then return some pf
  if e.isAppOfArity ``Finset.sum 5 then
    let pf? ← withSumBinder e.getAppArgs fun _ _ fvx fvhx b => do
      let some bp ← proveNonneg ctx b (depth + 1) | return none
      observing? (mkAppM ``Finset.sum_nonneg #[← mkLambdaFVars #[fvx, fvhx] bp])
    if pf?.isSome then return pf?
  if e.isAppOf ``ite then
    if let some pf ← proveSafe goalTy fun m => do
      setGoals [m]; withoutRecover (evalTactic (← `(tactic| split_ifs)))
      for sg in ← getUnsolvedGoals do
        let ok ← sg.withContext do
          let some (_, r) ← goalLe? sg | return false
          if let some p ← proveNonneg ctx r (depth + 1) then return ← assignChecked sg p
          evalClose sg (← `(tactic| first | assumption | positivity | omega | linarith))
        unless ok do return false
      return true then return some pf
  if let some pf ← proveSafe goalTy fun m => do evalClose m (← `(tactic| positivity)) then
    return some pf
  if let some (_, pf) ← matchBound ctx zero (some e) then return some pf
  match_expr e with
  | HMul.hMul _ _ _ _ x y =>
    if let some px ← proveNonneg ctx x (depth + 1) then
      if let some py ← proveNonneg ctx y (depth + 1) then
        return ← observing? (mkAppM ``mul_nonneg #[px, py])
  | _ => pure ()
  return none

/-- Swap two independent adjacent `Finset.sum` layers at the head of `e`. -/
private def swapHeadSums (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := e.consumeMData
  unless e.isAppOfArity ``Finset.sum 5 do return none
  let fn := e.getAppFn; let a := e.getAppArgs
  let .lam nx dx bodyx bix := a[4]! | return none
  let bodyx := bodyx.consumeMData
  unless bodyx.isAppOfArity ``Finset.sum 5 do return none
  let ifn := bodyx.getAppFn; let ia := bodyx.getAppArgs
  let .lam ny dy bodyxy biy := ia[4]! | return none
  if ia[0]!.hasLooseBVar 0 || ia[3]!.hasLooseBVar 0 || dy.hasLooseBVar 0 then return none
  let α' := ia[0]!.lowerLooseBVars 1 1; let t := ia[3]!.lowerLooseBVars 1 1
  let instOk ← if !ia[2]!.hasLooseBVar 0 && a[2]! == ia[2]!.lowerLooseBVars 1 1 then pure true
    else withLocalDecl nx bix dx fun fvx =>
      withNewMCtxDepth <| isDefEq a[2]! (ia[2]!.instantiate1 fvx)
  unless instOk do return none
  let .const _ [uγ, uβ] := fn | return none
  let .const _ [uα, _] := ifn | return none
  let f2 := Expr.lam nx dx (Expr.lam ny (dy.lowerLooseBVars 1 1) bodyxy biy) bix
  let pf := mkAppN (mkConst ``Finset.sum_comm [uα, uβ, uγ]) #[α', a[1]!, a[0]!, a[2]!, a[3]!, t, f2]
  let sw ← withLocalDecl ny biy α' fun fvy => do
    let bX ← withLocalDecl nx bix dx fun fvx =>
      return (bodyxy.instantiateRev #[fvx, fvy]).abstract #[fvx]
    let inner := mkApp5 fn a[0]! a[1]! a[2]! a[3]! (Expr.lam nx dx bX bix)
    return mkApp5 ifn α' a[1]! a[2]! t (Expr.lam ny α' (inner.abstract #[fvy]) biy)
  return some (sw, pf)

private def mkSumLeCongr (sumFn : Expr) (a : Array Expr) (nx : Name) (bix : BinderInfo)
    (fv fvhx body' pf : Expr) : MetaM (Option (Expr × Expr)) := do
  let some h ← observing? (mkAppM ``Finset.sum_le_sum #[← mkLambdaFVars #[fv, fvhx] pf])
    | return none
  return some (mkApp5 sumFn a[0]! a[1]! a[2]! a[3]! (.lam nx a[0]! (body'.abstract #[fv]) bix), h)

/-- Lift a monotone upper-bound step `leaf` recursively through `Finset.sum` and `*`. -/
private partial def liftMonotone (ctx : Ctx) (leaf : Expr → TacticM (Option (Expr × Expr)))
    (e : Expr) (depth : Nat := 0) : TacticM (Option (Expr × Expr)) := do
  if depth > 6 then return none
  let e := e.consumeMData
  if let some res ← leaf e then return some res
  if e.isAppOfArity ``Finset.sum 5 then
    let a := e.getAppArgs
    if let some res ← withSumBinder a fun nx bix fvx fvhx b => do
        let some (b', pf) ← liftMonotone ctx leaf b (depth + 1) | return none
        mkSumLeCongr e.getAppFn a nx bix fvx fvhx b' pf then return some res
  match_expr e with
  | HMul.hMul _ _ _ _ x y =>
    let f := e.appFn!.appFn!
    if let some (y', py) ← liftMonotone ctx leaf y (depth + 1) then
      if let some hx ← proveNonneg ctx x then
        if let some pf ← observing? (mkAppM ``mul_le_mul_of_nonneg_left #[py, hx]) then
          return some (mkApp2 f x y', pf)
    if let some (x', px) ← liftMonotone ctx leaf x (depth + 1) then
      if let some hy ← proveNonneg ctx y then
        if let some pf ← observing? (mkAppM ``mul_le_mul_of_nonneg_right #[px, hy]) then
          return some (mkApp2 f x' y, pf)
    return none
  | _ => return none

/-- Strip `|a| = a` when `0 ≤ a` holds across `*`, `/`, `+`. -/
private partial def stripNonnegAbs (ctx : Ctx) (t : Expr) (d : Nat := 0) :
    TacticM (Expr × Option Expr) := do
  if d > 6 then return (t, none)
  match_expr t.consumeMData with
  | abs _ _ _ inner =>
    if let some hnn ← proveNonneg ctx inner then
      if let some pf ← observing? (mkAppM ``abs_of_nonneg #[hnn]) then return (inner, some pf)
    return (t, none)
  | HMul.hMul _ _ _ _ x y => stripBin t x y d
  | HDiv.hDiv _ _ _ _ x y => stripBin t x y d
  | HAdd.hAdd _ _ _ _ x y => stripBin t x y d
  | _ => return (t, none)
where
  stripBin (t x y : Expr) (d : Nat) : TacticM (Expr × Option Expr) := do
    let (x', px?) ← stripNonnegAbs ctx x (d + 1); let (y', py?) ← stripNonnegAbs ctx y (d + 1)
    let f := t.appFn!.appFn!
    match px?, py? with
    | none, none => return (t, none)
    | some px, none => return (mkApp2 f x' y, some (← mkCongrFun (← mkCongrArg f px) y))
    | none, some py => return (mkApp2 f x y', some (← mkCongrArg (mkApp f x) py))
    | some px, some py => return (mkApp2 f x' y', some (← mkCongr (← mkCongrArg f px) py))

private def simpAbsNormInner (ctx : Ctx) (e : Expr) : TacticM (Expr × Option Expr) := do
  let sc ← mkSimpCtx
    [``abs_mul, ``abs_div, ``abs_neg, ``abs_pow, ``abs_abs, `norm_mul, `norm_div, `norm_inv,
      `norm_pow, `norm_smul, `norm_star, `Complex.norm_natCast] []
  let (r1, _) ← Simp.main e sc (methods := Simp.mkDefaultMethodsCore #[])
  let (e2, p2?) ← stripNonnegAbs ctx r1.expr
  match r1.proof?, p2? with
  | none, none => return (e, none)
  | some p1, none => return (r1.expr, some p1)
  | none, some p2 => return (e2, some p2)
  | some p1, some p2 => return (e2, some (← mkEqTrans p1 p2))

/-- Leaf step for triangle inequality: `|∑ …| ≤ ∑ |…|` and `‖∑ …‖ ≤ ∑ ‖…‖`. -/
private partial def pushAbsNorm (ctx : Ctx) (e : Expr) (depth : Nat := 0) :
    TacticM (Option (Expr × Expr)) :=
  liftMonotone ctx (fun t => do
    let (isAbs, inner) ← match_expr t.consumeMData with
      | abs _ _ _ x => pure (true, x.consumeMData)
      | Norm.norm _ _ x => pure (false, x.consumeMData)
      | _ => return none
    unless inner.isAppOfArity ``Finset.sum 5 do return none
    let a := inner.getAppArgs
    let some tri ← observing? (if isAbs then mkAppM ``Finset.abs_sum_le_sum_abs #[a[4]!, a[3]!]
      else mkAppM ``norm_sum_le #[a[3]!, a[4]!]) | return none
    let some (_, _, mid) := (← instantiateMVars (← inferType tri)).consumeMData.le? | return none
    let mid := mid.consumeMData
    unless mid.isAppOfArity ``Finset.sum 5 do return some (mid, tri)
    let ma := mid.getAppArgs
    let sub? ← withSumBinder ma fun nx bix fvx fvhx b => do
      let (b1, p1?) ← if (← matchBound ctx b).isSome then pure (b, none)
        else match ← pushAbsNorm ctx b (depth + 1) with
          | some (b', p') => pure (b', some p') | none => pure (b, none)
      let (b2, p2?) ← if p1?.isNone && (← matchBound ctx b).isSome then pure (b1, none)
        else simpAbsNormInner ctx b1
      let pfStep? ← match p1?, p2? with
        | none, none => pure none
        | some p1, none => pure (some p1)
        | none, some p2 => observing? (mkAppM ``le_of_eq #[p2])
        | some p1, some p2 => observing? (mkAppM ``le_of_le_of_eq #[p1, p2])
      let some pfStep := pfStep? | return none
      mkSumLeCongr mid.getAppFn ma nx bix fvx fvhx b2 pfStep
    if let some (res, hsum) := sub? then
      if let some pf ← observing? (mkAppM ``le_trans #[tri, hsum]) then return some (res, pf)
    return some (mid, tri)) e depth

private def shouldSwapForFactor (ctx : Ctx) (e : Expr) : TacticM Bool := do
  let e := e.consumeMData
  unless e.isAppOfArity ``Finset.sum 5 do return false
  let .lam _ _ bodyx _ := e.getAppArgs[4]! | return false
  let bodyx := bodyx.consumeMData
  unless bodyx.isAppOfArity ``Finset.sum 5 do return false
  let ia := bodyx.getAppArgs
  let .lam _ _ bodyxy _ := ia[4]! | return false
  if ia[0]!.hasLooseBVar 0 || ia[3]!.hasLooseBVar 0 then return false
  let hasIndep (idx : Nat) : Bool := match_expr bodyxy.consumeMData with
    | HMul.hMul _ _ _ _ x y => !x.hasLooseBVar idx || !y.hasLooseBVar idx
    | HDiv.hDiv _ _ _ _ _ y => !y.hasLooseBVar idx
    | _ => false
  if hasIndep 0 then return false
  if hasIndep 1 then return true
  let some (sw, _) ← swapHeadSums e | return false
  withSumBinder sw.getAppArgs fun _ _ _ _ inner => return (← matchBound ctx inner).isSome

/-- Widen a non-`univ` `Finset.sum` with nonnegative summand to `Finset.univ`, passing `s` and the
`AddCommMonoid` instance explicitly so no metavariable remains unassigned. -/
private def mkWidenUniv (ctx : Ctx) (t : Expr) : TacticM (Option (Expr × Expr)) := do
  let t := t.consumeMData
  unless t.isAppOfArity ``Finset.sum 5 do return none
  let a := t.getAppArgs
  if ← isUnivFinset a[0]! a[3]! then return none
  let (nx, dx, body, bix) := sumBody a
  let some hnn ← withLocalDecl nx bix dx fun fvx => do
    let some p ← proveNonneg ctx (body.instantiate1 fvx) | return none
    some <$> mkLambdaFVars #[fvx] p | return none
  let some hst ← observing? (mkAppOptM ``Finset.sum_le_univ_sum_of_nonneg
    #[some a[0]!, some a[1]!, some a[2]!, none, some a[4]!, none, none, some a[3]!, some hnn])
    | return none
  let some (_, _, mid) := (← instantiateMVars (← inferType hst)).consumeMData.le? | return none
  return some (mid, hst)

private def applyLeStep (g : MVarId) (pf newLhs rhs : Expr) (isEq : Bool := false) :
    MetaM (Option MVarId) := do
  let some leTy ← observing? (mkAppM ``LE.le #[newLhs, rhs]) | return none
  let mv ← mkMVar leTy
  let some step ← observing? (mkAppM (if isEq then ``le_of_eq_of_le else ``le_trans) #[pf, mv])
    | return none
  if ← assignChecked g step then return some mv.mvarId! else return none

private def factorAndCollapse (ctx : Ctx) (g : MVarId) : TacticM (MVarId × Bool) := do
  let (g1, c1) ← simpTargetWith g cardSimpNames pullInvNames
  let g2 ← runUserSimp ctx g1
  let mut cur := g2; let mut chg := c1 || (g2 != g1)
  if ← cur.isAssigned then return (cur, true)
  let swapped? ← cur.withContext do
    let some (lhs, rhs) ← goalLe? cur | return none
    if ← shouldSwapForFactor ctx lhs then
      if let some (lhs', pf) ← swapHeadSums lhs then return ← applyLeStep cur pf lhs' rhs true
    return none
  if let some g3 := swapped? then
    let (g4, _) ← simpTargetWith g3 cardSimpNames pullInvNames
    cur ← runUserSimp ctx g4; chg := true
  return (cur, chg)

private def cardCandidates (other β : Expr) : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  match_expr other.consumeMData with
  | HMul.hMul _ _ _ _ a b =>
    if ← defEqRed (← inferType b) β then out := out.push b
    if ← defEqRed (← inferType a) β then out := out.push a
  | _ => pure ()
  if let some one ← mkNatLitOf β 1 then out := out.push one
  return out.push other

private def tryBranch (k : MVarId → TacticM Bool) (m : MVarId) : TacticM Bool := do
  let s ← saveState; if ← k m then return true
  restoreState s; return false

private partial def solveGoal (ctx : Ctx) (g : MVarId) (depth : Nat := 0) : TacticM Bool := do
  if depth > 8 then return false
  if ← closeTrivial g then return true
  let g ← runUserSimp ctx g
  if (← g.isAssigned) || (← closeTrivial g) then return true
  let directMatch ← g.withContext do
    if let some (l, r) ← goalLe? g then
      if let some (_, pf) ← matchBound ctx l (some r) then return ← assignChecked g pf
    return false
  if directMatch then return true
  if !(← g.withContext (return hasFinsetSum (← instantiateMVars (← g.getType)))) then
    if ← closeArith g then return true
  for k in [strategyDirect ctx depth, strategySingle ctx depth,
      strategyCard ctx depth, strategyChain ctx depth] do
    if ← tryBranch k g then return true
  if depth == 0 then return ← tryBranch (strategyLinearAlign ctx) g
  return false
where
  strategyDirect (ctx : Ctx) (depth : Nat) (g : MVarId) : TacticM Bool := g.withContext do
    let some (lhs, rhs) ← goalLe? g | return false
    let lhsC := lhs.consumeMData; let rhsC := rhs.consumeMData
    if isZeroExpr lhsC && (depth > 0 || rhsC.isAppOfArity ``Finset.sum 5) then
      if let some pf ← proveNonneg ctx rhsC then return ← assignChecked g pf
    if depth > 0 && (hasIte lhsC || hasIte rhsC) then
      if ← tryCloseSafe g fun m => do
        setGoals [m]; withoutRecover (evalTactic (← `(tactic| split_ifs)))
        for sg in ← getUnsolvedGoals do
          unless (← solveGoal ctx sg (depth + 1)) ||
              (← evalClose sg (← `(tactic| contradiction))) do return false
        return true then return true
    if lhsC.isAppOfArity ``Finset.sum 5 && rhsC.isAppOfArity ``Finset.sum 5 then
      let al := lhsC.getAppArgs; let ar := rhsC.getAppArgs
      if ← defEqRed al[0]! ar[0]! then
        if ← defEqRed al[3]! ar[3]! then
          let (_, _, bR, _) := sumBody ar
          if let some pf ← withSumBinder al fun _ _ fvx fvhx bL => do
              let some leTy ← observing? (mkAppM ``LE.le #[bL, bR.instantiate1 fvx]) | return none
              let mv ← mkMVar leTy
              if ← solveGoal ctx mv.mvarId! (depth + 1) then
                observing? (mkAppM ``Finset.sum_le_sum
                  #[← mkLambdaFVars #[fvx, fvhx] (← instantiateMVars mv)])
              else return none then return ← assignChecked g pf
          return false
        if ← isUnivFinset ar[0]! ar[3]! then
          if let some (mid, hst) ← mkWidenUniv ctx lhsC then
            if let some g' ← applyLeStep g hst mid rhs then
              if ← solveGoal ctx g' (depth + 1) then return true
        if let some subTy ← observing? (mkAppM ``LE.le #[al[3]!, ar[3]!]) then
          if let some hsub ← proveSafe subTy closeSubset then
            if let some hnnR ← withSumBinder ar fun _ _ fvx fvht bR => do
                withLocalDeclD `hns (← mkAppM ``Not #[← mkAppM ``Membership.mem #[al[3]!, fvx]])
                  fun fvhns => do
                  let some p ← proveNonneg ctx bR | return none
                  some <$> mkLambdaFVars #[fvx, fvht, fvhns] p then
              if let some hst ← observing?
                  (mkAppM ``Finset.sum_le_sum_of_subset_of_nonneg #[hsub, hnnR]) then
                let some (_, midR, _) := (← inferType hst).consumeMData.le? | return false
                let some leTy ← observing? (mkAppM ``LE.le #[lhsC, midR]) | return false
                let mvPt ← mkMVar leTy
                if ← solveGoal ctx mvPt.mvarId! (depth + 1) then
                  if let some pf ← observing? (mkAppM ``le_trans #[mvPt, hst]) then
                    return ← assignChecked g (← instantiateMVars pf)
        return false
      if let some (lhs', pf) ← swapHeadSums lhsC then
        if let some g' ← applyLeStep g pf lhs' rhs true then
          if ← solveGoal ctx g' (depth + 1) then return true
      return false
    let fn := lhsC.getAppFn.constName?
    if fn == rhsC.getAppFn.constName? && (fn == some ``HMul.hMul || fn == some ``HAdd.hAdd) &&
        (hasFinsetSum lhs || hasFinsetSum rhs) then
      return ← tryCloseSafe g fun m => do
        setGoals [m]; withoutRecover (evalTactic (← `(tactic| gcongr)))
        let gs ← getUnsolvedGoals
        if gs.isEmpty then return true
        if gs == [m] then return false
        for sg in gs do
          let ok ← sg.withContext do
            if let some (l, r) ← goalLe? sg then
              if isZeroExpr l then
                if let some p ← proveNonneg ctx r then return ← assignChecked sg p
            if ← closeArith sg then return true
            if hasFinsetSum (← instantiateMVars (← sg.getType)) then
              return ← solveGoal ctx sg (depth + 1)
            return false
          unless ok do return false
        return true
    return false

  strategySingle (ctx : Ctx) (depth : Nat) (g : MVarId) : TacticM Bool := g.withContext do
    if depth > 4 then return false
    let some (lhs, rhs) ← goalLe? g | return false
    let rhsC := rhs.consumeMData
    unless rhsC.isAppOfArity ``Finset.sum 5 do return false
    let a := rhsC.getAppArgs; let α := a[0]!; let s := a[3]!
    let some hnn ← withSumBinder a fun _ _ fvx fvhx b => do
      let some p ← proveNonneg ctx b | return none
      some <$> mkLambdaFVars #[fvx, fvhx] p | return false
    let lctx ← getLCtx; let mut wits : Array Expr := #[]
    for d in lctx do
      if !isUserDecl d then continue
      match_expr (← instantiateMVars d.type).consumeMData with
      | Membership.mem _ _ _ s' _ => if ← defEqRed s' s then wits := wits.push d.toExpr
      | _ => pure ()
    if wits.isEmpty && (← isUnivFinset α s) then
      let (_, _, body, _) := sumBody a
      let mut prio : Array Expr := #[]; let mut rest : Array Expr := #[]
      for d in lctx do
        if isUserDecl d && (← defEqRed (← instantiateMVars d.type) α) then
          if lhs.containsFVar d.fvarId || body.containsFVar d.fvarId then
            prio := prio.push d.toExpr
          else rest := rest.push d.toExpr
      for w in (prio ++ rest).extract 0 4 do
        if let some hw ← observing? (mkAppM ``Finset.mem_univ #[w]) then wits := wits.push hw
    for hw in wits.extract 0 4 do
      let s0 ← saveState
      let some hsingle ← observing? (mkAppM ``Finset.single_le_sum #[hnn, hw]) | continue
      let some (_, termW, _) := (← inferType hsingle).consumeMData.le? | continue
      let some leTy ← observing? (mkAppM ``LE.le #[lhs, termW]) | continue
      let mv ← mkMVar leTy
      if let some pf ← observing? (mkAppM ``le_trans #[mv, hsingle]) then
        let gSub ← runUserSimp ctx mv.mvarId!
        let (gSub, _) ← if ← gSub.isAssigned then pure (gSub, true)
          else simpTargetWith gSub [``true_implies, ``and_self] []
        if (← gSub.isAssigned) || (← closeArith gSub) || (← solveGoal ctx gSub (depth + 1)) then
          if ← assignChecked g (← instantiateMVars pf) then return true
      restoreState s0
    return false

  strategyCard (ctx : Ctx) (depth : Nat) (g : MVarId) : TacticM Bool := g.withContext do
    let some (lhs, rhs) ← goalLe? g | return false
    let tryDir (isUpper : Bool) (sumE other : Expr) : TacticM Bool := do
      unless sumE.isAppOfArity ``Finset.sum 5 do return false
      let a := sumE.getAppArgs
      for cand in ← cardCandidates other a[1]! do
        let s0 ← saveState
        let some allTy ← withSumBinder a fun _ _ fvx fvhx b => do
          let some leTy ← observing? (mkAppM ``LE.le (if isUpper then #[b, cand] else #[cand, b]))
            | return none
          some <$> mkForallFVars #[fvx, fvhx] leTy | restoreState s0; continue
        let mvAll ← mkMVar allTy
        let lem := if isUpper then ``Finset.sum_le_card_nsmul else ``Finset.card_nsmul_le_sum
        if let some hc ← observing? (mkAppM lem #[a[3]!, a[4]!, cand, mvAll]) then
          let some (_, lM, rM) := (← inferType hc).consumeMData.le? | restoreState s0; continue
          let some sideTy ← observing?
              (mkAppM ``LE.le (if isUpper then #[rM, other] else #[other, lM]))
            | restoreState s0; continue
          let mvSide ← mkMVar sideTy
          let (s1, _) ← simpTargetWith mvSide.mvarId! cardSimpNames []
          let s2 ← runUserSimp ctx s1
          if (← s2.isAssigned) || (← closeArith s2) then
            let (_, gPt) ← mvAll.mvarId!.introN 2
            if ← solveGoal ctx gPt (depth + 1) then
              if let some pf ← observing?
                  (mkAppM ``le_trans (if isUpper then #[hc, mvSide] else #[mvSide, hc])) then
                if ← assignChecked g (← instantiateMVars pf) then return true
        restoreState s0
      return false
    if ← tryDir true lhs.consumeMData rhs.consumeMData then return true
    tryDir false rhs.consumeMData lhs.consumeMData

  strategyChain (ctx : Ctx) (depth : Nat) (g : MVarId) : TacticM Bool := do
    let mut cur := g; let mut prog := false
    let stepWith (m : MVarId) (f : Expr → TacticM (Option (Expr × Expr))) :
        TacticM (Option MVarId) := m.withContext do
      let some (lhs, rhs) ← goalLe? m | return none
      let some (lhs', pf) ← f lhs | return none
      applyLeStep m pf lhs' rhs
    if let some g1 ← stepWith cur (pushAbsNorm ctx) then
      cur := g1; prog := true
      if ← closeArith cur then return true
    for _ in [:6] do
      let mut cs := false
      if let some g2 ← stepWith cur (liftMonotone ctx (fun t => matchBound ctx t)) then
        cur := g2; prog := true; cs := true
        if ← closeArith cur then return true
      let (curF, cf) ← factorAndCollapse ctx cur
      if cf then cur := curF; prog := true
      if (← cur.isAssigned) || (← closeArith cur) then return true
      let splitAdd ← cur.withContext do
        let some (lhs, rhs) ← goalLe? cur | return false
        let lhsC := lhs.consumeMData
        return lhsC.isAppOfArity ``Finset.sum 5 &&
          (rhs.consumeMData.isAppOf ``HAdd.hAdd ||
            (sumBody lhsC.getAppArgs).2.2.1.consumeMData.isAppOf ``HAdd.hAdd)
      if splitAdd then
        let (curA, ca) ← simpTargetWith cur [``Finset.sum_add_distrib] []
        if ca then
          let (curA2, _) ← factorAndCollapse ctx curA
          cur := curA2; prog := true
          if (← cur.isAssigned) || (← closeArith cur) then return true
      if !cs && !cf then
        if let some gW ← stepWith cur (liftMonotone ctx (mkWidenUniv ctx)) then
          cur := gW; prog := true; cs := true
          if ← closeArith cur then return true
      if prog then
        for sub in [strategyDirect ctx (depth + 1), strategyCard ctx (depth + 1)] do
          if ← tryBranch sub cur then return true
        if depth == 0 then if ← tryBranch (strategyLinearAlign ctx) cur then return true
      if !cs && !cf then break
    return false

  strategyLinearAlign (ctx : Ctx) (g : MVarId) : TacticM Bool := do
    let (g1, chg) ← simpTargetWith g pullInvNames
      [``Finset.sum_add_distrib, ``Finset.sum_sub_distrib]
    if !chg then return false
    solveGoal ctx g1 1

private def isEqProp (ty : Expr) : MetaM Bool :=
  withTransparency .reducible <| forallTelescopeReducing ty fun _ b =>
    pure (b.consumeMData.eq?.isSome || b.consumeMData.iff?.isSome)

private def processArgs (args : Array (TSyntax `term)) (g : MVarId) : TacticM (Ctx × MVarId) := do
  let mut simpElems : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  let mut globalHints : Array Name := #[]
  let mut hintFVars : Array FVarId := #[]
  let mut cur := g
  for t in args do
    let glob? ← cur.withContext do
      if !t.raw.isIdent then return none
      let some nm ← observing? (resolveGlobalConstNoOverload t) | return none
      let ty := (← getConstInfo nm).type
      return some (if !(← isProp ty) || (← isEqProp ty) then Sum.inl () else Sum.inr nm)
    match glob? with
    | some (.inl ()) =>
      simpElems := simpElems.push (← `(Lean.Parser.Tactic.simpLemma| $t:term)); continue
    | some (.inr nm) => globalHints := globalHints.push nm; continue
    | none => pure ()
    let res? ← cur.withContext <| observing? do
      let e ← elabTerm t none; Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e; let ty ← instantiateMVars (← inferType e)
      if !(← isProp ty) then return (false, true, e, ty)
      return (true, ← isEqProp ty, e, ty)
    match res? with
    | none => simpElems := simpElems.push (← `(Lean.Parser.Tactic.simpLemma| $t:term))
    | some (isP, isEq, e, ty) =>
      if !isP || isEq then simpElems := simpElems.push (← `(Lean.Parser.Tactic.simpLemma| $t:term))
      if isP && e.isFVar then hintFVars := hintFVars.push e.fvarId!
      if isP && !ty.hasMVar && !e.hasMVar && !e.isFVar then
        let (_, cur') ← cur.note (← mkFreshUserName `hsb) e; cur := cur'
  return ({ simpElems, globalHints, hintFVars }, cur)

elab_rules : tactic
  | `(tactic| sum_bound $[[$args,*]]?) => focus do
    let g0 ← getMainGoal
    let type0 ← g0.withContext do instantiateMVars (← g0.getType)
    let savedGoals ← getGoals
    let proof ← try
      g0.withContext <| withNewMCtxDepth do
        let innerDepth := (← getMCtx).depth
        let inner ← mkMVar type0
        let target0 ← whnfR type0
        unless target0.consumeMData.le?.isSome do
          throwError "sum_bound: expected a `≤` inequality goal, got\n{target0}"
        let argArr := match args with | some a => a.getElems | none => #[]
        let (ctx, g1) ← processArgs argArr inner.mvarId!
        let g2 ← runUserSimp ctx g1
        let finish : TacticM Expr := do
          let pf ← instantiateMVars inner
          unless ← noLeakedMVars pf innerDepth do
            throwError "sum_bound: internal metavariable remained unassigned:\n{g0}"
          return pf
        if ← g2.isAssigned then return ← finish
        let target ← g2.withContext do whnfR (← instantiateMVars (← g2.getType))
        unless hasFinsetSum target do
          throwError "sum_bound: no `Finset.sum` found in goal:\n{target}"
        setGoals [g2]
        if ← solveGoal ctx g2 0 then return ← finish
        throwError "sum_bound: could not close `Finset.sum` inequality:\n{g0}"
    finally
      setGoals savedGoals
    unless ← assignChecked g0 proof do
      throwError "sum_bound: synthesized proof has unexpected type:\n{g0}"
    replaceMainGoal []

end Cslib.Tactic.SumBound

end
