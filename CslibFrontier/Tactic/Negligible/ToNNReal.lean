/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Negligible.Dyadic
public meta import Lean.Elab.Tactic.Simp
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Positivity

/-!
# Structural `Real.toNNReal` lifting for `negligible`

Object-level `Real.toNNReal` and `Nat.cast` bridge lemmas together with the structural
`Real.toNNReal` push-inward pass (`pushGoalToNNReal`) and selective `let`-expansion helper
(`expandSelectedLets`) backing `CslibFrontier.Tactic.Negligible`.
-/

public section

namespace Cslib.Tactic.Negligible

open Lean Meta Elab Tactic Cslib.Crypto
open scoped NNReal

/-- Bound `Real.toNNReal x` by `u` when `(u : ℝ) = x`. -/
theorem toNNReal_le_of_coe_eq {u : ℝ≥0} {x : ℝ} (h : (u : ℝ) = x) : Real.toNNReal x ≤ u := by
  rw [← h, Real.toNNReal_coe]

/-- Monotonicity of `Real.toNNReal` across addition without nonnegativity hypotheses. -/
theorem toNNReal_add_le_of_le {a b : ℝ} {u₁ u₂ : ℝ≥0}
    (h₁ : Real.toNNReal a ≤ u₁) (h₂ : Real.toNNReal b ≤ u₂) :
    Real.toNNReal (a + b) ≤ u₁ + u₂ :=
  Real.toNNReal_add_le.trans (add_le_add h₁ h₂)

/-- Monotonicity of `Real.toNNReal` across `Real.sqrt` without nonnegativity hypotheses. -/
theorem toNNReal_sqrt_le_of_le {a : ℝ} {u : ℝ≥0} (h : Real.toNNReal a ≤ u) :
    Real.toNNReal (Real.sqrt a) ≤ NNReal.sqrt u := by
  rw [Real.sqrt, Real.toNNReal_coe, NNReal.sqrt_le_sqrt]
  exact h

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

/-- Expand inline `Expr.letE` nodes and local `let` declarations satisfying `shouldUnfold`, then
beta-reduce. -/
partial def expandSelectedLets (shouldUnfold : FVarId → Bool) (e : Expr) :
    MetaM Expr := do
  let step (e : Expr) : MetaM TransformStep := do
    match e with
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | .fvar id =>
      if shouldUnfold id then
        if let some v ← id.getValue? then
          return .visit v
      return .continue
    | _ => return .continue
  Core.betaReduce (← Meta.transform (← instantiateMVars e) (pre := step))

/-- Try proving `0 ≤ x` in `ℝ` using `positivity` or `norm_num`, preserving the message log on
failure. -/
private def proveRealNonneg? (x : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  let savedMsgs ← Core.getMessageLog
  Core.resetMessageLog
  let zero ← mkNumeral (mkConst ``Real) 0
  let goalTy ← mkAppM ``LE.le #[zero, x]
  let mvar ← mkFreshExprSyntheticOpaqueMVar goalTy
  try
    let gs ← (Tactic.run mvar.mvarId! do
      evalTactic (← `(tactic| first | positivity | norm_num))).run'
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

/-- Structurally lift a nonnegative `x : ℝ` to `(u : ℝ≥0, hcoe : (u : ℝ) = x)`, or `none`. -/
private partial def liftNonnegReal? (x : Expr) : MetaM (Option (Expr × Expr)) := do
  let x := (← instantiateMVars x).consumeMData
  if x.isAppOfArity ``NNReal.toReal 1 then
    return some (x.appArg!, ← mkEqRefl x)
  if x.isAppOfArity ``Subtype.val 2 then
    if (← inferType x.appArg!).isConstOf ``NNReal then
      return some (x.appArg!, ← mkEqRefl x)
  if x.isAppOfArity ``ENNReal.toReal 1 then
    let u ← mkAppM ``ENNReal.toNNReal #[x.appArg!]
    return some (u, ← mkEqRefl x)
  if x.isAppOfArity ``Nat.cast 3 then
    let m := x.appArg!
    let u ← mkAppOptM ``Nat.cast #[some (mkConst ``NNReal), none, some m]
    let pf ← mkAppM ``NNReal.coe_natCast #[m]
    return some (u, pf)
  if x.isAppOfArity ``OfNat.ofNat 3 then
    if let some k := (x.getArg! 1).rawNatLit? then
      let u ← mkNumeral (mkConst ``NNReal) k
      return some (u, ← mkEqRefl x)
  if x.isAppOfArity ``Zero.zero 2 then
    let u ← mkNumeral (mkConst ``NNReal) 0
    return some (u, mkConst ``NNReal.coe_zero)
  if x.isAppOfArity ``One.one 2 then
    let u ← mkNumeral (mkConst ``NNReal) 1
    return some (u, mkConst ``NNReal.coe_one)
  for (opName, coeLem) in #[(``HAdd.hAdd, ``NNReal.coe_add), (``HMul.hMul, ``NNReal.coe_mul),
      (``HDiv.hDiv, ``NNReal.coe_div)] do
    if x.isAppOfArity opName 6 && (x.getArg! 0).isConstOf ``Real &&
        (x.getArg! 1).isConstOf ``Real then
      if let some (u₁, h₁) ← liftNonnegReal? (x.getArg! 4) then
        if let some (u₂, h₂) ← liftNonnegReal? (x.getArg! 5) then
          let u ← mkAppM opName #[u₁, u₂]
          let hcoe ← mkAppM coeLem #[u₁, u₂]
          let hcong ← mkCongr (← mkCongrArg x.appFn!.appFn! h₁) h₂
          return some (u, ← mkEqTrans hcoe hcong)
  if x.isAppOfArity ``Inv.inv 3 && (x.getArg! 0).isConstOf ``Real then
    if let some (u₁, h₁) ← liftNonnegReal? x.appArg! then
      let u ← mkAppM ``Inv.inv #[u₁]
      let hinv ← mkAppM ``NNReal.coe_inv #[u₁]
      let hcong ← mkCongrArg x.appFn! h₁
      return some (u, ← mkEqTrans hinv hcong)
  if x.isAppOfArity ``HPow.hPow 6 && (x.getArg! 0).isConstOf ``Real &&
      (x.getArg! 1).isConstOf ``Nat then
    let k := x.getArg! 5
    if let some (u₁, h₁) ← liftNonnegReal? (x.getArg! 4) then
      let u ← mkAppM ``HPow.hPow #[u₁, k]
      let hpow ← mkAppM ``NNReal.coe_pow #[u₁, k]
      let hcong ← mkCongrFun (← mkCongrArg x.appFn!.appFn! h₁) k
      return some (u, ← mkEqTrans hpow hcong)
  if x.isAppOfArity ``Real.sqrt 1 then
    if let some (u₁, h₁) ← liftNonnegReal? x.appArg! then
      let u ← mkAppM ``DFunLike.coe #[mkConst ``NNReal.sqrt, u₁]
      let hsqrt ← mkAppOptM ``Real.coe_sqrt #[some u₁]
      let hcong ← mkCongrArg (mkConst ``Real.sqrt) h₁
      return some (u, ← mkEqTrans hsqrt hcong)
  if x.isAppOfArity ``Finset.sum 5 && (x.getArg! 1).isConstOf ``Real then
    let s := x.getArg! 3
    let f := x.getArg! 4
    if let .forallE idxName dom _ _ ← whnf (← inferType f) then
      let res? ← withLocalDeclD idxName dom fun i => do
        let body := (mkApp f i).headBeta
        let some (uBody, hBody) ← liftNonnegReal? body | return none
        let uLam ← mkLambdaFVars #[i] uBody
        let memTy ← mkAppM ``Membership.mem #[s, i]
        let hLam ← withLocalDeclD `hi memTy fun hi => mkLambdaFVars #[i, hi] hBody
        return some (uLam, hLam)
      if let some (uLam, hLam) := res? then
        let u ← mkAppM ``Finset.sum #[s, uLam]
        let hsum ← mkAppM ``NNReal.coe_sum #[s, uLam]
        let hcong ← mkAppM ``Finset.sum_congr #[← mkEqRefl s, hLam]
        return some (u, ← mkEqTrans hsum hcong)
  if let some hnonneg ← proveRealNonneg? x then
    let u ← mkAppM ``Real.toNNReal #[x]
    let pf ← mkAppM ``Real.coe_toNNReal #[x, hnonneg]
    return some (u, pf)
  return none

/-- Bound `Real.toNNReal x` above by `u : ℝ≥0`, returning `(u, pf : x.toNNReal ≤ u)`. -/
private partial def boundToNNReal (x : Expr) : MetaM (Expr × Expr) := do
  let x := (← instantiateMVars x).consumeMData
  if let some (u, hcoe) ← liftNonnegReal? x then
    let pf ← mkAppM ``toNNReal_le_of_coe_eq #[hcoe]
    return (u, pf)
  if x.isAppOfArity ``HAdd.hAdd 6 && (x.getArg! 0).isConstOf ``Real &&
      (x.getArg! 1).isConstOf ``Real then
    let (u₁, h₁) ← boundToNNReal (x.getArg! 4)
    let (u₂, h₂) ← boundToNNReal (x.getArg! 5)
    let u ← mkAppM ``HAdd.hAdd #[u₁, u₂]
    let pf ← mkAppM ``toNNReal_add_le_of_le #[h₁, h₂]
    return (u, pf)
  if x.isAppOfArity ``Real.sqrt 1 then
    let (u₁, h₁) ← boundToNNReal x.appArg!
    let u ← mkAppM ``DFunLike.coe #[mkConst ``NNReal.sqrt, u₁]
    let pf ← mkAppM ``toNNReal_sqrt_le_of_le #[h₁]
    return (u, pf)
  let u ← mkAppM ``Real.toNNReal #[x]
  let pf ← mkAppM ``le_refl #[u]
  return (u, pf)

/-- Replace a goal `Negligible (fun n => Real.toNNReal (B n))` by `Negligible (fun n => U n)` where
`Real.toNNReal (B n)` is pushed inward to `U n : ℝ≥0`. -/
def pushGoalToNNReal : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let target := (← instantiateMVars (← g.getType)).consumeMData
  unless target.isAppOfArity ``Cslib.Crypto.Negligible 1 do return
  let fn ← Core.betaReduce (← etaExpand target.appArg!)
  let .lam paramName paramDom body _ := fn | return
  unless body.isAppOfArity ``Real.toNNReal 1 do return
  let realBody := body.appArg!
  let (uFn, hleFn) ← withLocalDeclD paramName paramDom fun n => do
    let realAtN ← Negligible.expandSelectedLets (fun _ => false) (realBody.instantiate1 n)
    let (uAtN, pfAtN) ← boundToNNReal realAtN
    return (← mkLambdaFVars #[n] uAtN, ← mkLambdaFVars #[n] pfAtN)
  let newGoalTy := mkApp (mkConst ``Cslib.Crypto.Negligible) uFn
  let newMVar ← mkFreshExprSyntheticOpaqueMVar newGoalTy
  let proof ← mkAppM ``Cslib.Crypto.negligible_of_le #[newMVar, hleFn]
  g.assign proof
  replaceMainGoal [newMVar.mvarId!]

end Cslib.Tactic.Negligible

end
