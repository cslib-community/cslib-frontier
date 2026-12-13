/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.AndOrTree
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted query cost, reluctant lifting, and lazy deterministic simulation

This module defines the weighted query cost (`weightedCost`, `weightedExpectedCost`), the
one-level reluctant input lifting (`liftInput`) preserving `nandTree` (`nandTree_liftInput`), and
the deterministic lazy bottom-up decision-tree simulation (`simTree`, `eval_simTree`) used in the
Saks–Wigderson and Santha lower bounds for complete binary NAND trees
[SaksWigderson1986, Santha1995].

## Main definitions

* `Cslib.QueryComplexity.NandTree.weightedCost`: weighted query cost charging `a` on `false`
  answers and `b` on `true` answers.
* `Cslib.QueryComplexity.NandTree.weightedExpectedCost`: expected weighted query cost of a
  randomized decision tree.
* `Cslib.QueryComplexity.NandTree.liftInput`: reluctant one-level lifting of an input from
  `nandTree d` to `nandTree (d + 1)`.
* `Cslib.QueryComplexity.NandTree.simTree`: lazy bottom-up simulation of a deterministic decision
  tree.

## Main results

* `Cslib.QueryComplexity.NandTree.nandTree_liftInput`: `liftInput` preserves `nandTree`.
* `Cslib.QueryComplexity.NandTree.eval_simTree`: `simTree A r` evaluates `A` on `liftInput y r`.

## References

* [M. Saks, A. Wigderson, *Probabilistic Boolean decision trees and the complexity of evaluating
  game trees*][SaksWigderson1986]
* [M. Santha, *On the Monte Carlo Boolean decision tree complexity of read-once
  formulae*][Santha1995]
-/

public section

namespace Cslib.QueryComplexity.NandTree

open DecisionTree RandomizedDecisionTree Finset

/-! ### Weighted query cost -/

/-- The weighted query cost of a deterministic decision tree `t` on input `x`, charging `a` for
each query whose bit is `false` and `b` for each query whose bit is `true`. -/
@[expose] def weightedCost {ι β : Type*} (a b : ℝ) : DecisionTree ι β → (ι → Bool) → ℝ
  | .leaf _, _ => 0
  | .node i t₀ t₁, x =>
    if x i then b + weightedCost a b t₁ x else a + weightedCost a b t₀ x

/-- A leaf has weighted query cost `0`. -/
@[simp] theorem weightedCost_leaf {ι β : Type*} (a b : ℝ) (c : β) (x : ι → Bool) :
    weightedCost a b (.leaf c : DecisionTree ι β) x = 0 :=
  rfl

/-- Unfolding `weightedCost` at an internal node. -/
@[simp] theorem weightedCost_node {ι β : Type*} (a b : ℝ) (i : ι)
    (t₀ t₁ : DecisionTree ι β) (x : ι → Bool) :
    weightedCost a b (.node i t₀ t₁) x =
      if x i then b + weightedCost a b t₁ x else a + weightedCost a b t₀ x :=
  rfl

/-- With unit weights `a = 1` and `b = 1`, `weightedCost` equals the standard query count `cost`. -/
theorem weightedCost_one_one {ι β : Type*} (t : DecisionTree ι β) (x : ι → Bool) :
    weightedCost 1 1 t x = (t.cost x : ℝ) := by
  induction t with
  | leaf c => simp only [weightedCost_leaf, cost_leaf, Nat.cast_zero]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases h : x i <;>
      simp only [weightedCost_node, cost_node, h, Bool.false_eq_true, ↓reduceIte,
        Bool.cond_false, Bool.cond_true, Nat.cast_add, Nat.cast_one, ih₀, ih₁] <;>
      ring

/-- Weighted query cost is nonnegative whenever both weights are nonnegative. -/
theorem weightedCost_nonneg {ι β : Type*} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (t : DecisionTree ι β) (x : ι → Bool) : 0 ≤ weightedCost a b t x := by
  induction t with
  | leaf _ => exact le_refl 0
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [weightedCost_node]
    split_ifs <;> linarith

/-- The expected weighted query cost of a randomized decision tree `μ` on input `x`. -/
@[expose] noncomputable def weightedExpectedCost {ι β : Type*} (a b : ℝ)
    (μ : RandomizedDecisionTree ι β) (x : ι → Bool) : ℝ :=
  μ.weights.sum fun t w => w * weightedCost a b t x

/-- With unit weights, `weightedExpectedCost` equals `RandomizedDecisionTree.expectedCost`. -/
theorem weightedExpectedCost_one_one {ι β : Type*} (μ : RandomizedDecisionTree ι β)
    (x : ι → Bool) :
    weightedExpectedCost 1 1 μ x = μ.expectedCost x := by
  rw [weightedExpectedCost, expectedCost_eq_sum, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [weightedCost_one_one]

/-- Expected weighted query cost is nonnegative whenever both weights are nonnegative. -/
theorem weightedExpectedCost_nonneg {ι β : Type*} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (μ : RandomizedDecisionTree ι β) (x : ι → Bool) :
    0 ≤ weightedExpectedCost a b μ x :=
  Finset.sum_nonneg fun t _ => mul_nonneg (μ.weights_nonneg t) (weightedCost_nonneg ha hb t x)

/-! ### Bottom-up input lifting for `nandTree` -/

/-- Lift an input `y : (Fin d → Bool) → Bool` to an input of `nandTree (d + 1)` using coin vector
`r : (Fin d → Bool) → Bool`: pairs with `y q = false` become `(true, true)`, and pairs with
`y q = true` become `(false, true)` or `(true, false)` according to `r q`. -/
@[expose] def liftInput {d : ℕ} (y r : (Fin d → Bool) → Bool) (p : Fin (d + 1) → Bool) : Bool :=
  if y (Fin.init p) then (p (Fin.last d) == r (Fin.init p)) else true

private theorem fin_init_cons {d : ℕ} (b : Bool) (p : Fin (d + 1) → Bool) :
    Fin.init (Fin.cons b p : Fin (d + 2) → Bool) =
      (Fin.cons b (Fin.init p) : Fin (d + 1) → Bool) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.init, Fin.castSucc_zero, Fin.cons_zero]
  · simp only [Fin.init, Fin.castSucc_succ, Fin.cons_succ]

private theorem fin_cons_last {d : ℕ} (b : Bool) (p : Fin (d + 1) → Bool) :
    (Fin.cons b p : Fin (d + 2) → Bool) (Fin.last (d + 1)) = p (Fin.last d) := by
  rw [← Fin.succ_last, Fin.cons_succ]

/-- `liftInput y r` preserves the value of `nandTree` for every input `y` and coin vector `r`. -/
theorem nandTree_liftInput {d : ℕ} (y r : (Fin d → Bool) → Bool) :
    nandTree (d + 1) (liftInput y r) = nandTree d y := by
  induction d with
  | zero =>
    rw [nandTree_succ, nandTree_zero, nandTree_zero, nandTree_zero]
    have h0 : Fin.init (Fin.cons false Fin.elim0 : Fin 1 → Bool) = Fin.elim0 :=
      Subsingleton.elim _ _
    have h1 : Fin.init (Fin.cons true Fin.elim0 : Fin 1 → Bool) = Fin.elim0 :=
      Subsingleton.elim _ _
    have hl0 : (Fin.cons false Fin.elim0 : Fin 1 → Bool) (Fin.last 0) = false := rfl
    have hl1 : (Fin.cons true Fin.elim0 : Fin 1 → Bool) (Fin.last 0) = true := rfl
    simp only [liftInput, h0, h1, hl0, hl1]
    cases y Fin.elim0 <;> cases r Fin.elim0 <;> rfl
  | succ d ih =>
    conv_lhs => rw [nandTree_succ]
    conv_rhs => rw [nandTree_succ]
    have hsub (b : Bool) : (fun p : Fin (d + 1) → Bool => liftInput y r (Fin.cons b p)) =
        liftInput (fun q => y (Fin.cons b q)) (fun q => r (Fin.cons b q)) := by
      funext p
      simp only [liftInput, fin_init_cons, fin_cons_last]
    rw [hsub false, hsub true, ih, ih]

/-! ### Lazy bottom-up decision-tree simulation -/

/-- Tracker for the query history of each bottom pair `q : Fin d → Bool`. -/
inductive PairState where
  /-- Neither leaf of pair `q` has been queried yet. -/
  | unseen
  /-- Leaf `(q, s₀)` has been queried and answered `true` (so either `r q = s₀`, or `r q ≠ s₀` and
  `y q = false` was already learned). -/
  | seenFirst (s₀ : Bool)
  /-- `y q = yVal` has already been queried and resolved. -/
  | seenBoth (yVal : Bool)
  deriving DecidableEq

/-- Auxiliary recursive lazy simulator tracking `seen : (Fin d → Bool) → PairState`. -/
@[expose] def simTreeAux {d : ℕ} (r : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) :
    DecisionTree (Fin (d + 1) → Bool) Bool → DecisionTree (Fin d → Bool) Bool
  | .leaf c => .leaf c
  | .node p t₀ t₁ =>
    let q := Fin.init p
    let s := p (Fin.last d)
    match seen q with
    | .unseen =>
      if r q = s then
        simTreeAux r (Function.update seen q (.seenFirst s)) t₁
      else
        .node q
          (simTreeAux r (Function.update seen q (.seenFirst s)) t₁)
          (simTreeAux r (Function.update seen q (.seenBoth true)) t₀)
    | .seenFirst s₀ =>
      if s = s₀ then
        simTreeAux r seen t₁
      else if r q = s₀ then
        .node q
          (simTreeAux r (Function.update seen q (.seenBoth false)) t₁)
          (simTreeAux r (Function.update seen q (.seenBoth true)) t₀)
      else
        simTreeAux r (Function.update seen q (.seenBoth false)) t₁
    | .seenBoth yVal =>
      if (if yVal then (s == r q) else true) then
        simTreeAux r seen t₁
      else
        simTreeAux r seen t₀

/-- Lazy one-step bottom-up simulation of a deterministic decision tree `A` on `Fin (d + 1) → Bool`
by a deterministic decision tree on `Fin d → Bool` parameterized by coin vector `r`. -/
def simTree {d : ℕ} (A : DecisionTree (Fin (d + 1) → Bool) Bool)
    (r : (Fin d → Bool) → Bool) : DecisionTree (Fin d → Bool) Bool :=
  simTreeAux r (fun _ => .unseen) A

/-- Unfolding `simTree` into its stateful recursion `simTreeAux`. -/
theorem simTree_eq_simTreeAux {d : ℕ} (A : DecisionTree (Fin (d + 1) → Bool) Bool)
    (r : (Fin d → Bool) → Bool) :
    simTree A r = simTreeAux r (fun _ => .unseen) A := by
  simp only [simTree]

/-- Consistency invariant between `(y, r)` and the pair tracker `seen`:
1. If `seen q = .seenFirst s₀` and `y q = true`, then `r q = s₀`.
2. If `seen q = .seenBoth yVal`, then `yVal = y q`. -/
@[expose] def StateOk {d : ℕ} (y r : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) : Prop :=
  (∀ q s₀, seen q = .seenFirst s₀ → y q = true → r q = s₀) ∧
  (∀ q yVal, seen q = .seenBoth yVal → yVal = y q)

/-- The all-`.unseen` tracker satisfies `StateOk` for every `(y, r)`. -/
theorem stateOk_unseen {d : ℕ} (y r : (Fin d → Bool) → Bool) :
    StateOk y r (fun _ => .unseen) :=
  ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- Updating `seen` at `q` to `.seenFirst s` preserves `StateOk` when `y q = true → r q = s`. -/
theorem stateOk_update_seenFirst {d : ℕ} {y r : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r seen)
    (q : Fin d → Bool) (s : Bool) (h : y q = true → r q = s) :
    StateOk y r (Function.update seen q (.seenFirst s)) := by
  refine ⟨fun q' s₀ hq' hy' => ?_, fun q' yVal hq' => ?_⟩
  · by_cases heq : q' = q
    · subst heq
      rw [Function.update_self] at hq'
      injection hq' with hs
      exact hs ▸ h hy'
    · rw [Function.update_of_ne heq] at hq'
      exact hok.1 q' s₀ hq' hy'
  · by_cases heq : q' = q
    · subst heq
      rw [Function.update_self] at hq'
      cases hq'
    · rw [Function.update_of_ne heq] at hq'
      exact hok.2 q' yVal hq'

/-- Updating `seen` at `q` to `.seenBoth yVal` preserves `StateOk` when `yVal = y q`. -/
theorem stateOk_update_seenBoth {d : ℕ} {y r : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r seen)
    (q : Fin d → Bool) (yVal : Bool) (h : yVal = y q) :
    StateOk y r (Function.update seen q (.seenBoth yVal)) := by
  refine ⟨fun q' s₀ hq' hy' => ?_, fun q' yVal' hq' => ?_⟩
  · by_cases heq : q' = q
    · subst heq
      rw [Function.update_self] at hq'
      cases hq'
    · rw [Function.update_of_ne heq] at hq'
      exact hok.1 q' s₀ hq' hy'
  · by_cases heq : q' = q
    · subst heq
      rw [Function.update_self] at hq'
      injection hq' with hy
      exact hy ▸ h
    · rw [Function.update_of_ne heq] at hq'
      exact hok.2 q' yVal' hq'

/-- Updating the coin vector `r₀` at an `.unseen` coordinate `q` preserves `StateOk`. -/
theorem stateOk_update_coin_of_unseen {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen)
    {q : Fin d → Bool} (hsq : seen q = .unseen) (v : Bool) :
    StateOk y (Function.update r₀ q v) seen := by
  refine ⟨fun q' s₀ hq' hy' => ?_, hok.2⟩
  have hne : q' ≠ q := fun heq => by
    subst heq
    rw [hsq] at hq'
    cases hq'
  rw [Function.update_of_ne hne]
  exact hok.1 q' s₀ hq' hy'

private theorem eval_simTreeAux_unseen {d : ℕ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r seen) (hsq : seen (Fin.init p) = .unseen)
    (ih₀ : ∀ seen', StateOk y r seen' → (simTreeAux r seen' t₀).eval y = t₀.eval (liftInput y r))
    (ih₁ : ∀ seen', StateOk y r seen' → (simTreeAux r seen' t₁).eval y = t₁.eval (liftInput y r)) :
    (simTreeAux r seen (.node p t₀ t₁)).eval y =
      (DecisionTree.node p t₀ t₁).eval (liftInput y r) := by
  dsimp only [simTreeAux]
  rw [hsq]
  by_cases hrs : r (Fin.init p) = p (Fin.last d)
  · simp only [hrs, ↓reduceIte]
    rw [ih₁ _ (stateOk_update_seenFirst hok (Fin.init p) (p (Fin.last d)) fun _ => hrs)]
    have hbit : liftInput y r p = true := by
      simp only [liftInput]
      cases y (Fin.init p) <;>
        simp only [hrs, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    simp only [eval_node, hbit, Bool.cond_true]
  · simp only [hrs, ↓reduceIte, eval_node]
    cases hyq : y (Fin.init p) with
    | false =>
      simp only [Bool.cond_false]
      rw [ih₁ _ (stateOk_update_seenFirst hok (Fin.init p) (p (Fin.last d)) fun h => by
        rw [hyq] at h
        cases h)]
      have hbit : liftInput y r p = true := by
        simp only [liftInput, hyq, Bool.false_eq_true, ↓reduceIte]
      simp only [hbit, Bool.cond_true]
    | true =>
      simp only [Bool.cond_true]
      rw [ih₀ _ (stateOk_update_seenBoth hok (Fin.init p) true hyq.symm)]
      have hbit : liftInput y r p = false := by
        simp only [liftInput, hyq, ↓reduceIte]
        exact beq_eq_false_iff_ne.2 (Ne.symm hrs)
      simp only [hbit, Bool.cond_false]

private theorem eval_simTreeAux_seenFirst {d : ℕ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r seen) {s₀ : Bool}
    (hsq : seen (Fin.init p) = .seenFirst s₀)
    (ih₀ : ∀ seen', StateOk y r seen' → (simTreeAux r seen' t₀).eval y = t₀.eval (liftInput y r))
    (ih₁ : ∀ seen', StateOk y r seen' → (simTreeAux r seen' t₁).eval y = t₁.eval (liftInput y r)) :
    (simTreeAux r seen (.node p t₀ t₁)).eval y =
      (DecisionTree.node p t₀ t₁).eval (liftInput y r) := by
  dsimp only [simTreeAux]
  rw [hsq]
  by_cases hss₀ : p (Fin.last d) = s₀
  · simp only [hss₀, ↓reduceIte]
    rw [ih₁ _ hok]
    have hbit : liftInput y r p = true := by
      simp only [liftInput]
      cases hyq : y (Fin.init p) with
      | false => rfl
      | true =>
        have hr : r (Fin.init p) = s₀ := hok.1 (Fin.init p) s₀ hsq hyq
        simp only [↓reduceIte, hss₀, hr, beq_self_eq_true]
    simp only [eval_node, hbit, Bool.cond_true]
  · by_cases hrs₀ : r (Fin.init p) = s₀
    · simp only [hss₀, hrs₀, ↓reduceIte, eval_node]
      cases hyq : y (Fin.init p) with
      | false =>
        simp only [Bool.cond_false]
        rw [ih₁ _ (stateOk_update_seenBoth hok (Fin.init p) false hyq.symm)]
        have hbit : liftInput y r p = true := by
          simp only [liftInput, hyq, Bool.false_eq_true, ↓reduceIte]
        simp only [hbit, Bool.cond_true]
      | true =>
        simp only [Bool.cond_true]
        rw [ih₀ _ (stateOk_update_seenBoth hok (Fin.init p) true hyq.symm)]
        have hbit : liftInput y r p = false := by
          simp only [liftInput, hyq, ↓reduceIte, hrs₀]
          exact beq_eq_false_iff_ne.2 hss₀
        simp only [hbit, Bool.cond_false]
    · simp only [hss₀, hrs₀, ↓reduceIte]
      have hyq : y (Fin.init p) = false := by
        cases hy : y (Fin.init p) with
        | false => rfl
        | true => exact absurd (hok.1 (Fin.init p) s₀ hsq hy) hrs₀
      rw [ih₁ _ (stateOk_update_seenBoth hok (Fin.init p) false hyq.symm)]
      have hbit : liftInput y r p = true := by
        simp only [liftInput, hyq, Bool.false_eq_true, ↓reduceIte]
      simp only [eval_node, hbit, Bool.cond_true]

private theorem eval_simTreeAux_seenBoth {d : ℕ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r seen) {yVal : Bool}
    (hsq : seen (Fin.init p) = .seenBoth yVal)
    (ih₀ : ∀ seen', StateOk y r seen' → (simTreeAux r seen' t₀).eval y = t₀.eval (liftInput y r))
    (ih₁ : ∀ seen', StateOk y r seen' → (simTreeAux r seen' t₁).eval y = t₁.eval (liftInput y r)) :
    (simTreeAux r seen (.node p t₀ t₁)).eval y =
      (DecisionTree.node p t₀ t₁).eval (liftInput y r) := by
  dsimp only [simTreeAux]
  rw [hsq, hok.2 (Fin.init p) yVal hsq]
  cases hval : liftInput y r p with
  | false =>
    have hif : (if y (Fin.init p) = true then p (Fin.last d) == r (Fin.init p) else true) =
        false := hval
    simp only [hif, Bool.false_eq_true, ↓reduceIte, eval_node, hval, Bool.cond_false]
    exact ih₀ _ hok
  | true =>
    have hif : (if y (Fin.init p) = true then p (Fin.last d) == r (Fin.init p) else true) =
        true := hval
    simp only [hif, ↓reduceIte, eval_node, hval, Bool.cond_true]
    exact ih₁ _ hok

private theorem eval_simTreeAux {d : ℕ} (A : DecisionTree (Fin (d + 1) → Bool) Bool)
    (y r : (Fin d → Bool) → Bool) (seen : (Fin d → Bool) → PairState) (hok : StateOk y r seen) :
    (simTreeAux r seen A).eval y = A.eval (liftInput y r) := by
  induction A generalizing seen with
  | leaf c => rfl
  | node p t₀ t₁ ih₀ ih₁ =>
    cases hsq : seen (Fin.init p) with
    | unseen => exact eval_simTreeAux_unseen hok hsq ih₀ ih₁
    | seenFirst s₀ => exact eval_simTreeAux_seenFirst hok hsq ih₀ ih₁
    | seenBoth yVal => exact eval_simTreeAux_seenBoth hok hsq ih₀ ih₁

/-- `simTree A r` evaluates identically to `A` on the lifted input `liftInput y r`. -/
theorem eval_simTree {d : ℕ} (A : DecisionTree (Fin (d + 1) → Bool) Bool)
    (y r : (Fin d → Bool) → Bool) :
    (simTree A r).eval y = A.eval (liftInput y r) :=
  eval_simTreeAux A y r (fun _ => .unseen) (stateOk_unseen y r)

end Cslib.QueryComplexity.NandTree
