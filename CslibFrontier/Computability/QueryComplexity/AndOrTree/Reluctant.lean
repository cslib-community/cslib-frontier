/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.AndOrTree.Reluctant.Simulation
public import CslibFrontier.Computability.QueryComplexity.AndOrTree.Reluctant.Contraction
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith

/-!
# Lazy bottom-up simulation and weighted query cost for NAND trees

This module provides the randomized lazy bottom-up simulation `simRand` and depth-`0` base case
underlying the tight randomized query complexity lower bounds of Saks–Wigderson (1986) (zero-error
`R₀`) and Santha (1995) (bounded-error `R_ε`) for the complete binary NAND tree
`QueryComplexity.nandTree d` [SaksWigderson1986, Santha1995], and re-exports the weighted query
cost, input lifting, deterministic simulation, and one-step contraction from
`AndOrTree.Reluctant.Simulation` and `AndOrTree.Reluctant.Contraction`.

## Main definitions

* `Cslib.QueryComplexity.NandTree.weightedCost`: weighted query cost charging `a` on `false`
  answers and `b` on `true` answers (from `Reluctant.Simulation`).
* `Cslib.QueryComplexity.NandTree.weightedExpectedCost`: expected weighted query cost of a
  randomized decision tree (from `Reluctant.Simulation`).
* `Cslib.QueryComplexity.NandTree.liftInput`: reluctant one-level lifting of an input from
  `nandTree d` to `nandTree (d + 1)` (from `Reluctant.Simulation`).
* `Cslib.QueryComplexity.NandTree.simTree`: lazy bottom-up simulation of a deterministic decision
  tree (from `Reluctant.Simulation`).
* `Cslib.QueryComplexity.NandTree.simRand`: lazy bottom-up simulation of a randomized decision
  tree.

## Main results

* `Cslib.QueryComplexity.NandTree.nandTree_liftInput`: `liftInput` preserves `nandTree` (from
  `Reluctant.Simulation`).
* `Cslib.QueryComplexity.NandTree.eval_simTree`: `simTree A r` evaluates `A` on `liftInput y r`
  (from `Reluctant.Simulation`).
* `Cslib.QueryComplexity.NandTree.expect_weightedCost_simTree_le`: exact one-step weighted-cost
  contraction `weightedCost (2 * b) (a + b / 2) ≤ weightedCost a b` (from
  `Reluctant.Contraction`).
* `Cslib.QueryComplexity.NandTree.computes_simRand`,
  `Cslib.QueryComplexity.NandTree.weightedExpectedCost_simRand_le_of_forall`: error-preserving
  weighted-cost contraction on randomized decision trees.
* `Cslib.QueryComplexity.NandTree.one_sub_two_mul_le_weightedExpectedCost_zero`: base-case lower
  bound at `d = 0`.

## References

* [M. Saks, A. Wigderson, *Probabilistic Boolean decision trees and the complexity of evaluating
  game trees*][SaksWigderson1986]
* [M. Santha, *On the Monte Carlo Boolean decision tree complexity of read-once
  formulae*][Santha1995]
-/

public section

namespace Cslib.QueryComplexity.NandTree

open DecisionTree RandomizedDecisionTree Finset
open scoped BigOperators

/-! ### Lifting the lazy simulation to randomized decision trees -/

private theorem sum_finset_sum_finsupp {α β : Type*} (S : Finset α)
    (f : α → β →₀ ℝ) (g : β → ℝ) :
    (∑ a ∈ S, f a).sum (fun b w => w * g b) = ∑ a ∈ S, (f a).sum (fun b w => w * g b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty, Finsupp.sum_zero_index]
  | insert a S ha ih =>
    rw [sum_insert ha, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      sum_insert ha, ih]

private theorem finset_sum_finsupp_apply {α β : Type*} (S : Finset α) (f : α → β →₀ ℝ) (b : β) :
    (∑ a ∈ S, f a) b = ∑ a ∈ S, f a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty, Finsupp.coe_zero, Pi.zero_apply]
  | insert a S ha ih =>
    rw [sum_insert ha, Finsupp.add_apply, sum_insert ha, ih]

private theorem sum_simRandWeights {d : ℕ}
    (μ : RandomizedDecisionTree (Fin (d + 1) → Bool) Bool)
    (g : DecisionTree (Fin d → Bool) Bool → ℝ) :
    (μ.weights.sum fun t w =>
        ∑ r : (Fin d → Bool) → Bool,
          Finsupp.single (simTree t r) (w * (Fintype.card ((Fin d → Bool) → Bool) : ℝ)⁻¹)).sum
        (fun t' w' => w' * g t') =
      μ.weights.sum fun t w => w * 𝔼 r, g (simTree t r) := by
  rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  rw [sum_finset_sum_finsupp]
  have hsingle (r : (Fin d → Bool) → Bool) :
      (Finsupp.single (simTree t r)
          (μ.weights t * (Fintype.card ((Fin d → Bool) → Bool) : ℝ)⁻¹)).sum
          (fun t' w' => w' * g t') =
        μ.weights t * (Fintype.card ((Fin d → Bool) → Bool) : ℝ)⁻¹ * g (simTree t r) :=
    Finsupp.sum_single_index (zero_mul (g (simTree t r)))
  sum_ring [hsingle, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]

/-- Lazy one-step bottom-up simulation of a randomized decision tree `μ` on `Fin (d + 1) → Bool`:
draw `t ~ μ` and a uniform coin vector `r : (Fin d → Bool) → Bool`, and run `simTree t r`. -/
noncomputable def simRand {d : ℕ}
    (μ : RandomizedDecisionTree (Fin (d + 1) → Bool) Bool) :
    RandomizedDecisionTree (Fin d → Bool) Bool where
  weights := μ.weights.sum fun t w =>
    ∑ r : (Fin d → Bool) → Bool,
      Finsupp.single (simTree t r) (w * (Fintype.card ((Fin d → Bool) → Bool) : ℝ)⁻¹)
  nonneg t' := by
    classical
    rw [Finsupp.sum_apply]
    refine sum_nonneg fun t _ => ?_
    dsimp only
    rw [finset_sum_finsupp_apply]
    refine sum_nonneg fun r _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact mul_nonneg (μ.weights_nonneg t) (inv_nonneg.2 (Nat.cast_nonneg _))
    · exact le_refl 0
  total := by
    have h := sum_simRandWeights μ (fun _ => (1 : ℝ))
    simp only [mul_one, expect_const (univ_nonempty (α := (Fin d → Bool) → Bool)) (1 : ℝ)] at h
    rw [h]
    exact μ.total

/-- The error probability of `simRand μ` on `y` is the average of `μ`'s error probability over
the lifted inputs `liftInput y r`. -/
theorem errorProb_simRand {d : ℕ} (μ : RandomizedDecisionTree (Fin (d + 1) → Bool) Bool)
    (y : (Fin d → Bool) → Bool) :
    (simRand μ).errorProb (nandTree d) y =
      𝔼 r, μ.errorProb (nandTree (d + 1)) (liftInput y r) := by
  rw [errorProb_eq_sum, simRand, sum_simRandWeights]
  have h2 (r : (Fin d → Bool) → Bool) :
      μ.errorProb (nandTree (d + 1)) (liftInput y r) =
        μ.weights.sum fun t w =>
          w * (if t.eval (liftInput y r) = nandTree (d + 1) (liftInput y r) then (0 : ℝ) else 1) :=
    errorProb_eq_sum μ (nandTree (d + 1)) (liftInput y r)
  rw [expect_congr rfl fun r _ => h2 r]
  simp only [Finsupp.sum, expect_sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_expect]
  congr 1
  refine expect_congr rfl fun r _ => ?_
  rw [eval_simTree, nandTree_liftInput]

/-- `simRand` preserves any worst-case error bound `ε` on `nandTree`. -/
theorem computes_simRand {d : ℕ} {ε : ℝ}
    {μ : RandomizedDecisionTree (Fin (d + 1) → Bool) Bool}
    (hμ : μ.Computes ε (nandTree (d + 1))) :
    (simRand μ).Computes ε (nandTree d) := by
  intro y
  rw [errorProb_simRand]
  calc 𝔼 r, μ.errorProb (nandTree (d + 1)) (liftInput y r)
      ≤ 𝔼 _r : (Fin d → Bool) → Bool, ε :=
        expect_le_expect fun r _ => hμ (liftInput y r)
    _ = ε := expect_const univ_nonempty ε

/-- One-step weighted expected-cost contraction for randomized decision trees. -/
theorem weightedExpectedCost_simRand_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (μ : RandomizedDecisionTree (Fin (d + 1) → Bool) Bool) (y : (Fin d → Bool) → Bool) :
    weightedExpectedCost (2 * b) (a + b / 2) (simRand μ) y ≤
      𝔼 r, weightedExpectedCost a b μ (liftInput y r) := by
  rw [weightedExpectedCost, simRand, sum_simRandWeights]
  have hstep :
      μ.weights.sum (fun t w => w * 𝔼 r, weightedCost (2 * b) (a + b / 2) (simTree t r) y) ≤
      μ.weights.sum (fun t w => w * 𝔼 r, weightedCost a b t (liftInput y r)) := by
    refine sum_le_sum fun t _ => ?_
    exact mul_le_mul_of_nonneg_left (expect_weightedCost_simTree_le ha hb t y) (μ.weights_nonneg t)
  refine hstep.trans_eq ?_
  simp only [weightedExpectedCost, Finsupp.sum, expect_sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_expect]

/-- Worst-case form of the one-step weighted expected-cost contraction. -/
theorem weightedExpectedCost_simRand_le_of_forall {d : ℕ} {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {μ : RandomizedDecisionTree (Fin (d + 1) → Bool) Bool}
    (hC : ∀ x, weightedExpectedCost a b μ x ≤ C) (y : (Fin d → Bool) → Bool) :
    weightedExpectedCost (2 * b) (a + b / 2) (simRand μ) y ≤ C := by
  calc weightedExpectedCost (2 * b) (a + b / 2) (simRand μ) y
      ≤ 𝔼 r, weightedExpectedCost a b μ (liftInput y r) :=
        weightedExpectedCost_simRand_le ha hb μ y
    _ ≤ 𝔼 _r : (Fin d → Bool) → Bool, C := expect_le_expect fun r _ => hC (liftInput y r)
    _ = C := expect_const univ_nonempty C

/-! ### Single-bit base case (`d = 0`) -/

private def isLeafTree {ι β : Type*} : DecisionTree ι β → Bool
  | .leaf _ => true
  | .node _ _ _ => false

private theorem pNode_mul_le_weightedExpectedCost_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ν : RandomizedDecisionTree (Fin 0 → Bool) Bool) (v : Bool) :
    (ν.weights.sum fun t w => if isLeafTree t then 0 else w) * (if v then b else a) ≤
      weightedExpectedCost a b ν (fun _ => v) := by
  simp only [weightedExpectedCost, Finsupp.sum, sum_mul]
  refine sum_le_sum fun t _ => ?_
  have hw := ν.weights_nonneg t
  cases t with
  | leaf c =>
    simp only [isLeafTree, ↓reduceIte, zero_mul, weightedCost_leaf, mul_zero, le_refl]
  | node i t₀ t₁ =>
    simp only [isLeafTree, Bool.false_eq_true, ↓reduceIte, weightedCost_node]
    cases v with
    | false =>
      have hnonneg := weightedCost_nonneg ha hb t₀ (fun _ => false)
      simp only [Bool.false_eq_true, ↓reduceIte]
      nlinarith
    | true =>
      have hnonneg := weightedCost_nonneg ha hb t₁ (fun _ => true)
      simp only [↓reduceIte]
      nlinarith

/-- **Base case at depth `0`**: any randomized decision tree computing the single-bit function
`nandTree 0` with error at most `ε` makes a query with probability at least `1 - 2 * ε`, hence
incurs weighted expected cost at least `(1 - 2 * ε) * a` on `false` and `(1 - 2 * ε) * b` on
`true`. -/
theorem one_sub_two_mul_le_weightedExpectedCost_zero {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ν : RandomizedDecisionTree (Fin 0 → Bool) Bool} (hν : ν.Computes ε (nandTree 0)) :
    (1 - 2 * ε) * a ≤ weightedExpectedCost a b ν (fun _ => false) ∧
    (1 - 2 * ε) * b ≤ weightedExpectedCost a b ν (fun _ => true) := by
  set pLeaf : ℝ := ν.weights.sum fun t w => if isLeafTree t then w else 0
  set pNode : ℝ := ν.weights.sum fun t w => if isLeafTree t then 0 else w
  have hsum : pLeaf + pNode = 1 := by
    have hadd : pLeaf + pNode = ν.weights.sum fun _ w => w := by
      simp only [pLeaf, pNode, Finsupp.sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      cases isLeafTree t <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
    rw [hadd, ν.total]
  have hpLeaf_le : pLeaf ≤ 2 * ε := by
    have h0 := hν (fun _ => false)
    have h1 := hν (fun _ => true)
    have hle : pLeaf ≤ ν.errorProb (nandTree 0) (fun _ => false) +
        ν.errorProb (nandTree 0) (fun _ => true) := by
      rw [errorProb_eq_sum, errorProb_eq_sum]
      simp only [pLeaf, Finsupp.sum, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      have hw := ν.weights_nonneg t
      cases t with
      | leaf c =>
        cases c <;> simp only [isLeafTree, eval_leaf, nandTree_zero, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte] <;> linarith
      | node i t₀ t₁ =>
        simp only [isLeafTree, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> linarith
    linarith
  have hpNode_ge : 1 - 2 * ε ≤ pNode := by linarith
  have hfalse := pNode_mul_le_weightedExpectedCost_zero ha hb ν false
  have htrue := pNode_mul_le_weightedExpectedCost_zero ha hb ν true
  simp only [Bool.false_eq_true, ↓reduceIte] at hfalse htrue
  exact ⟨(mul_le_mul_of_nonneg_right hpNode_ge ha).trans hfalse,
    (mul_le_mul_of_nonneg_right hpNode_ge hb).trans htrue⟩

end Cslib.QueryComplexity.NandTree
