/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential

/-!
# Product potentials for adaptive interleavings

A scheduler chooses one session and one legal action. Each possible reply can
lead to a different continuation, but the weight and state change at that move
use only the chosen local state. This covers fixed pairs of independent reply
kernels with weights given by their pointwise affinity contributions.

## Main results

* `Interleaved.prod_le` and `Interleaved.le_prod` lift one-session inequalities
  in either direction to a finite tree with arbitrary interleaving.
* `Interleaved.pow_le` and `Interleaved.le_pow` start all sessions at the same root.

The weights need not sum to one. All quantities here are finite reals.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open Finset
open scoped BigOperators

/-- A local transition rule with nonnegative reply weights. A state is terminal
exactly when it has no legal action. -/
structure WeightedSession (H A Y : Type*) where
  /-- Available actions at a local history. -/
  legal : H → A → Prop
  /-- Local history after the reply. -/
  next : H → A → Y → H
  /-- Contribution of this reply to the weighted sum of continuation values. -/
  weight : H → A → Y → ℝ
  /-- A zero weight permits omitting the corresponding continuation. -/
  nonneg : ∀ h a y, 0 ≤ weight h a y

variable {H A Y : Type*} [Fintype Y] {n : ℕ}

/-- A finite schedule tree with root state `h` and value `v`. Each step updates
one coordinate. The next choice of coordinate and action may depend on the reply. -/
inductive Interleaved (K : WeightedSession H A Y) : (Fin n → H) → ℝ → Prop where
  /-- Completion of every session pays one. -/
  | leaf (h : Fin n → H) (done : ∀ i a, ¬ K.legal (h i) a) : Interleaved K h 1
  /-- Sum child values with local weights, recursing only on positive branches. -/
  | step (h : Fin n → H) (i : Fin n) (a : A) (legal : K.legal (h i) a) (v : Y → ℝ)
      (child : ∀ y, 0 < K.weight (h i) a y →
        Interleaved K (Function.update h i (K.next (h i) a y)) (v y)) :
      Interleaved K h (∑ y, K.weight (h i) a y * v y)

namespace Interleaved

variable {K : WeightedSession H A Y} {h : Fin n → H} {v : ℝ} {V : H → ℝ}

private theorem prod_update (V : H → ℝ) (h : Fin n → H) (i : Fin n) (z : H) :
    (∏ j, V (Function.update h i z j)) = V z * ∏ j ∈ univ.erase i, V (h j) := by
  change (∏ j, (V ∘ Function.update h i z) j) = _
  rw [Function.comp_update, prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  rfl

-- A signed multiplier allows the same induction to give both inequalities.
private theorem signed_bound (tree : Interleaved K h v) (d : ℝ)
    (hn : ∀ x, 0 ≤ V x) (ht : ∀ x, (∀ a, ¬ K.legal x a) → V x = 1)
    (hs : ∀ x a, K.legal x a → d * V x ≤ d * ∑ y, K.weight x a y * V (K.next x a y)) :
    d * (∏ i, V (h i)) ≤ d * v := by
  induction tree with
  | leaf h done =>
    have hm (i : Fin n) : V (h i) = 1 := ht _ (done i)
    simp [hm]
  | step h i a ha v _ ih =>
    let rest := ∏ j ∈ univ.erase i, V (h j)
    have hr : 0 ≤ rest := prod_nonneg fun _ _ => hn _
    rw [← mul_prod_erase univ (fun j => V (h j)) (mem_univ i), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hs _ _ ha) hr).trans ?_
    rw [mul_sum, sum_mul, mul_sum]
    apply sum_le_sum
    intro y _
    rcases (K.nonneg (h i) a y).eq_or_lt with hy | hy
    · simp [← hy]
    have hb := ih y hy
    rw [prod_update, ← mul_assoc] at hb
    rw [mul_left_comm d (K.weight _ _ _), mul_assoc, mul_left_comm d (K.weight _ _ _)]
    exact mul_le_mul_of_nonneg_left hb hy.le

/-- A nonnegative potential with terminal value one that is at most the local
weighted sum gives a product lower bound for every interleaving. -/
theorem prod_le (tree : Interleaved K h v)
    (hn : ∀ x, 0 ≤ V x) (ht : ∀ x, (∀ a, ¬ K.legal x a) → V x = 1)
    (hs : ∀ x a, K.legal x a → V x ≤ ∑ y, K.weight x a y * V (K.next x a y)) :
    (∏ i, V (h i)) ≤ v := by
  simpa only [one_mul] using tree.signed_bound 1 hn ht (by simpa only [one_mul] using hs)

/-- The reversed local comparison gives a product upper bound. -/
theorem le_prod (tree : Interleaved K h v)
    (hn : ∀ x, 0 ≤ V x) (ht : ∀ x, (∀ a, ¬ K.legal x a) → V x = 1)
    (hs : ∀ x a, K.legal x a → (∑ y, K.weight x a y * V (K.next x a y)) ≤ V x) :
    v ≤ ∏ i, V (h i) := by
  simpa only [neg_one_mul, neg_le_neg_iff] using
    tree.signed_bound (-1) hn ht (by simpa only [neg_one_mul, neg_le_neg_iff] using hs)

/-- Starting every session at `root` gives the one-session lower bound to power `n`. -/
theorem pow_le {root : H} (tree : Interleaved K (fun _ : Fin n => root) v)
    (hn : ∀ x, 0 ≤ V x) (ht : ∀ x, (∀ a, ¬ K.legal x a) → V x = 1)
    (hs : ∀ x a, K.legal x a → V x ≤ ∑ y, K.weight x a y * V (K.next x a y)) :
    V root ^ n ≤ v := by
  simpa using tree.prod_le hn ht hs

/-- Starting every session at `root` gives the one-session upper bound to power `n`. -/
theorem le_pow {root : H} (tree : Interleaved K (fun _ : Fin n => root) v)
    (hn : ∀ x, 0 ≤ V x) (ht : ∀ x, (∀ a, ¬ K.legal x a) → V x = 1)
    (hs : ∀ x a, K.legal x a → (∑ y, K.weight x a y * V (K.next x a y)) ≤ V x) :
    v ≤ V root ^ n := by
  simpa using tree.le_prod hn ht hs

-- The tree for one action with terminal children has value equal to its row sum.
private example {x : H} {a : A} (ha : K.legal x a)
    (ht : ∀ y, 0 < K.weight x a y → ∀ b, ¬ K.legal (K.next x a y) b) :
    Interleaved K (fun _ : Fin 1 => x) (∑ y, K.weight x a y) := by
  have tree := Interleaved.step (K := K) (fun _ : Fin 1 => x) 0 a ha
    (fun _ => 1) (by
      intro y hy
      apply Interleaved.leaf
      intro i
      rw [Subsingleton.elim i (0 : Fin 1), Function.update_self]
      exact ht y hy)
  simpa using tree

end Interleaved

end Cslib.Probability.InteractiveTesting
