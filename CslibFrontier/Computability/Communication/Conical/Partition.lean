/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Certificate
import Mathlib.Algebra.Order.Group.Indicator

/-!
# Fractional partitions under a gadget lift

A communication partition assigns nonnegative weights to labeled rectangles and has total
weight one at each input, including outside the promise. On promised inputs at least
`1 - ε` of the weight must give valid answers. For each outer input `z`, `valid z` is the set
of rectangle indices whose labels are accepted. Several indices may carry the same label.

## Main results

* `HasSplit.partition` converts any such communication partition into a fractional query
  partition of the outer relation with the same error. The squared query cost at price
  `L` per fixed coordinate is at most the total communication weight.

This is an original application of the conical expansion.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {G : X → Y → Bool} {L : ℝ}
    {n : ℕ} {ι : Type*}

private theorem weighted_profile (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (w : ι → ℝ) (s : Finset ι) (z : Fin n → Bool) :
    (∑ j ∈ s, w j * profile G (u j) (v j) z) =
      𝔼 x, 𝔼 y, (∏ i, if G (x i) (y i) = z i then (2 : ℝ) else 0) *
        ∑ j ∈ s, w j * (u j x * v j y) := by
  simp only [profile, mul_expect, ← expect_sum_comm, mul_sum, mul_assoc, mul_left_comm]

variable [Fintype ι]

private theorem partition_cost [Nonempty X] [Nonempty Y]
    {u : ι → X → ℝ} {v : ι → Y → ℝ} {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hu : ∀ j x, u j x ^ 2 = u j x) (hv : ∀ j y, v j y ^ 2 = v j y)
    (hnorm : ∀ x y, (∑ j, w j * (u j x * v j y)) = 1) :
    (∑ j, w j * (Real.sqrt (𝔼 x, u j x ^ 2) * Real.sqrt (𝔼 y, v j y ^ 2))) ≤
      Real.sqrt (∑ j, w j) := by
  let μ (j : ι) := (𝔼 x, u j x ^ 2) * (𝔼 y, v j y ^ 2)
  have hμ (j) : 0 ≤ μ j :=
    mul_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)
  have htotal : (∑ j, w j * μ j) = 1 := by
    simp only [μ, Fintype.expect_mul_expect, hu, hv]
    simp only [mul_expect, ← expect_sum_comm, hnorm, Fintype.expect_one]
  have hcs := Real.sum_sqrt_mul_sqrt_le (g := fun j => w j * μ j) univ hw
    (fun j => mul_nonneg (hw j) (hμ j))
  rw [htotal, Real.sqrt_one, mul_one] at hcs
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) hcs
  rw [Real.sqrt_mul (hw j), ← mul_assoc (Real.sqrt (w j)), Real.mul_self_sqrt (hw j)]
  unfold μ
  rw [Real.sqrt_mul (expect_nonneg fun _ _ => sq_nonneg _)]

/-- Lift the lower bound on a fractional query partition to a communication partition.
The query weights retain the original label of each rectangle. The statement is at the
level of feasible solutions, so it needs no assumption that either optimum is attained. -/
theorem HasSplit.partition [Nonempty X] [Nonempty Y] (h : HasSplit G L) (hL : 0 ≤ L)
    (hbal : ∀ e : Bool, (𝔼 x, 𝔼 y, if G x y = e then (2 : ℝ) else 0) = 1)
    (D : Set (Fin n → Bool)) (valid : (Fin n → Bool) → Finset ι) (ε : ℝ)
    (A : ι → Set (Fin n → X)) (B : ι → Set (Fin n → Y))
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hnorm : ∀ x y, (∑ j, (A j ×ˢ B j).indicator (fun _ => w j) (x, y)) = 1)
    (hsucc : ∀ x y, (fun i => G (x i) (y i)) ∈ D →
      1 - ε ≤ ∑ j ∈ valid (fun i => G (x i) (y i)),
        (A j ×ˢ B j).indicator (fun _ => w j) (x, y)) :
    ∃ c : ι → (Fin n → Option Bool) → ℝ, (∀ j τ, 0 ≤ c j τ) ∧
      (∀ z, (∑ j, ∑ τ, c j τ * subcube τ z) = 1) ∧
      (∀ z ∈ D, 1 - ε ≤ ∑ j ∈ valid z, ∑ τ, c j τ * subcube τ z) ∧
      (∑ j, ∑ τ, L ^ width τ * c j τ) ^ 2 ≤ ∑ j, w j := by
  classical
  let u (j : ι) := (A j).indicator (fun _ => (1 : ℝ))
  let v (j : ι) := (B j).indicator (fun _ => (1 : ℝ))
  have hrect (j x y) :
      (A j ×ˢ B j).indicator (fun _ => w j) (x, y) = w j * (u j x * v j y) := by
    by_cases hx : x ∈ A j <;> by_cases hy : y ∈ B j <;>
      simp [u, v, hx, hy]
  simp_rw [hrect] at hnorm hsucc
  choose c hc heq hcost using fun j => h.tensor hL (u := u j) (v := v j)
    (Set.indicator_nonneg fun _ _ => zero_le_one)
    (Set.indicator_nonneg fun _ _ => zero_le_one)
  have hsum (s : Finset ι) (z : Fin n → Bool) :
      (∑ j ∈ s, ∑ τ, w j * c j τ * subcube τ z) =
        𝔼 x, 𝔼 y, (∏ i, if G (x i) (y i) = z i then (2 : ℝ) else 0) *
          ∑ j ∈ s, w j * (u j x * v j y) := by
    rw [← weighted_profile]
    simp only [heq, mul_sum, mul_assoc]
  refine ⟨fun j τ => w j * c j τ, fun j τ => mul_nonneg (hw j) (hc j τ), ?_, ?_, ?_⟩
  · intro z
    rw [hsum]
    simpa only [hnorm, profile, mul_one] using profile_one hbal z
  · intro z hz
    have he : 1 - ε = (1 - ε) * profile G (fun _ => 1) (fun _ => 1) z := by
      rw [profile_one hbal z, mul_one]
    rw [hsum, he]
    simp only [profile, mul_one, mul_expect]
    refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
    rw [mul_comm (1 - ε), prod_ite_zero]
    split
    · next he =>
        have heq : (fun i => G (x i) (y i)) = z := funext fun i => he i (mem_univ i)
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => zero_le_two)
        simpa only [heq] using hsucc x y (heq.symm ▸ hz)
    · simp
  · apply (Real.le_sqrt (sum_nonneg fun j _ => sum_nonneg fun τ _ =>
      mul_nonneg (pow_nonneg hL _) (mul_nonneg (hw j) (hc j τ))) (sum_nonneg fun j _ => hw j)).mp
    refine le_trans ?_ (partition_cost hw ?_ ?_ hnorm)
    · refine sum_le_sum fun j _ => ?_
      simpa only [mul_sum, mul_left_comm] using mul_le_mul_of_nonneg_left (hcost j) (hw j)
    · intro j x
      by_cases hx : x ∈ A j <;> simp [u, hx]
    · intro j y
      by_cases hy : y ∈ B j <;> simp [v, hy]

end Cslib.Communication.Conical
