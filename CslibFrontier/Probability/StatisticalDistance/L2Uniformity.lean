/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L₂-to-L₁ near-uniformity criterion

A normalized real vector `v : α → ℝ` (`∑ i, v i = 1`) on a finite nonempty `m`-element type `α`
whose squared L₂ norm satisfies `∑ i, v i ^ 2 ≤ (1 + β) ^ 2 / m` for some `β ∈ [0, 1]` has L₁
distance from the uniform distribution at most `√(3β)`.

## Main results

* `Cslib.Probability.sq_l1_sub_uniform_le`: Cauchy–Schwarz L₁-to-L₂ bound against the uniform
  vector for any normalized real vector.
* `Cslib.Probability.sum_sq_sub_inv_card`: L₂ expansion around uniform for normalized vectors.
* `Cslib.Probability.inv_two_mul_le_sum_sq_sub_uniform`: L₂ lower bound from uniform for
  small-support normalized vectors.
* `Cslib.Probability.l1_sub_uniform_le_sqrt_three_mul`: L₂-to-L₁ near-uniformity bound.
-/

public section

namespace Cslib.Probability

open Finset
open scoped BigOperators

/-- Expanding the squared L₂ distance from uniform: for any normalized real vector `v : α → ℝ`
(`∑ i, v i = 1`) on a nonempty finite type `α`,
`∑ i, (v i - 1 / |α|) ^ 2 = ∑ i, v i ^ 2 - 1 / |α|`. -/
theorem sum_sq_sub_inv_card {α : Type*} [Fintype α] [Nonempty α]
    (v : α → ℝ) (hsum : ∑ i, v i = 1) :
    ∑ i : α, (v i - 1 / (Fintype.card α : ℝ)) ^ 2 =
      ∑ i : α, v i ^ 2 - 1 / (Fintype.card α : ℝ) := by
  let m : ℝ := Fintype.card α
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hmid : ∑ x : α, 2 * v x * (1 / m) = 2 * (1 / m) * ∑ x : α, v x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hmid, hsum]
  change ∑ i, v i ^ 2 - 2 * (1 / m) * 1 + m * (1 / m) ^ 2 = ∑ i, v i ^ 2 - 1 / m
  field_simp
  ring

/-- **Cauchy–Schwarz `L₁`-to-`L₂` bound against the uniform vector**: for any normalized real
vector `v : α → ℝ` on a nonempty finite type `α` with `∑ i, v i = 1`,
`(∑ i, |v i - 1 / |α||) ^ 2 ≤ |α| * ∑ i, v i ^ 2 - 1`. -/
theorem sq_l1_sub_uniform_le {α : Type*} [Fintype α] [Nonempty α]
    (v : α → ℝ) (hsum : ∑ i, v i = 1) :
    (∑ i, |v i - 1 / (Fintype.card α : ℝ)|) ^ 2 ≤
      (Fintype.card α : ℝ) * ∑ i, v i ^ 2 - 1 := by
  let m : ℝ := Fintype.card α
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |v i - 1 / m|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  calc (∑ i : α, |v i - 1 / m|) ^ 2
      ≤ (∑ i : α, (v i - 1 / m) ^ 2) * m := hcs
    _ = (∑ i : α, v i ^ 2 - 1 / m) * m := by rw [sum_sq_sub_inv_card v hsum]
    _ = m * ∑ i : α, v i ^ 2 - 1 := by
        rw [sub_mul, div_mul_cancel₀ _ hm.ne', mul_comm]

/-- A normalized real vector `v : α → ℝ` (`∑ i, v i = 1`) concentrating sum `1` on a subset `S`
(`∑ i ∈ S, v i = 1`) of size at most `D` with `2 * D ≤ |α|` has squared L₂ distance at least
`(2 * D)⁻¹` from uniform. -/
theorem inv_two_mul_le_sum_sq_sub_uniform {α : Type*} [Fintype α] [Nonempty α]
    (v : α → ℝ) (S : Finset α) (hsum : ∑ i, v i = 1) (hSsum : ∑ i ∈ S, v i = 1)
    {D : ℕ} (hSD : S.card ≤ D) (hDM : 2 * D ≤ Fintype.card α) :
    (2 * (D : ℝ))⁻¹ ≤ ∑ i : α, (v i - 1 / (Fintype.card α : ℝ)) ^ 2 := by
  have hDpos : 1 ≤ D := by
    by_contra h0
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp only [hS0, Finset.sum_empty] at hSsum
    exact zero_ne_one hSsum
  rw [sum_sq_sub_inv_card v hsum]
  have hcs : 1 ≤ (S.card : ℝ) * ∑ i ∈ S, v i ^ 2 := by
    simpa only [hSsum, one_pow] using sq_sum_le_card_mul_sum_sq (s := S) (f := v)
  have hsub : ∑ i ∈ S, v i ^ 2 ≤ ∑ i : α, v i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  have hD0 : (0 : ℝ) < D := by positivity
  have hp2_ge : (D : ℝ)⁻¹ ≤ ∑ i : α, v i ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' hD0]
    exact hcs.trans (mul_le_mul (by exact_mod_cast hSD) hsub
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hD0.le)
  have hMinv : (Fintype.card α : ℝ)⁻¹ ≤ (2 * (D : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast hDM)
  have hhalf : (2 * (D : ℝ))⁻¹ = (D : ℝ)⁻¹ - (2 * (D : ℝ))⁻¹ := by
    field_simp [hD0.ne']; ring
  rw [one_div]; linarith

/-- **L₂-to-L₁ near-uniformity criterion**:
If a normalized vector `v : α → ℝ` on a nonempty finite type `α` satisfies
`∑ i, v i = 1` and `∑ i, v i ^ 2 ≤ (1 + β) ^ 2 / |α|` for `β ∈ [0, 1]`, then
`∑ i, |v i - 1 / |α|| ≤ √(3β)`. -/
theorem l1_sub_uniform_le_sqrt_three_mul {α : Type*} [Fintype α] [Nonempty α]
    (v : α → ℝ) (hsum : ∑ i, v i = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hl2 : ∑ i, v i ^ 2 ≤ (1 + β) ^ 2 / Fintype.card α) :
    ∑ i, |v i - 1 / (Fintype.card α : ℝ)| ≤ Real.sqrt (3 * β) := by
  let m : ℝ := Fintype.card α
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (∑ i, |v i - 1 / m|) ^ 2 ≤ 3 * β := by
    calc (∑ i, |v i - 1 / m|) ^ 2
        ≤ m * ∑ i, v i ^ 2 - 1 := sq_l1_sub_uniform_le v hsum
      _ ≤ m * ((1 + β) ^ 2 / m) - 1 := by gcongr
      _ = 2 * β + β ^ 2 := by rw [mul_div_cancel₀ _ hm.ne']; ring
      _ ≤ 3 * β := by nlinarith
  exact Real.le_sqrt_of_sq_le hsq

end Cslib.Probability
