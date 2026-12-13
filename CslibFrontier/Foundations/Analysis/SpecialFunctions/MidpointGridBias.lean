/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Midpoint bias grids

For the midpoint grid on a symmetric interval, we bound the total exponential weight
and the number of grid points within one of the origin. These estimates support the
row-budget argument of [OpenAI2026HamiltonianPermanent, Section 11].

## Main results

* `sum_exp_gridBias_le` controls the exponential sum by a geometric series.
* `card_gridBias_le_one` bounds the size of the central region from below.
-/

public section

open Finset Real

namespace Cslib.PartyTensor.RowLetters

/-- The biases `θ_j = -M + (2j + 1) M / q`, `0 ≤ j < q`, evenly spaced in `[-M, M]`. -/
@[expose] noncomputable def gridBias (M : ℝ) (q : ℕ) (j : Fin q) : ℝ := -M + (2 * j + 1) * M / q

/-- `|θ_j| = M |2j + 1 - q| / q`. -/
theorem abs_gridBias {M : ℝ} (hM : 0 ≤ M) {q : ℕ} (j : Fin q) :
    |gridBias M q j| = M * ((2 * (j : ℕ) + 1 : ℤ) - q).natAbs / q := by
  have hq : 0 < q := Nat.zero_lt_of_lt j.isLt
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : gridBias M q j = M * (((2 * (j : ℕ) + 1 : ℤ) - q : ℤ) : ℝ) / q := by
    rw [gridBias]
    push_cast
    field_simp
    ring
  rw [h, abs_div, abs_mul, abs_of_nonneg hM, abs_of_pos hq', Nat.cast_natAbs, Int.cast_abs]

/-- **The grid weights are summable:** `∑_j e^{-|θ_j|/4} ≤ 2 (1 + 4q/M)`. -/
theorem sum_exp_gridBias_le {M : ℝ} (hM : 0 < M) {q : ℕ} :
    ∑ j, Real.exp (-|gridBias M q j| / 4) ≤ 2 * (1 + 4 * q / M) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · norm_num
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set s := M / (4 * q) with hs
  have hs0 : 0 < s := by positivity
  set x := Real.exp (-s)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set n : Fin q → ℕ := fun j => ((2 * (j : ℕ) + 1 : ℤ) - q).natAbs
  have hterm (j : Fin q) : Real.exp (-|gridBias M q j| / 4) = x ^ n j := by
    rw [abs_gridBias hM.le, ← Real.exp_natCast_mul]
    congr 1
    rw [hs]
    field_simp
    rfl
  simp only [hterm]
  -- each half of the grid has distinct exponents below `q`
  have hhalf (A : Finset (Fin q)) (hA : Set.InjOn n A) : ∑ j ∈ A, x ^ n j ≤ 1 / (1 - x) := by
    rw [← Finset.sum_image (g := n) (f := fun k => x ^ k) fun a ha b hb h => hA ha hb h]
    calc ∑ k ∈ A.image n, x ^ k ≤ ∑ k ∈ Finset.Ico 0 (2 * q), x ^ k := by
          refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => pow_nonneg hx0 _
          obtain ⟨j, -, rfl⟩ := mem_image.1 hk
          simp only [Finset.mem_Ico, zero_le, true_and, n]
          omega
      _ ≤ x ^ 0 / (1 - x) := geom_sum_Ico_le_of_lt_one hx0 hx1
      _ = 1 / (1 - x) := by rw [pow_zero]
  have hsplit := (Finset.sum_filter_add_sum_filter_not univ (fun j : Fin q => q ≤ 2 * (j : ℕ) + 1)
    fun j => x ^ n j).symm
  have h1 := hhalf (univ.filter fun j : Fin q => q ≤ 2 * (j : ℕ) + 1) fun a ha b hb h => by
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha hb
    simp only [n] at h
    exact Fin.ext (by omega)
  have h2 := hhalf (univ.filter fun j : Fin q => ¬ q ≤ 2 * (j : ℕ) + 1) fun a ha b hb h => by
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha hb
    simp only [n] at h
    exact Fin.ext (by omega)
  -- `1 / (1 - e^{-s}) ≤ 1 + 1 / s`
  have hgeo : 1 / (1 - x) ≤ 1 + 4 * q / M := by
    have he : x ≤ 1 / (1 + s) := by
      change Real.exp (-s) ≤ _
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp s])
    have hpos : 0 < 1 - x := by linarith
    rw [div_le_iff₀ hpos]
    have : 4 * q / M = 1 / s := by rw [hs]; field_simp
    rw [this]
    have h1s : 1 - x ≥ s / (1 + s) := by
      have : 1 - 1 / (1 + s) = s / (1 + s) := by field_simp; ring
      linarith
    calc (1 : ℝ) = (1 + 1 / s) * (s / (1 + s)) := by field_simp; ring
      _ ≤ (1 + 1 / s) * (1 - x) := mul_le_mul_of_nonneg_left h1s (by positivity)
  rw [hsplit]
  linarith

/-- **Many small biases:** if `M ≥ 1`, at least `(q/M - 1)/2` of the grid biases have
`|θ_j| ≤ 1`. -/
theorem card_gridBias_le_one {M : ℝ} (hM : 1 ≤ M) {q : ℕ} :
    ((q : ℝ) / M - 1) / 2 ≤ (univ.filter fun j : Fin q => |gridBias M q j| ≤ 1).card := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · norm_num
  have hM0 : 0 < M := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set K := (q : ℝ) / M
  by_cases hK : K < 1
  · have : (K - 1) / 2 < 0 := by linarith
    exact this.le.trans (Nat.cast_nonneg _)
  push Not at hK
  have hKq : K ≤ q := div_le_self hq'.le hM
  set c := (q - 1) / 2
  set m := ⌊(K - 1) / 2⌋₊
  have hm : (m : ℝ) ≤ (K - 1) / 2 := Nat.floor_le (by linarith)
  have hm' : (K - 1) / 2 < m + 1 := Nat.lt_floor_add_one _
  have hmc : m ≤ c := by
    have : (K - 1) / 2 ≤ ((q - 1 : ℕ) : ℝ) / (2 : ℕ) := by
      rw [Nat.cast_sub hq]
      push_cast
      linarith
    calc m ≤ ⌊((q - 1 : ℕ) : ℝ) / (2 : ℕ)⌋₊ := Nat.floor_le_floor this
      _ = c := Nat.floor_div_eq_div _ _
  let f : ℕ → Fin q := fun i => if h : i < q then ⟨i, h⟩ else ⟨0, hq⟩
  have hcard := Finset.card_le_card_of_injOn (s := Finset.Icc (c - m) c)
    (t := univ.filter fun j : Fin q => |gridBias M q j| ≤ 1) f ?_ ?_
  · rw [Nat.card_Icc, show c + 1 - (c - m) = m + 1 by omega] at hcard
    have : ((m : ℝ) + 1) ≤ ((univ.filter fun j : Fin q => |gridBias M q j| ≤ 1).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  · intro i hi
    have hi' := Finset.mem_Icc.1 hi
    have hiq : i < q := by omega
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, f, dite_eq_left hiq]
    rw [abs_gridBias hM0.le]
    change M * (((2 * i + 1 : ℤ) - q).natAbs : ℝ) / q ≤ 1
    have hn : ((2 * i + 1 : ℤ) - q).natAbs ≤ 2 * m + 1 := by omega
    have hn' : (((2 * i + 1 : ℤ) - q).natAbs : ℝ) ≤ K := by
      calc (((2 * i + 1 : ℤ) - q).natAbs : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
        _ ≤ K := by push_cast; linarith
    rw [div_le_one hq']
    calc M * (((2 * i + 1 : ℤ) - q).natAbs : ℝ) ≤ M * K := mul_le_mul_of_nonneg_left hn' hM0.le
      _ = q := by simp only [K]; field_simp
  · intro a ha b hb h
    have ha' := Finset.mem_Icc.1 ha
    have hb' := Finset.mem_Icc.1 hb
    have haq : a < q := by omega
    have hbq : b < q := by omega
    simp only [f, dite_eq_left haq, dite_eq_left hbq, Fin.mk.injEq] at h
    exact h

end Cslib.PartyTensor.RowLetters
