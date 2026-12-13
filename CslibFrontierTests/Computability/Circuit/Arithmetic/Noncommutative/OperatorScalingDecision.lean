/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScalingDecision
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Tests for `OperatorScalingDecision`

This strict `module` client test imports only the public API (zero `import all`) and checks:

1. The identity Kraus tuple (`n = 2`, `m = 1`, `A 0 = 1`, `M = 1`) is accepted by exact
   Algorithm G within `ggowIterBound 2 1 1` iterations at threshold `1 / 24`, via the completeness
   theorem with the blow-up witness `d = 1`, `D 0 = 1`.
2. The zero Kraus tuple (`n = 2`, `m = 1`) is rank-decreasing, so by soundness no Algorithm G
   iterate has `dsDist < 1 / 2` (this exercises the singular-normalization branch).
3. The reduction lemma: for the identity tuple on `Fin 2`, `barKraus A 1` is not rank-decreasing,
   and `maxRankDecrease A = 0`; for the zero tuple, `barKraus 0 1` is rank-decreasing.
4. The oracle scan agrees with `maxRankDecrease` for the (noncomputable) exact oracle.
-/

public section

namespace CslibFrontierTests.OperatorScalingDecision

open Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling Matrix
open scoped Kronecker

private theorem identity_not_isRankDecreasing :
    ¬ IsRankDecreasing (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  have hL : cpOp (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 = 1 := by
    simp only [cpOp, Fin.sum_univ_one, mul_one, transpose_one]
  have hR : cpDual (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 = 1 := by
    simp only [cpDual, Fin.sum_univ_one, mul_one, transpose_one]
  have hds : dsDist (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
    simp only [dsDist, hL, hR, sub_self, zero_pow (by decide : 2 ≠ 0), trace_zero, add_zero]
  exact not_isRankDecreasing_of_dsDist_lt (by decide) (.inl hL) (by rw [hds]; norm_num)

private theorem zero_isRankDecreasing :
    IsRankDecreasing (fun _ : Fin 1 => (0 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  refine ⟨1, PosSemidef.one, ?_⟩
  have h0 : cpOp (fun _ : Fin 1 => (0 : Matrix (Fin 2) (Fin 2) ℝ)) 1 = 0 := by
    simp only [cpOp, Fin.sum_univ_one, zero_mul]
  rw [h0, rank_zero, rank_one, Fintype.card_fin]
  norm_num

/-- Exact Algorithm G accepts the identity Kraus tuple on `Fin 2` within the corrected
iteration bound. -/
theorem test_exactAlgorithmG_accepts_identity :
    ∃ j ≤ ggowIterBound 2 1 1,
      dsDist (exactIter (fun i => ((fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℤ)) i).map
        (Int.cast : ℤ → ℝ)) j) < 1 / (12 * ((2 : ℕ) : ℝ)) := by
  let AZ : Fin 1 → Matrix (Fin 2) (Fin 2) ℤ := fun _ => 1
  let D : Fin 1 → Matrix (Fin 1) (Fin 1) ℕ := fun _ => 1
  have hmap : (fun i => (AZ i).map (Int.cast : ℤ → ℝ)) = fun _ => 1 := by
    funext i; ext r c
    simp only [AZ, map_apply, Matrix.one_apply]
    by_cases hrc : r = c
    · simp only [hrc, ↓reduceIte, Int.cast_one]
    · simp only [hrc, ↓reduceIte, Int.cast_zero]
  have hA : ∀ i r c, |AZ i r c| ≤ ((1 : ℕ) : ℤ) := by
    intro i r c
    simp only [AZ, Matrix.one_apply]
    by_cases hrc : r = c
    · simp only [hrc, ↓reduceIte, abs_one, Nat.cast_one, le_refl]
    · simp only [hrc, ↓reduceIte, abs_zero, Nat.cast_one, zero_le_one]
  have hdet : (∑ i : Fin 1, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ AZ i).det ≠ 0 := by
    simp only [Fin.sum_univ_one, D, AZ]
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℕ).map (Nat.cast : ℕ → ℤ) = 1 := by
      ext r c
      simp only [map_apply, Matrix.one_apply]
      by_cases hrc : r = c
      · simp only [hrc, ↓reduceIte, Nat.cast_one]
      · simp only [hrc, ↓reduceIte, Nat.cast_zero]
    rw [h1, one_kronecker_one, det_one]
    decide
  have hnorm : ∑ i : Fin 1, ∑ k : Fin 1, ∑ l : Fin 1, (D i k l) ^ 2 ≤ 2 ^ 2 * 1 := by
    simp only [Fin.sum_univ_one, D, one_apply_eq]
    decide
  have hnd : ¬ IsRankDecreasing (fun i => (AZ i).map (Int.cast : ℤ → ℝ)) 1 := by
    rw [hmap]; exact identity_not_isRankDecreasing
  exact exists_exactIter_dsDist_lt_of_blowup (by decide) (by decide)
    AZ hA D hdet hnorm hnd

/-- Soundness on the rank-decreasing zero tuple: no Algorithm G iterate has `dsDist < 1 / 2`. -/
theorem test_exactAlgorithmG_rejects_zero (j : ℕ) :
    ¬ dsDist (exactIter (fun _ : Fin 1 => (0 : Matrix (Fin 2) (Fin 2) ℝ)) j) <
      1 / ((2 : ℕ) : ℝ) :=
  fun h => not_isRankDecreasing_of_exactIter_dsDist_lt (by decide) _ j h zero_isRankDecreasing

/-- The reduction lemma on concrete tuples. -/
theorem test_barKraus_reduction :
    ¬ IsRankDecreasing (barKraus (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) 1 ∧
      IsRankDecreasing (barKraus (fun _ : Fin 1 => (0 : Matrix (Fin 2) (Fin 2) ℝ)) 1) 1 ∧
      maxRankDecrease (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isRankDecreasing_barKraus_one_iff _ (by decide)]
    exact fun h => identity_not_isRankDecreasing (h.mono (by decide))
  · rw [isRankDecreasing_barKraus_one_iff _ (by decide)]
    refine ⟨1, PosSemidef.one, ?_⟩
    have h0 : cpOp (fun _ : Fin 1 => (0 : Matrix (Fin 2) (Fin 2) ℝ)) 1 = 0 := by
      simp only [cpOp, Fin.sum_univ_one, zero_mul]
    rw [h0, rank_zero, rank_one, Fintype.card_fin]
  · by_contra hne
    have h1 : 1 ≤ maxRankDecrease (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by omega
    exact identity_not_isRankDecreasing
      ((isRankDecreasing_iff_le_maxRankDecrease _ (by decide)).mpr h1)

/-- The oracle scan agrees with `maxRankDecrease` for the exact (classical) oracle. -/
theorem test_maxRankDecreaseVia_exact_oracle {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ) :
    maxRankDecreaseVia
        (fun _ _ B => @decide (¬ IsRankDecreasing (fun i => (B i).map (Int.cast : ℤ → ℝ)) 1)
          (Classical.dec _)) A =
      maxRankDecrease (fun i => (A i).map (Int.cast : ℤ → ℝ)) :=
  maxRankDecreaseVia_eq _ (fun _ _ _ => @decide_eq_true_iff _ (Classical.dec _)) A

end CslibFrontierTests.OperatorScalingDecision

namespace CslibFrontierTests.OperatorScaling

open Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling Matrix
open scoped Kronecker

/-- Concrete `n = 2, m = 1` identity Kraus operator is doubly stochastic, rank non-decreasing,
and satisfies `1 / 16 ≤ capacity ≤ 1`. -/
theorem test_identity_kraus_fin2 :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
    dsDist A = 0 ∧ ¬ IsRankDecreasing A 1 ∧ capacity A ≤ 1 ∧ ((2 : ℝ) ^ 4)⁻¹ ≤ capacity A := by
  intro A
  have hL : cpOp A 1 = 1 := by
    simp only [cpOp, Fin.sum_univ_one, A, mul_one, transpose_one]
  have hR : cpDual A 1 = 1 := by
    simp only [cpDual, Fin.sum_univ_one, A, mul_one, transpose_one]
  have hds : dsDist A = 0 := by
    simp only [dsDist, hL, hR, sub_self, zero_pow (by decide : 2 ≠ 0), trace_zero, add_zero]
  have hnd : ¬ IsRankDecreasing A 1 :=
    not_isRankDecreasing_of_dsDist_lt (by decide) (.inl hL) (by rw [hds]; norm_num)
  have hcap_le : capacity A ≤ 1 := capacity_le_one_of_cpOp_one hL
  have hcap_ge : ((2 : ℝ) ^ 4)⁻¹ ≤ capacity A := by
    let AZ : Fin 1 → Matrix (Fin 2) (Fin 2) ℤ := fun _ => 1
    let D : Fin 1 → Matrix (Fin 1) (Fin 1) ℕ := fun _ => 1
    have hmap : (fun i => (AZ i).map (Int.cast : ℤ → ℝ)) = A := by
      funext i; ext r c
      simp only [AZ, A, map_apply, Matrix.one_apply]
      by_cases hrc : r = c
      · simp only [hrc, ↓reduceIte, Int.cast_one]
      · simp only [hrc, ↓reduceIte, Int.cast_zero]
    have hdet : (∑ i : Fin 1, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ AZ i).det ≠ 0 := by
      simp only [Fin.sum_univ_one, D, AZ]
      have h1 : (1 : Matrix (Fin 1) (Fin 1) ℕ).map (Nat.cast : ℕ → ℤ) = 1 := by
        ext r c
        simp only [map_apply, Matrix.one_apply]
        by_cases hrc : r = c
        · simp only [hrc, ↓reduceIte, Nat.cast_one]
        · simp only [hrc, ↓reduceIte, Nat.cast_zero]
      rw [h1, one_kronecker_one, det_one]; decide
    have hnorm : ∑ i : Fin 1, ∑ k : Fin 1, ∑ l : Fin 1, (D i k l) ^ 2 ≤ 2 ^ 2 * 1 := by
      simp only [Fin.sum_univ_one, D, one_apply_eq]; decide
    have h := inv_pow_le_capacity_of_blowup_witness (m := 1) (n := 2) (d := 1)
      (by decide) (by decide) AZ D hdet hnorm
    rw [hmap] at h
    simpa only [Nat.cast_ofNat] using h
  exact ⟨hds, hnd, hcap_le, hcap_ge⟩

/-- Concrete `n = 2` non-uniform robust AM-GM check (`x = ![1/2, 3/2]`). -/
theorem test_robust_amgm_fin2 :
    (1 / 2 : ℝ) * (3 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) / 6) := by
  let x : Fin 2 → ℝ := ![1 / 2, 3 / 2]
  have h := prod_le_exp_neg_min_div_six (x := x)
    (fun i => by fin_cases i <;> norm_num [x])
    (by simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, x, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  norm_num at h ⊢
  exact h

end CslibFrontierTests.OperatorScaling
