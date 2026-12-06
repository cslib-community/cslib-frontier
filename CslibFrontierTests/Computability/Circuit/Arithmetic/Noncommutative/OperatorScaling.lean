/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScaling
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Tests for `OperatorScaling`

This strict `module` client test imports only the public API (zero `import all`) and checks:

1. Concrete identity Kraus tuple (`n = 2`, `m = 1`, `A 0 = 1`): `cpOp`, `cpDual`, `dsDist = 0`,
   `¬ IsRankDecreasing A 1` via `not_isRankDecreasing_of_dsDist_lt`, `capacity A ≤ 1`, and
   `((2 : ℝ) ^ 4)⁻¹ ≤ capacity A` via `inv_pow_le_capacity_of_blowup_witness` (`d = 1`, `D 0 = 1`).
2. A concrete robust AM-GM witness.
-/

public section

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
