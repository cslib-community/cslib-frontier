/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Discrepancy.Basic
import CslibFrontier.Foundations.Combinatorics.Discrepancy.LowerBounds
import CslibFrontier.Foundations.Combinatorics.Discrepancy.Spencer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for combinatorial discrepancy theory (Spencer, spectral/Hadamard lower bounds, cut-norm)
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.Discrepancy.Spencer

open Finset Cslib.Combinatorics.Discrepancy

/-! ### 1. Exact `4 × 4` Sylvester–Hadamard discrepancy witness (`disc(H₄) = 2 = √4`) -/

/-- Exact discrepancy of the `4 × 4` Sylvester–Hadamard matrix equals `2 = √4`, certifying both
sharpness of `sqrt_two_pow_le_matrixDiscrepancy_sylvesterHadamard` and non-vacuity of the
matrix-discrepancy API. -/
example : matrixDiscrepancy (Matrix.sylvesterHadamard ℝ 2) = 2 := by
  apply le_antisymm
  · rw [matrixDiscrepancy_le_iff]
    refine ⟨![true, true, true, false], by norm_num, fun i => ?_⟩
    change |∑ x : Fin 4, Matrix.sylvesterHadamard ℝ 2 i x *
        (if (![true, true, true, false] : Fin 4 → Bool) x then (1 : ℝ) else -1)| ≤ 2
    rw [Fin.sum_univ_four]
    fin_cases i <;>
      (simp only [Matrix.sylvesterHadamard_apply, Finset.prod_range_succ, Finset.prod_range_zero,
        one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.testBit_zero, Nat.testBit_succ]
       norm_num)
  · have h := sqrt_two_pow_le_matrixDiscrepancy_sylvesterHadamard 2
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h

/-! ### 2. Boundary cases, subadditivity, and exact set-system discrepancy witnesses -/

/-- Empty-row and empty-column matrices have zero discrepancy, and `colorDiscrepancy` is
subadditive. -/
example (A₀ : Matrix Empty (Fin 3) ℝ) (B₀ : Matrix (Fin 3) Empty ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (χ₁ χ₂ : Fin 2 → ℝ) :
    matrixDiscrepancy A₀ = 0 ∧
    matrixDiscrepancy B₀ = 0 ∧
    colorDiscrepancy A (χ₁ + χ₂) ≤ colorDiscrepancy A χ₁ + colorDiscrepancy A χ₂ ∧
    matrixDiscrepancy A ≤ hereditaryDiscrepancy A :=
  ⟨matrixDiscrepancy_of_isEmpty_left A₀, matrixDiscrepancy_of_isEmpty_right B₀,
    colorDiscrepancy_add_le A χ₁ χ₂, matrixDiscrepancy_le_hereditaryDiscrepancy A⟩

/-- Concrete set-system discrepancy witnesses: empty family (`0`), singleton (`1`), `K₃` edge
family (`2`), incidence-matrix bridge, and Spencer set-system bound on the Fano plane. -/
example :
    setSystemDiscrepancy (fun _ : Fin 2 => (∅ : Finset (Fin 3))) = 0 ∧
    setSystemDiscrepancy (fun _ : Fin 1 => ({0} : Finset (Fin 1))) = 1 ∧
    setSystemDiscrepancy ![({0, 1} : Finset (Fin 3)), {1, 2}, {0, 2}] = 2 ∧
    matrixDiscrepancy (incidenceMatrix ![({0, 1} : Finset (Fin 3)), {1, 2}, {0, 2}]) = 2 ∧
    (setSystemDiscrepancy
        ![({0, 1, 3} : Finset (Fin 7)), {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1},
          {6, 0, 2}] : ℝ) ≤
      29 * Real.sqrt (7 * Real.log (2 * 7 / 7 + Real.exp 1)) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [matrixDiscrepancy_incidenceMatrix_eq_setSystemDiscrepancy]
    have h2 : setSystemDiscrepancy ![({0, 1} : Finset (Fin 3)), {1, 2}, {0, 2}] = 2 := by decide
    rw [h2]
    norm_num
  · have h := setSystemDiscrepancy_le_mul_sqrt
      (![({0, 1, 3} : Finset (Fin 7)), {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1},
        {6, 0, 2}] : Fin 7 → Finset (Fin 7))
    simpa only [Fintype.card_fin, Nat.reduceSucc, Nat.cast_ofNat] using h

/-! ### 3. Non-vacuous Spencer partial coloring, Spencer upper bounds, and cut-norm upper bound -/

/-- Non-vacuous instantiation of `exists_partialColoring_discrepancy_le` on `sylvesterHadamard ℝ 2`
at `λ = 4` (`(41 / 10) * 4 * exp (-6) ≤ (3 / 40) * 4`). -/
example :
    ∃ z : Fin (2 ^ 2) → ℤ,
      (∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1) ∧
      (3 / 10 : ℝ) * 4 < (#{j : Fin (2 ^ 2) | z j ≠ 0} : ℝ) ∧
      ∀ i : Fin (2 ^ 2),
        |∑ j : Fin (2 ^ 2), Matrix.sylvesterHadamard ℝ 2 i j * (z j : ℝ)| ≤ 4 * Real.sqrt 4 := by
  have hA : ∀ i j : Fin 4, |Matrix.sylvesterHadamard ℝ 2 i j| ≤ 1 := fun i j => by
    rcases Matrix.sylvesterHadamard_apply_eq_one_or_neg_one ℝ 2 i j with h | h <;>
      (rw [h]
       norm_num)
  have hbud : (41 / 10 : ℝ) * (Fintype.card (Fin 4) : ℝ) * Real.exp (-(3 * (4 : ℝ) ^ 2 / 8)) ≤
      (3 / 40 : ℝ) * (Fintype.card (Fin 4) : ℝ) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h64 : (64 : ℝ) ≤ Real.exp 6 := by
      have h26 : (64 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
      have hpow : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he 6
      have hex : (Real.exp 1) ^ 6 = Real.exp 6 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      linarith
    have hexp : Real.exp (-(3 * (4 : ℝ) ^ 2 / 8)) ≤ (64 : ℝ)⁻¹ := by
      rw [show -(3 * (4 : ℝ) ^ 2 / 8) = -(6 : ℝ) by norm_num, Real.exp_neg]
      exact inv_anti₀ (by norm_num) h64
    nlinarith
  have h := exists_partialColoring_discrepancy_le (by decide) (Matrix.sylvesterHadamard ℝ 2) hA
    (by norm_num : (2 : ℝ) ≤ 4) hbud
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) ^ 2 = 4 by norm_num] using h

/-- Concrete Spencer upper-bound and cut-norm upper-bound checks on `sylvesterHadamard ℝ 3`. -/
example :
    matrixDiscrepancy (Matrix.sylvesterHadamard ℝ 3) ≤ 32 * Real.sqrt 8 ∧
    matrixDiscrepancy (Matrix.sylvesterHadamard ℝ 3) ≤
      29 * Real.sqrt (8 * Real.log (2 * 8 / 8 + Real.exp 1)) ∧
    hereditaryDiscrepancy (Matrix.sylvesterHadamard ℝ 3) ≤
      (Matrix.sylvesterHadamard ℝ 3).cutNorm := by
  have hA : ∀ i j : Fin 8, |Matrix.sylvesterHadamard ℝ 3 i j| ≤ 1 := fun i j => by
    rcases Matrix.sylvesterHadamard_apply_eq_one_or_neg_one ℝ 3 i j with h | h <;>
      (rw [h]
       norm_num)
  refine ⟨?_, ?_, hereditaryDiscrepancy_le_cutNorm _⟩
  · have h := matrixDiscrepancy_le_mul_sqrt_of_le (Matrix.sylvesterHadamard ℝ 3) hA le_rfl
    simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ) ^ 3 = 8 by norm_num] using h
  · have h := matrixDiscrepancy_le_mul_sqrt (Matrix.sylvesterHadamard ℝ 3) hA
    simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ) ^ 3 = 8 by norm_num] using h

/-- Concrete spectral lower-bound instantiation of
`min_eigenvalue_mul_card_le_card_mul_sq_matrixDiscrepancy` on `A = diag(2, 3)` (`λ_min(Aᵀ A) = 4`,
yielding `4 * 2 ≤ 2 * disc(A) ^ 2`). -/
example :
    (4 : ℝ) * 2 ≤ 2 * (matrixDiscrepancy (Matrix.diagonal ![(2 : ℝ), 3])) ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 3]
  have hμ : ∀ k : Fin 2, (4 : ℝ) ≤ (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k := by
    intro k
    let hH := Matrix.isHermitian_conjTranspose_mul_self A
    let v : Fin 2 → ℝ := (hH.eigenvectorBasis k).ofLp
    have hv_norm : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have h1 : ‖hH.eigenvectorBasis k‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 k, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa only [v, Real.norm_eq_abs, sq_abs] using h1
    have heig : hH.eigenvalues k = 4 * v 0 ^ 2 + 9 * v 1 ^ 2 := by
      rw [hH.eigenvalues_eq k]
      change star v ⬝ᵥ ((A.conjTranspose * A).mulVec v) = 4 * v 0 ^ 2 + 9 * v 1 ^ 2
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, star_trivial, Fin.sum_univ_two, A, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte]
      ring
    rw [heig]
    nlinarith [sq_nonneg (v 1)]
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    min_eigenvalue_mul_card_le_card_mul_sq_matrixDiscrepancy A hμ

end CslibFrontierTests.Foundations.Combinatorics.Discrepancy.Spencer
