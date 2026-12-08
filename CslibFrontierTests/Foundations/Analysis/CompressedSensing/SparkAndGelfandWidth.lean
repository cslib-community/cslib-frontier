/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.CompressedSensing.SparkAndGelfandWidth
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Client Witnesses for Kruskal Spark, Sparse Packing, and Gelfand Width

Concrete non-vacuous witnesses exercising every public headline theorem of
`CslibFrontier.Foundations.Analysis.CompressedSensing.SparkAndGelfandWidth`, using the canonical
`IsSparse`, `l1Norm`, `l2Norm`, and `bestSparseErrL1` definitions from `NullSpaceAndCoherence`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Analysis.CompressedSensing.SparkAndGelfandWidth

open Cslib.CompressedSensing Finset

/-- Witness for `exists_sparse_decoder_iff_spark`, `matrixSpark_le_rows_add_one`, and
`exists_matrix_sparse_decoder_iff` at `s = 1`, `N = 3`, `m = 2`: proves `matrixSpark A = 3`,
invokes `exists_sparse_decoder_iff_spark A` directly for `1`-sparse recovery, and verifies the
exact `m = 2` vs. `m = 1` Vandermonde threshold. -/
example :
    let A : Matrix (Fin 2) (Fin 3) ℝ := ![![1, 1, 1], ![0, 1, 2]]
    matrixSpark A = (3 : ℕ∞) ∧
    (∃ Δ : (Fin 2 → ℝ) → (Fin 3 → ℝ),
      ∀ x : Fin 3 → ℝ, IsSparse 1 x → Δ (A.mulVec x) = x) ∧
    (∃ (B : Matrix (Fin 2) (Fin 3) ℝ) (Δ : (Fin 2 → ℝ) → (Fin 3 → ℝ)),
      ∀ x : Fin 3 → ℝ, IsSparse 1 x → Δ (B.mulVec x) = x) ∧
    ¬ (∃ (B : Matrix (Fin 1) (Fin 3) ℝ) (Δ : (Fin 1 → ℝ) → (Fin 3 → ℝ)),
      ∀ x : Fin 3 → ℝ, IsSparse 1 x → Δ (B.mulVec x) = x) := by
  classical
  intro A
  have hge3 : ((2 * 1 + 1 : ℕ) : ℕ∞) ≤ matrixSpark A := by
    refine le_sInf ?_
    rintro k ⟨v, hv0, hAv, rfl⟩
    have hrow0 : v 0 + v 1 + v 2 = 0 := by
      have := congr_fun hAv 0
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have hrow1 : v 1 + 2 * v 2 = 0 := by
      have := congr_fun hAv 1
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have hv2 : v 2 ≠ 0 := by
      intro h0
      apply hv0
      funext j
      fin_cases j
      · change v 0 = 0
        linarith
      · change v 1 = 0
        linarith
      · change v 2 = 0
        linarith
    have hall : (univ.filter fun j : Fin 3 => v j ≠ 0) = univ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, iff_true]
      fin_cases j
      · intro h
        change v 0 = 0 at h
        exact hv2 (by linarith)
      · intro h
        change v 1 = 0 at h
        exact hv2 (by linarith)
      · exact hv2
    rw [hall, card_univ, Fintype.card_fin]
  have hle3 : matrixSpark A ≤ (3 : ℕ∞) := matrixSpark_le_rows_add_one A (by decide)
  have hspark_eq : matrixSpark A = (3 : ℕ∞) := le_antisymm hle3 hge3
  refine ⟨hspark_eq, (exists_sparse_decoder_iff_spark A).2 hge3,
    (exists_matrix_sparse_decoder_iff (m := 2) (N := 3) (s := 1) (by decide)).2 (by decide), ?_⟩
  rw [exists_matrix_sparse_decoder_iff (m := 1) (N := 3) (s := 1) (by decide)]
  decide

/-- Witness for `exists_adaptive_one_sparse_decoder_iff`: `m = 2` suffices for `N = 3` while
`m = 1` fails for `N = 2`. -/
example :
    (∃ P : AdaptiveLinearDecoder 3 2,
      ∀ x : Fin 3 → ℝ, IsSparse 1 x → P.eval x = x) ∧
    ¬ (∃ P : AdaptiveLinearDecoder 2 1,
      ∀ x : Fin 2 → ℝ, IsSparse 1 x → P.eval x = x) := by
  constructor
  · rw [exists_adaptive_one_sparse_decoder_iff]
    decide
  · rw [exists_adaptive_one_sparse_decoder_iff]
    decide

/-- Full witness for `exists_sparse_l1_packing` in both regimes (`N = 12, s = 1` and
`N = 4, s = 2`), retaining sparsity, `ℓ₁`/`ℓ₂` normalization, and pairwise `ℓ₁`/`ℓ₂` separation
conjuncts, plus `instance_optimal_l1_l2_measurements_ge` on the `4 × 4` identity at `C = 0`. -/
example :
    (∃ P : Finset (Fin 12 → ℝ),
      2 ≤ P.card ∧
      (1 + (12 : ℝ) / (2 * 1)) ^ ((1 : ℝ) / 8) ≤ (P.card : ℝ) ∧
      (∀ z ∈ P, IsSparse 1 z ∧ l1Norm z = 1 ∧ l2Norm z = 1 / Real.sqrt 1) ∧
      ∀ z₁ ∈ P, ∀ z₂ ∈ P, z₁ ≠ z₂ →
        (1 / 4 : ℝ) ≤ l1Norm (z₁ - z₂) ∧ 1 / Real.sqrt (2 * (1 : ℝ)) ≤ l2Norm (z₁ - z₂)) ∧
    (∃ P : Finset (Fin 4 → ℝ),
      2 ≤ P.card ∧
      (1 + (4 : ℝ) / (2 * 2)) ^ ((2 : ℝ) / 8) ≤ (P.card : ℝ) ∧
      (∀ z ∈ P, IsSparse 2 z ∧ l1Norm z = 1 ∧ l2Norm z = 1 / Real.sqrt 2) ∧
      ∀ z₁ ∈ P, ∀ z₂ ∈ P, z₁ ≠ z₂ →
        (1 / 4 : ℝ) ≤ l1Norm (z₁ - z₂) ∧ 1 / Real.sqrt (2 * (2 : ℝ)) ≤ l2Norm (z₁ - z₂)) ∧
    (2 : ℝ) * Real.log (1 + (4 : ℝ) / (2 * 2)) / (8 * Real.log (11 + 20 * 0)) ≤ (4 : ℕ) := by
  refine ⟨by simpa only [Nat.cast_ofNat, Nat.cast_one] using
      exists_sparse_l1_packing (N := 12) (s := 1) (by decide) (by decide),
    by simpa only [Nat.cast_ofNat, Nat.cast_one] using
      exists_sparse_l1_packing (N := 4) (s := 2) (by decide) (by decide), ?_⟩
  have hrec : ∀ x : Fin 4 → ℝ,
      l2Norm (x - id ((1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec x)) ≤
        0 / Real.sqrt 2 * bestSparseErrL1 2 x := by
    intro x
    simp only [Matrix.one_mulVec, id_eq, sub_self, l2Norm, l2NormSq, Pi.zero_apply,
      zero_pow two_ne_zero, sum_const_zero, Real.sqrt_zero, zero_div, zero_mul, le_refl]
  exact instance_optimal_l1_l2_measurements_ge (m := 4) (N := 4) (s := 2) (C := 0)
    (by decide) (by decide) le_rfl 1 id hrec

/-- Witness for `gelfandWidthL1L2_boundary` and `gelfandWidth_l1_l2_ge`. -/
example :
    gelfandWidthL1L2 3 0 = 1 ∧
    gelfandWidthL1L2 3 3 = 0 ∧
    (1 / 160 : ℝ) * min 1 (Real.sqrt (Real.log (1 + (10 : ℝ) / (2 * 2)) / 2)) ≤
      gelfandWidthL1L2 10 2 :=
  ⟨(gelfandWidthL1L2_boundary 3 0).1 (by decide),
    (gelfandWidthL1L2_boundary 3 3).2 (by decide),
    gelfandWidth_l1_l2_ge (N := 10) (m := 2) (by decide) (by decide)⟩

/-- Boundary witnesses for `N = 0`, `N = 1`, and `s = 0`: `0` queries suffice for `N = 0` or
`s = 0`, `N = 1` requires exactly `m ≥ 1` adaptive query, and `gelfandWidthL1L2 0 0 = 0`. -/
example :
    (∃ P : AdaptiveLinearDecoder 0 0,
      ∀ x : Fin 0 → ℝ, IsSparse 1 x → P.eval x = x) ∧
    ¬ (∃ P : AdaptiveLinearDecoder 1 0,
      ∀ x : Fin 1 → ℝ, IsSparse 1 x → P.eval x = x) ∧
    (∃ P : AdaptiveLinearDecoder 1 1,
      ∀ x : Fin 1 → ℝ, IsSparse 1 x → P.eval x = x) ∧
    (∃ (A : Matrix (Fin 0) (Fin 2) ℝ) (Δ : (Fin 0 → ℝ) → (Fin 2 → ℝ)),
      ∀ x : Fin 2 → ℝ, IsSparse 0 x → Δ (A.mulVec x) = x) ∧
    gelfandWidthL1L2 0 0 = 0 := by
  refine ⟨?_, ?_, ?_,
    (exists_matrix_sparse_decoder_iff (m := 0) (N := 2) (s := 0) (by decide)).2 (by decide),
    (gelfandWidthL1L2_boundary 0 0).2 (by decide)⟩
  · rw [exists_adaptive_one_sparse_decoder_iff]
    decide
  · rw [exists_adaptive_one_sparse_decoder_iff]
    decide
  · rw [exists_adaptive_one_sparse_decoder_iff]
    decide

end CslibFrontierTests.Foundations.Analysis.CompressedSensing.SparkAndGelfandWidth
