/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Hadamard determinant inequalities

This module establishes Hadamard's determinant inequality for square matrices over `ℝ` and `ℂ`
(`[RCLike K]`), together with entrywise uniform bounds derived from it for square matrices over `ℝ`
indexed by an arbitrary finite type.

## Main results

* `Matrix.hadamard_det_sq_le`: `‖A.det‖ ^ 2 ≤ ∏ i, ∑ j, ‖A i j‖ ^ 2` for `A` over `[RCLike K]`.
* `Matrix.det_sq_le_card_pow_mul_of_abs_le`: `A.det ^ 2 ≤ (card ι) ^ (card ι) * C ^ (2 * card ι)`
  when `|A i j| ≤ C` for `0 ≤ C`.
* `Matrix.det_sq_le_card_pow_card_of_abs_le_one`: the `C = 1` specialization
  `A.det ^ 2 ≤ (card ι) ^ (card ι)`.
-/

public section

open scoped Matrix

namespace Matrix

/-- Hadamard's determinant inequality for a square matrix `A` over `ℝ` or `ℂ` (`[RCLike K]`): the
squared norm of `A.det` is bounded by the product of the squared Euclidean norms of the rows of
`A`. -/
theorem hadamard_det_sq_le {K : Type*} [RCLike K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ‖A.det‖ ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  let v : Fin n → EuclideanSpace K (Fin n) := fun i => WithLp.toLp 2 (A i)
  have hgram : Matrix.gram K v = (A * Aᴴ)ᵀ := by
    ext i j
    simp only [Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply, Matrix.transpose_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    rfl
  have hdet_eq : (Matrix.gram K v).det = ((‖A.det‖ ^ 2 : ℝ) : K) := by
    rw [hgram, Matrix.det_transpose, Matrix.det_mul, Matrix.det_conjTranspose,
      RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
  have hgs := InnerProductSpace.det_gram_eq_prod_norm_gramSchmidt_sq (𝕜 := K) v
  rw [hdet_eq] at hgs
  have hreal : ‖A.det‖ ^ 2 = ∏ i : Fin n, ‖InnerProductSpace.gramSchmidt K v i‖ ^ 2 := by
    exact_mod_cast hgs
  rw [hreal]
  refine Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (InnerProductSpace.norm_gramSchmidt_le K v i) 2).trans_eq
      (EuclideanSpace.norm_sq_eq (v i))

/-- Entrywise Hadamard determinant bound over `ℝ` for an arbitrary finite index type:
if `|A i j| ≤ C` with `0 ≤ C`, then
`A.det ^ 2 ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι * C ^ (2 * Fintype.card ι)`. -/
theorem det_sq_le_card_pow_mul_of_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    A.det ^ 2 ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι * C ^ (2 * Fintype.card ι) := by
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let B : Matrix (Fin n) (Fin n) ℝ := A.submatrix e.symm e.symm
  have hdet : B.det = A.det := Matrix.det_submatrix_equiv_self e.symm A
  have hhad := hadamard_det_sq_le (K := ℝ) B
  simp only [Real.norm_eq_abs, sq_abs, hdet] at hhad
  refine hhad.trans ?_
  calc (∏ i : Fin n, ∑ j : Fin n, B i j ^ 2)
      ≤ ∏ _i : Fin n, (n : ℝ) * C ^ 2 := by
        refine Finset.prod_le_prod₀
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun i _ => ?_
        calc (∑ j : Fin n, B i j ^ 2)
            ≤ ∑ _j : Fin n, C ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have h1 : |B i j| ≤ C := hA (e.symm i) (e.symm j)
              nlinarith [sq_abs (B i j), abs_nonneg (B i j), hC]
          _ = (n : ℝ) * C ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n : ℝ) ^ n * C ^ (2 * n) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul]

/-- Entrywise `±1` Hadamard determinant bound over `ℝ`: if `|A i j| ≤ 1`, then
`A.det ^ 2 ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι`. -/
theorem det_sq_le_card_pow_card_of_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    A.det ^ 2 ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by
  simpa only [one_pow, mul_one] using det_sq_le_card_pow_mul_of_abs_le A zero_le_one hA

end Matrix
