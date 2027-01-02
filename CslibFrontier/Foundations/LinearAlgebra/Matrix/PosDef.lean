/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/LinearAlgebra/Matrix/PosDef.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LDL
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive (semi)definiteness criteria

A symmetric `2 × 2` real matrix `!![a, b; b, c]` with `a, c ≥ 0` and `b² ≤ ac` is positive
semidefinite (`Matrix.posSemidef_fin_two`), and so is any Hermitian matrix over an `RCLike` field
(such as `ℝ` or `ℂ`) that is diagonally dominant, `∑_{j ≠ i} ‖H i j‖ ≤ RCLike.re (H i i)`
(`Cslib.ForMathlib.Matrix.posSemidef_of_isHermitian_diagDominant`, specialized to symmetric real
matrices in `Matrix.posSemidef_of_diagDominant`). An `LDLᴴ` product
`L * diagonal d * Lᴴ` with `L` unit lower triangular is positive definite exactly when every `d i`
is positive, and positive semidefinite exactly when every `d i` is nonnegative. Since `L` is
invertible, this is a case of Sylvester's law of inertia for the congruence by `L`. Conversely,
over a field with trivial star, such as `ℚ`, every positive semidefinite (definite) matrix has
such a factorization with `d ≥ 0` (`d > 0`), delegated to the zero-`Real` symmetric elimination in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.LDL`; Mathlib's `LDL.lower_conj_diag` covers only
positive definite matrices over `RCLike` fields.

## Main results

* `Matrix.posSemidef_fin_two`: the diagonal-and-determinant criterion for a symmetric `2 × 2` real
  matrix to be positive semidefinite.
* `Cslib.ForMathlib.Matrix.posSemidef_of_isHermitian_diagDominant`: a Hermitian, diagonally
  dominant matrix over an `RCLike` field is positive semidefinite.
* `Matrix.posSemidef_of_diagDominant`: a symmetric, diagonally dominant real matrix is positive
  semidefinite.
* `Matrix.posDef_mul_diagonal_mul_conjTranspose_iff`,
  `Matrix.posSemidef_mul_diagonal_mul_conjTranspose_iff`: the `LDLᴴ` criteria.
* `Matrix.exists_LDL_of_posSemidef`, `Matrix.exists_LDL_of_posDef`: their converses over a field
  with trivial star, such as `ℚ`: a positive semidefinite (definite) matrix factors as
  `L * diagonal d * Lᵀ` with `L` unit lower triangular and `d ≥ 0` (`d > 0`), by symmetric
  elimination without pivoting.
-/

public section

namespace Matrix

/-- A symmetric `2 × 2` real matrix with nonnegative diagonal and nonnegative determinant is
positive semidefinite. -/
theorem posSemidef_fin_two {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b ^ 2 ≤ a * c) :
    (!![a, b; b, c]).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, star_trivial]
    rcases ha.eq_or_lt with rfl | hapos
    · obtain rfl : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa using h) (sq_nonneg b))
      nlinarith [mul_nonneg hc (sq_nonneg (x 1))]
    · refine (mul_nonneg_iff_of_pos_left hapos).1 ?_
      nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_nonneg (sub_nonneg.2 h) (sq_nonneg (x 1))]

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix
open scoped ComplexOrder

/-- **Hermitian diagonal dominance.** A Hermitian matrix `H` over an `RCLike` field (such as `ℝ` or
`ℂ`) with `∑_{j ≠ i} ‖H i j‖ ≤ RCLike.re (H i i)` for every `i` is positive semidefinite. -/
theorem posSemidef_of_isHermitian_diagDominant {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ≤ RCLike.re (H i i)) : H.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  rw [RCLike.nonneg_iff]
  refine ⟨?_, RCLike.conj_eq_iff_im.mp (by
    simpa [RCLike.star_def] using
      (show star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) by
        rw [← star_dotProduct, star_mulVec, hH.eq, dotProduct_mulVec]))⟩
  have hnorm_symm (i j : n) : ‖H j i‖ = ‖H i j‖ := by
    have hij : H j i = star (H i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
    rw [hij, norm_star]
  have hdiag_re (i : n) :
      RCLike.re (star (x i) * (H i i * x i)) = RCLike.re (H i i) * ‖x i‖ ^ 2 := by
    have hHii : (RCLike.re (H i i) : 𝕜) = H i i := RCLike.conj_eq_iff_re.mp (by
      simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hH.eq i) i)
    rw [← hHii, mul_left_comm, mul_comm (star (x i)) (x i), RCLike.star_def, RCLike.mul_conj,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re, RCLike.ofReal_re]
  have hre_split : RCLike.re (star x ⬝ᵥ (H *ᵥ x)) = ∑ i, (RCLike.re (H i i) * ‖x i‖ ^ 2 +
      ∑ j ∈ Finset.univ.erase i, RCLike.re (star (x i) * (H i j * x j))) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, map_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag_re i]
  have hsum_le : 2 * -(∑ i, ∑ j ∈ Finset.univ.erase i, RCLike.re (star (x i) * (H i j * x j))) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, ‖H i j‖ * ‖x i‖ ^ 2 +
        ∑ i, ∑ j ∈ Finset.univ.erase i, ‖H i j‖ * ‖x j‖ ^ 2 := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h1 : -RCLike.re (star (x i) * (H i j * x j)) ≤ ‖H i j‖ * (‖x i‖ * ‖x j‖) := by
      simpa [norm_mul, norm_star, mul_comm, mul_left_comm, mul_assoc] using
        (neg_le_abs _).trans (RCLike.abs_re_le_norm (star (x i) * (H i j * x j)))
    have h2 := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)] : 2 * (‖x i‖ * ‖x j‖) ≤ ‖x i‖ ^ 2 + ‖x j‖ ^ 2)
      (norm_nonneg (H i j))
    linarith
  have hswap : ∑ i, ∑ j ∈ Finset.univ.erase i, ‖H i j‖ * ‖x j‖ ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ‖H i j‖ * ‖x i‖ ^ 2 := by
    have hite (f : n → n → ℝ) :
        ∑ i, ∑ j ∈ Finset.univ.erase i, f i j = ∑ i, ∑ j, if j = i then 0 else f i j :=
      Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.filter_ne']
    rw [hite, hite, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      by_cases hji : j = i <;> simp [hji, Ne.symm, hnorm_symm]
  have hdiag_dom : ∑ i, ∑ j ∈ Finset.univ.erase i, ‖H i j‖ * ‖x i‖ ^ 2 ≤
      ∑ i, RCLike.re (H i i) * ‖x i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  rw [hre_split, Finset.sum_add_distrib]
  linarith

end Cslib.ForMathlib.Matrix

namespace Matrix

/-- **Diagonal dominance.** A symmetric real matrix with `∑_{j ≠ i} |R i j| ≤ R i i` for every
`i` is positive semidefinite. -/
theorem posSemidef_of_diagDominant {n : Type*} [Fintype n] [DecidableEq n] {R : Matrix n n ℝ}
    (hR : Rᵀ = R) (h : ∀ i, ∑ j, (if i = j then 0 else |R i j|) ≤ R i i) : R.PosSemidef := by
  refine Cslib.ForMathlib.Matrix.posSemidef_of_isHermitian_diagDominant
    (show Rᴴ = R by rw [conjTranspose_eq_transpose_of_trivial, hR]) fun i => ?_
  have hsum : ∑ j ∈ Finset.univ.erase i, ‖R i j‖ = ∑ j, if i = j then 0 else |R i j| := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.filter_ne]
    exact Finset.sum_congr rfl fun j _ => Real.norm_eq_abs (R i j)
  rw [hsum]
  exact h i

section LDL

variable {n R : Type*} [Fintype n] [DecidableEq n] [LinearOrder n] [CommRing R]
  {L : Matrix n n R} {d : n → R}

/-- An `LDLᴴ` product with `L` unit lower triangular is positive definite exactly when every
diagonal entry `d i` is positive. -/
theorem posDef_mul_diagonal_mul_conjTranspose_iff [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [NoZeroDivisors R] [Nontrivial R] (hL : L.IsLowerTriangular)
    (h1 : ∀ i, L i i = 1) :
    (L * diagonal d * Lᴴ).PosDef ↔ ∀ i, 0 < d i := by
  rw [← star_eq_conjTranspose,
    IsUnit.posDef_star_right_conjugate_iff (isUnit_of_isLowerTriangular hL h1), posDef_diagonal_iff]

/-- An `LDLᴴ` product with `L` unit lower triangular is positive semidefinite exactly when every
diagonal entry `d i` is nonnegative. -/
theorem posSemidef_mul_diagonal_mul_conjTranspose_iff [PartialOrder R] [StarRing R]
    [StarOrderedRing R] (hL : L.IsLowerTriangular) (h1 : ∀ i, L i i = 1) :
    (L * diagonal d * Lᴴ).PosSemidef ↔ ∀ i, 0 ≤ d i := by
  rw [← star_eq_conjTranspose,
    IsUnit.posSemidef_star_right_conjugate_iff (isUnit_of_isLowerTriangular hL h1),
    posSemidef_diagonal_iff]

end LDL

section LDLExistence

variable {K : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K] [TrivialStar K]

/-- **Existence of `LDLᵀ` for positive semidefinite matrices.** Over a field with trivial star
and a star order, such as `ℚ` or `ℝ`, every positive semidefinite `M` factors as
`M = L * diagonal d * Lᵀ` with `L` unit lower triangular and every `d i ≥ 0`, including a
singular `M`. Delegates to the zero-`Real` elimination in `Matrix.exists_LDL_of_symm_nonneg`. -/
theorem exists_LDL_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hM : M.PosSemidef) :
    ∃ (L : Matrix (Fin n) (Fin n) K) (d : Fin n → K), L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
      (∀ i, 0 ≤ d i) ∧ M = L * diagonal d * Lᵀ :=
  exists_LDL_of_symm_nonneg
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq)
    (fun x => by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x)
    (fun x hx => hM.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hx))

/-- **Existence of `LDLᵀ` for positive definite matrices.** Every positive definite `M` factors as
`M = L * diagonal d * Lᵀ` with `L` unit lower triangular and every `d i > 0`. -/
theorem exists_LDL_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hM : M.PosDef) :
    ∃ (L : Matrix (Fin n) (Fin n) K) (d : Fin n → K), L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
      (∀ i, 0 < d i) ∧ M = L * diagonal d * Lᵀ := by
  obtain ⟨L, d, hL, h1, -, rfl⟩ := exists_LDL_of_posSemidef hM.posSemidef
  refine ⟨L, d, hL, h1, ?_, rfl⟩
  rwa [← conjTranspose_eq_transpose_of_trivial, posDef_mul_diagonal_mul_conjTranspose_iff hL h1]
    at hM

end LDLExistence

end Matrix
