/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, `Mathlib/LinearAlgebra/Matrix/PosDef.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LDL
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive (semi)definiteness criteria

A symmetric `2 × 2` real matrix `!![a, b; b, c]` with `a, c ≥ 0` and `b² ≤ ac` is positive
semidefinite (`Matrix.posSemidef_fin_two`), and so is a symmetric real matrix that is diagonally
dominant, `∑_{j ≠ i} |R i j| ≤ R i i` (`Matrix.posSemidef_of_diagDominant`). An `LDLᴴ` product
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

/-- **Diagonal dominance.** A symmetric real matrix with `∑_{j ≠ i} |R i j| ≤ R i i` for every
`i` is positive semidefinite. -/
theorem posSemidef_of_diagDominant {n : Type*} [Fintype n] [DecidableEq n] {R : Matrix n n ℝ}
    (hR : Rᵀ = R) (h : ∀ i, ∑ j, (if i = j then 0 else |R i j|) ≤ R i i) : R.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hR], fun x => ?_⟩
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
  set c : n → n → ℝ := fun i j => if i = j then 0 else |R i j| with hc
  have hsymm (i j : n) : R j i = R i j := by rw [← transpose_apply R i j, hR]
  have hcs (i j : n) : c j i = c i j := by simp only [hc, hsymm, eq_comm]
  -- each off-diagonal pair is bounded below
  have hT : ∀ i j, 0 ≤ 2 * (x i * (R i j * x j)) + c i j * x i ^ 2 + c i j * x j ^ 2 -
      (if i = j then 2 * (x i * (R i j * x j)) else 0) := by
    intro i j
    simp only [hc]
    split_ifs with hij
    · simp
    · rcases abs_cases (R i j) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
      · nlinarith [mul_nonneg h2 (sq_nonneg (x i + x j))]
      · nlinarith [mul_nonneg (neg_nonneg.2 h2.le) (sq_nonneg (x i - x j))]
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hT i j
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, two_mul] at hsum
  have hswap : ∑ i, ∑ j, c i j * x j ^ 2 = ∑ i, ∑ j, c i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hcs]
  have hdiag : ∑ i, ∑ j, c i j * x i ^ 2 ≤ ∑ i, x i * (R i i * x i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    nlinarith [mul_le_mul_of_nonneg_right (h i) (sq_nonneg (x i))]
  rw [hswap] at hsum
  linarith [hsum, hdiag]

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
