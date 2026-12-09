/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Witt Cancellation, Cartan–Dieudonné Reflections, Sylvester Inertia, and Chevalley Quadratic Forms

Pure-Mathlib, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of four foundational pillars of quadratic-form theory
and orthogonal groups over arbitrary fields of characteristic `≠ 2`, arbitrary linearly ordered
fields, and odd finite fields:

1. **Symmetric Pairings, Householder Reflections, & E. Witt's (1937) Theorems:**
   Matrix congruence (`IsMatCongruent`), Householder reflections (`householderRefl`), orthogonal
   diagonalization (bridging Mathlib's `QuadraticForm.equivalent_weightedSumSquares`), block Witt
   cancellation even for singular `A, B` (`witt_cancellation`, `witt_cancellation_fromBlocks`),
   global isometric extension from arbitrary (degenerate or totally isotropic) subspaces
   (`witt_isometric_extension`), and unique hyperbolic-plane-plus-anisotropic splitting
   (`witt_hyperbolic_decomposition`, `witt_hyperbolic_uniqueness`).
2. **É. Cartan (1938) & J. Dieudonné's (1948) `≤ n` Householder Reflection Theorem:**
   Factorization of every orthogonal matrix `Gᵀ A G = A` into `k ≤ n` Householder reflections with
   `G.det = (-1)^k`, handling the unipotent Siegel case (`(G - 1)^2 = 0`, `Even n`, `det G = 1`,
   including `O^+(4, 𝔽_3)`), together with sharpness at `-1` (`n ≤ k`).
3. **All-Ordered-Field Sylvester (1852) Law of Inertia:**
   Bridging Mathlib's `Mathlib.LinearAlgebra.QuadraticForm.Signature` (`sigPos`, `sigNeg`) to
   concrete matrix congruence `posInertia A + negInertia A = A.rank` over every linearly ordered
   field (including non-Archimedean fields), Euclidean congruence classification, and explicit `ℚ`
   non-congruence (`diag(1) ≄ diag(2)`) and infinitesimal-hyperbolic `!![ε, 1; 1, 0]` witnesses.
4. **C. Chevalley (1935) / L. E. Dickson (1901) Odd-Finite-Field Quadratic Forms:**
   Isotropy for `n ≥ 3`, binary anisotropic forms, complete determinant-square classification
   `IsMatCongruent A B ↔ IsSquare (A.det * B.det)`, and exact quadric zero counts and Witt indices
   in all four parity/discriminant regimes.

## Main definitions

* `Cslib.LinearAlgebra.WittAndCartanDieudonne.symmPair`, `symmQuad`, `IsMatCongruent`
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.householderRefl`, `matBlockDiag`, `hyperbolicSum`
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.IsTotallyIsotropicSubspace`, `IsAnisotropic`,
  `wittIndex`
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.IsPosDefSubspace`, `IsNegDefSubspace`,
  `posInertia`, `negInertia`

## Main results

* `Cslib.LinearAlgebra.WittAndCartanDieudonne.isMatCongruent_equiv_and_det`,
  `symmQuad_polarization_and_parallelogram`, `householderRefl_spec`, `householderRefl_exchange`
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.exists_isMatCongruent_diagonal`,
  `witt_cancellation`, `witt_cancellation_fromBlocks`, `witt_isometric_extension`,
  `hyperbolicSum_spec`, `witt_hyperbolic_decomposition`, `witt_hyperbolic_uniqueness`
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.cartan_dieudonne_reflections`,
  `cartan_dieudonne_neg_one_sharp`
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.sylvester_law_of_inertia`,
  `isMatCongruent_iff_inertia_of_pos_isSquare`,
  `rat_noncongruent_witness_and_infinitesimal_inertia`
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.chevalley_exists_isotropic_and_binary_anisotropic`,
  `chevalley_dickson_isMatCongruent_iff`, `card_symmQuad_eq_zero_finiteField`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.WittAndCartanDieudonne

universe u

/-! ### 1. Symmetric pairings, Householder reflections, and Witt's (1937) theorems -/

/-- The bilinear pairing `xᵀ A y` associated with a matrix `A`. -/
@[expose] def symmPair {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) : K :=
  dotProduct x (A.mulVec y)

/-- The quadratic form `xᵀ A x` associated with a matrix `A`. -/
@[expose] def symmQuad {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : K :=
  symmPair A x x

/-- Congruence of square matrices `Pᵀ A P = B` with invertible `P`. -/
@[expose] def IsMatCongruent {K : Type u} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) K, IsUnit P.det ∧ P.transpose * A * P = B

/-! #### Private basic pairing and congruence helpers -/

private theorem symmPair_add_left {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x₁ x₂ y : Fin n → K) :
    symmPair A (x₁ + x₂) y = symmPair A x₁ y + symmPair A x₂ y := by
  simp [symmPair, add_dotProduct]

private theorem symmPair_add_right {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x y₁ y₂ : Fin n → K) :
    symmPair A x (y₁ + y₂) = symmPair A x y₁ + symmPair A x y₂ := by
  simp [symmPair, Matrix.mulVec_add, dotProduct_add]

private theorem symmPair_sub_left {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x₁ x₂ y : Fin n → K) :
    symmPair A (x₁ - x₂) y = symmPair A x₁ y - symmPair A x₂ y := by
  simp [symmPair, sub_dotProduct]

private theorem symmPair_sub_right {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x y₁ y₂ : Fin n → K) :
    symmPair A x (y₁ - y₂) = symmPair A x y₁ - symmPair A x y₂ := by
  simp [symmPair, Matrix.mulVec_sub, dotProduct_sub]

private theorem symmPair_smul_left {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (c : K) (x y : Fin n → K) :
    symmPair A (c • x) y = c * symmPair A x y := by
  simp [symmPair, smul_dotProduct]

private theorem symmPair_smul_right {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (c : K) (x y : Fin n → K) :
    symmPair A x (c • y) = c * symmPair A x y := by
  simp [symmPair, Matrix.mulVec_smul, dotProduct_smul]

private theorem symmPair_neg_left {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    symmPair A (-x) y = -symmPair A x y := by
  simp [symmPair, neg_dotProduct]

private theorem symmPair_neg_right {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    symmPair A x (-y) = -symmPair A x y := by
  simp [symmPair, Matrix.mulVec_neg, dotProduct_neg]

private theorem symmPair_zero_left {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (y : Fin n → K) :
    symmPair A 0 y = 0 := by
  simp [symmPair]

private theorem symmPair_zero_right {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    symmPair A x 0 = 0 := by
  simp [symmPair]

private theorem symmPair_single {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    symmPair A (Pi.single i 1) (Pi.single j 1) = A i j := by
  simp [symmPair, Matrix.mulVec_single]

private theorem symmPair_conj {K : Type u} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (P : Matrix (Fin m) (Fin n) K) (x y : Fin n → K) :
    symmPair (P.transpose * A * P) x y = symmPair A (P.mulVec x) (P.mulVec y) := by
  unfold symmPair
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem symmQuad_conj {K : Type u} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (P : Matrix (Fin m) (Fin n) K) (x : Fin n → K) :
    symmQuad (P.transpose * A * P) x = symmQuad A (P.mulVec x) :=
  symmPair_conj A P x x

private theorem symmQuad_smul {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (c : K) (x : Fin n → K) :
    symmQuad A (c • x) = c * c * symmQuad A x := by
  unfold symmQuad
  rw [symmPair_smul_left, symmPair_smul_right, mul_assoc]

private theorem symmQuad_add {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (x y : Fin n → K) :
    symmQuad A (x + y) = symmQuad A x + 2 * symmPair A x y + symmQuad A y := by
  unfold symmQuad
  rw [symmPair_add_left, symmPair_add_right, symmPair_add_right,
    show symmPair A y x = symmPair A x y from hA.dotProduct_mulVec_comm]
  ring

private theorem symmQuad_sub {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (x y : Fin n → K) :
    symmQuad A (x - y) = symmQuad A x - 2 * symmPair A x y + symmQuad A y := by
  unfold symmQuad
  rw [symmPair_sub_left, symmPair_sub_right, symmPair_sub_right,
    show symmPair A y x = symmPair A x y from hA.dotProduct_mulVec_comm]
  ring

private theorem symmQuad_neg {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    symmQuad A (-x) = symmQuad A x := by
  unfold symmQuad
  rw [symmPair_neg_left, symmPair_neg_right, neg_neg]

private theorem four_ne_zero {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2

private theorem symm_eq_of_symmQuad_eq {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hB : B.IsSymm)
    (hQ : ∀ x : Fin n → K, symmQuad A x = symmQuad B x) :
    A = B := by
  ext i j
  rw [← symmPair_single A i j, ← symmPair_single B i j]
  have hpolA : symmQuad A (Pi.single i 1 + Pi.single j 1) -
      symmQuad A (Pi.single i 1 - Pi.single j 1) =
      4 * symmPair A (Pi.single i 1) (Pi.single j 1) := by
    rw [symmQuad_add hA, symmQuad_sub hA]; ring
  have hpolB : symmQuad B (Pi.single i 1 + Pi.single j 1) -
      symmQuad B (Pi.single i 1 - Pi.single j 1) =
      4 * symmPair B (Pi.single i 1) (Pi.single j 1) := by
    rw [symmQuad_add hB, symmQuad_sub hB]; ring
  have hmul : 4 * symmPair A (Pi.single i 1) (Pi.single j 1) =
      4 * symmPair B (Pi.single i 1) (Pi.single j 1) := by
    rw [← hpolA, ← hpolB, hQ, hQ]
  exact mul_left_cancel₀ (four_ne_zero h2) hmul

private theorem isSymm_conj {K : Type u} [Field K] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.IsSymm) (P : Matrix (Fin m) (Fin n) K) :
    (P.transpose * A * P).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]

private theorem isMatCongruent_of_perm {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n)) :
    IsMatCongruent A (A.submatrix σ σ) := by
  let P : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => if i = σ j then 1 else 0
  have hP_inv : P * Matrix.of (fun i j => if i = σ.symm j then 1 else 0) = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
        simp [hij, hne]
    · intro k _ hk
      have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdet : IsUnit P.det := by
    have hmul : P.det * (Matrix.of (fun i j => if i = σ.symm j then (1 : K) else 0)).det = 1 := by
      rw [← Matrix.det_mul, hP_inv, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩
  refine ⟨P, hdet, ?_⟩
  ext i j
  simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply]
  have hsum1 : ∀ k, (∑ l : Fin n, (if l = σ i then (1 : K) else 0) * A l k) = A (σ i) k := by
    intro k
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsum1]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix congruence is an equivalence relation preserving symmetry and square class of the
determinant. -/
theorem isMatCongruent_equiv_and_det {K : Type u} [Field K] {n : ℕ} :
    (∀ A : Matrix (Fin n) (Fin n) K, IsMatCongruent A A) ∧
    (∀ {A B : Matrix (Fin n) (Fin n) K}, IsMatCongruent A B → IsMatCongruent B A) ∧
    (∀ {A B C : Matrix (Fin n) (Fin n) K},
      IsMatCongruent A B → IsMatCongruent B C → IsMatCongruent A C) ∧
    (∀ {A B : Matrix (Fin n) (Fin n) K},
      A.IsSymm → IsMatCongruent A B → B.IsSymm ∧ IsSquare (A.det * B.det)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    exact ⟨1, by simp, by simp⟩
  · rintro A B ⟨P, hP, rfl⟩
    have hPinv_det : IsUnit P⁻¹.det := by
      rw [Matrix.det_nonsing_inv]
      exact hP.ringInverse
    refine ⟨P⁻¹, hPinv_det, ?_⟩
    calc P⁻¹.transpose * (P.transpose * A * P) * P⁻¹
        = (P⁻¹.transpose * P.transpose) * A * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (P * P⁻¹).transpose * A * (P * P⁻¹) := by rw [Matrix.transpose_mul]
      _ = A := by
          rw [Matrix.mul_nonsing_inv P hP, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  · rintro A B C ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    refine ⟨P * Q, ?_, ?_⟩
    · rw [Matrix.det_mul]; exact hP.mul hQ
    · rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
  · rintro A B hA ⟨P, _, rfl⟩
    refine ⟨isSymm_conj hA P, ⟨A.det * P.det, ?_⟩⟩
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring

/-- Symmetry, parallelogram law, and polarization identity for `symmPair` / `symmQuad`. -/
theorem symmQuad_polarization_and_parallelogram {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (x y : Fin n → K) :
    symmPair A x y = symmPair A y x ∧
    symmQuad A (x + y) + symmQuad A (x - y) = 2 * (symmQuad A x + symmQuad A y) ∧
    symmQuad A (x + y) - symmQuad A (x - y) = 4 * symmPair A x y := by
  refine ⟨hA.dotProduct_mulVec_comm, ?_, ?_⟩
  · rw [symmQuad_add hA, symmQuad_sub hA]; ring
  · rw [symmQuad_add hA, symmQuad_sub hA]; ring

/-- The Householder reflection across `v⊥` for the symmetric bilinear form `A`. -/
@[expose] def householderRefl {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    (if i = j then (1 : K) else 0) - 2 * (symmQuad A v)⁻¹ * v i * A.mulVec v j

private theorem mulVec_householderRefl {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (v x : Fin n → K) :
    (householderRefl A v).mulVec x = x - (2 * (symmQuad A v)⁻¹ * symmPair A v x) • v := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp only [householderRefl, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  have hsum : (∑ j : Fin n, 2 * (symmQuad A v)⁻¹ * v i * A.mulVec v j * x j) =
      2 * (symmQuad A v)⁻¹ * symmPair A v x * v i := by
    have h1 : (∑ j : Fin n, 2 * (symmQuad A v)⁻¹ * v i * A.mulVec v j * x j) =
        2 * (symmQuad A v)⁻¹ * v i * ∑ j : Fin n, A.mulVec v j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j : Fin n, A.mulVec v j * x j = symmPair A v x := by
      rw [show symmPair A v x = symmPair A x v from hA.dotProduct_mulVec_comm, symmPair,
        dotProduct_comm]
      rfl
    rw [h1, h2]
    ring
  rw [hsum]

/-- Complete specification of a Householder reflection: `A`-orthogonality, involution, determinant
`-1`, reflection of `v` to `-v`, and pointwise fixation of `v⊥`. -/
theorem householderRefl_spec {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    {v : Fin n → K} (hv : symmQuad A v ≠ 0) :
    (householderRefl A v).transpose * A * householderRefl A v = A ∧
    (∀ x y : Fin n → K,
      symmPair A ((householderRefl A v).mulVec x) ((householderRefl A v).mulVec y) =
        symmPair A x y) ∧
    householderRefl A v * householderRefl A v = 1 ∧
    (householderRefl A v).det = -1 ∧
    (householderRefl A v).mulVec v = -v ∧
    (∀ w : Fin n → K, symmPair A v w = 0 → (householderRefl A v).mulVec w = w) := by
  have hmv_v : (householderRefl A v).mulVec v = -v := by
    rw [mulVec_householderRefl hA]
    change v - (2 * (symmQuad A v)⁻¹ * symmQuad A v) • v = -v
    rw [mul_assoc, inv_mul_cancel₀ hv, mul_one, two_smul]
    abel
  have hmv_orth : ∀ w : Fin n → K, symmPair A v w = 0 → (householderRefl A v).mulVec w = w := by
    intro w hw
    rw [mulVec_householderRefl hA, hw, mul_zero, zero_smul, sub_zero]
  have hpair : ∀ x y : Fin n → K,
      symmPair A ((householderRefl A v).mulVec x) ((householderRefl A v).mulVec y) =
        symmPair A x y := by
    intro x y
    rw [mulVec_householderRefl hA, mulVec_householderRefl hA, symmPair_sub_left,
      symmPair_sub_right, symmPair_sub_right, symmPair_smul_left, symmPair_smul_right,
      symmPair_smul_left, symmPair_smul_right,
      (symmQuad_polarization_and_parallelogram hA x v).left]
    change symmPair A x y - 2 * (symmQuad A v)⁻¹ * symmPair A v y * symmPair A v x -
        (2 * (symmQuad A v)⁻¹ * symmPair A v x * symmPair A v y -
          2 * (symmQuad A v)⁻¹ * symmPair A v x *
            (2 * (symmQuad A v)⁻¹ * symmPair A v y * symmQuad A v)) = symmPair A x y
    field_simp [hv]
    ring
  have horth_mat : (householderRefl A v).transpose * A * householderRefl A v = A := by
    ext i j
    rw [← symmPair_single ((householderRefl A v).transpose * A * householderRefl A v) i j,
      symmPair_conj, hpair, symmPair_single]
  have hinv : householderRefl A v * householderRefl A v = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, mulVec_householderRefl hA,
      mulVec_householderRefl hA, symmPair_sub_right, symmPair_smul_right]
    change Pi.single j 1 - (2 * (symmQuad A v)⁻¹ * symmPair A v (Pi.single j 1)) • v -
        (2 * (symmQuad A v)⁻¹ * (symmPair A v (Pi.single j 1) -
          2 * (symmQuad A v)⁻¹ * symmPair A v (Pi.single j 1) * symmQuad A v)) • v =
      Pi.single j 1
    have hcoeff : 2 * (symmQuad A v)⁻¹ * (symmPair A v (Pi.single j 1) -
        2 * (symmQuad A v)⁻¹ * symmPair A v (Pi.single j 1) * symmQuad A v) =
        -(2 * (symmQuad A v)⁻¹ * symmPair A v (Pi.single j 1)) := by
      field_simp [hv]; ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hdet : (householderRefl A v).det = -1 := by
    let φ : (Fin n → K) →ₗ[K] K :=
      { toFun := fun x => symmPair A v x
        map_add' := fun x y => symmPair_add_right A v x y
        map_smul' := fun c x => by simp [symmPair_smul_right] }
    let H : Submodule K (Fin n → K) := LinearMap.ker φ
    let bH := Module.finBasis K H
    let eH : (Fin (Module.finrank K H) → K) →ₗ[K] (Fin n → K) :=
      H.subtype.comp bH.equivFun.symm.toLinearMap
    let f : (Unit ⊕ Fin (Module.finrank K H) → K) →ₗ[K] (Fin n → K) :=
      { toFun := fun c => c (Sum.inl ()) • v + eH (fun i => c (Sum.inr i))
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, add_smul]
          have hadd : eH (fun i => c₁ (Sum.inr i) + c₂ (Sum.inr i)) =
              eH (fun i => c₁ (Sum.inr i)) + eH (fun i => c₂ (Sum.inr i)) :=
            eH.map_add (fun i => c₁ (Sum.inr i)) (fun i => c₂ (Sum.inr i))
          rw [hadd]
          abel
        map_smul' := fun r c => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
          have hsm : eH (fun i => r * c (Sum.inr i)) = r • eH (fun i => c (Sum.inr i)) :=
            eH.map_smul r (fun i => c (Sum.inr i))
          rw [hsm, smul_add] }
    have hf_bij : Function.Bijective f := by
      constructor
      · intro c₁ c₂ heq
        have hsub : (c₁ (Sum.inl ()) - c₂ (Sum.inl ())) • v +
            eH (fun i => c₁ (Sum.inr i) - c₂ (Sum.inr i)) = 0 := by
          have h := congrArg (· - f c₂) heq
          simp only [sub_self, f, LinearMap.coe_mk, AddHom.coe_mk] at h
          have he : eH (fun i => c₁ (Sum.inr i) - c₂ (Sum.inr i)) =
              eH (fun i => c₁ (Sum.inr i)) - eH (fun i => c₂ (Sum.inr i)) :=
            eH.map_sub (fun i => c₁ (Sum.inr i)) (fun i => c₂ (Sum.inr i))
          rw [sub_smul, he, ← h]
          abel
        have hφ0 := congrArg φ hsub
        have heH_ker : ∀ w, φ (eH w) = 0 := fun w =>
          (LinearMap.mem_ker.mp (bH.equivFun.symm w).property)
        rw [map_add, map_smul, map_zero, heH_ker, add_zero] at hφ0
        have hφv : φ v = symmQuad A v := rfl
        rw [hφv, smul_eq_mul] at hφ0
        have hinl : c₁ (Sum.inl ()) = c₂ (Sum.inl ()) := by
          rcases mul_eq_zero.mp hφ0 with h0 | h0
          · exact sub_eq_zero.mp h0
          · exact absurd h0 hv
        rw [hinl, sub_self, zero_smul, zero_add] at hsub
        have hinr : (fun i => c₁ (Sum.inr i) - c₂ (Sum.inr i)) = 0 := by
          have h1 : bH.equivFun.symm (fun i => c₁ (Sum.inr i) - c₂ (Sum.inr i)) = 0 :=
            Subtype.ext hsub
          have h2 := congrArg bH.equivFun h1
          rw [LinearEquiv.apply_symm_apply, map_zero] at h2
          exact h2
        ext s
        cases s with
        | inl u => cases u; exact hinl
        | inr i => exact sub_eq_zero.mp (congrFun hinr i)
      · intro x
        let α : K := (symmQuad A v)⁻¹ * symmPair A v x
        let w : Fin n → K := x - α • v
        have hwH : w ∈ H := by
          rw [LinearMap.mem_ker]
          change symmPair A v (x - α • v) = 0
          rw [symmPair_sub_right, symmPair_smul_right]
          change symmPair A v x - ((symmQuad A v)⁻¹ * symmPair A v x) * symmQuad A v = 0
          field_simp [hv]; ring
        let g := bH.equivFun ⟨w, hwH⟩
        refine ⟨Sum.elim (fun _ => α) g, ?_⟩
        change α • v + (bH.equivFun.symm g).val = x
        have hg : (bH.equivFun.symm g : Fin n → K) = w := by
          simp [g]
        rw [hg]
        dsimp only [w]
        abel
    let b := Module.Basis.ofEquivFun (LinearEquiv.ofBijective f hf_bij).symm
    have hb_inl : b (Sum.inl ()) = v := by
      have : f (Pi.single (Sum.inl ()) 1) = v := by
        dsimp only [f, eH, LinearMap.coe_mk, AddHom.coe_mk]
        have hzero : (fun i => (Pi.single (Sum.inl ()) (1 : K) :
            Unit ⊕ Fin (Module.finrank K H) → K) (Sum.inr i)) = 0 := by
          ext i; simp
        rw [hzero, map_zero, add_zero]
        simp
      simpa [b, LinearEquiv.ofBijective_apply] using this
    have hb_inr : ∀ i, b (Sum.inr i) ∈ H := by
      intro i
      have : f (Pi.single (Sum.inr i) 1) = eH (Pi.single i 1) := by
        dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : (Pi.single (Sum.inr i) (1 : K) :
            Unit ⊕ Fin (Module.finrank K H) → K) (Sum.inl ()) = 0 := by simp
        have h2 : (fun j => (Pi.single (Sum.inr i) (1 : K) :
            Unit ⊕ Fin (Module.finrank K H) → K) (Sum.inr j)) = Pi.single i 1 := by
          ext j; by_cases hji : j = i <;> simp [hji]
        rw [h1, zero_smul, zero_add, h2]
      have hmem : eH (Pi.single i 1) ∈ H := (bH.equivFun.symm (Pi.single i 1)).property
      simpa [b, LinearEquiv.ofBijective_apply, this] using hmem
    have hmat : LinearMap.toMatrix b b (householderRefl A v).mulVecLin =
        Matrix.diagonal (Sum.elim (fun _ => (-1 : K)) (fun _ => (1 : K))) := by
      ext t s
      rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply]
      cases s with
      | inl u =>
        cases u
        rw [hb_inl, hmv_v, map_neg]
        have hb0 : b.repr v = Finsupp.single (Sum.inl ()) 1 := by
          rw [← hb_inl, b.repr_self]
        rw [hb0, Finsupp.coe_neg, Pi.neg_apply, Finsupp.single_apply]
        by_cases ht : t = Sum.inl ()
        · subst ht; simp [Matrix.diagonal]
        · simp [ht, Ne.symm ht, Matrix.diagonal]
      | inr i =>
        rw [hmv_orth (b (Sum.inr i)) (LinearMap.mem_ker.mp (hb_inr i)), b.repr_self,
          Finsupp.single_apply]
        by_cases ht : t = Sum.inr i
        · subst ht; simp [Matrix.diagonal]
        · simp [ht, Ne.symm ht, Matrix.diagonal]
    rw [← Matrix.det_mulVecLin, ← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
    simp
  exact ⟨horth_mat, hpair, hinv, hdet, hmv_v, hmv_orth⟩

private theorem householderRefl_mul_conj {K : Type u} [Field K] {n : ℕ}
    {A H : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) {u : Fin n → K}
    (hu : symmQuad A u ≠ 0) :
    (householderRefl A u * H).transpose * A * (householderRefl A u * H) =
      H.transpose * A * H := by
  rw [Matrix.transpose_mul]
  calc H.transpose * (householderRefl A u).transpose * A * (householderRefl A u * H)
      = H.transpose * ((householderRefl A u).transpose * A * householderRefl A u) * H := by
          simp only [Matrix.mul_assoc]
    _ = H.transpose * A * H := by rw [(householderRefl_spec hA hu).1]

private theorem householderRefl_sub_mulVec {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) {u v : Fin n → K}
    (heq : symmQuad A u = symmQuad A v) (hsub : symmQuad A (u - v) ≠ 0) :
    (householderRefl A (u - v)).mulVec u = v := by
  rw [mulVec_householderRefl hA]
  have hpair : 2 * symmPair A (u - v) u = symmQuad A (u - v) := by
    rw [symmPair_sub_left, symmQuad_sub hA,
      (symmQuad_polarization_and_parallelogram hA v u).left, ← heq]
    change 2 * (symmQuad A u - symmPair A u v) = symmQuad A u - 2 * symmPair A u v + symmQuad A u
    ring
  have hcoeff : 2 * (symmQuad A (u - v))⁻¹ * symmPair A (u - v) u = 1 := by
    rw [mul_comm (2 : K), mul_assoc, hpair, inv_mul_cancel₀ hsub]
  rw [hcoeff, one_smul]
  abel

/-- Householder exchange lemma: for `u, v` with `symmQuad A u = symmQuad A v ≠ 0` (`(2 : K) ≠ 0`),
either `householderRefl A (u - v)` maps `u` to `v` or `householderRefl A (u + v)` maps `u` to
`-v`. -/
theorem householderRefl_exchange {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) {u v : Fin n → K}
    (hu : symmQuad A u ≠ 0) (heq : symmQuad A u = symmQuad A v) :
    (symmQuad A (u - v) ≠ 0 ∧ (householderRefl A (u - v)).mulVec u = v) ∨
    (symmQuad A (u + v) ≠ 0 ∧ (householderRefl A (u + v)).mulVec u = -v) := by
  have hsum : symmQuad A (u - v) + symmQuad A (u + v) = 4 * symmQuad A u := by
    rw [symmQuad_sub hA, symmQuad_add hA, ← heq]; ring
  by_cases hsub : symmQuad A (u - v) = 0
  · right
    have hadd : symmQuad A (u + v) ≠ 0 := by
      intro h0
      rw [hsub, h0, add_zero] at hsum
      exact mul_ne_zero (four_ne_zero h2) hu hsum.symm
    refine ⟨hadd, ?_⟩
    rw [show u + v = u - (-v) by abel]
    exact householderRefl_sub_mulVec hA (heq.trans (symmQuad_neg A v).symm)
      (by rwa [sub_neg_eq_add])
  · exact Or.inl ⟨hsub, householderRefl_sub_mulVec hA heq hsub⟩

/-- Orthogonal diagonalization of every symmetric matrix over any field with `(2 : K) ≠ 0`,
bridging Mathlib's `QuadraticForm.equivalent_weightedSumSquares` to matrix congruence. -/
theorem exists_isMatCongruent_diagonal {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) :
    ∃ d : Fin n → K, IsMatCongruent A (Matrix.diagonal d) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let Q : QuadraticForm K (Fin n → K) := (Matrix.toBilin' A).toQuadraticMap
  obtain ⟨w, ⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares Q
  let eqvFin : Fin n ≃ Fin (Module.finrank K (Fin n → K)) :=
    finCongr (Module.finrank_fin_fun K).symm
  let d : Fin n → K := fun i => w (eqvFin i)
  let eqvFun : (Fin n → K) ≃ₗ[K] (Fin (Module.finrank K (Fin n → K)) → K) :=
    LinearEquiv.funCongrLeft K K eqvFin.symm
  let L : (Fin n → K) ≃ₗ[K] (Fin n → K) := eqvFun.trans e.symm.toLinearEquiv
  let P : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' L.toLinearMap
  have hP_det : IsUnit P.det := by
    have hmul : P * LinearMap.toMatrix' L.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_mul]
      have hcomp : L.toLinearMap * L.symm.toLinearMap = 1 := by
        ext x; simp
      rw [hcomp, LinearMap.toMatrix'_one]
    have hd : P.det * (LinearMap.toMatrix' L.symm.toLinearMap).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨_, hd⟩
  refine ⟨d, P, hP_det, ?_⟩
  refine symm_eq_of_symmQuad_eq h2 (isSymm_conj hA P) (Matrix.isSymm_diagonal d) fun x => ?_
  rw [symmQuad_conj]
  have hPx : P.mulVec x = L x := by
    rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
    rfl
  rw [hPx]
  have hQ_apply : ∀ z : Fin n → K, Q z = symmQuad A z := fun z => by
    simp [Q, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply', symmQuad, symmPair]
  rw [← hQ_apply]
  have hiso : Q (L x) = QuadraticMap.weightedSumSquares K w (eqvFun x) :=
    e.symm.map_app (eqvFun x)
  rw [hiso, QuadraticMap.weightedSumSquares_apply]
  have hsum_eq : ∑ i : Fin (Module.finrank K (Fin n → K)),
      w i • (eqvFun x i * eqvFun x i) = ∑ j : Fin n, d j * (x j * x j) := by
    rw [← Equiv.sum_comp eqvFin]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [d, eqvFun, smul_eq_mul]
  rw [hsum_eq]
  simp only [symmQuad, symmPair, Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem diag_entries_ne_zero_of_isMatCongruent {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hAdet : IsUnit A.det)
    {d : Fin n → K} (hcong : IsMatCongruent A (Matrix.diagonal d)) :
    ∀ i : Fin n, d i ≠ 0 := by
  rcases hcong with ⟨P, hP, hPeq⟩
  have hdet : (Matrix.diagonal d).det ≠ 0 := by
    rw [← hPeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hP.ne_zero hAdet.ne_zero) hP.ne_zero
  rw [Matrix.det_diagonal] at hdet
  exact fun i hi => hdet (Finset.prod_eq_zero (Finset.mem_univ i) hi)

/-- Block-diagonal sum `C ⊕ A` reindexed along `finSumFinEquiv.symm`. -/
@[expose] def matBlockDiag {K : Type u} [Field K] {m n : ℕ}
    (C : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (m + n)) (Fin (m + n)) K :=
  (Matrix.fromBlocks C 0 0 A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private theorem matBlockDiag_isSymm {K : Type u} [Field K] {m n : ℕ}
    {C : Matrix (Fin m) (Fin m) K} {A : Matrix (Fin n) (Fin n) K}
    (hC : C.IsSymm) (hA : A.IsSymm) :
    (matBlockDiag C A).IsSymm := by
  simp only [matBlockDiag, Matrix.IsSymm, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, hC.eq, hA.eq]

private theorem matBlockDiag_det {K : Type u} [Field K] {m n : ℕ}
    (C : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin n) (Fin n) K) :
    (matBlockDiag C A).det = C.det * A.det := by
  rw [matBlockDiag, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]

private theorem matBlockDiag_mul {K : Type u} [Field K] {m n : ℕ}
    (C₁ C₂ : Matrix (Fin m) (Fin m) K) (A₁ A₂ : Matrix (Fin n) (Fin n) K) :
    matBlockDiag C₁ A₁ * matBlockDiag C₂ A₂ = matBlockDiag (C₁ * C₂) (A₁ * A₂) := by
  simp only [matBlockDiag, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private theorem matBlockDiag_transpose {K : Type u} [Field K] {m n : ℕ}
    (C : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin n) (Fin n) K) :
    (matBlockDiag C A).transpose = matBlockDiag C.transpose A.transpose := by
  simp only [matBlockDiag, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero]

private theorem matBlockDiag_congr {K : Type u} [Field K] {m n : ℕ}
    {C₁ C₂ : Matrix (Fin m) (Fin m) K} {A₁ A₂ : Matrix (Fin n) (Fin n) K}
    (hC : IsMatCongruent C₁ C₂) (hA : IsMatCongruent A₁ A₂) :
    IsMatCongruent (matBlockDiag C₁ A₁) (matBlockDiag C₂ A₂) := by
  rcases hC with ⟨P, hP, rfl⟩
  rcases hA with ⟨Q, hQ, rfl⟩
  refine ⟨matBlockDiag P Q, ?_, ?_⟩
  · rw [matBlockDiag_det]; exact hP.mul hQ
  · rw [matBlockDiag_transpose, matBlockDiag_mul, matBlockDiag_mul]

private theorem witt_cancellation_one {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {α : K} (hα : α ≠ 0) {A B : Matrix (Fin n) (Fin n) K}
    (hA : A.IsSymm)
    (hcong : IsMatCongruent (matBlockDiag (Matrix.diagonal ![α]) A)
      (matBlockDiag (Matrix.diagonal ![α]) B)) :
    IsMatCongruent A B := by
  rcases hcong with ⟨P, hPdet, hPeq⟩
  set M₁ := matBlockDiag (Matrix.diagonal ![α]) A
  set M₂ := matBlockDiag (Matrix.diagonal ![α]) B
  have hM₁_symm : M₁.IsSymm := matBlockDiag_isSymm (Matrix.isSymm_diagonal _) hA
  let z0 : Fin (1 + n) := ⟨0, Nat.zero_lt_of_lt (Nat.lt_add_of_pos_left Nat.zero_lt_one)⟩
  let e₀ : Fin (1 + n) → K := Pi.single z0 1
  let u : Fin (1 + n) → K := P.mulVec e₀
  have hsym0 : finSumFinEquiv.symm z0 = Sum.inl 0 := by
    apply finSumFinEquiv.injective; apply Fin.ext; simp [z0]
  have hsymAdd : ∀ j : Fin n, finSumFinEquiv.symm (Fin.natAdd 1 j) = Sum.inr j := by
    intro j; apply finSumFinEquiv.injective; apply Fin.ext; simp
  have hQ_e₀ : symmQuad M₁ e₀ = α := by
    rw [symmQuad, symmPair_single]
    simp only [M₁, matBlockDiag, Matrix.submatrix_apply, hsym0, Matrix.fromBlocks_apply₁₁,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
  have hQ_u : symmQuad M₁ u = α := by
    dsimp only [u]
    rw [← symmQuad_conj, hPeq, symmQuad, symmPair_single]
    simp only [M₂, matBlockDiag, Matrix.submatrix_apply, hsym0, Matrix.fromBlocks_apply₁₁,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
  have hex := householderRefl_exchange h2 hM₁_symm (hQ_u.symm ▸ hα) (hQ_u.trans hQ_e₀.symm)
  have hQ_exists : ∃ Q : Matrix (Fin (1 + n)) (Fin (1 + n)) K,
      IsUnit Q.det ∧ Q.transpose * M₁ * Q = M₂ ∧ Q.mulVec e₀ = e₀ := by
    rcases hex with ⟨hsub, hmv⟩ | ⟨hadd, hmv⟩
    · have hspec := householderRefl_spec hM₁_symm hsub
      let R := householderRefl M₁ (u - e₀)
      refine ⟨R * P, ?_, ?_, ?_⟩
      · rw [Matrix.det_mul, hspec.right.right.right.left]
        exact (isUnit_one.neg).mul hPdet
      · exact (householderRefl_mul_conj hM₁_symm hsub).trans hPeq
      · rw [← Matrix.mulVec_mulVec]; exact hmv
    · have hspec := householderRefl_spec hM₁_symm hadd
      let R := -(householderRefl M₁ (u + e₀))
      refine ⟨R * P, ?_, ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, hspec.right.right.right.left]
        have h1 : IsUnit ((-1 : K) ^ (1 + n)) := (isUnit_one.neg).pow _
        exact (h1.mul isUnit_one.neg).mul hPdet
      · dsimp only [R]
        simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg]
        exact (householderRefl_mul_conj hM₁_symm hadd).trans hPeq
      · dsimp only [R]
        rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, hmv, neg_neg]
  obtain ⟨Q, hQdet, hQeq, hQe₀⟩ := hQ_exists
  have hcol0 : ∀ i : Fin (1 + n), Q i z0 = if i = z0 then 1 else 0 := by
    intro i
    have hi := congrFun hQe₀ i
    simpa [e₀, Matrix.mulVec_single, Pi.single_apply, eq_comm] using hi
  have hrow0 : ∀ j : Fin n, Q z0 (Fin.natAdd 1 j) = 0 := by
    intro j
    have h0j : M₂ z0 (Fin.natAdd 1 j) = 0 := by
      simp only [M₂, matBlockDiag, Matrix.submatrix_apply, hsym0, hsymAdd,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    rw [← hQeq, ← symmPair_single (Q.transpose * M₁ * Q) z0 (Fin.natAdd 1 j),
      symmPair_conj] at h0j
    have hpair_e₀ : symmPair M₁ (Q.mulVec (Pi.single z0 1))
        (Q.mulVec (Pi.single (Fin.natAdd 1 j) 1)) = α * Q z0 (Fin.natAdd 1 j) := by
      change symmPair M₁ (Q.mulVec e₀) (Q.mulVec (Pi.single (Fin.natAdd 1 j) 1)) = _
      rw [hQe₀, symmPair, single_dotProduct, one_mul, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single z0]
      · simp only [M₁, matBlockDiag, Matrix.submatrix_apply, hsym0, Matrix.fromBlocks_apply₁₁,
          Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.mulVec_single, Pi.smul_apply,
          Matrix.col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one]
      · intro k _ hk
        have hMk : M₁ z0 k = 0 := by
          have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
          simp only [M₁, matBlockDiag, Matrix.submatrix_apply]
          have hsymk : finSumFinEquiv.symm k = Sum.inr ⟨k.val - 1, by omega⟩ := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
          rw [hsym0, hsymk]; simp
        rw [hMk, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpair_e₀] at h0j
    exact (mul_eq_zero.mp h0j).resolve_left hα
  let Q' : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => Q (Fin.natAdd 1 i) (Fin.natAdd 1 j)
  have hQ_eq_block : Q = matBlockDiag (1 : Matrix (Fin 1) (Fin 1) K) Q' := by
    ext i j
    by_cases hi : i.val = 0
    · have hi0 : i = z0 := Fin.ext hi
      rw [hi0]
      by_cases hj : j.val = 0
      · have hj0 : j = z0 := Fin.ext hj
        rw [hj0, hcol0]
        simp only [↓reduceIte, matBlockDiag, Matrix.submatrix_apply, hsym0,
          Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq]
      · have hj' : j = Fin.natAdd 1 ⟨j.val - 1, by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [hj', hrow0]
        simp only [matBlockDiag, Matrix.submatrix_apply, hsym0, hsymAdd,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · have hi' : i = Fin.natAdd 1 ⟨i.val - 1, by omega⟩ := by
        apply Fin.ext; simp; omega
      by_cases hj : j.val = 0
      · have hj0 : j = z0 := Fin.ext hj
        rw [hi', hj0, hcol0]
        have hne : Fin.natAdd 1 (⟨i.val - 1, by omega⟩ : Fin n) ≠ z0 := by
          intro h; have := congrArg Fin.val h; simp [z0] at this
        simp only [hne, ↓reduceIte, matBlockDiag, Matrix.submatrix_apply, hsym0, hsymAdd,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      · have hj' : j = Fin.natAdd 1 ⟨j.val - 1, by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [hi', hj']
        simp only [matBlockDiag, Matrix.submatrix_apply, hsymAdd, Matrix.fromBlocks_apply₂₂, Q',
          Matrix.of_apply]
  have hQ'_det : IsUnit Q'.det := by
    rw [hQ_eq_block, matBlockDiag_det, Matrix.det_one, one_mul] at hQdet
    exact hQdet
  refine ⟨Q', hQ'_det, ?_⟩
  rw [hQ_eq_block, matBlockDiag_transpose, Matrix.transpose_one] at hQeq
  dsimp only [M₁, M₂] at hQeq
  rw [matBlockDiag_mul, matBlockDiag_mul] at hQeq
  ext i j
  have hij := congrFun (congrFun hQeq (Fin.natAdd 1 i)) (Fin.natAdd 1 j)
  simpa [matBlockDiag, hsymAdd] using hij

/-- **E. Witt's (1937) Cancellation Theorem** (block-diagonal form, allowing singular `A, B`):
if `C` is symmetric and nondegenerate and `C ⊕ A ≅ C ⊕ B`, then `A ≅ B`. -/
theorem witt_cancellation {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {m n : ℕ}
    {C : Matrix (Fin m) (Fin m) K} {A B : Matrix (Fin n) (Fin n) K}
    (hC : C.IsSymm) (hCdet : IsUnit C.det) (hA : A.IsSymm) (hB : B.IsSymm)
    (hcong : IsMatCongruent (matBlockDiag C A) (matBlockDiag C B)) :
    IsMatCongruent A B := by
  obtain ⟨d, hCd⟩ := exists_isMatCongruent_diagonal h2 hC
  have hC_det_d := diag_entries_ne_zero_of_isMatCongruent hCdet hCd
  have hdiag_cong : IsMatCongruent (matBlockDiag (Matrix.diagonal d) A)
      (matBlockDiag (Matrix.diagonal d) B) := by
    have h1 := matBlockDiag_congr hCd (isMatCongruent_equiv_and_det.left A)
    have h2' := matBlockDiag_congr hCd (isMatCongruent_equiv_and_det.left B)
    exact isMatCongruent_equiv_and_det.right.right.left
      (isMatCongruent_equiv_and_det.right.left h1)
      (isMatCongruent_equiv_and_det.right.right.left hcong h2')
  clear hC hCdet hCd hcong C
  induction m with
  | zero =>
    rcases hdiag_cong with ⟨P, hP, hPeq⟩
    let e : Fin (0 + n) ≃ Fin n := finCongr (Nat.zero_add n)
    have hsym : ∀ k : Fin n, finSumFinEquiv.symm (e.symm k) = Sum.inr k := by
      intro k; apply finSumFinEquiv.injective; apply Fin.ext; simp [e]
    have hAeq : (matBlockDiag (Matrix.diagonal d) A).submatrix e.symm e.symm = A := by
      ext i j; simp [matBlockDiag, hsym]
    have hBeq : (matBlockDiag (Matrix.diagonal d) B).submatrix e.symm e.symm = B := by
      ext i j; simp [matBlockDiag, hsym]
    refine ⟨P.submatrix e.symm e.symm, by rwa [Matrix.det_submatrix_equiv_self], ?_⟩
    rw [← hB.eq, ← hBeq]
    conv_rhs => rw [Matrix.transpose_submatrix, matBlockDiag_transpose, Matrix.diagonal_transpose,
      hB.eq]
    rw [← hAeq, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      hPeq]
  | succ m ih =>
    let d_tail : Fin m → K := fun i => d i.succ
    let eAssoc : Fin ((m + 1) + n) ≃ Fin (1 + (m + n)) :=
      finCongr (by omega)
    have hreidx : ∀ X : Matrix (Fin n) (Fin n) K,
        (matBlockDiag (Matrix.diagonal d) X).submatrix eAssoc.symm eAssoc.symm =
          matBlockDiag (Matrix.diagonal ![d 0]) (matBlockDiag (Matrix.diagonal d_tail) X) := by
      intro X
      ext i j
      simp only [matBlockDiag, Matrix.submatrix_apply]
      by_cases hi0 : i.val = 0
      · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi']
        have h1 : finSumFinEquiv.symm (eAssoc.symm (⟨0, by omega⟩ : Fin (1 + (m + n)))) =
            Sum.inl 0 := by
          apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]
        have h2' : finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (1 + (m + n))) = Sum.inl 0 := by
          apply finSumFinEquiv.injective; apply Fin.ext; simp
        rw [h1, h2']
        by_cases hj0 : j.val = 0
        · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj', h1, h2']; simp
        · have hj_r : finSumFinEquiv.symm j = Sum.inr ⟨j.val - 1, by omega⟩ := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
          rw [hj_r]
          by_cases hjm : j.val - 1 < m
          · have hj_l : finSumFinEquiv.symm (eAssoc.symm j) =
                Sum.inl (Fin.succ ⟨j.val - 1, hjm⟩) := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]; omega
            rw [hj_l]; simp [Matrix.diagonal]
          · have hj_l : finSumFinEquiv.symm (eAssoc.symm j) =
                Sum.inr ⟨j.val - 1 - m, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]; omega
            rw [hj_l]; simp
      · have hi_r : finSumFinEquiv.symm i = Sum.inr ⟨i.val - 1, by omega⟩ := by
          apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
        rw [hi_r]
        by_cases hj0 : j.val = 0
        · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj']
          have h1 : finSumFinEquiv.symm (eAssoc.symm (⟨0, by omega⟩ : Fin (1 + (m + n)))) =
              Sum.inl 0 := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]
          have h2' : finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (1 + (m + n))) = Sum.inl 0 := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp
          rw [h1, h2']
          by_cases him : i.val - 1 < m
          · have hi_l : finSumFinEquiv.symm (eAssoc.symm i) =
                Sum.inl (Fin.succ ⟨i.val - 1, him⟩) := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]; omega
            rw [hi_l]; simp [Matrix.diagonal]
          · have hi_l : finSumFinEquiv.symm (eAssoc.symm i) =
                Sum.inr ⟨i.val - 1 - m, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]; omega
            rw [hi_l]; simp
        · have hj_r : finSumFinEquiv.symm j = Sum.inr ⟨j.val - 1, by omega⟩ := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
          rw [hj_r, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply]
          by_cases him : i.val - 1 < m <;> by_cases hjm : j.val - 1 < m
          · have hi_l : finSumFinEquiv.symm (eAssoc.symm i) =
                Sum.inl (Fin.succ ⟨i.val - 1, him⟩) := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]; omega
            have hj_l : finSumFinEquiv.symm (eAssoc.symm j) =
                Sum.inl (Fin.succ ⟨j.val - 1, hjm⟩) := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]; omega
            have hi_in : finSumFinEquiv.symm (⟨i.val - 1, by omega⟩ : Fin (m + n)) =
                Sum.inl ⟨i.val - 1, him⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp
            have hj_in : finSumFinEquiv.symm (⟨j.val - 1, by omega⟩ : Fin (m + n)) =
                Sum.inl ⟨j.val - 1, hjm⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp
            rw [hi_l, hj_l, hi_in, hj_in]
            simp [Matrix.diagonal, d_tail]
          · have hi_l : finSumFinEquiv.symm (eAssoc.symm i) =
                Sum.inl (Fin.succ ⟨i.val - 1, him⟩) := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]; omega
            have hj_l : finSumFinEquiv.symm (eAssoc.symm j) =
                Sum.inr ⟨j.val - 1 - m, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]; omega
            have hi_in : finSumFinEquiv.symm (⟨i.val - 1, by omega⟩ : Fin (m + n)) =
                Sum.inl ⟨i.val - 1, him⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp
            have hj_in : finSumFinEquiv.symm (⟨j.val - 1, by omega⟩ : Fin (m + n)) =
                Sum.inr ⟨j.val - 1 - m, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
            rw [hi_l, hj_l, hi_in, hj_in]; simp
          · have hi_l : finSumFinEquiv.symm (eAssoc.symm i) =
                Sum.inr ⟨i.val - 1 - m, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]; omega
            have hj_l : finSumFinEquiv.symm (eAssoc.symm j) =
                Sum.inl (Fin.succ ⟨j.val - 1, hjm⟩) := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]; omega
            have hi_in : finSumFinEquiv.symm (⟨i.val - 1, by omega⟩ : Fin (m + n)) =
                Sum.inr ⟨i.val - 1 - m, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
            have hj_in : finSumFinEquiv.symm (⟨j.val - 1, by omega⟩ : Fin (m + n)) =
                Sum.inl ⟨j.val - 1, hjm⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp
            rw [hi_l, hj_l, hi_in, hj_in]; simp
          · have hi_l : finSumFinEquiv.symm (eAssoc.symm i) =
                Sum.inr ⟨i.val - 1 - m, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]; omega
            have hj_l : finSumFinEquiv.symm (eAssoc.symm j) =
                Sum.inr ⟨j.val - 1 - m, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eAssoc]; omega
            have hi_in : finSumFinEquiv.symm (⟨i.val - 1, by omega⟩ : Fin (m + n)) =
                Sum.inr ⟨i.val - 1 - m, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
            have hj_in : finSumFinEquiv.symm (⟨j.val - 1, by omega⟩ : Fin (m + n)) =
                Sum.inr ⟨j.val - 1 - m, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
            rw [hi_l, hj_l, hi_in, hj_in]; simp
    have hstep_cong : IsMatCongruent
        (matBlockDiag (Matrix.diagonal ![d 0]) (matBlockDiag (Matrix.diagonal d_tail) A))
        (matBlockDiag (Matrix.diagonal ![d 0]) (matBlockDiag (Matrix.diagonal d_tail) B)) := by
      rw [← hreidx A, ← hreidx B]
      rcases hdiag_cong with ⟨P, hP, hPeq⟩
      refine ⟨P.submatrix eAssoc.symm eAssoc.symm, by rwa [Matrix.det_submatrix_equiv_self], ?_⟩
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        hPeq]
    have htail := witt_cancellation_one h2 (hC_det_d 0)
      (matBlockDiag_isSymm (Matrix.isSymm_diagonal d_tail) hA) hstep_cong
    exact ih (d := d_tail) (fun i => hC_det_d i.succ) htail

/-- **E. Witt's (1937) Cancellation Theorem** (`Matrix.fromBlocks` form). -/
theorem witt_cancellation_fromBlocks {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {m n : ℕ}
    {C : Matrix (Fin m) (Fin m) K} {A B : Matrix (Fin n) (Fin n) K}
    (hC : C.IsSymm) (hCdet : IsUnit C.det) (hA : A.IsSymm) (hB : B.IsSymm)
    (hcong : ∃ P : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K,
      IsUnit P.det ∧ P.transpose * Matrix.fromBlocks C 0 0 A * P = Matrix.fromBlocks C 0 0 B) :
    IsMatCongruent A B := by
  refine witt_cancellation h2 hC hCdet hA hB ?_
  rcases hcong with ⟨P, hP, hPeq⟩
  refine ⟨P.submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    by rwa [Matrix.det_submatrix_equiv_self], ?_⟩
  simp only [matBlockDiag, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hPeq]

/-! #### Orthogonal complement and Witt's isometric extension theorem -/

private def orthCompl {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (U : Submodule K (Fin n → K)) :
    Submodule K (Fin n → K) where
  carrier := {v | ∀ x ∈ U, symmPair A v x = 0}
  add_mem' ha hb x hx := by rw [symmPair_add_left, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := symmPair_zero_left A x
  smul_mem' c v hv x hx := by rw [symmPair_smul_left, hv x hx, mul_zero]

private theorem finrank_orthCompl {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (U : Submodule K (Fin n → K)) :
    Module.finrank K (orthCompl A U) + Module.finrank K U = n := by
  let ψ : (Fin n → K) →ₗ[K] Module.Dual K U :=
    { toFun := fun v =>
        { toFun := fun x => symmPair A v x.val
          map_add' := fun x y => symmPair_add_right A v x.val y.val
          map_smul' := fun c x => by simp [symmPair_smul_right] }
      map_add' := fun v₁ v₂ => by ext x; exact symmPair_add_left A v₁ v₂ x.val
      map_smul' := fun c v => by ext x; simp [symmPair_smul_left] }
  have hker : LinearMap.ker ψ = orthCompl A U := by
    ext v
    simp only [LinearMap.mem_ker, orthCompl, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.ext_iff, LinearMap.zero_apply]
    constructor
    · intro h x hx; exact h ⟨x, hx⟩
    · intro h x; exact h x.val x.property
  have hsurj : Function.Surjective ψ := by
    intro φ
    obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend (p := U) φ
    let w : Fin n → K := fun i => Φ (Pi.single i 1)
    let v : Fin n → K := A⁻¹.mulVec w
    refine ⟨v, ?_⟩
    ext ⟨x, hx⟩
    have hΦx : Φ x = dotProduct w x := by
      have hx_sum : x = ∑ i : Fin n, x i • Pi.single i (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx_sum]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, w]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hAv : A.mulVec v = w := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]
    have hpair : symmPair A v x = dotProduct w x := by
      rw [show symmPair A v x = symmPair A x v from hA.dotProduct_mulVec_comm, symmPair, hAv,
        dotProduct_comm]
    have hres : Φ x = φ ⟨x, hx⟩ := by
      have := LinearMap.ext_iff.mp hΦ ⟨x, hx⟩
      simpa using this
    change symmPair A v x = φ ⟨x, hx⟩
    rw [hpair, ← hΦx, hres]
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
    Module.finrank_fin_fun, add_comm] at hrn
  exact hrn

private theorem orthCompl_orthCompl {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (U : Submodule K (Fin n → K)) :
    orthCompl A (orthCompl A U) = U := by
  have hle : U ≤ orthCompl A (orthCompl A U) := by
    intro x hx v hv
    exact hA.dotProduct_mulVec_comm.trans (hv x hx)
  have hdim1 := finrank_orthCompl hA hAdet U
  have hdim2 := finrank_orthCompl hA hAdet (orthCompl A U)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- **E. Witt's (1937) Isometric Extension Theorem**: every injective isometry from an arbitrary
(possibly degenerate or totally isotropic) subspace `U` into `(Fin n → K, A)` extends to an
orthogonal matrix `P` (`Pᵀ A P = A`). -/
theorem witt_isometric_extension {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (U : Submodule K (Fin n → K)) (f : U →ₗ[K] (Fin n → K)) (hf_inj : Function.Injective f)
    (hf_iso : ∀ x y : U, symmPair A (f x) (f y) = symmPair A x.val y.val) :
    ∃ P : Matrix (Fin n) (Fin n) K,
      IsUnit P.det ∧ P.transpose * A * P = A ∧ ∀ x : U, P.mulVec x.val = f x := by
  suffices hmain : ∀ s : ℕ, ∀ (U : Submodule K (Fin n → K)) (f : U →ₗ[K] (Fin n → K)),
      Function.Injective f →
      (∀ x y : U, symmPair A (f x) (f y) = symmPair A x.val y.val) →
      Module.finrank K (U ⊓ orthCompl A U : Submodule K (Fin n → K)) ≤ s →
      ∃ P : Matrix (Fin n) (Fin n) K,
        IsUnit P.det ∧ P.transpose * A * P = A ∧ ∀ x : U, P.mulVec x.val = f x by
    exact hmain _ U f hf_inj hf_iso le_rfl
  intro s
  induction s with
  | zero =>
    intro U f hf_inj hf_iso hrad0
    have hrad_bot : U ⊓ orthCompl A U = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hrad0)
    let V : Submodule K (Fin n → K) := LinearMap.range f
    have hV_dim : Module.finrank K V = Module.finrank K U :=
      LinearMap.finrank_range_of_inj hf_inj
    have hV_rad : V ⊓ orthCompl A V = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y ⟨hyV, hyP⟩
      obtain ⟨x, rfl⟩ := hyV
      have hxP : x.val ∈ orthCompl A U := by
        intro z hz
        rw [← hf_iso x ⟨z, hz⟩]
        exact hyP (f ⟨z, hz⟩) ⟨⟨z, hz⟩, rfl⟩
      have hx0 : x.val = 0 := by
        have : x.val ∈ U ⊓ orthCompl A U := ⟨x.property, hxP⟩
        rwa [hrad_bot, Submodule.mem_bot] at this
      have : x = 0 := Subtype.ext hx0
      rw [this, map_zero]
    set m := Module.finrank K U
    set k := Module.finrank K (orthCompl A U)
    have hmk : m + k = n := by
      have := finrank_orthCompl hA hAdet U; omega
    have hV_perp_dim : Module.finrank K (orthCompl A V) = k := by
      have := finrank_orthCompl hA hAdet V; omega
    let bU : Module.Basis (Fin m) K U := Module.finBasis K U
    let bUP : Module.Basis (Fin k) K (orthCompl A U) := Module.finBasis K (orthCompl A U)
    let bVP : Module.Basis (Fin k) K (orthCompl A V) :=
      (Module.finBasis K (orthCompl A V)).reindex (finCongr hV_perp_dim)
    have hU_sup : U ⊔ orthCompl A U = ⊤ := by
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq U (orthCompl A U)
      rw [hrad_bot, finrank_bot, add_zero] at hdim
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    have hV_sup : V ⊔ orthCompl A V = ⊤ := by
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq V (orthCompl A V)
      rw [hV_rad, finrank_bot, add_zero] at hdim
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    let E₁ : Matrix (Fin n) (Fin (m + k)) K :=
      Matrix.of fun i j =>
        match finSumFinEquiv.symm j with
        | Sum.inl r => (bU r).val i
        | Sum.inr r => (bUP r).val i
    let E₂ : Matrix (Fin n) (Fin (m + k)) K :=
      Matrix.of fun i j =>
        match finSumFinEquiv.symm j with
        | Sum.inl r => f (bU r) i
        | Sum.inr r => (bVP r).val i
    let eFin : Fin (m + k) ≃ Fin n := finCongr hmk
    let E₁' : Matrix (Fin n) (Fin n) K := E₁.submatrix id eFin.symm
    let E₂' : Matrix (Fin n) (Fin n) K := E₂.submatrix id eFin.symm
    have hE₁_inj : ∀ c : Fin (m + k) → K, E₁.mulVec c = 0 → c = 0 := by
      intro c hc
      let uVec : Fin n → K := ∑ r : Fin m, c (finSumFinEquiv (Sum.inl r)) • (bU r).val
      let pVec : Fin n → K := ∑ r : Fin k, c (finSumFinEquiv (Sum.inr r)) • (bUP r).val
      have hu_mem : uVec ∈ U := Submodule.sum_mem _ fun r _ => U.smul_mem _ (bU r).property
      have hp_mem : pVec ∈ orthCompl A U :=
        Submodule.sum_mem _ fun r _ => (orthCompl A U).smul_mem _ (bUP r).property
      have hsum_eq : uVec + pVec = E₁.mulVec c := by
        ext i
        simp only [uVec, pVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, E₁, Matrix.of_apply]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply]
        congr 1 <;> refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      have hu0 : uVec = 0 := by
        have hmem : uVec ∈ U ⊓ orthCompl A U :=
          ⟨hu_mem, by
            have heq : uVec = -pVec := eq_neg_of_add_eq_zero_left (hsum_eq.trans hc)
            rw [heq]; exact (orthCompl A U).neg_mem hp_mem⟩
        rwa [hrad_bot, Submodule.mem_bot] at hmem
      have hp0 : pVec = 0 := by
        have : uVec + pVec = 0 := hsum_eq.trans hc
        rw [hu0, zero_add] at this; exact this
      have hcL : ∀ r : Fin m, c (finSumFinEquiv (Sum.inl r)) = 0 := by
        have hlin : ∑ r : Fin m, c (finSumFinEquiv (Sum.inl r)) • bU r = 0 :=
          Subtype.ext (by simpa [uVec] using hu0)
        intro r
        have := congrArg (fun z => bU.repr z r) hlin
        simpa [map_sum, map_smul, Finsupp.single_apply] using this
      have hcR : ∀ r : Fin k, c (finSumFinEquiv (Sum.inr r)) = 0 := by
        have hlin : ∑ r : Fin k, c (finSumFinEquiv (Sum.inr r)) • bUP r = 0 :=
          Subtype.ext (by simpa [pVec] using hp0)
        intro r
        have := congrArg (fun z => bUP.repr z r) hlin
        simpa [map_sum, map_smul, Finsupp.single_apply] using this
      ext j
      cases hj : finSumFinEquiv.symm j with
      | inl r =>
        have : j = finSumFinEquiv (Sum.inl r) := by rw [← hj, Equiv.apply_symm_apply]
        rw [this]; exact hcL r
      | inr r =>
        have : j = finSumFinEquiv (Sum.inr r) := by rw [← hj, Equiv.apply_symm_apply]
        rw [this]; exact hcR r
    have hE₂_inj : ∀ c : Fin (m + k) → K, E₂.mulVec c = 0 → c = 0 := by
      intro c hc
      let vVec : Fin n → K := ∑ r : Fin m, c (finSumFinEquiv (Sum.inl r)) • f (bU r)
      let pVec : Fin n → K := ∑ r : Fin k, c (finSumFinEquiv (Sum.inr r)) • (bVP r).val
      have hv_mem : vVec ∈ V :=
        Submodule.sum_mem _ fun r _ => V.smul_mem _ ⟨bU r, rfl⟩
      have hp_mem : pVec ∈ orthCompl A V :=
        Submodule.sum_mem _ fun r _ => (orthCompl A V).smul_mem _ (bVP r).property
      have hsum_eq : vVec + pVec = E₂.mulVec c := by
        ext i
        simp only [vVec, pVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, E₂, Matrix.of_apply]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply]
        congr 1 <;> refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      have hv0 : vVec = 0 := by
        have hmem : vVec ∈ V ⊓ orthCompl A V :=
          ⟨hv_mem, by
            have heq : vVec = -pVec := eq_neg_of_add_eq_zero_left (hsum_eq.trans hc)
            rw [heq]; exact (orthCompl A V).neg_mem hp_mem⟩
        rwa [hV_rad, Submodule.mem_bot] at hmem
      have hp0 : pVec = 0 := by
        have : vVec + pVec = 0 := hsum_eq.trans hc
        rw [hv0, zero_add] at this; exact this
      have hcL : ∀ r : Fin m, c (finSumFinEquiv (Sum.inl r)) = 0 := by
        have hlin_f : f (∑ r : Fin m, c (finSumFinEquiv (Sum.inl r)) • bU r) = 0 := by
          simpa [vVec, map_sum, map_smul] using hv0
        have hlin : ∑ r : Fin m, c (finSumFinEquiv (Sum.inl r)) • bU r = 0 :=
          hf_inj (hlin_f.trans (map_zero f).symm)
        intro r
        have := congrArg (fun z => bU.repr z r) hlin
        simpa [map_sum, map_smul, Finsupp.single_apply] using this
      have hcR : ∀ r : Fin k, c (finSumFinEquiv (Sum.inr r)) = 0 := by
        have hlin : ∑ r : Fin k, c (finSumFinEquiv (Sum.inr r)) • bVP r = 0 :=
          Subtype.ext (by simpa [pVec] using hp0)
        intro r
        have := congrArg (fun z => bVP.repr z r) hlin
        simpa [map_sum, map_smul, Finsupp.single_apply] using this
      ext j
      cases hj : finSumFinEquiv.symm j with
      | inl r =>
        have : j = finSumFinEquiv (Sum.inl r) := by rw [← hj, Equiv.apply_symm_apply]
        rw [this]; exact hcL r
      | inr r =>
        have : j = finSumFinEquiv (Sum.inr r) := by rw [← hj, Equiv.apply_symm_apply]
        rw [this]; exact hcR r
    have hE₁'_det : IsUnit E₁'.det := by
      rw [isUnit_iff_ne_zero]
      intro hdet0
      obtain ⟨x, hx, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have h0 : E₁.mulVec (x ∘ eFin) = 0 := by
        ext i
        have hi := congrFun hmul i
        simpa [E₁', Matrix.mulVec, dotProduct, ← Equiv.sum_comp eFin.symm] using hi
      have := hE₁_inj _ h0
      exact hx (funext fun j => by simpa using congrFun this (eFin.symm j))
    have hE₂'_det : IsUnit E₂'.det := by
      rw [isUnit_iff_ne_zero]
      intro hdet0
      obtain ⟨x, hx, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have h0 : E₂.mulVec (x ∘ eFin) = 0 := by
        ext i
        have hi := congrFun hmul i
        simpa [E₂', Matrix.mulVec, dotProduct, ← Equiv.sum_comp eFin.symm] using hi
      have := hE₂_inj _ h0
      exact hx (funext fun j => by simpa using congrFun this (eFin.symm j))
    let C : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => symmPair A (bU i).val (bU j).val
    let D₁ : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => symmPair A (bUP i).val (bUP j).val
    let D₂ : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => symmPair A (bVP i).val (bVP j).val
    have hE₁_block : E₁.transpose * A * E₁ = matBlockDiag C D₁ := by
      ext i j
      rw [← symmPair_single (E₁.transpose * A * E₁) i j, symmPair_conj]
      have hcol : ∀ t : Fin (m + k), E₁.mulVec (Pi.single t 1) =
          match finSumFinEquiv.symm t with
          | Sum.inl r => (bU r).val
          | Sum.inr r => (bUP r).val := by
        intro t; ext l
        rw [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one]
        simp only [E₁, Matrix.of_apply]
        cases finSumFinEquiv.symm t <;> rfl
      rw [hcol i, hcol j]
      simp only [matBlockDiag, Matrix.submatrix_apply]
      cases hi : finSumFinEquiv.symm i with
      | inl a =>
        cases hj : finSumFinEquiv.symm j with
        | inl b => simp [C]
        | inr b =>
          have h0 := (bUP b).property (bU a).val (bU a).property
          exact hA.dotProduct_mulVec_comm.trans h0
      | inr a =>
        cases hj : finSumFinEquiv.symm j with
        | inl b => exact (bUP a).property (bU b).val (bU b).property
        | inr b => simp [D₁]
    have hE₂_block : E₂.transpose * A * E₂ = matBlockDiag C D₂ := by
      ext i j
      rw [← symmPair_single (E₂.transpose * A * E₂) i j, symmPair_conj]
      have hcol : ∀ t : Fin (m + k), E₂.mulVec (Pi.single t 1) =
          match finSumFinEquiv.symm t with
          | Sum.inl r => f (bU r)
          | Sum.inr r => (bVP r).val := by
        intro t; ext l
        rw [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one]
        simp only [E₂, Matrix.of_apply]
        cases finSumFinEquiv.symm t <;> rfl
      rw [hcol i, hcol j]
      simp only [matBlockDiag, Matrix.submatrix_apply]
      cases hi : finSumFinEquiv.symm i with
      | inl a =>
        cases hj : finSumFinEquiv.symm j with
        | inl b => simp [C, hf_iso]
        | inr b =>
          have h0 := (bVP b).property (f (bU a)) ⟨bU a, rfl⟩
          exact hA.dotProduct_mulVec_comm.trans h0
      | inr a =>
        cases hj : finSumFinEquiv.symm j with
        | inl b => exact (bVP a).property (f (bU b)) ⟨bU b, rfl⟩
        | inr b => simp [D₂]
    have hCD₁_det : IsUnit (matBlockDiag C D₁).det := by
      have heq : (E₁'.transpose * A * E₁').submatrix eFin eFin = matBlockDiag C D₁ := by
        rw [← hE₁_block]
        ext i j
        simp only [E₁', Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
        simp [id]
      rw [← heq, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose]
      exact (hE₁'_det.mul hAdet).mul hE₁'_det
    have hC_det : IsUnit C.det := by
      rw [matBlockDiag_det] at hCD₁_det
      exact isUnit_of_mul_isUnit_left hCD₁_det
    have hC_symm : C.IsSymm := by
      ext i j; exact hA.dotProduct_mulVec_comm
    have hD₁_symm : D₁.IsSymm := by
      ext i j; exact hA.dotProduct_mulVec_comm
    have hD₂_symm : D₂.IsSymm := by
      ext i j; exact hA.dotProduct_mulVec_comm
    have hcong_block : IsMatCongruent (matBlockDiag C D₁) (matBlockDiag C D₂) := by
      let T : Matrix (Fin (m + k)) (Fin (m + k)) K := (E₁'⁻¹ * E₂').submatrix eFin eFin
      have hT_det : IsUnit T.det := by
        dsimp only [T]
        rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_nonsing_inv]
        exact hE₁'_det.ringInverse.mul hE₂'_det
      refine ⟨T, hT_det, ?_⟩
      have hE₁_eq : E₁ = E₁'.submatrix id eFin := by ext i j; simp [E₁']
      have hE₂_eq : E₂ = E₂'.submatrix id eFin := by ext i j; simp [E₂']
      have hT_mul : E₁ * T = E₂ := by
        rw [hE₁_eq, hE₂_eq]
        dsimp only [T]
        rw [Matrix.submatrix_mul_equiv]
        have : E₁' * (E₁'⁻¹ * E₂') = E₂' := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hE₁'_det, Matrix.one_mul]
        rw [this]
      rw [← hE₁_block, ← hE₂_block, ← hT_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    obtain ⟨S, hS_det, hS_eq⟩ := witt_cancellation h2 hC_symm hC_det hD₁_symm hD₂_symm hcong_block
    let Bmat : Matrix (Fin n) (Fin n) K :=
      (matBlockDiag (1 : Matrix (Fin m) (Fin m) K) S).submatrix eFin.symm eFin.symm
    have hB_det : IsUnit Bmat.det := by
      dsimp only [Bmat]
      rw [Matrix.det_submatrix_equiv_self, matBlockDiag_det, Matrix.det_one, one_mul]
      exact hS_det
    let P : Matrix (Fin n) (Fin n) K := E₂' * Bmat⁻¹ * E₁'⁻¹
    have hP_det : IsUnit P.det := by
      dsimp only [P]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv]
      exact (hE₂'_det.mul hB_det.ringInverse).mul hE₁'_det.ringInverse
    have hE₁'_A : E₁'.transpose * A * E₁' = (matBlockDiag C D₁).submatrix eFin.symm eFin.symm := by
      rw [← hE₁_block]
      ext i j
      simp [E₁', Matrix.mul_apply, Matrix.transpose_apply]
    have hE₂'_A : E₂'.transpose * A * E₂' = (matBlockDiag C D₂).submatrix eFin.symm eFin.symm := by
      rw [← hE₂_block]
      ext i j
      simp [E₂', Matrix.mul_apply, Matrix.transpose_apply]
    have hB_conj : Bmat.transpose * (E₁'.transpose * A * E₁') * Bmat =
        E₂'.transpose * A * E₂' := by
      rw [hE₁'_A, hE₂'_A]
      dsimp only [Bmat]
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        matBlockDiag_transpose, Matrix.transpose_one, matBlockDiag_mul, matBlockDiag_mul,
        Matrix.one_mul, Matrix.mul_one, hS_eq]
    have hP_orth : P.transpose * A * P = A := by
      dsimp only [P]
      have h1 : Bmat⁻¹.transpose * (E₂'.transpose * A * E₂') * Bmat⁻¹ =
          E₁'.transpose * A * E₁' := by
        rw [← hB_conj]
        calc Bmat⁻¹.transpose * (Bmat.transpose * (E₁'.transpose * A * E₁') * Bmat) * Bmat⁻¹
            = (Bmat⁻¹.transpose * Bmat.transpose) * (E₁'.transpose * A * E₁') *
                (Bmat * Bmat⁻¹) := by simp only [Matrix.mul_assoc]
          _ = (Bmat * Bmat⁻¹).transpose * (E₁'.transpose * A * E₁') * (Bmat * Bmat⁻¹) := by
                rw [Matrix.transpose_mul]
          _ = E₁'.transpose * A * E₁' := by
              rw [Matrix.mul_nonsing_inv _ hB_det, Matrix.transpose_one,
                Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc E₁'⁻¹.transpose * (Bmat⁻¹.transpose * E₂'.transpose) * A * (E₂' * Bmat⁻¹ * E₁'⁻¹)
          = E₁'⁻¹.transpose * (Bmat⁻¹.transpose * (E₂'.transpose * A * E₂') * Bmat⁻¹) * E₁'⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = E₁'⁻¹.transpose * (E₁'.transpose * A * E₁') * E₁'⁻¹ := by rw [h1]
        _ = (E₁'⁻¹.transpose * E₁'.transpose) * A * (E₁' * E₁'⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = A := by
            rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hE₁'_det, Matrix.transpose_one,
              Matrix.one_mul, Matrix.mul_one]
    have hP_ext : ∀ x : U, P.mulVec x.val = f x := by
      suffices hbasis : ∀ r : Fin m, P.mulVec (bU r).val = f (bU r) by
        intro x
        have hx : x = ∑ r : Fin m, bU.repr x r • bU r := (bU.sum_repr x).symm
        have hxval : x.val = ∑ r : Fin m, bU.repr x r • (bU r).val := by
          conv_lhs => rw [hx]
          simp only [Submodule.coe_sum, SetLike.val_smul]
        rw [hxval, Matrix.mulVec_sum]
        conv_rhs => rw [hx, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.mulVec_smul, map_smul, hbasis r]
      intro r
      let j : Fin n := eFin (finSumFinEquiv (Sum.inl r))
      have hE₁_j : E₁'.mulVec (Pi.single j 1) = (bU r).val := by
        ext i
        simp [E₁', E₁, j, Matrix.mulVec_single]
      have hE₂_j : E₂'.mulVec (Pi.single j 1) = f (bU r) := by
        ext i
        simp [E₂', E₂, j, Matrix.mulVec_single]
      have hB_j : Bmat.mulVec (Pi.single j 1) = Pi.single j 1 := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [Bmat, matBlockDiag, j, Matrix.mulVec_single]
        · have hne : finSumFinEquiv.symm (eFin.symm i) ≠ Sum.inl r := by
            intro h
            apply hij
            apply eFin.symm.injective
            apply finSumFinEquiv.symm.injective
            simpa [j] using h
          cases hs : finSumFinEquiv.symm (eFin.symm i) with
          | inl r' =>
            have hr' : r' ≠ r := fun h => hne (by rw [hs, h])
            rw [Pi.single_eq_of_ne hij]
            simp [Bmat, matBlockDiag, j, Matrix.mulVec_single, hs, hr']
          | inr r' =>
            rw [Pi.single_eq_of_ne hij]
            simp [Bmat, matBlockDiag, j, Matrix.mulVec_single, hs]
      have hBinv_j : Bmat⁻¹.mulVec (Pi.single j 1) = Pi.single j 1 := by
        conv_lhs => rw [← hB_j]
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mulVec]
      have hE₁inv_j : E₁'⁻¹.mulVec (bU r).val = Pi.single j 1 := by
        rw [← hE₁_j, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE₁'_det, Matrix.one_mulVec]
      dsimp only [P]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE₁inv_j, hBinv_j,
        hE₂_j]
    exact ⟨P, hP_det, hP_orth, hP_ext⟩
  | succ s ih =>
    intro U f hf_inj hf_iso hrad_le
    by_cases hle : Module.finrank K (U ⊓ orthCompl A U : Submodule K (Fin n → K)) ≤ s
    · exact ih U f hf_inj hf_iso hle
    · have hrad_pos : 0 < Module.finrank K (U ⊓ orthCompl A U : Submodule K (Fin n → K)) := by
        omega
      have hrad_ne : (U ⊓ orthCompl A U : Submodule K (Fin n → K)) ≠ ⊥ := fun h => by
        rw [h, finrank_bot] at hrad_pos; omega
      obtain ⟨r, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrad_ne
      -- Choose a complement `U'` of `K ∙ r` inside `U`.
      let Rsub : Submodule K U := Submodule.span K ({⟨r, hr_mem.left⟩} : Set U)
      obtain ⟨U'sub, hcompl⟩ := Submodule.exists_isCompl Rsub
      let U' : Submodule K (Fin n → K) := U'sub.map U.subtype
      have hU'_le : U' ≤ U := Submodule.map_subtype_le U U'sub
      have hr_not_U' : r ∉ U' := by
        rintro ⟨x, hx, hxr⟩
        have hx_eq : x = ⟨r, hr_mem.left⟩ := Subtype.ext hxr
        have hmem_both : (⟨r, hr_mem.left⟩ : U) ∈ Rsub ⊓ U'sub :=
          ⟨Submodule.subset_span (Set.mem_singleton _), hx_eq ▸ hx⟩
        rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem_both
        exact hr_ne (congrArg Subtype.val hmem_both)
      have hU_eq_sup : U = Submodule.span K {r} ⊔ U' := by
        apply le_antisymm
        · intro x hx
          have hmem : (⟨x, hx⟩ : U) ∈ Rsub ⊔ U'sub := by
            rw [hcompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
          rw [Submodule.mem_span_singleton] at ha
          rcases ha with ⟨c, rfl⟩
          refine Submodule.mem_sup.mpr ⟨c • r, Submodule.smul_mem _ c
            (Submodule.subset_span (Set.mem_singleton r)), b.val, ⟨b, hb, rfl⟩, ?_⟩
          exact congrArg Subtype.val hab
        · exact sup_le ((Submodule.span_singleton_le_iff_mem r U).mpr hr_mem.left) hU'_le
      have hU'_dim : Module.finrank K U' + 1 = Module.finrank K U := by
        have hdisj : Disjoint (Submodule.span K {r}) U' := by
          rw [Submodule.disjoint_def]
          intro x hx1 hx2
          rw [Submodule.mem_span_singleton] at hx1
          rcases hx1 with ⟨c, rfl⟩
          by_cases hc : c = 0
          · simp [hc]
          · exfalso
            have : r ∈ U' := by
              have h := U'.smul_mem c⁻¹ hx2
              rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
            exact hr_not_U' this
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {r}) U'
        rw [← hU_eq_sup, hdisj.eq_bot, finrank_bot, add_zero,
          finrank_span_singleton hr_ne] at hdim
        omega
      -- Helper to pick a hyperbolic partner `z` orthogonal to `W'` with `B(z, v) = 1`.
      have hpick : ∀ (W W' : Submodule K (Fin n → K)) (v : Fin n → K),
          W = Submodule.span K {v} ⊔ W' → Module.finrank K W' + 1 = Module.finrank K W →
          v ∈ W ⊓ orthCompl A W →
          ∃ z : Fin n → K, z ∈ orthCompl A W' ∧ symmPair A z v = 1 ∧ symmQuad A z = 0 ∧
            z ∉ W := by
        intro W W' v hW_sup hW'dim hvW
        have hW'W : W' ≤ W := hW_sup ▸ le_sup_right
        have hlt_perp : Module.finrank K (orthCompl A W) < Module.finrank K (orthCompl A W') := by
          have h1 := finrank_orthCompl hA hAdet W
          have h2' := finrank_orthCompl hA hAdet W'
          omega
        have hne_perp : orthCompl A W ≠ orthCompl A W' := fun h => by rw [h] at hlt_perp; omega
        have hle_perp : orthCompl A W ≤ orthCompl A W' := fun x hx y hy => hx y (hW'W hy)
        have hex : ∃ w ∈ orthCompl A W', w ∉ orthCompl A W := by
          by_contra hall
          push Not at hall
          exact hne_perp (le_antisymm hle_perp hall)
        obtain ⟨w, hwW', hwnotW⟩ := hex
        have hwv : symmPair A w v ≠ 0 := by
          intro h0
          apply hwnotW
          intro x hx
          rw [hW_sup] at hx
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
          rw [Submodule.mem_span_singleton] at ha
          rcases ha with ⟨c, rfl⟩
          rw [symmPair_add_right, symmPair_smul_right, h0, mul_zero, zero_add, hwW' b hb]
        set w₁ : Fin n → K := (symmPair A w v)⁻¹ • w
        have hw₁_W' : w₁ ∈ orthCompl A W' := (orthCompl A W').smul_mem _ hwW'
        have hw₁_v : symmPair A w₁ v = 1 := by
          rw [symmPair_smul_left, inv_mul_cancel₀ hwv]
        set z : Fin n → K := w₁ - ((2 : K)⁻¹ * symmQuad A w₁) • v
        have hvP : ∀ x ∈ W, symmPair A v x = 0 := hvW.right
        have hz_W' : z ∈ orthCompl A W' := by
          intro x hx
          rw [symmPair_sub_left, hw₁_W' x hx, symmPair_smul_left, hvP x (hW'W hx),
            mul_zero, sub_zero]
        have hz_v : symmPair A z v = 1 := by
          rw [symmPair_sub_left, hw₁_v, symmPair_smul_left, hvP v hvW.left,
            mul_zero, sub_zero]
        have hz_q : symmQuad A z = 0 := by
          rw [symmQuad_sub hA, symmPair_smul_right, hw₁_v, symmQuad_smul A _ v]
          have hvv : symmQuad A v = 0 := hvP v hvW.left
          rw [hvv]
          field_simp [h2]
          ring
        have hz_not_W : z ∉ W := fun hzW => by
          have h0 : symmPair A z v = 0 :=
            hA.dotProduct_mulVec_comm.trans (hvP z hzW)
          rw [hz_v] at h0
          exact one_ne_zero h0
        exact ⟨z, hz_W', hz_v, hz_q, hz_not_W⟩
      let V : Submodule K (Fin n → K) := LinearMap.range f
      let V' : Submodule K (Fin n → K) := U'sub.map f
      have hV_sup : V = Submodule.span K {f ⟨r, hr_mem.left⟩} ⊔ V' := by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          have hmem : x ∈ Rsub ⊔ U'sub := by rw [hcompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, rfl⟩
          rw [Submodule.mem_span_singleton] at ha
          rcases ha with ⟨c, rfl⟩
          rw [map_add, map_smul]
          exact Submodule.mem_sup.mpr ⟨c • f ⟨r, hr_mem.left⟩,
            Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)),
            f b, ⟨b, hb, rfl⟩, rfl⟩
        · refine sup_le ((Submodule.span_singleton_le_iff_mem _ V).mpr ⟨⟨r, hr_mem.left⟩, rfl⟩) ?_
          rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
      have hV'_dim : Module.finrank K V' + 1 = Module.finrank K V := by
        have hVdim : Module.finrank K V = Module.finrank K U :=
          LinearMap.finrank_range_of_inj hf_inj
        have hU'dim : Module.finrank K U'sub = Module.finrank K U' :=
          (Submodule.equivMapOfInjective U.subtype Subtype.val_injective U'sub).finrank_eq
        have hV'dim : Module.finrank K V' = Module.finrank K U'sub :=
          (Submodule.equivMapOfInjective f hf_inj U'sub).finrank_eq.symm
        omega
      have hfr_rad : f ⟨r, hr_mem.left⟩ ∈ V ⊓ orthCompl A V := by
        refine ⟨⟨⟨r, hr_mem.left⟩, rfl⟩, ?_⟩
        rintro _ ⟨x, rfl⟩
        rw [hf_iso]
        exact hr_mem.right x.val x.property
      obtain ⟨z, hz_U', hz_r, hz_q, hz_not_U⟩ := hpick U U' r hU_eq_sup hU'_dim hr_mem
      obtain ⟨z', hz'_V', hz'_r, hz'_q, hz'_not_V⟩ :=
        hpick V V' (f ⟨r, hr_mem.left⟩) hV_sup hV'_dim hfr_rad
      -- Extend `f` to `Ũ := U ⊔ K ∙ z` sending `u + c • z ↦ f u + c • z'`.
      let Utilde : Submodule K (Fin n → K) := U ⊔ Submodule.span K {z}
      have huniq : ∀ {u₁ u₂ : Fin n → K} {c₁ c₂ : K}, u₁ ∈ U → u₂ ∈ U →
          u₁ + c₁ • z = u₂ + c₂ • z → u₁ = u₂ ∧ c₁ = c₂ := by
        intro u₁ u₂ c₁ c₂ hu₁ hu₂ heq
        have hc : c₁ = c₂ := by
          by_contra hne
          have hsub : (c₁ - c₂) • z = u₂ - u₁ := by
            rw [sub_smul]; linear_combination heq
          have hz_mem : z ∈ U := by
            have := U.smul_mem (c₁ - c₂)⁻¹ (U.sub_mem hu₂ hu₁)
            rwa [← hsub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
          exact hz_not_U hz_mem
        subst hc
        exact ⟨add_right_cancel heq, rfl⟩
      have hdecomp : ∀ x : Utilde, ∃! p : U × K, x.val = p.fst.val + p.snd • z := by
        intro x
        rcases Submodule.mem_sup.mp x.property with ⟨u, hu, w, hw, huw⟩
        rw [Submodule.mem_span_singleton] at hw
        rcases hw with ⟨c, rfl⟩
        refine ⟨(⟨u, hu⟩, c), huw.symm, ?_⟩
        rintro ⟨⟨u', hu'⟩, c'⟩ heq
        have ⟨hu_eq, hc_eq⟩ := huniq hu' hu (heq.symm.trans huw.symm)
        exact Prod.ext (Subtype.ext hu_eq) hc_eq
      choose pVal hpEq using fun x : Utilde => (hdecomp x).exists
      have hp_eq_of : ∀ (x : Utilde) (u : U) (c : K), x.val = u.val + c • z →
          pVal x = (u, c) := by
        intro x u c h
        have ⟨hu_eq, hc_eq⟩ := huniq (pVal x).fst.property u.property ((hpEq x).symm.trans h)
        exact Prod.ext (Subtype.ext hu_eq) hc_eq
      let ftilde : Utilde →ₗ[K] (Fin n → K) :=
        { toFun := fun x => f (pVal x).fst + (pVal x).snd • z'
          map_add' := fun x y => by
            have hsum : (x + y).val = ((pVal x).fst + (pVal y).fst).val +
                ((pVal x).snd + (pVal y).snd) • z := by
              change x.val + y.val = (pVal x).fst.val + (pVal y).fst.val + _
              rw [hpEq x, hpEq y, add_smul]
              abel
            rw [hp_eq_of (x + y) ((pVal x).fst + (pVal y).fst) ((pVal x).snd + (pVal y).snd) hsum]
            simp only [map_add, add_smul]
            abel
          map_smul' := fun c x => by
            have hsm : (c • x).val = (c • (pVal x).fst).val + (c * (pVal x).snd) • z := by
              change c • x.val = c • (pVal x).fst.val + _
              rw [hpEq x, smul_add, mul_smul]
            rw [hp_eq_of (c • x) (c • (pVal x).fst) (c * (pVal x).snd) hsm]
            simp only [map_smul, mul_smul, RingHom.id_apply, smul_add] }
      have hftilde_U : ∀ x : U, ftilde ⟨x.val, Submodule.mem_sup_left x.property⟩ = f x := by
        intro x
        have hp := hp_eq_of ⟨x.val, Submodule.mem_sup_left x.property⟩ x 0 (by simp)
        change f (pVal _).fst + (pVal _).snd • z' = f x
        rw [hp]
        simp
      have hftilde_inj : Function.Injective ftilde := by
        intro x y hxy
        have hdiff : f ((pVal x).fst - (pVal y).fst) + ((pVal x).snd - (pVal y).snd) • z' = 0 := by
          change f (pVal x).fst + (pVal x).snd • z' = f (pVal y).fst + (pVal y).snd • z' at hxy
          rw [map_sub, sub_smul]
          linear_combination hxy
        have hc : (pVal x).snd = (pVal y).snd := by
          by_contra hne
          have hz'_mem : z' ∈ V := by
            have h1 : ((pVal x).snd - (pVal y).snd) • z' =
                -f ((pVal x).fst - (pVal y).fst) := eq_neg_of_add_eq_zero_right hdiff
            have h2 := V.smul_mem ((pVal x).snd - (pVal y).snd)⁻¹
              (V.neg_mem ⟨(pVal x).fst - (pVal y).fst, rfl⟩)
            rwa [← h1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h2
          exact hz'_not_V hz'_mem
        rw [hc, sub_self, zero_smul, add_zero, map_sub] at hdiff
        have hu : (pVal x).fst = (pVal y).fst := hf_inj (sub_eq_zero.mp hdiff)
        apply Subtype.ext
        rw [hpEq x, hpEq y, hu, hc]
      have hz_pair_U : ∀ u : U, symmPair A (f u) z' = symmPair A u.val z := by
        intro u
        have hmem : u ∈ Rsub ⊔ U'sub := by rw [hcompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, rfl⟩
        rw [Submodule.mem_span_singleton] at ha
        rcases ha with ⟨c, rfl⟩
        rw [map_add, map_smul, symmPair_add_left, symmPair_smul_left,
          (symmQuad_polarization_and_parallelogram hA _ z').left, hz'_r,
          (symmQuad_polarization_and_parallelogram hA (f b) z').left, hz'_V' (f b) ⟨b, hb, rfl⟩]
        change c * 1 + 0 = symmPair A (c • r + b.val) z
        rw [symmPair_add_left, symmPair_smul_left,
          (symmQuad_polarization_and_parallelogram hA r z).left, hz_r,
          (symmQuad_polarization_and_parallelogram hA b.val z).left, hz_U' b.val ⟨b, hb, rfl⟩]
      have hftilde_iso : ∀ x y : Utilde,
          symmPair A (ftilde x) (ftilde y) = symmPair A x.val y.val := by
        intro x y
        change symmPair A (f (pVal x).fst + (pVal x).snd • z')
            (f (pVal y).fst + (pVal y).snd • z') = _
        conv_rhs => rw [hpEq x, hpEq y]
        rw [symmPair_add_left, symmPair_add_right, symmPair_add_right, symmPair_add_left,
          symmPair_add_right, symmPair_add_right, symmPair_smul_left, symmPair_smul_right,
          symmPair_smul_left, symmPair_smul_right, symmPair_smul_left, symmPair_smul_right,
          symmPair_smul_left, symmPair_smul_right, hf_iso, hz_pair_U,
          (symmQuad_polarization_and_parallelogram hA z' (f (pVal y).fst)).left, hz_pair_U,
          (symmQuad_polarization_and_parallelogram hA z (pVal y).fst.val).left]
        change symmPair A (pVal x).fst.val (pVal y).fst.val +
            (pVal y).snd * symmPair A (pVal x).fst.val z +
            ((pVal x).snd * symmPair A (pVal y).fst.val z +
              (pVal x).snd * ((pVal y).snd * symmQuad A z')) =
          symmPair A (pVal x).fst.val (pVal y).fst.val +
            (pVal y).snd * symmPair A (pVal x).fst.val z +
            ((pVal x).snd * symmPair A (pVal y).fst.val z +
              (pVal x).snd * ((pVal y).snd * symmQuad A z))
        rw [hz_q, hz'_q]
      have hrad_tilde_lt :
          Module.finrank K (Utilde ⊓ orthCompl A Utilde : Submodule K (Fin n → K)) <
          Module.finrank K (U ⊓ orthCompl A U : Submodule K (Fin n → K)) := by
        have hsub : (Utilde ⊓ orthCompl A Utilde : Submodule K (Fin n → K)) <
            (U ⊓ orthCompl A U : Submodule K (Fin n → K)) := by
          refine lt_of_le_of_ne ?_ ?_
          · intro x ⟨hxUt, hxP⟩
            have hx_pair_r : symmPair A x r = 0 :=
              hxP r (Submodule.mem_sup_left hr_mem.left)
            rcases Submodule.mem_sup.mp hxUt with ⟨u, hu, w, hw, rfl⟩
            rw [Submodule.mem_span_singleton] at hw
            rcases hw with ⟨c, rfl⟩
            have hc0 : c = 0 := by
              rw [symmPair_add_left, symmPair_smul_left,
                (symmQuad_polarization_and_parallelogram hA u r).left,
                hr_mem.right u hu, zero_add, hz_r, mul_one] at hx_pair_r
              exact hx_pair_r
            subst hc0
            simp only [zero_smul, add_zero] at hxP ⊢
            exact ⟨hu, fun y hy => hxP y (Submodule.mem_sup_left hy)⟩
          · intro heq
            have hr_in : r ∈ (Utilde ⊓ orthCompl A Utilde : Submodule K (Fin n → K)) :=
              heq ▸ hr_mem
            have h0 : symmPair A r z = 0 :=
              hr_in.right z (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton z)))
            rw [(symmQuad_polarization_and_parallelogram hA _ _).left, hz_r] at h0
            exact one_ne_zero h0
        exact Submodule.finrank_lt_finrank_of_lt hsub
      obtain ⟨P, hPdet, hPorth, hPext⟩ :=
        ih Utilde ftilde hftilde_inj hftilde_iso (by omega)
      refine ⟨P, hPdet, hPorth, fun x => ?_⟩
      have h := hPext ⟨x.val, Submodule.mem_sup_left x.property⟩
      rwa [hftilde_U x] at h

/-- A subspace `W` is totally isotropic for `A` if `symmPair A x y = 0` for all `x, y ∈ W`. -/
@[expose] def IsTotallyIsotropicSubspace {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (W : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, symmPair A x y = 0

private theorem isTotallyIsotropic_of_symmQuad_eq_zero {K : Type u} [Field K] (h2 : (2 : K) ≠ 0)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) {W : Submodule K (Fin n → K)}
    (hW : ∀ z ∈ W, symmQuad A z = 0) : IsTotallyIsotropicSubspace A W := by
  intro x hx y hy
  have hpol := (symmQuad_polarization_and_parallelogram hA x y).2.2
  rw [hW _ (W.add_mem hx hy), hW _ (W.sub_mem hx hy), sub_self] at hpol
  exact (mul_eq_zero.mp hpol.symm).resolve_left (four_ne_zero h2)

/-- A symmetric matrix `A` is anisotropic if `symmQuad A x = 0` implies `x = 0`. -/
@[expose] def IsAnisotropic {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ x : Fin n → K, x ≠ 0 → symmQuad A x ≠ 0

/-- The Witt index of `A`: maximal dimension of a totally isotropic subspace. -/
@[expose] noncomputable def wittIndex {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : ℕ :=
  sSup {d : ℕ |
    ∃ W : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W ∧ Module.finrank K W = d}

/-- The orthogonal direct sum of `w` hyperbolic planes `H_w = ⨁_{k < w} !![0, 1; 1, 0]`. -/
@[expose] def hyperbolicSum (K : Type u) [Field K] (w : ℕ) : Matrix (Fin (2 * w)) (Fin (2 * w)) K :=
  Matrix.of fun i j => if i.val / 2 = j.val / 2 ∧ i.val ≠ j.val then 1 else 0

private theorem hyperbolicSum_succ_eq (K : Type u) [Field K] (w : ℕ) :
    hyperbolicSum K (w + 1) =
      (matBlockDiag (hyperbolicSum K w) !![(0 : K), 1; 1, 0]).submatrix
        (finCongr (by omega)) (finCongr (by omega)) := by
  ext i j
  simp only [hyperbolicSum, matBlockDiag, Matrix.submatrix_apply, Matrix.of_apply]
  by_cases hi : i.val < 2 * w <;> by_cases hj : j.val < 2 * w
  · have hsi : finSumFinEquiv.symm (finCongr (by omega : 2 * (w + 1) = 2 * w + 2) i) =
        Sum.inl ⟨i.val, hi⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
    have hsj : finSumFinEquiv.symm (finCongr (by omega : 2 * (w + 1) = 2 * w + 2) j) =
        Sum.inl ⟨j.val, hj⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
    rw [hsi, hsj]; simp
  · have hsi : finSumFinEquiv.symm (finCongr (by omega : 2 * (w + 1) = 2 * w + 2) i) =
        Sum.inl ⟨i.val, hi⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
    have hsj : finSumFinEquiv.symm (finCongr (by omega : 2 * (w + 1) = 2 * w + 2) j) =
        Sum.inr ⟨j.val - 2 * w, by omega⟩ := by
      apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
    rw [hsi, hsj]
    have hdiv : i.val / 2 ≠ j.val / 2 := by omega
    simp [hdiv]
  · have hsi : finSumFinEquiv.symm (finCongr (by omega : 2 * (w + 1) = 2 * w + 2) i) =
        Sum.inr ⟨i.val - 2 * w, by omega⟩ := by
      apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
    have hsj : finSumFinEquiv.symm (finCongr (by omega : 2 * (w + 1) = 2 * w + 2) j) =
        Sum.inl ⟨j.val, hj⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
    rw [hsi, hsj]
    have hdiv : i.val / 2 ≠ j.val / 2 := by omega
    simp [hdiv]
  · have hsi : finSumFinEquiv.symm (finCongr (by omega : 2 * (w + 1) = 2 * w + 2) i) =
        Sum.inr ⟨i.val - 2 * w, by omega⟩ := by
      apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
    have hsj : finSumFinEquiv.symm (finCongr (by omega : 2 * (w + 1) = 2 * w + 2) j) =
        Sum.inr ⟨j.val - 2 * w, by omega⟩ := by
      apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
    rw [hsi, hsj]
    simp only [Matrix.fromBlocks_apply₂₂]
    have hi_eq : i.val = 2 * w ∨ i.val = 2 * w + 1 := by omega
    have hj_eq : j.val = 2 * w ∨ j.val = 2 * w + 1 := by omega
    rcases hi_eq with hi0 | hi1 <;> rcases hj_eq with hj0 | hj1
    · have ha : i.val - 2 * w = 0 := by omega
      have hb : j.val - 2 * w = 0 := by omega
      simp [hi0, hj0]
    · have ha : i.val - 2 * w = 0 := by omega
      have hb : j.val - 2 * w = 1 := by omega
      have hdiv : i.val / 2 = j.val / 2 := by omega
      have hne : i.val ≠ j.val := by omega
      simp [hdiv, hne, ha, hb]
    · have ha : i.val - 2 * w = 1 := by omega
      have hb : j.val - 2 * w = 0 := by omega
      have hdiv : i.val / 2 = j.val / 2 := by omega
      have hne : i.val ≠ j.val := by omega
      simp [hdiv, hne, ha, hb]
    · have ha : i.val - 2 * w = 1 := by omega
      have hb : j.val - 2 * w = 1 := by omega
      simp [hi1, hj1]

/-- Basic properties of `hyperbolicSum K w`: symmetry, determinant `(-1)^w`, and `H_1`. -/
theorem hyperbolicSum_spec (K : Type u) [Field K] (w : ℕ) :
    (hyperbolicSum K w).IsSymm ∧
    (hyperbolicSum K w).det = (-1 : K) ^ w ∧
    hyperbolicSum K 1 = !![(0 : K), 1; 1, 0] := by
  have hsymm : (hyperbolicSum K w).IsSymm := by
    ext i j
    simp only [hyperbolicSum, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i.val / 2 = j.val / 2 ∧ i.val ≠ j.val
    · have h' : j.val / 2 = i.val / 2 ∧ j.val ≠ i.val := ⟨h.left.symm, h.right.symm⟩
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ (j.val / 2 = i.val / 2 ∧ j.val ≠ i.val) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
      rw [ite_eq_right h, ite_eq_right h']
  have h1 : hyperbolicSum K 1 = !![(0 : K), 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hyperbolicSum]
  have hdet : ∀ m : ℕ, (hyperbolicSum K m).det = (-1 : K) ^ m := by
    intro m
    induction m with
    | zero => simp [Matrix.det_isEmpty]
    | succ m ih =>
      rw [hyperbolicSum_succ_eq, Matrix.det_submatrix_equiv_self, matBlockDiag_det, ih,
        Matrix.det_fin_two_of]
      ring
  exact ⟨hsymm, hdet w, h1⟩

private theorem exists_hyperbolic_split {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) K}, A.IsSymm → IsUnit A.det →
    ∃ (w : ℕ) (hw : 2 * w ≤ n) (C : Matrix (Fin (n - 2 * w)) (Fin (n - 2 * w)) K),
      C.IsSymm ∧ IsUnit C.det ∧ IsAnisotropic C ∧
      IsMatCongruent A
        ((matBlockDiag (hyperbolicSum K w) C).submatrix
          (finCongr (Nat.add_sub_cancel' hw).symm)
          (finCongr (Nat.add_sub_cancel' hw).symm)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A hA hAdet
    by_cases han : IsAnisotropic A
    · refine ⟨0, Nat.zero_le n, A.submatrix (finCongr (by omega)) (finCongr (by omega)), ?_, ?_,
        ?_, ?_⟩
      · rw [Matrix.IsSymm, Matrix.transpose_submatrix, hA.eq]
      · rwa [Matrix.det_submatrix_equiv_self]
      · intro x hx hq
        let x' : Fin n → K := fun i => x (finCongr (by omega) i)
        have hx' : x' ≠ 0 := fun h0 => hx (funext fun i => by
          have := congrFun h0 (finCongr (by omega) i); simpa [x'] using this)
        have hq' : symmQuad A x' = 0 := by
          rw [← hq]
          simp [symmQuad, symmPair, dotProduct, Matrix.mulVec, x']
        exact han x' hx' hq'
      · have heq : ((matBlockDiag (hyperbolicSum K 0)
            (A.submatrix (finCongr (by omega)) (finCongr (by omega)))).submatrix
              (finCongr (Nat.add_sub_cancel' (Nat.zero_le n)).symm)
              (finCongr (Nat.add_sub_cancel' (Nat.zero_le n)).symm)) = A := by
          ext i j
          simp only [matBlockDiag, Matrix.submatrix_apply]
          have hsi : finSumFinEquiv.symm
              (finCongr (Nat.add_sub_cancel' (Nat.zero_le n)).symm i) =
              Sum.inr (finCongr (by omega : n = n - 2 * 0) i) := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp
          have hsj : finSumFinEquiv.symm
              (finCongr (Nat.add_sub_cancel' (Nat.zero_le n)).symm j) =
              Sum.inr (finCongr (by omega : n = n - 2 * 0) j) := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp
          rw [hsi, hsj]
          simp
        rw [heq]
        exact isMatCongruent_equiv_and_det.left A
    · simp only [IsAnisotropic, not_forall, not_not] at han
      obtain ⟨x, hx_ne, hx_q⟩ := han
      have hAx_ne : A.mulVec x ≠ 0 := fun h0 => by
        have h1 : x = 0 := by
          have := congrArg A⁻¹.mulVec h0
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
        exact hx_ne h1
      obtain ⟨i₀, hi₀⟩ : ∃ i, A.mulVec x i ≠ 0 := by
        by_contra h; push Not at h; exact hAx_ne (funext h)
      set y₀ : Fin n → K := (A.mulVec x i₀)⁻¹ • Pi.single i₀ 1
      have hxy₀ : symmPair A x y₀ = 1 := by
        rw [(symmQuad_polarization_and_parallelogram hA _ _).left, symmPair_smul_left, symmPair,
          single_dotProduct, one_mul, inv_mul_cancel₀ hi₀]
      set z : Fin n → K := y₀ - ((2 : K)⁻¹ * symmQuad A y₀) • x
      have hxz : symmPair A x z = 1 := by
        rw [symmPair_sub_right, hxy₀, symmPair_smul_right]
        change 1 - _ * symmQuad A x = 1
        rw [hx_q, mul_zero, sub_zero]
      have hz_q : symmQuad A z = 0 := by
        rw [symmQuad_sub hA, symmPair_smul_right,
          (symmQuad_polarization_and_parallelogram hA y₀ x).left, hxy₀, symmQuad_smul A _ x,
          hx_q]
        field_simp [h2]; ring
      let H : Submodule K (Fin n → K) := Submodule.span K ({x, z} : Set (Fin n → K))
      have hH_lin : ∀ a b : K, a • x + b • z = 0 → a = 0 ∧ b = 0 := by
        intro a b hab
        have h1 := congrArg (symmPair A x) hab
        rw [symmPair_add_right, symmPair_smul_right, symmPair_smul_right, symmPair_zero_right] at h1
        change a * symmQuad A x + b * symmPair A x z = 0 at h1
        rw [hx_q, hxz, mul_zero, zero_add, mul_one] at h1
        have h2' := congrArg (symmPair A z) hab
        rw [symmPair_add_right, symmPair_smul_right, symmPair_smul_right,
          symmPair_zero_right] at h2'
        change a * symmPair A z x + b * symmQuad A z = 0 at h2'
        rw [(symmQuad_polarization_and_parallelogram hA z x).left, hxz, hz_q, mul_zero, add_zero,
          mul_one] at h2'
        exact ⟨h2', h1⟩
      have hH_rad : H ⊓ orthCompl A H = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v ⟨hvH, hvP⟩
        have hvH' : v ∈ Submodule.span K ({x, z} : Set (Fin n → K)) := hvH
        rw [Submodule.mem_span_pair] at hvH'
        rcases hvH' with ⟨a, b, rfl⟩
        have hvx := hvP x (Submodule.subset_span (Set.mem_insert _ _))
        have hvz := hvP z (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        rw [symmPair_add_left, symmPair_smul_left, symmPair_smul_left,
          (symmQuad_polarization_and_parallelogram hA z x).left, hxz] at hvx
        change a * symmQuad A x + b * 1 = 0 at hvx
        rw [hx_q, mul_zero, zero_add, mul_one] at hvx
        rw [symmPair_add_left, symmPair_smul_left, symmPair_smul_left, hxz] at hvz
        change a * 1 + b * symmQuad A z = 0 at hvz
        rw [hz_q, mul_zero, add_zero, mul_one] at hvz
        simp [hvx, hvz]
      have hH_dim : Module.finrank K H = 2 := by
        let f : (Fin 2 → K) →ₗ[K] H :=
          { toFun := fun c => ⟨c 0 • x + c 1 • z,
              Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
                (Submodule.smul_mem _ _ (Submodule.subset_span
                  (Set.mem_insert_of_mem _ (Set.mem_singleton _))))⟩
            map_add' := fun c₁ c₂ => by apply Subtype.ext; simp [add_smul]; abel
            map_smul' := fun r c => by apply Subtype.ext; simp [smul_add, mul_smul] }
        have hf_bij : Function.Bijective f := by
          constructor
          · intro c₁ c₂ heq
            have hsub : (c₁ 0 - c₂ 0) • x + (c₁ 1 - c₂ 1) • z = 0 := by
              have := congrArg Subtype.val heq
              dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk] at this
              rw [sub_smul, sub_smul]; linear_combination this
            have ⟨h0, h1⟩ := hH_lin _ _ hsub
            ext i; fin_cases i <;> exact sub_eq_zero.mp ‹_›
          · rintro ⟨v, hv⟩
            rw [Submodule.mem_span_pair] at hv
            rcases hv with ⟨a, b, rfl⟩
            exact ⟨![a, b], by apply Subtype.ext; simp [f]⟩
        rw [← (LinearEquiv.ofBijective f hf_bij).finrank_eq, Module.finrank_fin_fun]
      have hn2 : 2 ≤ n := by
        have := finrank_orthCompl hA hAdet H; omega
      have hHP_dim : Module.finrank K (orthCompl A H) = n - 2 := by
        have := finrank_orthCompl hA hAdet H; omega
      let bHP : Module.Basis (Fin (n - 2)) K (orthCompl A H) :=
        (Module.finBasis K (orthCompl A H)).reindex (finCongr hHP_dim)
      let P_raw : Matrix (Fin n) (Fin (2 + (n - 2))) K :=
        Matrix.of fun i j =>
          match finSumFinEquiv.symm j with
          | Sum.inl r => if r = 0 then x i else z i
          | Sum.inr r => (bHP r).val i
      let eN : Fin (2 + (n - 2)) ≃ Fin n := finCongr (by omega)
      let P : Matrix (Fin n) (Fin n) K := P_raw.submatrix id eN.symm
      have hP_inj : ∀ c : Fin (2 + (n - 2)) → K, P_raw.mulVec c = 0 → c = 0 := by
        intro c hc
        let hVec : Fin n → K :=
          c (finSumFinEquiv (Sum.inl 0)) • x + c (finSumFinEquiv (Sum.inl 1)) • z
        let pVec : Fin n → K := ∑ r : Fin (n - 2), c (finSumFinEquiv (Sum.inr r)) • (bHP r).val
        have hh_mem : hVec ∈ H := Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        have hp_mem : pVec ∈ orthCompl A H :=
          Submodule.sum_mem _ fun r _ => (orthCompl A H).smul_mem _ (bHP r).property
        have hsum_eq : hVec + pVec = P_raw.mulVec c := by
          ext i
          simp only [hVec, pVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.mulVec, dotProduct, P_raw, Matrix.of_apply]
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Fin.sum_univ_two]
          simp only [Equiv.symm_apply_apply, ↓reduceIte, Fin.one_eq_zero_iff,
            Nat.reduceEqDiff]
          have h1 : c (finSumFinEquiv (Sum.inl 0)) * x i +
              c (finSumFinEquiv (Sum.inl 1)) * z i =
              x i * c (finSumFinEquiv (Sum.inl 0)) + z i * c (finSumFinEquiv (Sum.inl 1)) := by
            ring
          rw [h1]
          congr 1
          refine Finset.sum_congr rfl fun r _ => mul_comm _ _
        have hh0 : hVec = 0 := by
          have hmem : hVec ∈ H ⊓ orthCompl A H :=
            ⟨hh_mem, by
              have heq : hVec = -pVec := eq_neg_of_add_eq_zero_left (hsum_eq.trans hc)
              rw [heq]; exact (orthCompl A H).neg_mem hp_mem⟩
          rwa [hH_rad, Submodule.mem_bot] at hmem
        have hp0 : pVec = 0 := by
          have : hVec + pVec = 0 := hsum_eq.trans hc
          rw [hh0, zero_add] at this; exact this
        have ⟨hc0, hc1⟩ := hH_lin _ _ hh0
        have hcR : ∀ r : Fin (n - 2), c (finSumFinEquiv (Sum.inr r)) = 0 := by
          have hlin : ∑ r : Fin (n - 2), c (finSumFinEquiv (Sum.inr r)) • bHP r = 0 :=
            Subtype.ext (by simpa [pVec] using hp0)
          intro r
          have := congrArg (fun z => bHP.repr z r) hlin
          simpa [map_sum, map_smul, Finsupp.single_apply] using this
        ext j
        cases hj : finSumFinEquiv.symm j with
        | inl r =>
          fin_cases r
          · dsimp at hj
            have : j = finSumFinEquiv (Sum.inl 0) := by rw [← hj, Equiv.apply_symm_apply]
            rw [this]; exact hc0
          · dsimp at hj
            have : j = finSumFinEquiv (Sum.inl 1) := by rw [← hj, Equiv.apply_symm_apply]
            rw [this]; exact hc1
        | inr r =>
          have : j = finSumFinEquiv (Sum.inr r) := by rw [← hj, Equiv.apply_symm_apply]
          rw [this]; exact hcR r
      have hP_det : IsUnit P.det := by
        rw [isUnit_iff_ne_zero]
        intro hdet0
        obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        have h0 : P_raw.mulVec (v ∘ eN) = 0 := by
          ext i
          have hi := congrFun hmul i
          simpa [P, Matrix.mulVec, dotProduct, ← Equiv.sum_comp eN.symm] using hi
        have := hP_inj _ h0
        exact hv (funext fun j => by simpa using congrFun this (eN.symm j))
      let A' : Matrix (Fin (n - 2)) (Fin (n - 2)) K :=
        Matrix.of fun i j => symmPair A (bHP i).val (bHP j).val
      have hA'_symm : A'.IsSymm := by ext i j; exact hA.dotProduct_mulVec_comm
      have hP_block : P.transpose * A * P =
          (matBlockDiag !![(0 : K), 1; 1, 0] A').submatrix eN.symm eN.symm := by
        have hraw : P_raw.transpose * A * P_raw = matBlockDiag !![(0 : K), 1; 1, 0] A' := by
          ext i j
          rw [← symmPair_single (P_raw.transpose * A * P_raw) i j, symmPair_conj]
          have hcol : ∀ t : Fin (2 + (n - 2)), P_raw.mulVec (Pi.single t 1) =
              match finSumFinEquiv.symm t with
              | Sum.inl r => if r = 0 then x else z
              | Sum.inr r => (bHP r).val := by
            intro t; ext l
            rw [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
              MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one]
            simp only [P_raw, Matrix.of_apply]
            cases finSumFinEquiv.symm t with
            | inl r => by_cases hr : r = 0 <;> simp [hr]
            | inr r => rfl
          rw [hcol i, hcol j]
          simp only [matBlockDiag, Matrix.submatrix_apply]
          cases hi : finSumFinEquiv.symm i with
          | inl r =>
            cases hj : finSumFinEquiv.symm j with
            | inl s =>
              fin_cases r <;> fin_cases s
              · change symmQuad A x = 0; exact hx_q
              · change symmPair A x z = 1; exact hxz
              · change symmPair A z x = 1; exact hA.dotProduct_mulVec_comm.trans hxz
              · change symmQuad A z = 0; exact hz_q
            | inr s =>
              fin_cases r
              · change symmPair A x (bHP s).val = 0
                exact hA.dotProduct_mulVec_comm.trans
                  ((bHP s).property x (Submodule.subset_span (Set.mem_insert _ _)))
              · change symmPair A z (bHP s).val = 0
                exact hA.dotProduct_mulVec_comm.trans ((bHP s).property z
                  (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
          | inr r =>
            cases hj : finSumFinEquiv.symm j with
            | inl s =>
              fin_cases s
              · change symmPair A (bHP r).val x = 0
                exact (bHP r).property x (Submodule.subset_span (Set.mem_insert _ _))
              · change symmPair A (bHP r).val z = 0
                exact (bHP r).property z
                  (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            | inr s => simp [A']
        rw [← hraw]
        ext i j
        simp [P, Matrix.mul_apply, Matrix.transpose_apply]
      have hA'_det : IsUnit A'.det := by
        have hdet : IsUnit
            ((matBlockDiag !![(0 : K), 1; 1, 0] A').submatrix eN.symm eN.symm).det := by
          rw [← hP_block, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
          exact (hP_det.mul hAdet).mul hP_det
        rw [Matrix.det_submatrix_equiv_self, matBlockDiag_det] at hdet
        exact isUnit_of_mul_isUnit_right hdet
      obtain ⟨w', hw', C', hC'_symm, hC'_det, hC'_an, hA'_cong⟩ :=
        ih (n - 2) (by omega) hA'_symm hA'_det
      have hw : 2 * (w' + 1) ≤ n := by omega
      have hdim_eq : n - 2 - 2 * w' = n - 2 * (w' + 1) := by omega
      let C : Matrix (Fin (n - 2 * (w' + 1))) (Fin (n - 2 * (w' + 1))) K :=
        C'.submatrix (finCongr hdim_eq.symm) (finCongr hdim_eq.symm)
      have hC_symm : C.IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_submatrix, hC'_symm.eq]
      have hC_det : IsUnit C.det := by
        rwa [Matrix.det_submatrix_equiv_self]
      have hC_an : IsAnisotropic C := by
        intro v hv hq
        let v' : Fin (n - 2 - 2 * w') → K := fun i => v (finCongr hdim_eq i)
        have hv' : v' ≠ 0 := fun h0 => hv (funext fun i => by
          have := congrFun h0 (finCongr hdim_eq.symm i); simpa [v'] using this)
        have hq' : symmQuad C' v' = 0 := by
          rw [← hq]
          simp only [C, symmQuad, symmPair, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
          rw [← Equiv.sum_comp (finCongr hdim_eq.symm)]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [← Equiv.sum_comp (finCongr hdim_eq.symm)]
          refine Finset.sum_congr rfl fun j _ => by simp [v']
        exact hC'_an v' hv' hq'
      -- Assemble `A ≅ H_1 ⊕ A' ≅ H_1 ⊕ (H_{w'} ⊕ C) ≅ H_{w'+1} ⊕ C`.
      have hA_step1 : IsMatCongruent A
          ((matBlockDiag !![(0 : K), 1; 1, 0] A').submatrix eN.symm eN.symm) :=
        ⟨P, hP_det, hP_block⟩
      have hA_step2 : IsMatCongruent
          ((matBlockDiag !![(0 : K), 1; 1, 0] A').submatrix eN.symm eN.symm)
          ((matBlockDiag !![(0 : K), 1; 1, 0]
            ((matBlockDiag (hyperbolicSum K w') C').submatrix
              (finCongr (Nat.add_sub_cancel' hw').symm)
              (finCongr (Nat.add_sub_cancel' hw').symm))).submatrix eN.symm eN.symm) := by
        have hbl := matBlockDiag_congr (isMatCongruent_equiv_and_det.left !![(0 : K), 1; 1, 0])
          hA'_cong
        rcases hbl with ⟨Q, hQ, hQeq⟩
        refine ⟨Q.submatrix eN.symm eN.symm, by rwa [Matrix.det_submatrix_equiv_self], ?_⟩
        rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
          hQeq]
      -- Permute the first `2` indices past the next `2 * w'` indices to match `H_{w' + 1} ⊕ C`.
      let σ : Equiv.Perm (Fin n) :=
        { toFun := fun i =>
            if h1 : i.val < 2 * w' then ⟨i.val + 2, by omega⟩
            else if h2 : i.val < 2 * (w' + 1) then ⟨i.val - 2 * w', by omega⟩
            else i
          invFun := fun i =>
            if h1 : i.val < 2 then ⟨i.val + 2 * w', by omega⟩
            else if h2 : i.val < 2 * (w' + 1) then ⟨i.val - 2, by omega⟩
            else i
          left_inv := fun i => by
            apply Fin.ext
            by_cases h1 : i.val < 2 * w'
            · simp only [h1, ↓reduceDIte, show ¬ i.val + 2 < 2 by omega,
                show i.val + 2 < 2 * (w' + 1) by omega]
              omega
            · by_cases h2 : i.val < 2 * (w' + 1)
              · simp only [h1, h2, ↓reduceDIte, show i.val - 2 * w' < 2 by omega]
                omega
              · simp only [h1, h2, ↓reduceDIte, show ¬ i.val < 2 by omega]
          right_inv := fun i => by
            apply Fin.ext
            by_cases h1 : i.val < 2
            · simp only [h1, ↓reduceDIte, show ¬ i.val + 2 * w' < 2 * w' by omega,
                show i.val + 2 * w' < 2 * (w' + 1) by omega]
              omega
            · by_cases h2 : i.val < 2 * (w' + 1)
              · simp only [h1, h2, ↓reduceDIte, show i.val - 2 < 2 * w' by omega]
                omega
              · simp only [h1, h2, ↓reduceDIte, show ¬ i.val < 2 * w' by omega] }
      have hperm_eq : (((matBlockDiag !![(0 : K), 1; 1, 0]
            ((matBlockDiag (hyperbolicSum K w') C').submatrix
              (finCongr (Nat.add_sub_cancel' hw').symm)
              (finCongr (Nat.add_sub_cancel' hw').symm))).submatrix eN.symm eN.symm).submatrix
            σ σ) =
          (matBlockDiag (hyperbolicSum K (w' + 1)) C).submatrix
            (finCongr (Nat.add_sub_cancel' hw).symm)
            (finCongr (Nat.add_sub_cancel' hw).symm) := by
        ext i j
        have hblock_val : ∀ (a b : Fin n),
            ((matBlockDiag !![(0 : K), 1; 1, 0]
              ((matBlockDiag (hyperbolicSum K w') C').submatrix
                (finCongr (Nat.add_sub_cancel' hw').symm)
                (finCongr (Nat.add_sub_cancel' hw').symm))).submatrix eN.symm eN.symm) a b =
            if ha : a.val < 2 then
              if hb : b.val < 2 then
                if a.val ≠ b.val then 1 else 0
              else 0
            else if ha2 : a.val < 2 * (w' + 1) then
              if hb : b.val < 2 then 0
              else if hb2 : b.val < 2 * (w' + 1) then
                if (a.val - 2) / 2 = (b.val - 2) / 2 ∧ a.val ≠ b.val then 1 else 0
              else 0
            else
              if hb : b.val < 2 * (w' + 1) then 0
              else C' ⟨a.val - 2 * (w' + 1), by omega⟩ ⟨b.val - 2 * (w' + 1), by omega⟩ := by
          intro a b
          simp only [matBlockDiag, Matrix.submatrix_apply]
          by_cases ha : a.val < 2
          · have hsa : finSumFinEquiv.symm (eN.symm a) = Sum.inl ⟨a.val, ha⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eN]
            rw [hsa, dite_eq_left ha]
            by_cases hb : b.val < 2
            · have hsb : finSumFinEquiv.symm (eN.symm b) = Sum.inl ⟨b.val, hb⟩ := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp [eN]
              rw [hsb, dite_eq_left hb]
              have ha01 : a.val = 0 ∨ a.val = 1 := by omega
              have hb01 : b.val = 0 ∨ b.val = 1 := by omega
              rcases ha01 with ha0 | ha1 <;> rcases hb01 with hb0 | hb1
              · simp [ha0, hb0]
              · simp [ha0, hb1]
              · simp [ha1, hb0]
              · simp [ha1, hb1]
            · have hsb : finSumFinEquiv.symm (eN.symm b) = Sum.inr ⟨b.val - 2, by omega⟩ := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp [eN]; omega
              rw [hsb, dite_eq_right hb]; simp
          · have hsa : finSumFinEquiv.symm (eN.symm a) = Sum.inr ⟨a.val - 2, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [eN]; omega
            rw [hsa, dite_eq_right ha]
            by_cases ha2 : a.val < 2 * (w' + 1)
            · rw [dite_eq_left ha2]
              by_cases hb : b.val < 2
              · have hsb : finSumFinEquiv.symm (eN.symm b) = Sum.inl ⟨b.val, hb⟩ := by
                  apply finSumFinEquiv.injective; apply Fin.ext; simp [eN]
                rw [hsb, dite_eq_left hb]; simp
              · have hsb : finSumFinEquiv.symm (eN.symm b) = Sum.inr ⟨b.val - 2, by omega⟩ := by
                  apply finSumFinEquiv.injective; apply Fin.ext; simp [eN]; omega
                rw [hsb, dite_eq_right hb]
                simp only [Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply]
                have hsa2 : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw').symm
                    ⟨a.val - 2, by omega⟩) = Sum.inl ⟨a.val - 2, by omega⟩ := by
                  apply finSumFinEquiv.injective; apply Fin.ext; simp
                rw [hsa2]
                by_cases hb2 : b.val < 2 * (w' + 1)
                · have hsb2 : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw').symm
                      ⟨b.val - 2, by omega⟩) = Sum.inl ⟨b.val - 2, by omega⟩ := by
                    apply finSumFinEquiv.injective; apply Fin.ext; simp
                  rw [hsb2, dite_eq_left hb2]
                  simp only [Matrix.fromBlocks_apply₁₁, hyperbolicSum, Matrix.of_apply]
                  have hneq : (a.val - 2 ≠ b.val - 2) ↔ (a.val ≠ b.val) := by omega
                  simp [hneq]
                · have hsb2 : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw').symm
                      ⟨b.val - 2, by omega⟩) = Sum.inr ⟨b.val - 2 - 2 * w', by omega⟩ := by
                    apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
                  rw [hsb2, dite_eq_right hb2]; simp
            · rw [dite_eq_right ha2]
              have hsa2 : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw').symm
                  ⟨a.val - 2, by omega⟩) = Sum.inr ⟨a.val - 2 * (w' + 1), by omega⟩ := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
              by_cases hb : b.val < 2
              · have hsb : finSumFinEquiv.symm (eN.symm b) = Sum.inl ⟨b.val, hb⟩ := by
                  apply finSumFinEquiv.injective; apply Fin.ext; simp [eN]
                rw [hsb, dite_eq_left (by omega : b.val < 2 * (w' + 1))]; simp
              · have hsb : finSumFinEquiv.symm (eN.symm b) = Sum.inr ⟨b.val - 2, by omega⟩ := by
                  apply finSumFinEquiv.injective; apply Fin.ext; simp [eN]; omega
                rw [hsb]
                simp only [Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply]
                rw [hsa2]
                by_cases hb2 : b.val < 2 * (w' + 1)
                · have hsb2 : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw').symm
                      ⟨b.val - 2, by omega⟩) = Sum.inl ⟨b.val - 2, by omega⟩ := by
                    apply finSumFinEquiv.injective; apply Fin.ext; simp
                  rw [hsb2, dite_eq_left hb2]; simp
                · have hsb2 : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw').symm
                      ⟨b.val - 2, by omega⟩) = Sum.inr ⟨b.val - 2 * (w' + 1), by omega⟩ := by
                    apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
                  rw [hsb2, dite_eq_right hb2]; simp
        rw [Matrix.submatrix_apply, hblock_val (σ i) (σ j)]
        simp only [matBlockDiag, Matrix.submatrix_apply]
        by_cases hi1 : i.val < 2 * w'
        · have hσi : (σ i).val = i.val + 2 := by simp [σ, hi1]
          have hsi : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm i) =
              Sum.inl ⟨i.val, by omega⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
          rw [hsi, dite_eq_right (by omega), dite_eq_left (by omega)]
          by_cases hj1 : j.val < 2 * w'
          · have hσj : (σ j).val = j.val + 2 := by simp [σ, hj1]
            have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
                Sum.inl ⟨j.val, by omega⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
            rw [hsj, dite_eq_right (by omega), dite_eq_left (by omega)]
            simp only [Matrix.fromBlocks_apply₁₁, hyperbolicSum, Matrix.of_apply]
            have h1 : ((σ i).val - 2) / 2 = i.val / 2 := by omega
            have h2' : ((σ j).val - 2) / 2 = j.val / 2 := by omega
            have h3 : (σ i).val ≠ (σ j).val ↔ i.val ≠ j.val := by omega
            simp [h1, h2', h3]
          · by_cases hj2 : j.val < 2 * (w' + 1)
            · have hσj : (σ j).val = j.val - 2 * w' := by simp [σ, hj1, hj2]
              have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
                  Sum.inl ⟨j.val, hj2⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
              rw [hsj, dite_eq_left (by omega)]
              simp only [Matrix.fromBlocks_apply₁₁, hyperbolicSum, Matrix.of_apply]
              have hdiv : i.val / 2 ≠ j.val / 2 := by omega
              simp [hdiv]
            · have hσj : (σ j).val = j.val := by simp [σ, hj1, hj2]
              have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
                  Sum.inr ⟨j.val - 2 * (w' + 1), by omega⟩ := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
              rw [hsj, dite_eq_right (by omega), dite_eq_right (by omega)]; simp
        · by_cases hi2 : i.val < 2 * (w' + 1)
          · have hσi : (σ i).val = i.val - 2 * w' := by simp [σ, hi1, hi2]
            have hsi : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm i) =
                Sum.inl ⟨i.val, hi2⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
            rw [hsi, dite_eq_left (by omega)]
            by_cases hj1 : j.val < 2 * w'
            · have hσj : (σ j).val = j.val + 2 := by simp [σ, hj1]
              have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
                  Sum.inl ⟨j.val, by omega⟩ := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp
              rw [hsj, dite_eq_right (by omega)]
              simp only [Matrix.fromBlocks_apply₁₁, hyperbolicSum, Matrix.of_apply]
              have hdiv : i.val / 2 ≠ j.val / 2 := by omega
              simp [hdiv]
            · by_cases hj2 : j.val < 2 * (w' + 1)
              · have hσj : (σ j).val = j.val - 2 * w' := by simp [σ, hj1, hj2]
                have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
                    Sum.inl ⟨j.val, hj2⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
                rw [hsj, dite_eq_left (by omega)]
                simp only [Matrix.fromBlocks_apply₁₁, hyperbolicSum, Matrix.of_apply]
                have hdiv : i.val / 2 = j.val / 2 := by omega
                have hneq : (σ i).val ≠ (σ j).val ↔ i.val ≠ j.val := by omega
                simp [hdiv, hneq]
              · have hσj : (σ j).val = j.val := by simp [σ, hj1, hj2]
                have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
                    Sum.inr ⟨j.val - 2 * (w' + 1), by omega⟩ := by
                  apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
                rw [hsj, dite_eq_right (by omega)]; simp
          · have hσi : (σ i).val = i.val := by simp [σ, hi1, hi2]
            have hsi : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm i) =
                Sum.inr ⟨i.val - 2 * (w' + 1), by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
            rw [hsi, dite_eq_right (by omega), dite_eq_right (by omega)]
            by_cases hj1 : j.val < 2 * w'
            · have hσj : (σ j).val = j.val + 2 := by simp [σ, hj1]
              have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
                  Sum.inl ⟨j.val, by omega⟩ := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp
              rw [hsj, dite_eq_left (by omega)]; simp
            · by_cases hj2 : j.val < 2 * (w' + 1)
              · have hσj : (σ j).val = j.val - 2 * w' := by simp [σ, hj1, hj2]
                have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
                    Sum.inl ⟨j.val, hj2⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
                rw [hsj, dite_eq_left (by omega)]; simp
              · have hσj : (σ j).val = j.val := by simp [σ, hj1, hj2]
                have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
                    Sum.inr ⟨j.val - 2 * (w' + 1), by omega⟩ := by
                  apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
                rw [hsj, dite_eq_right (by omega)]
                simp [C, hσi, hσj]
      have hA_step3 : IsMatCongruent
          ((matBlockDiag !![(0 : K), 1; 1, 0]
            ((matBlockDiag (hyperbolicSum K w') C').submatrix
              (finCongr (Nat.add_sub_cancel' hw').symm)
              (finCongr (Nat.add_sub_cancel' hw').symm))).submatrix eN.symm eN.symm)
          ((matBlockDiag (hyperbolicSum K (w' + 1)) C).submatrix
            (finCongr (Nat.add_sub_cancel' hw).symm)
            (finCongr (Nat.add_sub_cancel' hw).symm)) := by
        rw [← hperm_eq]
        exact isMatCongruent_of_perm _ σ
      exact ⟨w' + 1, hw, C, hC_symm, hC_det, hC_an,
        isMatCongruent_equiv_and_det.right.right.left hA_step1
          (isMatCongruent_equiv_and_det.right.right.left hA_step2 hA_step3)⟩

private theorem wittIndex_and_maximal_of_split {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n w : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det) (hw : 2 * w ≤ n)
    {C : Matrix (Fin (n - 2 * w)) (Fin (n - 2 * w)) K}
    (han : IsAnisotropic C)
    (hsplit : IsMatCongruent A
      ((matBlockDiag (hyperbolicSum K w) C).submatrix
        (finCongr (Nat.add_sub_cancel' hw).symm) (finCongr (Nat.add_sub_cancel' hw).symm))) :
    wittIndex A = w ∧
    (∃ W : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W ∧ Module.finrank K W = w) ∧
    (∀ W : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W →
      (∀ W' : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W' → W ≤ W' → W = W') →
      Module.finrank K W = w) := by
  set M : Matrix (Fin n) (Fin n) K :=
    (matBlockDiag (hyperbolicSum K w) C).submatrix
      (finCongr (Nat.add_sub_cancel' hw).symm) (finCongr (Nat.add_sub_cancel' hw).symm)
  rcases hsplit with ⟨P, hPdet, hPeq⟩
  -- Standard `w`-dimensional totally isotropic subspace `W0M` for `M` (even hyperbolic indices).
  let W0M : Submodule K (Fin n → K) :=
    { carrier := {x | ∀ i : Fin n, (i.val < 2 * w → i.val % 2 = 1 → x i = 0) ∧
        (2 * w ≤ i.val → x i = 0)}
      add_mem' := fun ha hb i => ⟨fun h1 h2 => by simp [(ha i).left h1 h2, (hb i).left h1 h2],
        fun h1 => by simp [(ha i).right h1, (hb i).right h1]⟩
      zero_mem' := fun _ => ⟨fun _ _ => rfl, fun _ => rfl⟩
      smul_mem' := fun c _ hx i => ⟨fun h1 h2 => by simp [(hx i).left h1 h2],
        fun h1 => by simp [(hx i).right h1]⟩ }
  have hM_entry : ∀ i j : Fin n, M i j =
      if hi : i.val < 2 * w then
        if hj : j.val < 2 * w then
          if i.val / 2 = j.val / 2 ∧ i.val ≠ j.val then 1 else 0
        else 0
      else
        if hj : j.val < 2 * w then 0
        else C ⟨i.val - 2 * w, by omega⟩ ⟨j.val - 2 * w, by omega⟩ := by
    intro i j
    simp only [M, matBlockDiag, Matrix.submatrix_apply]
    by_cases hi : i.val < 2 * w
    · have hsi : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm i) =
          Sum.inl ⟨i.val, hi⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
      rw [hsi, dite_eq_left hi]
      by_cases hj : j.val < 2 * w
      · have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
            Sum.inl ⟨j.val, hj⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
        rw [hsj, dite_eq_left hj]; simp [hyperbolicSum]
      · have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
            Sum.inr ⟨j.val - 2 * w, by omega⟩ := by
          apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
        rw [hsj, dite_eq_right hj]; simp
    · have hsi : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm i) =
          Sum.inr ⟨i.val - 2 * w, by omega⟩ := by
        apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
      rw [hsi, dite_eq_right hi]
      by_cases hj : j.val < 2 * w
      · have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
            Sum.inl ⟨j.val, hj⟩ := by apply finSumFinEquiv.injective; apply Fin.ext; simp
        rw [hsj, dite_eq_left hj]; simp
      · have hsj : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hw).symm j) =
            Sum.inr ⟨j.val - 2 * w, by omega⟩ := by
          apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
        rw [hsj, dite_eq_right hj]; simp
  have hW0M_iso : IsTotallyIsotropicSubspace M W0M := by
    intro x hx y hy
    simp only [symmPair, dotProduct, Matrix.mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < 2 * w
    · by_cases hio : i.val % 2 = 1
      · rw [(hx i).left hi hio, zero_mul]
      · suffices ∑ j : Fin n, M i j * y j = 0 by rw [this, mul_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hM_entry i j, dite_eq_left hi]
        by_cases hj : j.val < 2 * w
        · rw [dite_eq_left hj]
          by_cases hpair : i.val / 2 = j.val / 2 ∧ i.val ≠ j.val
          · have hjo : j.val % 2 = 1 := by omega
            rw [(hy j).left hj hjo, mul_zero]
          · simp [hpair]
        · simp [hj]
    · rw [(hx i).right (by omega), zero_mul]
  have hW0M_dim : Module.finrank K W0M = w := by
    let f : (Fin w → K) →ₗ[K] W0M :=
      { toFun := fun c => ⟨fun i =>
          if h : i.val < 2 * w ∧ i.val % 2 = 0 then c ⟨i.val / 2, by omega⟩ else 0, by
            intro i; constructor
            · intro h1 h2; simp [h2]
            · intro h1; simp [show ¬ i.val < 2 * w by omega]⟩
        map_add' := fun c₁ c₂ => by
          apply Subtype.ext; ext i
          change (if h : i.val < 2 * w ∧ i.val % 2 = 0 then
              (c₁ + c₂) ⟨i.val / 2, by omega⟩ else 0) =
            (if h : i.val < 2 * w ∧ i.val % 2 = 0 then c₁ ⟨i.val / 2, by omega⟩ else 0) +
            (if h : i.val < 2 * w ∧ i.val % 2 = 0 then c₂ ⟨i.val / 2, by omega⟩ else 0)
          by_cases h : i.val < 2 * w ∧ i.val % 2 = 0 <;> simp [h]
        map_smul' := fun r c => by
          apply Subtype.ext; ext i
          change (if h : i.val < 2 * w ∧ i.val % 2 = 0 then (r • c) ⟨i.val / 2, by omega⟩ else 0) =
            r * (if h : i.val < 2 * w ∧ i.val % 2 = 0 then c ⟨i.val / 2, by omega⟩ else 0)
          by_cases h : i.val < 2 * w ∧ i.val % 2 = 0 <;> simp [h] }
    have hf_bij : Function.Bijective f := by
      constructor
      · intro c₁ c₂ heq
        ext k
        have h := congrFun (congrArg Subtype.val heq) ⟨2 * k.val, by omega⟩
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at h
        have hcond : (2 * k.val < 2 * w ∧ (2 * k.val) % 2 = 0) := ⟨by omega, by omega⟩
        rw [dite_eq_left hcond, dite_eq_left hcond] at h
        have hdiv : (⟨(2 * k.val) / 2, by omega⟩ : Fin w) = k := Fin.ext (by dsimp; omega)
        rwa [hdiv] at h
      · rintro ⟨x, hx⟩
        refine ⟨fun k => x ⟨2 * k.val, by omega⟩, ?_⟩
        apply Subtype.ext; ext i
        dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h : i.val < 2 * w ∧ i.val % 2 = 0
        · rw [dite_eq_left h]
          congr 1; apply Fin.ext; dsimp; omega
        · rw [dite_eq_right h]
          by_cases hi : i.val < 2 * w
          · exact ((hx i).left hi (by omega)).symm
          · exact ((hx i).right (by omega)).symm
    rw [← (LinearEquiv.ofBijective f hf_bij).finrank_eq, Module.finrank_fin_fun]
  have hW0M_max : ∀ W' : Submodule K (Fin n → K), IsTotallyIsotropicSubspace M W' →
      W0M ≤ W' → W0M = W' := by
    intro W' hW'iso hle
    apply le_antisymm hle
    intro x hxW'
    -- First show `x` vanishes on odd hyperbolic coordinates (orthogonality to even basis vectors).
    have hodd : ∀ i : Fin n, i.val < 2 * w → i.val % 2 = 1 → x i = 0 := by
      intro i hi hio
      let e : Fin n → K := Pi.single ⟨i.val - 1, by omega⟩ 1
      have heW0 : e ∈ W0M := by
        intro j
        constructor
        · intro hj hjo
          have hne : j ≠ ⟨i.val - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [e, hne]
        · intro hj
          have hne : j ≠ ⟨i.val - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [e, hne]
      have h0 : symmPair M e x = 0 := hW'iso e (hle heW0) x hxW'
      dsimp only [e] at h0
      rw [symmPair, single_dotProduct, one_mul, Matrix.mulVec, dotProduct] at h0
      rw [Finset.sum_eq_single i] at h0
      · rw [hM_entry ⟨i.val - 1, by omega⟩ i, dite_eq_left (by dsimp; omega), dite_eq_left hi] at h0
        have hcond : (i.val - 1) / 2 = i.val / 2 ∧ i.val - 1 ≠ i.val := ⟨by omega, by omega⟩
        simpa [hcond] using h0
      · intro j _ hji
        rw [hM_entry ⟨i.val - 1, by omega⟩ j, dite_eq_left (by dsimp; omega)]
        by_cases hj : j.val < 2 * w
        · rw [dite_eq_left hj]
          have hnot : ¬ ((i.val - 1) / 2 = j.val / 2 ∧ i.val - 1 ≠ j.val) := by
            intro ⟨h1, h2'⟩; apply hji; apply Fin.ext; omega
          simp [hnot]
        · simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Next show `x` vanishes on the anisotropic `C`-tail via `IsAnisotropic C`.
    have htail : ∀ i : Fin n, 2 * w ≤ i.val → x i = 0 := by
      let y : Fin (n - 2 * w) → K := fun k => x ⟨2 * w + k.val, by omega⟩
      have hqM : symmQuad M x = 0 := hW'iso x hxW' x hxW'
      have hqC : symmQuad C y = 0 := by
        rw [← hqM]
        simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec]
        have hsum_eq : ∑ i : Fin n, x i * ∑ j : Fin n, M i j * x j =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => 2 * w ≤ i.val),
              x i * ∑ j ∈ Finset.univ.filter (fun j : Fin n => 2 * w ≤ j.val), M i j * x j := by
          rw [← Finset.sum_subset
            (Finset.filter_subset (fun i : Fin n => 2 * w ≤ i.val) Finset.univ)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi2 : 2 * w ≤ i.val := (Finset.mem_filter.mp hi).right
            congr 1
            rw [← Finset.sum_subset
              (Finset.filter_subset (fun j : Fin n => 2 * w ≤ j.val) Finset.univ)]
            intro j _ hj
            have hj2 : j.val < 2 * w := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj; exact hj
            rw [hM_entry i j, dite_eq_right (by omega), dite_eq_left hj2, zero_mul]
          · intro i _ hi
            have hi2 : i.val < 2 * w := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi; exact hi
            by_cases hio : i.val % 2 = 1
            · rw [hodd i hi2 hio, zero_mul]
            · suffices ∑ j : Fin n, M i j * x j = 0 by rw [this, mul_zero]
              refine Finset.sum_eq_zero fun j _ => ?_
              rw [hM_entry i j, dite_eq_left hi2]
              by_cases hj : j.val < 2 * w
              · rw [dite_eq_left hj]
                by_cases hpair : i.val / 2 = j.val / 2 ∧ i.val ≠ j.val
                · rw [hodd j hj (by omega), mul_zero]
                · simp [hpair]
              · simp [hj]
        rw [hsum_eq]
        refine Finset.sum_bij (fun k _ => (⟨2 * w + k.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro k _; simp
        · intro k₁ _ k₂ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        · intro i hi
          have hi2 : 2 * w ≤ i.val := (Finset.mem_filter.mp hi).right
          refine ⟨⟨i.val - 2 * w, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro k _
          dsimp only [y]
          congr 1
          refine Finset.sum_bij (fun l _ => (⟨2 * w + l.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
          · intro l _; simp
          · intro l₁ _ l₂ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
          · intro j hj
            have hj2 : 2 * w ≤ j.val := (Finset.mem_filter.mp hj).right
            refine ⟨⟨j.val - 2 * w, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro l _
            rw [hM_entry ⟨2 * w + k.val, by omega⟩ ⟨2 * w + l.val, by omega⟩,
              dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
            have hk : (⟨2 * w + k.val - 2 * w, by omega⟩ : Fin (n - 2 * w)) = k :=
              Fin.ext (by dsimp; omega)
            have hl : (⟨2 * w + l.val - 2 * w, by omega⟩ : Fin (n - 2 * w)) = l :=
              Fin.ext (by dsimp; omega)
            rw [hk, hl]
      have hy0 : y = 0 := by
        by_contra hne
        exact han y hne hqC
      intro i hi
      have := congrFun hy0 ⟨i.val - 2 * w, by omega⟩
      dsimp only [y] at this
      have hfin : (⟨2 * w + (i.val - 2 * w), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      rwa [hfin] at this
    exact fun i => ⟨hodd i, htail i⟩
  -- Transport `W0M` back to `A` via `P`: `W0 := W0M.map P.mulVecLin`.
  let L : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofLinearMap P.mulVecLin P⁻¹.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv P hPdet, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul P hPdet, Matrix.mulVecLin_one])
  have hL_pair : ∀ x y, symmPair A (L x) (L y) = symmPair M x y := fun x y => by
    change symmPair A (P.mulVec x) (P.mulVec y) = _
    rw [← symmPair_conj, hPeq]
  let W0 : Submodule K (Fin n → K) := W0M.map L.toLinearMap
  have hW0_iso : IsTotallyIsotropicSubspace A W0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap]
    rw [hL_pair]; exact hW0M_iso x hx y hy
  have hW0_dim : Module.finrank K W0 = w := by
    rw [LinearEquiv.finrank_map_eq, hW0M_dim]
  have hW0_max : ∀ W' : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W' →
      W0 ≤ W' → W0 = W' := by
    intro W' hW'iso hle
    let W'M := W'.map L.symm.toLinearMap
    have hW'M_iso : IsTotallyIsotropicSubspace M W'M := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp only [LinearEquiv.coe_toLinearMap]
      rw [← hL_pair, L.apply_symm_apply, L.apply_symm_apply]
      exact hW'iso x hx y hy
    have hleM : W0M ≤ W'M := by
      intro x hx
      refine ⟨L x, hle ⟨x, hx, rfl⟩, L.symm_apply_apply x⟩
    have heqM := hW0M_max W'M hW'M_iso hleM
    ext y
    constructor
    · exact fun hy => hle hy
    · intro hy
      have hyM : L.symm y ∈ W0M := heqM ▸ ⟨y, hy, rfl⟩
      exact ⟨L.symm y, hyM, L.apply_symm_apply y⟩
  -- By Witt extension, any smaller totally isotropic subspace embeds into a larger one via `O(A)`.
  have hex_super : ∀ (U V : Submodule K (Fin n → K)),
      IsTotallyIsotropicSubspace A U → IsTotallyIsotropicSubspace A V →
      Module.finrank K U ≤ Module.finrank K V →
      ∃ W' : Submodule K (Fin n → K),
        IsTotallyIsotropicSubspace A W' ∧ U ≤ W' ∧ Module.finrank K W' = Module.finrank K V := by
    intro U V hUiso hViso hdim
    let bU := Module.finBasis K U
    let bV := Module.finBasis K V
    let f : U →ₗ[K] (Fin n → K) :=
      V.subtype.comp (bU.constr K fun i => bV ⟨i.val, by omega⟩)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hsub : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hval : (bU.constr K fun i => bV ⟨i.val, by omega⟩) (x - y) = 0 := Subtype.ext hsub
      have hcoeff : ∀ i : Fin (Module.finrank K U), bU.repr (x - y) i = 0 := by
        intro i
        have := congrArg (fun z => bV.equivFun z ⟨i.val, by omega⟩) hval
        rw [← bU.sum_repr (x - y), map_sum, map_sum, Finset.sum_apply, map_zero,
          Pi.zero_apply] at this
        rw [Finset.sum_eq_single i] at this
        · simpa [map_smul, Module.Basis.constr_basis, bV.equivFun_self] using this
        · intro j _ hji
          have hne : (⟨j.val, by omega⟩ : Fin (Module.finrank K V)) ≠ ⟨i.val, by omega⟩ :=
            fun h => hji (Fin.ext (Fin.mk.inj h))
          simp [map_smul, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h0 : bU.repr (x - y) = 0 := Finsupp.ext hcoeff
      exact sub_eq_zero.mp (bU.repr.injective (h0.trans (map_zero _).symm))
    have hf_iso : ∀ x y : U, symmPair A (f x) (f y) = symmPair A x.val y.val := fun x y => by
      have h1 : symmPair A (f x) (f y) = 0 :=
        hViso _ ((bU.constr K fun i => bV ⟨i.val, by omega⟩) x).property
          _ ((bU.constr K fun i => bV ⟨i.val, by omega⟩) y).property
      have h2' : symmPair A x.val y.val = 0 := hUiso x.val x.property y.val y.property
      rw [h1, h2']
    obtain ⟨Q, hQdet, hQorth, hQext⟩ := witt_isometric_extension h2 hA hAdet U f hf_inj hf_iso
    let LQ : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
      LinearEquiv.ofLinearMap Q.mulVecLin Q⁻¹.mulVecLin
        (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv Q hQdet, Matrix.mulVecLin_one])
        (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul Q hQdet, Matrix.mulVecLin_one])
    refine ⟨V.map LQ.symm.toLinearMap, ?_, ?_, LinearEquiv.finrank_map_eq _ V⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp only [LinearEquiv.coe_toLinearMap]
      have h1 : symmPair A (Q.mulVec (LQ.symm x)) (Q.mulVec (LQ.symm y)) =
          symmPair A (LQ.symm x) (LQ.symm y) := by
        rw [← symmPair_conj, hQorth]
      rw [← h1]
      have h2' : Q.mulVec (LQ.symm x) = x := LQ.apply_symm_apply x
      have h3' : Q.mulVec (LQ.symm y) = y := LQ.apply_symm_apply y
      rw [h2', h3']
      exact hViso x hx y hy
    · intro x hx
      refine ⟨Q.mulVec x, ?_, LQ.symm_apply_apply x⟩
      rw [hQext ⟨x, hx⟩]
      exact ((bU.constr K fun i => bV ⟨i.val, by omega⟩) ⟨x, hx⟩).property
  have hle_w : ∀ W : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W →
      Module.finrank K W ≤ w := by
    intro W hWiso
    by_contra hgt
    obtain ⟨W', hW'_iso, hW0_le, hdimW'⟩ := hex_super W0 W hW0_iso hWiso (by omega)
    have heq := hW0_max W' hW'_iso hW0_le
    rw [← heq, hW0_dim] at hdimW'
    omega
  have hmax_eq : ∀ W : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W →
      (∀ W' : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W' → W ≤ W' → W = W') →
      Module.finrank K W = w := by
    intro W hWiso hWmax
    have hle := hle_w W hWiso
    by_contra hne
    obtain ⟨W', hW'_iso, hW_le, hdimW'⟩ := hex_super W W0 hWiso hW0_iso (by omega)
    have heq := hWmax W' hW'_iso hW_le
    rw [← heq, hW0_dim] at hdimW'
    omega
  have hwitt : wittIndex A = w := by
    unfold wittIndex
    have hgr : IsGreatest
        {d : ℕ | ∃ W : Submodule K (Fin n → K),
          IsTotallyIsotropicSubspace A W ∧ Module.finrank K W = d} w := by
      refine ⟨⟨W0, hW0_iso, hW0_dim⟩, ?_⟩
      rintro d ⟨W, hWiso, rfl⟩
      exact hle_w W hWiso
    exact hgr.csSup_eq
  exact ⟨hwitt, ⟨W0, hW0_iso, hW0_dim⟩, hmax_eq⟩

/-- **E. Witt's (1937) Hyperbolic Decomposition Theorem**: every nondegenerate symmetric matrix `A`
splits as `H_{wittIndex A} ⊕ C` with `C` anisotropic, and every inclusion-maximal totally isotropic
subspace has dimension `wittIndex A`. -/
theorem witt_hyperbolic_decomposition {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det) :
    ∃ hw : 2 * wittIndex A ≤ n,
      (∃ W : Submodule K (Fin n → K),
        IsTotallyIsotropicSubspace A W ∧ Module.finrank K W = wittIndex A) ∧
      (∀ W : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W →
        (∀ W' : Submodule K (Fin n → K), IsTotallyIsotropicSubspace A W' → W ≤ W' → W = W') →
        Module.finrank K W = wittIndex A) ∧
      ∃ C : Matrix (Fin (n - 2 * wittIndex A)) (Fin (n - 2 * wittIndex A)) K,
        C.IsSymm ∧ IsUnit C.det ∧ IsAnisotropic C ∧
        IsMatCongruent A
          ((matBlockDiag (hyperbolicSum K (wittIndex A)) C).submatrix
            (finCongr (Nat.add_sub_cancel' hw).symm)
            (finCongr (Nat.add_sub_cancel' hw).symm)) := by
  obtain ⟨w, hw, C, hCsymm, hCdet, hCan, hsplit⟩ := exists_hyperbolic_split h2 hA hAdet
  obtain ⟨hwitt, hex, hmax⟩ := wittIndex_and_maximal_of_split h2 hA hAdet hw hCan hsplit
  subst hwitt
  exact ⟨hw, hex, hmax, C, hCsymm, hCdet, hCan, hsplit⟩

/-- **Uniqueness of Witt's Hyperbolic Decomposition**: if `A ≅ H_w ⊕ C₁` with `C₁` anisotropic and
`A ≅ H_w ⊕ C₂`, then `w = wittIndex A` and `C₁ ≅ C₂`. -/
theorem witt_hyperbolic_uniqueness {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n w : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det) (hw : 2 * w ≤ n)
    {C₁ C₂ : Matrix (Fin (n - 2 * w)) (Fin (n - 2 * w)) K}
    (hC₁ : C₁.IsSymm) (han₁ : IsAnisotropic C₁)
    (hsplit₁ : IsMatCongruent A
      ((matBlockDiag (hyperbolicSum K w) C₁).submatrix
        (finCongr (Nat.add_sub_cancel' hw).symm) (finCongr (Nat.add_sub_cancel' hw).symm)))
    (hC₂ : C₂.IsSymm)
    (hsplit₂ : IsMatCongruent A
      ((matBlockDiag (hyperbolicSum K w) C₂).submatrix
        (finCongr (Nat.add_sub_cancel' hw).symm) (finCongr (Nat.add_sub_cancel' hw).symm))) :
    w = wittIndex A ∧ IsMatCongruent C₁ C₂ := by
  obtain ⟨hwitt, _, _⟩ := wittIndex_and_maximal_of_split h2 hA hAdet hw han₁ hsplit₁
  refine ⟨hwitt.symm, ?_⟩
  have hcong_sub := isMatCongruent_equiv_and_det.right.right.left
    (isMatCongruent_equiv_and_det.right.left hsplit₁) hsplit₂
  have hcong_bl : IsMatCongruent (matBlockDiag (hyperbolicSum K w) C₁)
      (matBlockDiag (hyperbolicSum K w) C₂) := by
    rcases hcong_sub with ⟨P, hP, hPeq⟩
    let e := finCongr (Nat.add_sub_cancel' hw).symm
    have hsub1 : ((matBlockDiag (hyperbolicSum K w) C₁).submatrix e e).submatrix e.symm e.symm =
        matBlockDiag (hyperbolicSum K w) C₁ := by ext i j; simp [e]
    have hsub2 : ((matBlockDiag (hyperbolicSum K w) C₂).submatrix e e).submatrix e.symm e.symm =
        matBlockDiag (hyperbolicSum K w) C₂ := by ext i j; simp [e]
    refine ⟨P.submatrix e.symm e.symm, by rwa [Matrix.det_submatrix_equiv_self], ?_⟩
    rw [← hsub1, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      hPeq, hsub2]
  have ⟨hHsymm, hHdet, _⟩ := hyperbolicSum_spec K w
  have hHunit : IsUnit (hyperbolicSum K w).det := by
    rw [hHdet]; exact (isUnit_one.neg).pow w
  exact witt_cancellation h2 hHsymm hHunit hC₁ hC₂ hcong_bl

/-! ### 2. É. Cartan (1938) and J. Dieudonné's (1948) `≤ n` Householder reflection theorem -/

private theorem det_one_add_sq_zero {K : Type u} [Field K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN2 : N * N = 0) :
    (1 + N).det = 1 := by
  let W : Submodule K (Fin n → K) := LinearMap.ker N.mulVecLin
  obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl W
  let bW := Module.finBasis K W
  let bU := Module.finBasis K U
  let f : (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K U) → K) →ₗ[K]
      (Fin n → K) :=
    { toFun := fun c =>
        (bW.equivFun.symm (fun i => c (Sum.inl i))).val +
        (bU.equivFun.symm (fun j => c (Sum.inr j))).val
      map_add' := fun c₁ c₂ => by
        change (bW.equivFun.symm ((fun i => c₁ (Sum.inl i)) + (fun i => c₂ (Sum.inl i)))).val +
            (bU.equivFun.symm ((fun j => c₁ (Sum.inr j)) + (fun j => c₂ (Sum.inr j)))).val = _
        rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add]
        abel
      map_smul' := fun r c => by
        change (bW.equivFun.symm (r • fun i => c (Sum.inl i))).val +
            (bU.equivFun.symm (r • fun j => c (Sum.inr j))).val =
          r • ((bW.equivFun.symm (fun i => c (Sum.inl i))).val +
            (bU.equivFun.symm (fun j => c (Sum.inr j))).val)
        rw [map_smul, map_smul, SetLike.val_smul, SetLike.val_smul, smul_add] }
  have hf_bij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ heq
      have hsub : (bW.equivFun.symm (fun i => c₁ (Sum.inl i) - c₂ (Sum.inl i))).val +
          (bU.equivFun.symm (fun j => c₁ (Sum.inr j) - c₂ (Sum.inr j))).val = 0 := by
        have h1 : (bW.equivFun.symm ((fun i => c₁ (Sum.inl i)) - (fun i => c₂ (Sum.inl i)))).val =
            (bW.equivFun.symm (fun i => c₁ (Sum.inl i))).val -
              (bW.equivFun.symm (fun i => c₂ (Sum.inl i))).val := by
          rw [map_sub, Submodule.coe_sub]
        have h2 : (bU.equivFun.symm ((fun j => c₁ (Sum.inr j)) - (fun j => c₂ (Sum.inr j)))).val =
            (bU.equivFun.symm (fun j => c₁ (Sum.inr j))).val -
              (bU.equivFun.symm (fun j => c₂ (Sum.inr j))).val := by
          rw [map_sub, Submodule.coe_sub]
        have heq' : (bW.equivFun.symm (fun i => c₁ (Sum.inl i))).val +
            (bU.equivFun.symm (fun j => c₁ (Sum.inr j))).val =
            (bW.equivFun.symm (fun i => c₂ (Sum.inl i))).val +
            (bU.equivFun.symm (fun j => c₂ (Sum.inr j))).val := heq
        change (bW.equivFun.symm ((fun i => c₁ (Sum.inl i)) - (fun i => c₂ (Sum.inl i)))).val +
            (bU.equivFun.symm ((fun j => c₁ (Sum.inr j)) - (fun j => c₂ (Sum.inr j)))).val = 0
        rw [h1, h2]
        have := sub_eq_zero.mpr heq'
        rw [← this]; abel
      have hw0 : (bW.equivFun.symm (fun i => c₁ (Sum.inl i) - c₂ (Sum.inl i))).val = 0 := by
        have hmem : (bW.equivFun.symm (fun i => c₁ (Sum.inl i) - c₂ (Sum.inl i))).val ∈ W ⊓ U :=
          ⟨(bW.equivFun.symm _).property, by
            have := eq_neg_of_add_eq_zero_left hsub
            rw [this]; exact U.neg_mem (bU.equivFun.symm _).property⟩
        rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
      have hu0 : (bU.equivFun.symm (fun j => c₁ (Sum.inr j) - c₂ (Sum.inr j))).val = 0 := by
        rw [hw0, zero_add] at hsub; exact hsub
      have hcL : (fun i => c₁ (Sum.inl i) - c₂ (Sum.inl i)) = 0 := by
        have h1 : bW.equivFun.symm (fun i => c₁ (Sum.inl i) - c₂ (Sum.inl i)) = 0 :=
          Subtype.ext hw0
        have h2 := congrArg bW.equivFun h1
        rw [LinearEquiv.apply_symm_apply, map_zero] at h2
        exact h2
      have hcR : (fun j => c₁ (Sum.inr j) - c₂ (Sum.inr j)) = 0 := by
        have h1 : bU.equivFun.symm (fun j => c₁ (Sum.inr j) - c₂ (Sum.inr j)) = 0 :=
          Subtype.ext hu0
        have h2 := congrArg bU.equivFun h1
        rw [LinearEquiv.apply_symm_apply, map_zero] at h2
        exact h2
      ext s
      cases s with
      | inl i => exact sub_eq_zero.mp (congrFun hcL i)
      | inr j => exact sub_eq_zero.mp (congrFun hcR j)
    · intro x
      have hx : x ∈ W ⊔ U := by rw [hcompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨w, hw, u, hu, rfl⟩
      refine ⟨Sum.elim (bW.equivFun ⟨w, hw⟩) (bU.equivFun ⟨u, hu⟩), ?_⟩
      change (bW.equivFun.symm (bW.equivFun ⟨w, hw⟩)).val +
        (bU.equivFun.symm (bU.equivFun ⟨u, hu⟩)).val = w + u
      simp
  let b := Module.Basis.ofEquivFun (LinearEquiv.ofBijective f hf_bij).symm
  have hb_inl : ∀ i, b (Sum.inl i) ∈ W := by
    intro i
    have : f (Pi.single (Sum.inl i) 1) = (bW.equivFun.symm (Pi.single i 1)).val := by
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : (fun k => (Pi.single (Sum.inl i) (1 : K) :
          Fin (Module.finrank K W) ⊕ Fin (Module.finrank K U) → K)
          (Sum.inl k)) = Pi.single i 1 := by
        ext k; by_cases h : k = i <;> simp [h]
      have h2 : (fun j => (Pi.single (Sum.inl i) (1 : K) :
          Fin (Module.finrank K W) ⊕ Fin (Module.finrank K U) → K)
          (Sum.inr j)) = 0 := by ext j; simp
      rw [h1, h2, map_zero]; simp
    have hmem := (bW.equivFun.symm (Pi.single i 1)).property
    rwa [show b (Sum.inl i) = (bW.equivFun.symm (Pi.single i 1)).val by
      simpa [b, LinearEquiv.ofBijective_apply] using this]
  have hN_into_W : ∀ x, N.mulVec x ∈ W := by
    intro x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hN2, Matrix.zero_mulVec]
  have hblock : LinearMap.toMatrix b b (1 + N).mulVecLin =
      Matrix.fromBlocks 1
        (Matrix.of fun i j => b.repr (N.mulVec (b (Sum.inr j))) (Sum.inl i)) 0 1 := by
    ext t s
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec,
      map_add, b.repr_self]
    cases s with
    | inl i =>
      have hNi : N.mulVec (b (Sum.inl i)) = 0 := LinearMap.mem_ker.mp (hb_inl i)
      rw [hNi, map_zero, add_zero, Finsupp.single_apply]
      cases t with
      | inl i' =>
        by_cases h : i' = i
        · subst h; simp
        · simp [h, Ne.symm h]
      | inr j' => simp
    | inr j =>
      have hNj_W : N.mulVec (b (Sum.inr j)) ∈ W := hN_into_W (b (Sum.inr j))
      have hNj_inr : ∀ j', b.repr (N.mulVec (b (Sum.inr j))) (Sum.inr j') = 0 := by
        let w : W := ⟨N.mulVec (b (Sum.inr j)), hNj_W⟩
        have hrepr : f (Sum.elim (bW.equivFun w) 0) = N.mulVec (b (Sum.inr j)) := by
          change (bW.equivFun.symm (bW.equivFun w)).val + (bU.equivFun.symm 0).val = _
          simp [w]
        have hbrepr : b.repr (N.mulVec (b (Sum.inr j))) =
            Finsupp.equivFunOnFinite.symm (Sum.elim (bW.equivFun w) 0) := by
          ext u
          have := congrArg (fun z => b.repr z u) hrepr.symm
          simpa [b, LinearEquiv.ofBijective_apply] using this
        intro j'; rw [hbrepr]; simp
      cases t with
      | inl i' => simp
      | inr j' =>
        rw [Finsupp.add_apply, hNj_inr j', add_zero, Finsupp.single_apply]
        by_cases h : j' = j
        · subst h; simp
        · simp [h, Ne.symm h]
  rw [← Matrix.det_mulVecLin, ← LinearMap.det_toMatrix b, hblock, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, mul_one]

private theorem siegel_unipotent_of_orth {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {A H : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hH : H.transpose * A * H = A)
    (hnoB : ∀ x : Fin n → K, symmQuad A x ≠ 0 → symmQuad A (H.mulVec x - x) = 0) :
    (H - 1) * (H - 1) = 0 ∧ H.det = 1 ∧
      IsTotallyIsotropicSubspace A (LinearMap.range (H - 1).mulVecLin) ∧
      orthCompl A (LinearMap.range (H - 1).mulVecLin) =
        LinearMap.ker (H - 1).mulVecLin := by
  have hH_det_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr fun h0 =>
    hAdet.ne_zero (by simpa [h0, Matrix.det_mul] using (congrArg Matrix.det hH).symm)
  have hH_pair : ∀ x y, symmPair A (H.mulVec x) (H.mulVec y) = symmPair A x y := fun x y => by
    rw [← symmPair_conj, hH]
  have hall_iso : ∀ x : Fin n → K, symmQuad A (H.mulVec x - x) = 0 := by
    intro x
    by_cases hxq : symmQuad A x = 0
    · by_contra hne
      set c : K := symmPair A (H.mulVec x) x
      have hHx_q : symmQuad A (H.mulVec x) = 0 := by rw [← symmQuad_conj, hH, hxq]
      have hH2x_q : symmQuad A (H.mulVec (H.mulVec x)) = 0 := by rw [← symmQuad_conj, hH, hHx_q]
      have hc_ne : c ≠ 0 := fun hc0 => hne <| by
        rw [symmQuad_sub hA, hHx_q, hxq]
        change 0 - 2 * c + 0 = 0
        rw [hc0]; ring
      have hv1_q : symmQuad A (x + H.mulVec x) ≠ 0 := by
        rw [symmQuad_add hA, hxq, hHx_q,
          (symmQuad_polarization_and_parallelogram hA x (H.mulVec x)).1]
        change 0 + 2 * c + 0 ≠ 0
        rw [zero_add, add_zero]
        exact mul_ne_zero h2 hc_ne
      have h1 := hnoB (x + H.mulVec x) hv1_q
      rw [show H.mulVec (x + H.mulVec x) - (x + H.mulVec x) = H.mulVec (H.mulVec x) - x by
        rw [Matrix.mulVec_add]; abel, symmQuad_sub hA, hH2x_q, hxq] at h1
      have hH2x_x : symmPair A (H.mulVec (H.mulVec x)) x = 0 :=
        (mul_eq_zero.mp (by linear_combination h1 :
          -2 * symmPair A (H.mulVec (H.mulVec x)) x = 0)).resolve_left (neg_ne_zero.mpr h2)
      have hv2_q : symmQuad A (x - H.mulVec x) ≠ 0 := by
        rw [symmQuad_sub hA, hxq, hHx_q,
          (symmQuad_polarization_and_parallelogram hA x (H.mulVec x)).1]
        change 0 - 2 * c + 0 ≠ 0
        rw [zero_sub, add_zero, neg_ne_zero]
        exact mul_ne_zero h2 hc_ne
      have h2' := hnoB (x - H.mulVec x) hv2_q
      rw [show H.mulVec (x - H.mulVec x) - (x - H.mulVec x) =
          (2 : K) • H.mulVec x - (x + H.mulVec (H.mulVec x)) by
          rw [Matrix.mulVec_sub, two_smul]; abel,
        symmQuad_sub hA, symmQuad_smul, hHx_q, symmQuad_add hA, hxq, hH2x_q,
        (symmQuad_polarization_and_parallelogram hA x (H.mulVec (H.mulVec x))).1,
        hH2x_x, symmPair_smul_left, symmPair_add_right,
        (symmQuad_polarization_and_parallelogram hA (H.mulVec x) (H.mulVec (H.mulVec x))).1,
        hH_pair (H.mulVec x) x] at h2'
      have h8c : (-8 : K) * c = 0 := by
        change (2 * 2 * 0 - 2 * (2 * (c + c)) + (0 + 2 * 0 + 0)) = 0 at h2'
        linear_combination h2'
      exact hc_ne ((mul_eq_zero.mp h8c).resolve_left (by
        rw [show (-8 : K) = -(2 * (2 * 2)) by norm_num]
        exact neg_ne_zero.mpr (mul_ne_zero h2 (mul_ne_zero h2 h2))))
    · exact hnoB x hxq
  let W : Submodule K (Fin n → K) := LinearMap.range (H - 1).mulVecLin
  have hW_iso : IsTotallyIsotropicSubspace A W :=
    isTotallyIsotropic_of_symmQuad_eq_zero h2 hA fun _ ⟨x, hx⟩ => by
      rw [← hx, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
      exact hall_iso x
  have hW_perp_eq : orthCompl A W = LinearMap.ker (H - 1).mulVecLin := by
    ext u
    simp only [orthCompl, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
    constructor
    · intro hu
      have h0 : ∀ y, symmPair A (H.mulVec u - u) y = 0 := by
        intro y
        have h1 := hu ((H - 1).mulVec (H⁻¹.mulVec y)) ⟨H⁻¹.mulVec y, rfl⟩
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv H hH_det_unit, Matrix.one_mulVec] at h1
        have hHinv : symmPair A (H.mulVec u) y = symmPair A u (H⁻¹.mulVec y) := by
          have := hH_pair u (H⁻¹.mulVec y)
          rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH_det_unit,
            Matrix.one_mulVec] at this
        rw [symmPair_sub_left, hHinv, ← symmPair_sub_right, ← neg_sub y (H⁻¹.mulVec y),
          symmPair_neg_right, h1, neg_zero]
      have hAu : A.mulVec (H.mulVec u - u) = 0 := by
        ext i
        have := h0 (Pi.single i 1)
        rwa [symmPair, hA.dotProduct_mulVec_comm, single_dotProduct, one_mul] at this
      have hdiff := congrArg A⁻¹.mulVec hAu
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    · rintro hu _ ⟨z, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, symmPair_sub_right,
        ← hH_pair u z, hu, sub_self]
  have hN2 : (H - 1) * (H - 1) = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    have hmem : (H - 1).mulVec (Pi.single j 1) ∈ orthCompl A W :=
      fun y hy => hW_iso _ ⟨Pi.single j 1, rfl⟩ y hy
    rw [hW_perp_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
    exact hmem
  have hH_det_one : H.det = 1 := by
    rw [show H = 1 + (H - 1) by abel]
    exact det_one_add_sq_zero hN2
  exact ⟨hN2, hH_det_one, hW_iso, hW_perp_eq⟩

private theorem list_prod_householderRefl_det {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) {k : ℕ}
    (v : Fin k → Fin n → K) (hv : ∀ i : Fin k, symmQuad A (v i) ≠ 0) :
    (((List.finRange k).map fun i => householderRefl A (v i)).prod).det = (-1 : K) ^ k := by
  have hlist : ∀ l : List (Fin k),
      ((l.map fun i => householderRefl A (v i)).prod).det = (-1 : K) ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, Matrix.det_mul,
        (householderRefl_spec hA (hv i)).right.right.right.left, ih, List.length_cons, pow_succ']
  simpa [List.length_finRange] using hlist (List.finRange k)

private theorem householderRefl_cons_prod {K : Type u} [Field K] {n : ℕ}
    {A H : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) {u : Fin n → K}
    (hu : symmQuad A u ≠ 0) {k : ℕ} {v : Fin k → Fin n → K}
    (hv : ∀ i : Fin k, symmQuad A (v i) ≠ 0)
    (hprod : householderRefl A u * H =
      ((List.finRange k).map fun i => householderRefl A (v i)).prod) :
    (∀ i : Fin (k + 1), symmQuad A ((Fin.cons u v : Fin (k + 1) → Fin n → K) i) ≠ 0) ∧
    H = ((List.finRange (k + 1)).map fun i =>
      householderRefl A ((Fin.cons u v : Fin (k + 1) → Fin n → K) i)).prod ∧
    H.det = (-1 : K) ^ (k + 1) := by
  let v' : Fin (k + 1) → Fin n → K := Fin.cons u v
  have hv' : ∀ i : Fin (k + 1), symmQuad A (v' i) ≠ 0 := Fin.cases hu hv
  have hH : H = ((List.finRange (k + 1)).map fun i => householderRefl A (v' i)).prod := by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    have hmap : ((List.finRange k).map ((fun i => householderRefl A (v' i)) ∘ Fin.succ)) =
        (List.finRange k).map (fun i => householderRefl A (v i)) := rfl
    rw [hmap, ← hprod]
    dsimp only [v']
    rw [Fin.cons_zero, ← Matrix.mul_assoc, (householderRefl_spec hA hu).2.2.1, Matrix.one_mul]
  exact ⟨hv', hH, hH ▸ list_prod_householderRefl_det hA _ hv'⟩

/-- **É. Cartan (1938) & J. Dieudonné's (1948) Reflection Theorem**: every orthogonal matrix
`Gᵀ A G = A` over any field with `(2 : K) ≠ 0` is a product of `k ≤ n` Householder reflections
with `G.det = (-1)^k` (covering all Case-C unipotent Siegel elements over `𝔽_3`). -/
theorem cartan_dieudonne_reflections {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {A G : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hG : G.transpose * A * G = A) :
    ∃ (k : ℕ) (v : Fin k → Fin n → K),
      k ≤ n ∧
      (∀ i : Fin k, symmQuad A (v i) ≠ 0) ∧
      G = ((List.finRange k).map fun i => householderRefl A (v i)).prod ∧
      G.det = (-1 : K) ^ k := by
  induction n with
  | zero =>
    refine ⟨0, Fin.elim0, le_rfl, fun i => i.elim0, ?_, ?_⟩
    · ext i; exact i.elim0
    · simp [Matrix.det_isEmpty]
  | succ n ih =>
    -- Case A helper: if `G` fixes an anisotropic vector `v₀`, factor `G` in `≤ n` reflections.
    have hcaseA : ∀ (H : Matrix (Fin (n + 1)) (Fin (n + 1)) K),
        H.transpose * A * H = A →
        ∀ v₀ : Fin (n + 1) → K, symmQuad A v₀ ≠ 0 → H.mulVec v₀ = v₀ →
        ∃ (k : ℕ) (v : Fin k → Fin (n + 1) → K),
          k ≤ n ∧ (∀ i : Fin k, symmQuad A (v i) ≠ 0) ∧
          H = ((List.finRange k).map fun i => householderRefl A (v i)).prod ∧
          H.det = (-1 : K) ^ k := by
      intro H hH v₀ hv₀ hHv₀
      let V₀ : Submodule K (Fin (n + 1) → K) := Submodule.span K {v₀}
      let P : Submodule K (Fin (n + 1) → K) := orthCompl A V₀
      have hv₀_ne : v₀ ≠ 0 := fun h0 => hv₀ (by simp [h0, symmQuad, symmPair])
      have hV₀_dim : Module.finrank K V₀ = 1 := finrank_span_singleton hv₀_ne
      have hP_dim : Module.finrank K P = n := by
        have : Module.finrank K P + Module.finrank K V₀ = n + 1 := finrank_orthCompl hA hAdet V₀
        omega
      have hV₀_rad : V₀ ⊓ P = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x ⟨hxV, hxP⟩
        rcases Submodule.mem_span_singleton.mp hxV with ⟨c, rfl⟩
        have h0 := hxP v₀ (Submodule.subset_span (Set.mem_singleton v₀))
        rw [symmPair_smul_left] at h0
        rcases mul_eq_zero.mp h0 with rfl | hq
        · simp
        · exact absurd hq hv₀
      have hsup : V₀ ⊔ P = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have h := Submodule.finrank_sup_add_finrank_inf_eq V₀ P
        rw [hV₀_rad, finrank_bot, add_zero, hV₀_dim, hP_dim] at h
        rw [h, Module.finrank_fin_fun, add_comm]
      let bP : Module.Basis (Fin n) K P := (Module.finBasis K P).reindex (finCongr hP_dim)
      let φ : (Fin n → K) →ₗ[K] (Fin (n + 1) → K) := P.subtype.comp bP.equivFun.symm.toLinearMap
      let B : Matrix (Fin (n + 1)) (Fin n) K := LinearMap.toMatrix' φ
      let A' : Matrix (Fin n) (Fin n) K := B.transpose * A * B
      have hB_mulVec : ∀ u, B.mulVec u = φ u := fun u => by
        rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
      have hA'_symm : A'.IsSymm := isSymm_conj hA B
      have hφ_pair : ∀ u y, symmPair A (φ u) (φ y) = symmPair A' u y := fun u y => by
        rw [← hB_mulVec u, ← hB_mulVec y, symmPair_conj]
      have hφ_quad : ∀ u, symmQuad A (φ u) = symmQuad A' u := fun u => hφ_pair u u
      have hA'_det : IsUnit A'.det := by
        rw [isUnit_iff_ne_zero]
        intro hdet0
        obtain ⟨u, hu0, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        have hP_orth : ∀ b ∈ P, symmPair A b (φ u) = 0 := fun b hb => by
          rw [show b = φ (bP.equivFun ⟨b, hb⟩) from
            congrArg Subtype.val (bP.equivFun.symm_apply_apply ⟨b, hb⟩).symm,
            hφ_pair, symmPair, hAu, dotProduct_zero]
        have hv₀_orth : symmPair A v₀ (φ u) = 0 :=
          hA.dotProduct_mulVec_comm.trans
            ((bP.equivFun.symm u).property v₀ (Submodule.subset_span (Set.mem_singleton v₀)))
        have hAφu : A.mulVec (φ u) = 0 := by
          ext i
          have hmem : Pi.single i (1 : K) ∈ V₀ ⊔ P := hsup ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hmem with ⟨v, hv, b, hb, hvb⟩
          rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
          have h0 : symmPair A (Pi.single i 1) (φ u) = 0 := by
            rw [← hvb, symmPair_add_left, symmPair_smul_left, hv₀_orth, mul_zero,
              hP_orth b hb, add_zero]
          simpa [symmPair, single_dotProduct] using h0
        have hφu0 : φ u = 0 := by
          have := congrArg A⁻¹.mulVec hAφu
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
        exact hu0 ((LinearEquiv.map_eq_zero_iff bP.equivFun.symm).mp (Subtype.ext hφu0))
      have hHP : ∀ p ∈ P, H.mulVec p ∈ P := by
        intro p hp x hx
        rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        rw [symmPair_smul_right, ← hHv₀, ← symmPair_conj, hH, hp v₀
          (Submodule.subset_span (Set.mem_singleton v₀)), mul_zero]
      let h_res : P →ₗ[K] P := H.mulVecLin.restrict hHP
      let H' : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix bP bP h_res
      have hH'_mulVec : ∀ u, H.mulVec (φ u) = φ (H'.mulVec u) := fun u => by
        have h := LinearMap.toMatrix_mulVec_repr bP bP h_res (bP.equivFun.symm u)
        change H'.mulVec (bP.equivFun (bP.equivFun.symm u)) =
          bP.equivFun (h_res (bP.equivFun.symm u)) at h
        rw [bP.equivFun.apply_symm_apply] at h
        have h' := congrArg bP.equivFun.symm h.symm
        rw [bP.equivFun.symm_apply_apply] at h'
        exact congrArg Subtype.val h'
      have hH'_orth : H'.transpose * A' * H' = A' := by
        ext i j
        rw [← symmPair_single (H'.transpose * A' * H') i j, symmPair_conj, ← hφ_pair,
          ← hH'_mulVec, ← hH'_mulVec, ← symmPair_conj, hH, hφ_pair, symmPair_single]
      obtain ⟨k, w, hk_le, hw_ne, hH'_prod, _⟩ := ih hA'_symm hA'_det hH'_orth
      let v : Fin k → Fin (n + 1) → K := fun i => φ (w i)
      have hv_ne : ∀ i : Fin k, symmQuad A (v i) ≠ 0 := fun i => by
        dsimp only [v]; rw [hφ_quad]; exact hw_ne i
      have horth_v₀ : ∀ u, symmPair A (φ u) v₀ = 0 := fun u =>
        (bP.equivFun.symm u).property v₀ (Submodule.subset_span (Set.mem_singleton v₀))
      have hrefl_compat : ∀ u y,
          (householderRefl A (φ u)).mulVec (φ y) = φ ((householderRefl A' u).mulVec y) := by
        intro u y
        rw [mulVec_householderRefl hA, mulVec_householderRefl hA'_symm, hφ_quad, hφ_pair,
          map_sub, map_smul]
      have hlist : ∀ l : List (Fin k),
          ((l.map fun i => householderRefl A (v i)).prod).mulVec v₀ = v₀ ∧
          ∀ x, ((l.map fun i => householderRefl A (v i)).prod).mulVec (φ x) =
            φ (((l.map fun i => householderRefl A' (w i)).prod).mulVec x) := by
        intro l
        induction l with
        | nil => simp
        | cons i l ihl =>
          simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ihl.1, ihl.2]
          refine ⟨(householderRefl_spec hA (hv_ne i)).2.2.2.2.2 v₀ (horth_v₀ (w i)),
            fun x => hrefl_compat (w i) _⟩
      obtain ⟨hP_v₀, hP_φ⟩ := hlist (List.finRange k)
      have hH_eq : H = ((List.finRange k).map fun i => householderRefl A (v i)).prod := by
        apply Matrix.ext_of_mulVec_single
        intro j
        have hmem : Pi.single j (1 : K) ∈ V₀ ⊔ P := hsup ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hmem with ⟨a, ha, p, hp, hap⟩
        rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
        have hp_eq : p = φ (bP.equivFun ⟨p, hp⟩) :=
          congrArg Subtype.val (bP.equivFun.symm_apply_apply ⟨p, hp⟩).symm
        rw [← hap, hp_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hHv₀, hP_v₀, hH'_mulVec, hP_φ, ← hH'_prod]
      exact ⟨k, v, hk_le, hv_ne, hH_eq, hH_eq ▸ list_prod_householderRefl_det hA v hv_ne⟩
    -- Case A/B combined helper: any orthogonal `H` in Case A or B factors into `≤ n + 1` refls.
    have hcaseAB : ∀ (H : Matrix (Fin (n + 1)) (Fin (n + 1)) K),
        H.transpose * A * H = A →
        (∃ v₀ : Fin (n + 1) → K, symmQuad A v₀ ≠ 0 ∧ H.mulVec v₀ = v₀) ∨
        (∃ v₀ : Fin (n + 1) → K, symmQuad A v₀ ≠ 0 ∧ symmQuad A (H.mulVec v₀ - v₀) ≠ 0) →
        ∃ (k : ℕ) (v : Fin k → Fin (n + 1) → K),
          k ≤ n + 1 ∧ (∀ i : Fin k, symmQuad A (v i) ≠ 0) ∧
          H = ((List.finRange k).map fun i => householderRefl A (v i)).prod ∧
          H.det = (-1 : K) ^ k := by
      intro H hH hAB
      rcases hAB with ⟨v₀, hv₀, hfix⟩ | ⟨v₀, hv₀, hsub⟩
      · obtain ⟨k, v, hk, hv, heq, hdet⟩ := hcaseA H hH v₀ hv₀ hfix
        exact ⟨k, v, by omega, hv, heq, hdet⟩
      · let u := H.mulVec v₀ - v₀
        have hq : symmQuad A (H.mulVec v₀) = symmQuad A v₀ := by rw [← symmQuad_conj, hH]
        have hRu : (householderRefl A u).mulVec (H.mulVec v₀) = v₀ :=
          householderRefl_sub_mulVec hA hq hsub
        let H' := householderRefl A u * H
        have hH'_orth : H'.transpose * A * H' = A := (householderRefl_mul_conj hA hsub).trans hH
        have hH'_fix : H'.mulVec v₀ = v₀ := by
          dsimp only [H']; rw [← Matrix.mulVec_mulVec]; exact hRu
        obtain ⟨k, v, hk, hv, hH'_eq, _⟩ := hcaseA H' hH'_orth v₀ hv₀ hH'_fix
        obtain ⟨hv', hprod, hdet⟩ := householderRefl_cons_prod hA hsub hv hH'_eq
        exact ⟨k + 1, Fin.cons u v, by omega, hv', hprod, hdet⟩
    -- Main split: check if `G` is in Case A/B, otherwise Case C (unipotent Siegel).
    by_cases hAB :
        (∃ v₀ : Fin (n + 1) → K, symmQuad A v₀ ≠ 0 ∧ G.mulVec v₀ = v₀) ∨
        (∃ v₀ : Fin (n + 1) → K, symmQuad A v₀ ≠ 0 ∧ symmQuad A (G.mulVec v₀ - v₀) ≠ 0)
    · exact hcaseAB G hG hAB
    · push Not at hAB
      obtain ⟨hnoA, hnoB⟩ := hAB
      -- Case C: prove `G` is unipotent `(G - 1)^2 = 0`, `Even (n + 1)`, and `G.det = 1`.
      obtain ⟨_, hG_det_one, hW_iso, hW_perp_eq⟩ := siegel_unipotent_of_orth h2 hA hAdet hG hnoB
      let W : Submodule K (Fin (n + 1) → K) := LinearMap.range (G - 1).mulVecLin
      have hW_eq_perp : W = orthCompl A W := by
        apply le_antisymm hW_iso
        conv_rhs => rw [← orthCompl_orthCompl hA hAdet W]
        refine isTotallyIsotropic_of_symmQuad_eq_zero h2 hA fun z hz => by
          by_contra hq
          refine hnoA z hq ?_
          rwa [hW_perp_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
            Matrix.one_mulVec, sub_eq_zero] at hz
      have hEven : Even (n + 1) := by
        have hdim := finrank_orthCompl hA hAdet W
        rw [← hW_eq_perp] at hdim
        exact ⟨Module.finrank K W, by omega⟩
      have hex_aniso : ∃ v₀ : Fin (n + 1) → K, symmQuad A v₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hA0 : A = 0 := symm_eq_of_symmQuad_eq h2 hA Matrix.isSymm_zero
          fun x => (hall x).trans (by simp [symmQuad, symmPair])
        exact hAdet.ne_zero (hA0 ▸ Matrix.det_zero)
      obtain ⟨v₀, hv₀⟩ := hex_aniso
      let G' := householderRefl A v₀ * G
      have hG'_orth : G'.transpose * A * G' = A := (householderRefl_mul_conj hA hv₀).trans hG
      have hG'_det : G'.det = -1 := by
        dsimp only [G']
        rw [Matrix.det_mul, (householderRefl_spec hA hv₀).2.2.2.1, hG_det_one, mul_one]
      have hG'_AB :
          (∃ v₁ : Fin (n + 1) → K, symmQuad A v₁ ≠ 0 ∧ G'.mulVec v₁ = v₁) ∨
          (∃ v₁ : Fin (n + 1) → K, symmQuad A v₁ ≠ 0 ∧ symmQuad A (G'.mulVec v₁ - v₁) ≠ 0) := by
        by_contra hnot
        push Not at hnot
        exact h2 (by
          linear_combination (siegel_unipotent_of_orth h2 hA hAdet hG'_orth hnot.2).2.1.symm.trans
            hG'_det)
      obtain ⟨k', v', hk'_le, hv'_ne, hG'_prod, hG'_det_pow⟩ := hcaseAB G' hG'_orth hG'_AB
      have hk'_odd : Odd k' := by
        rw [Nat.odd_iff]
        by_contra hne
        have hev : Even k' := Nat.even_iff.mpr (by omega)
        rw [hG'_det, hev.neg_one_pow] at hG'_det_pow
        exact h2 (by linear_combination -hG'_det_pow)
      have hk'_lt : k' + 1 ≤ n + 1 := by
        obtain ⟨a, ha⟩ := hEven
        obtain ⟨b, hb⟩ := hk'_odd
        omega
      obtain ⟨hv_ne, hG_eq, hG_det⟩ := householderRefl_cons_prod hA hv₀ hv'_ne hG'_prod
      exact ⟨k' + 1, Fin.cons v₀ v', hk'_lt, hv_ne, hG_eq, hG_det⟩

/-- Sharpness of Cartan–Dieudonné at `-1`: every factorization of `-1` as a product of Householder
reflections uses at least `n` reflections (even for singular symmetric `A`). -/
theorem cartan_dieudonne_neg_one_sharp {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    (v : Fin k → Fin n → K) (hv : ∀ i : Fin k, symmQuad A (v i) ≠ 0)
    (heq : (-1 : Matrix (Fin n) (Fin n) K) =
      ((List.finRange k).map fun i => householderRefl A (v i)).prod) :
    n ≤ k := by
  let φ : Fin k → (Fin n → K) →ₗ[K] K := fun i =>
    { toFun := fun x => symmPair A (v i) x
      map_add' := fun x y => symmPair_add_right A (v i) x y
      map_smul' := fun c x => by simp [symmPair_smul_right] }
  have hcodim : ∀ l : List (Fin k),
      n ≤ Module.finrank K ((⨅ i ∈ l, LinearMap.ker (φ i)) : Submodule K (Fin n → K)) +
        l.length := by
    intro l
    induction l with
    | nil =>
      have htop : ((⨅ i ∈ ([] : List (Fin k)), LinearMap.ker (φ i)) :
          Submodule K (Fin n → K)) = ⊤ := by simp
      rw [htop, finrank_top, Module.finrank_fin_fun, List.length_nil, add_zero]
    | cons i l ih =>
      rw [List.length_cons]
      have hinf : ((⨅ j ∈ (i :: l), LinearMap.ker (φ j)) : Submodule K (Fin n → K)) =
          LinearMap.ker (φ i) ⊓ (⨅ j ∈ l, LinearMap.ker (φ j)) := by
        simp [iInf_or, iInf_inf_eq]
      rw [hinf]
      have hdim_ker : n ≤ Module.finrank K (LinearMap.ker (φ i)) + 1 := by
        have hr := LinearMap.finrank_range_add_finrank_ker (φ i)
        have hle1 : Module.finrank K (LinearMap.range (φ i)) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range (φ i))
          simpa using this
        rw [Module.finrank_fin_fun] at hr
        omega
      let Lsub : Submodule K (Fin n → K) := ⨅ j ∈ l, LinearMap.ker (φ j)
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (φ i)) Lsub
      have hsup_le : Module.finrank K ((LinearMap.ker (φ i) ⊔ Lsub : Submodule K (Fin n → K))) ≤
          n := by
        have := Submodule.finrank_le (LinearMap.ker (φ i) ⊔ Lsub)
        rwa [Module.finrank_fin_fun] at this
      change n ≤ Module.finrank K Lsub + l.length at ih
      change n ≤ Module.finrank K ((LinearMap.ker (φ i) ⊓ Lsub : Submodule K (Fin n → K))) +
        (l.length + 1)
      omega
  set K₀ : Submodule K (Fin n → K) := ⨅ i ∈ List.finRange k, LinearMap.ker (φ i)
  have hK₀_bot : K₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hfix : ∀ l : List (Fin k), (∀ i ∈ l, x ∈ LinearMap.ker (φ i)) →
        ((l.map fun i => householderRefl A (v i)).prod).mulVec x = x := by
      intro l hl
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
          ih (fun j hj => hl j (List.mem_cons_of_mem i hj))]
        exact (householderRefl_spec hA (hv i)).right.right.right.right.right x
          (LinearMap.mem_ker.mp (hl i List.mem_cons_self))
    have hprod_x : (((List.finRange k).map fun i => householderRefl A (v i)).prod).mulVec x = x :=
      hfix (List.finRange k) fun i hi => by
        have := (Submodule.mem_iInf _).mp hx i
        exact (Submodule.mem_iInf _).mp this hi
    rw [← heq, Matrix.neg_mulVec, Matrix.one_mulVec] at hprod_x
    have h2x : (2 : K) • x = 0 := by
      rw [two_smul]
      linear_combination -hprod_x
    exact (smul_eq_zero.mp h2x).resolve_left h2
  have hbound := hcodim (List.finRange k)
  change n ≤ Module.finrank K K₀ + (List.finRange k).length at hbound
  rw [hK₀_bot, finrank_bot, zero_add, List.length_finRange] at hbound
  exact hbound

/-! ### 3. J. J. Sylvester's (1852) law of inertia over all linearly ordered fields (`0 Real`) -/

/-- A subspace `W` is strictly positive-definite for `A` when `0 < symmQuad A x` for every
nonzero `x ∈ W`. -/
@[expose] def IsPosDefSubspace {K : Type u} [Field K] [LinearOrder K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (W : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ W, x ≠ 0 → 0 < symmQuad A x

/-- A subspace `W` is strictly negative-definite for `A` when `symmQuad A x < 0` for every
nonzero `x ∈ W`. -/
@[expose] def IsNegDefSubspace {K : Type u} [Field K] [LinearOrder K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (W : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ W, x ≠ 0 → symmQuad A x < 0

/-- Positive index of inertia of `A`: maximum dimension of a strictly positive-definite
subspace. -/
@[expose] noncomputable def posInertia {K : Type u} [Field K] [LinearOrder K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : ℕ :=
  sSup {d : ℕ | ∃ W : Submodule K (Fin n → K), IsPosDefSubspace A W ∧ Module.finrank K W = d}

/-- Negative index of inertia of `A`: maximum dimension of a strictly negative-definite
subspace. -/
@[expose] noncomputable def negInertia {K : Type u} [Field K] [LinearOrder K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : ℕ :=
  sSup {d : ℕ | ∃ W : Submodule K (Fin n → K), IsNegDefSubspace A W ∧ Module.finrank K W = d}

private theorem posDef_restrict_iff {K : Type u} [Field K] [LinearOrder K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (W : Submodule K (Fin n → K)) :
    (((Matrix.toBilin' A).toQuadraticMap).restrict W).PosDef ↔ IsPosDefSubspace A W := by
  constructor
  · intro h x hx hne
    have := h ⟨x, hx⟩ (by simpa [Submodule.mk_eq_zero] using hne)
    simpa [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toBilin'_apply', symmQuad, symmPair] using this
  · intro h ⟨x, hx⟩ hne
    have hne' : x ≠ 0 := fun h0 => hne (Subtype.ext h0)
    simpa [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toBilin'_apply', symmQuad, symmPair] using h x hx hne'

private theorem negDef_restrict_iff {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (W : Submodule K (Fin n → K)) :
    ((-((Matrix.toBilin' A).toQuadraticMap)).restrict W).PosDef ↔ IsNegDefSubspace A W := by
  constructor
  · intro h x hx hne
    have h0 := h ⟨x, hx⟩ (by simpa [Submodule.mk_eq_zero] using hne)
    simp only [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toBilin'_apply'] at h0
    exact neg_pos.mp h0
  · intro h ⟨x, hx⟩ hne
    have hne' : x ≠ 0 := fun h0 => hne (Subtype.ext h0)
    simp only [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toBilin'_apply']
    exact neg_pos.mpr (h x hx hne')

private theorem posInertia_eq_sigPos {K : Type u} [Field K] [LinearOrder K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    posInertia A = sigPos ((Matrix.toBilin' A).toQuadraticMap) := by
  unfold posInertia
  have hset : {d : ℕ | ∃ W : Submodule K (Fin n → K),
      IsPosDefSubspace A W ∧ Module.finrank K W = d} =
      {r : ℕ | ∃ W : Submodule K (Fin n → K),
        Module.finrank K W = r ∧ (((Matrix.toBilin' A).toQuadraticMap).restrict W).PosDef} := by
    ext d
    simp only [Set.mem_ofPred_eq, posDef_restrict_iff, and_comm]
  rw [hset]
  exact (sigPos_isGreatest ((Matrix.toBilin' A).toQuadraticMap)).csSup_eq

private theorem negInertia_eq_sigNeg {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    negInertia A = sigNeg ((Matrix.toBilin' A).toQuadraticMap) := by
  unfold negInertia
  have hset : {d : ℕ | ∃ W : Submodule K (Fin n → K),
      IsNegDefSubspace A W ∧ Module.finrank K W = d} =
      {r : ℕ | ∃ W : Submodule K (Fin n → K),
        Module.finrank K W = r ∧ ((-((Matrix.toBilin' A).toQuadraticMap)).restrict W).PosDef} := by
    ext d
    simp only [Set.mem_ofPred_eq, negDef_restrict_iff, and_comm]
  rw [hset]
  exact (sigNeg_isGreatest ((Matrix.toBilin' A).toQuadraticMap)).csSup_eq

/-- **J. J. Sylvester's (1852) Law of Inertia** over every linearly ordered field: positive and
negative diagonal entry counts equal `posInertia A` and `negInertia A`, both are attained by
subspaces, and they sum to `A.rank`. -/
theorem sylvester_law_of_inertia {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    {d : Fin n → K} (hd : IsMatCongruent A (Matrix.diagonal d)) :
    (Finset.univ.filter fun i : Fin n => 0 < d i).card = posInertia A ∧
    (Finset.univ.filter fun i : Fin n => d i < 0).card = negInertia A ∧
    posInertia A + negInertia A = A.rank ∧
    (∃ W : Submodule K (Fin n → K), IsPosDefSubspace A W ∧ Module.finrank K W = posInertia A) ∧
    (∃ W : Submodule K (Fin n → K), IsNegDefSubspace A W ∧ Module.finrank K W = negInertia A) := by
  rcases hd with ⟨P, hPdet, hPeq⟩
  let Q : QuadraticForm K (Fin n → K) := (Matrix.toBilin' A).toQuadraticMap
  let L : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofLinearMap P.mulVecLin P⁻¹.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv P hPdet, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul P hPdet, Matrix.mulVecLin_one])
  let iso : QuadraticMap.IsometryEquiv (QuadraticMap.weightedSumSquares K d) Q :=
    { toLinearEquiv := L
      map_app' := fun x => by
        change Q (L x) = QuadraticMap.weightedSumSquares K d x
        have hQx : Q (L x) = symmQuad A (P.mulVec x) := by
          simp [Q, L, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply',
            symmQuad, symmPair]
        rw [hQx, ← symmQuad_conj, hPeq, QuadraticMap.weightedSumSquares_apply]
        simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec_diagonal, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hequiv : Q.Equivalent (QuadraticMap.weightedSumSquares K d) := ⟨iso.symm⟩
  have hpos : (Finset.univ.filter fun i : Fin n => 0 < d i).card = posInertia A := by
    rw [posInertia_eq_sigPos, QuadraticForm.sigPos_of_equiv_weightedSumSquares hequiv]
    have hset : ({i : Fin n | 0 < d i} : Set (Fin n)) =
        ↑(Finset.univ.filter fun i : Fin n => 0 < d i) := by
      ext i; simp
    rw [hset, Set.ncard_coe_finset]
  have hneg : (Finset.univ.filter fun i : Fin n => d i < 0).card = negInertia A := by
    rw [negInertia_eq_sigNeg, QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequiv]
    have hset : ({i : Fin n | d i < 0} : Set (Fin n)) =
        ↑(Finset.univ.filter fun i : Fin n => d i < 0) := by
      ext i; simp
    rw [hset, Set.ncard_coe_finset]
  have hrank : posInertia A + negInertia A = A.rank := by
    rw [← hpos, ← hneg]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => 0 < d i)
        (Finset.univ.filter fun i : Fin n => d i < 0) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun i : Fin n => 0 < d i) ∪
        (Finset.univ.filter fun i : Fin n => d i < 0) =
        Finset.univ.filter fun i : Fin n => d i ≠ 0 := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_iff_lt_or_gt,
        or_comm]
    rw [hunion, ← Fintype.card_subtype, ← Matrix.rank_diagonal, ← hPeq,
      Matrix.rank_mul_eq_left_of_isUnit_det P (P.transpose * A) hPdet,
      Matrix.rank_mul_eq_right_of_isUnit_det P.transpose A (by rwa [Matrix.det_transpose])]
  have hattPos : ∃ W : Submodule K (Fin n → K),
      IsPosDefSubspace A W ∧ Module.finrank K W = posInertia A := by
    obtain ⟨W, hdim, hdef⟩ := exists_finrank_eq_sigPos_and_posDef Q
    exact ⟨W, (posDef_restrict_iff A W).mp hdef, hdim.trans (posInertia_eq_sigPos A).symm⟩
  have hattNeg : ∃ W : Submodule K (Fin n → K),
      IsNegDefSubspace A W ∧ Module.finrank K W = negInertia A := by
    obtain ⟨W, hdim, hdef⟩ := exists_finrank_eq_sigNeg_and_negDef Q
    exact ⟨W, (negDef_restrict_iff A W).mp hdef, hdim.trans (negInertia_eq_sigNeg A).symm⟩
  exact ⟨hpos, hneg, hrank, hattPos, hattNeg⟩

/-- Complete congruence classification (`iff`) over Euclidean linearly ordered fields (where every
strictly positive element is a square): `A ≅ B` iff `posInertia` and `negInertia` coincide. -/
theorem isMatCongruent_iff_inertia_of_pos_isSquare {K : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (hsq : ∀ x : K, 0 < x → IsSquare x) {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hB : B.IsSymm) :
    IsMatCongruent A B ↔ posInertia A = posInertia B ∧ negInertia A = negInertia B := by
  have h2 : (2 : K) ≠ 0 := (by linarith : (0 : K) < 2).ne'
  constructor
  · intro hAB
    obtain ⟨d, hdA⟩ := exists_isMatCongruent_diagonal h2 hA
    have hdB : IsMatCongruent B (Matrix.diagonal d) :=
      isMatCongruent_equiv_and_det.right.right.left
        (isMatCongruent_equiv_and_det.right.left hAB) hdA
    have hSA := sylvester_law_of_inertia hdA
    have hSB := sylvester_law_of_inertia hdB
    exact ⟨hSA.left.symm.trans hSB.left, hSA.right.left.symm.trans hSB.right.left⟩
  · rintro ⟨hpos, hneg⟩
    -- Normalize any symmetric matrix to a `{1, -1, 0}` diagonal form.
    have hnorm : ∀ (X : Matrix (Fin n) (Fin n) K), X.IsSymm →
        ∃ s : Fin n → K, IsMatCongruent X (Matrix.diagonal s) ∧
          (∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0) ∧
          (Finset.univ.filter fun i : Fin n => s i = 1).card = posInertia X ∧
          (Finset.univ.filter fun i : Fin n => s i = -1).card = negInertia X := by
      intro X hX
      obtain ⟨d, hdX⟩ := exists_isMatCongruent_diagonal h2 hX
      have hscale : ∀ i : Fin n, ∃ c : K, c ≠ 0 ∧
          (c * c * d i = 1 ∨ c * c * d i = -1 ∨ c * c * d i = 0) := by
        intro i
        rcases lt_trichotomy (d i) 0 with hlt | heq | hgt
        · obtain ⟨r, hr⟩ := hsq (-d i) (neg_pos.mpr hlt)
          have hr_ne : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr; linarith
          refine ⟨r⁻¹, inv_ne_zero hr_ne, Or.inr (Or.inl ?_)⟩
          have hdi : d i = -(r * r) := by linarith
          rw [hdi]; field_simp [hr_ne]
        · refine ⟨1, one_ne_zero, Or.inr (Or.inr ?_)⟩
          rw [heq, mul_zero]
        · obtain ⟨r, hr⟩ := hsq (d i) hgt
          have hr_ne : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr; linarith
          refine ⟨r⁻¹, inv_ne_zero hr_ne, Or.inl ?_⟩
          rw [hr]; field_simp [hr_ne]
      choose c hc_ne hc_val using hscale
      let s : Fin n → K := fun i => c i * c i * d i
      have hds : IsMatCongruent (Matrix.diagonal d) (Matrix.diagonal s) := by
        refine ⟨Matrix.diagonal c, ?_, ?_⟩
        · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
          exact Finset.prod_ne_zero_iff.mpr fun i _ => hc_ne i
        · ext i j
          simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_apply, s]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]; ring
          · simp [hij]
      have hsX : IsMatCongruent X (Matrix.diagonal s) :=
        isMatCongruent_equiv_and_det.right.right.left hdX hds
      have hS := sylvester_law_of_inertia hsX
      have hfilt_pos : (Finset.univ.filter fun i : Fin n => s i = 1) =
          Finset.univ.filter fun i : Fin n => 0 < s i := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [s]
        rcases hc_val i with h1 | h1 | h1 <;> rw [h1] <;>
          constructor <;> intro h <;> linarith
      have hfilt_neg : (Finset.univ.filter fun i : Fin n => s i = -1) =
          Finset.univ.filter fun i : Fin n => s i < 0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [s]
        rcases hc_val i with h1 | h1 | h1 <;> rw [h1] <;>
          constructor <;> intro h <;> linarith
      exact ⟨s, hsX, hc_val, hfilt_pos ▸ hS.left, hfilt_neg ▸ hS.right.left⟩
    obtain ⟨sA, hsA_cong, hsA_val, hsA_pos, hsA_neg⟩ := hnorm A hA
    obtain ⟨sB, hsB_cong, hsB_val, hsB_pos, hsB_neg⟩ := hnorm B hB
    -- Build a permutation matching the `1`, `-1`, and `0` fibers of `sA` and `sB`.
    let A1 := Finset.univ.filter fun i : Fin n => sA i = 1
    let Am := Finset.univ.filter fun i : Fin n => sA i = -1
    let A0 := Finset.univ.filter fun i : Fin n => sA i = 0
    let B1 := Finset.univ.filter fun i : Fin n => sB i = 1
    let Bm := Finset.univ.filter fun i : Fin n => sB i = -1
    let B0 := Finset.univ.filter fun i : Fin n => sB i = 0
    have hcard1 : A1.card = B1.card := hsA_pos.trans (hpos.trans hsB_pos.symm)
    have hcardm : Am.card = Bm.card := hsA_neg.trans (hneg.trans hsB_neg.symm)
    have hpart : ∀ (s : Fin n → K), (∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0) →
        (Finset.univ.filter fun i : Fin n => s i = 1).card +
        (Finset.univ.filter fun i : Fin n => s i = -1).card +
        (Finset.univ.filter fun i : Fin n => s i = 0).card = n := by
      intro s hs
      have h12 : Disjoint (Finset.univ.filter fun i : Fin n => s i = 1)
          (Finset.univ.filter fun i : Fin n => s i = -1) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2'; linarith
      have h120 : Disjoint ((Finset.univ.filter fun i : Fin n => s i = 1) ∪
          (Finset.univ.filter fun i : Fin n => s i = -1))
          (Finset.univ.filter fun i : Fin n => s i = 0) := by
        rw [Finset.disjoint_left]; intro i hi h0
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h0
        rcases hi with h1 | h1 <;> linarith
      rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h120]
      have huniv : ((Finset.univ.filter fun i : Fin n => s i = 1) ∪
          (Finset.univ.filter fun i : Fin n => s i = -1)) ∪
          (Finset.univ.filter fun i : Fin n => s i = 0) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases hs i with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hcard0 : A0.card = B0.card := by
      have hA_tot := hpart sA hsA_val
      have hB_tot := hpart sB hsB_val
      change A1.card + Am.card + A0.card = n at hA_tot
      change B1.card + Bm.card + B0.card = n at hB_tot
      omega
    let e1 : {i : Fin n // i ∈ B1} ≃ {i : Fin n // i ∈ A1} :=
      Fintype.equivOfCardEq (by simp [hcard1])
    let em : {i : Fin n // i ∈ Bm} ≃ {i : Fin n // i ∈ Am} :=
      Fintype.equivOfCardEq (by simp [hcardm])
    let e0 : {i : Fin n // i ∈ B0} ≃ {i : Fin n // i ∈ A0} :=
      Fintype.equivOfCardEq (by simp [hcard0])
    let hsplit : ∀ (s : Fin n → K), (∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0) →
        Fin n ≃ ({i : Fin n // i ∈ Finset.univ.filter fun j => s j = 1} ⊕
          ({i : Fin n // i ∈ Finset.univ.filter fun j => s j = -1} ⊕
           {i : Fin n // i ∈ Finset.univ.filter fun j => s j = 0})) := fun s hs =>
      { toFun := fun i =>
          if h1 : s i = 1 then Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          else if hm : s i = -1 then
            Sum.inr (Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩)
          else
            Sum.inr (Sum.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rcases hs i with h | h | h
              · exact absurd h h1
              · exact absurd h hm
              · exact h⟩⟩)
        invFun := fun x => match x with
          | Sum.inl ⟨i, _⟩ => i
          | Sum.inr (Sum.inl ⟨i, _⟩) => i
          | Sum.inr (Sum.inr ⟨i, _⟩) => i
        left_inv := fun i => by
          by_cases h1 : s i = 1
          · dsimp only; rw [dite_eq_left h1]
          · by_cases hm : s i = -1
            · dsimp only; rw [dite_eq_right h1, dite_eq_left hm]
            · dsimp only; rw [dite_eq_right h1, dite_eq_right hm]
        right_inv := fun x => by
          rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
          · have h1 : s i = 1 := (Finset.mem_filter.mp hi).right
            dsimp only; rw [dite_eq_left h1]
          · have hm : s i = -1 := (Finset.mem_filter.mp hi).right
            have h1 : s i ≠ 1 := by linarith
            dsimp only; rw [dite_eq_right h1, dite_eq_left hm]
          · have h0 : s i = 0 := (Finset.mem_filter.mp hi).right
            have h1 : s i ≠ 1 := by linarith
            have hm : s i ≠ -1 := by linarith
            dsimp only; rw [dite_eq_right h1, dite_eq_right hm] }
    let σ : Equiv.Perm (Fin n) :=
      ((hsplit sB hsB_val).trans (e1.sumCongr (em.sumCongr e0))).trans (hsplit sA hsA_val).symm
    have hs_perm : ∀ i : Fin n, sA (σ i) = sB i := by
      intro i
      by_cases h1 : sB i = 1
      · let y := e1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        have hσ : σ i = y.val := by
          simp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply, hsplit, Equiv.coe_fn_mk,
            Equiv.coe_fn_symm_mk, h1, ↓reduceDIte, Sum.map_inl, y]
        rw [hσ, (Finset.mem_filter.mp y.property).right, h1]
      · by_cases hm : sB i = -1
        · let y := em ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
          have hσ : σ i = y.val := by
            dsimp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply, hsplit, Equiv.coe_fn_mk,
              Equiv.coe_fn_symm_mk, y]
            rw [dite_eq_right h1, dite_eq_left hm]
            rfl
          rw [hσ, (Finset.mem_filter.mp y.property).right, hm]
        · have h0 : sB i = 0 := by
            rcases hsB_val i with h | h | h
            · exact absurd h h1
            · exact absurd h hm
            · exact h
          let y := e0 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
          have hσ : σ i = y.val := by
            dsimp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply, hsplit, Equiv.coe_fn_mk,
              Equiv.coe_fn_symm_mk, y]
            rw [dite_eq_right h1, dite_eq_right hm]
            rfl
          rw [hσ, (Finset.mem_filter.mp y.property).right, h0]
    have hdiag_eq : (Matrix.diagonal sA).submatrix σ σ = Matrix.diagonal sB := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [hs_perm]
      · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
        simp [hij, hne]
    have hperm_cong : IsMatCongruent (Matrix.diagonal sA) (Matrix.diagonal sB) := by
      rw [← hdiag_eq]
      exact isMatCongruent_of_perm (Matrix.diagonal sA) σ
    exact isMatCongruent_equiv_and_det.right.right.left hsA_cong
      (isMatCongruent_equiv_and_det.right.right.left hperm_cong
        (isMatCongruent_equiv_and_det.right.left hsB_cong))

/-- Rational sharpness witness (`diag(1) ≄ diag(2)` with equal inertia `(1, 0)`) and universal
infinitesimal hyperbolic signature `!![ε, 1; 1, 0]` (`(1, 1)` for every `0 < ε` in any linearly
ordered field). -/
theorem rat_noncongruent_witness_and_infinitesimal_inertia :
    posInertia (Matrix.diagonal ![(1 : ℚ)]) = 1 ∧
    negInertia (Matrix.diagonal ![(1 : ℚ)]) = 0 ∧
    posInertia (Matrix.diagonal ![(2 : ℚ)]) = 1 ∧
    negInertia (Matrix.diagonal ![(2 : ℚ)]) = 0 ∧
    ¬ IsMatCongruent (Matrix.diagonal ![(1 : ℚ)]) (Matrix.diagonal ![(2 : ℚ)]) ∧
    ∀ {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ε : K), 0 < ε →
      posInertia !![ε, (1 : K); 1, 0] = 1 ∧ negInertia !![ε, (1 : K); 1, 0] = 1 := by
  have hS1 := sylvester_law_of_inertia
    (isMatCongruent_equiv_and_det.left (Matrix.diagonal ![(1 : ℚ)]))
  have hS2 := sylvester_law_of_inertia
    (isMatCongruent_equiv_and_det.left (Matrix.diagonal ![(2 : ℚ)]))
  have hp1 : posInertia (Matrix.diagonal ![(1 : ℚ)]) = 1 := by
    rw [← hS1.left]; decide
  have hn1 : negInertia (Matrix.diagonal ![(1 : ℚ)]) = 0 := by
    rw [← hS1.right.left]; decide
  have hp2 : posInertia (Matrix.diagonal ![(2 : ℚ)]) = 1 := by
    rw [← hS2.left]; decide
  have hn2 : negInertia (Matrix.diagonal ![(2 : ℚ)]) = 0 := by
    rw [← hS2.right.left]; decide
  have hnc : ¬ IsMatCongruent (Matrix.diagonal ![(1 : ℚ)]) (Matrix.diagonal ![(2 : ℚ)]) := by
    rintro ⟨P, _, hPeq⟩
    have h00 := congrFun (congrFun hPeq 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_one,
      ↓reduceIte, Matrix.cons_val_zero, mul_one] at h00
    set q : ℚ := P 0 0
    have hq2 : q * q = 2 := h00
    have hnum_eq : q.num * q.num = 2 * (q.den : ℤ) * (q.den : ℤ) := by
      have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hcast : ((q.num * q.num : ℤ) : ℚ) = ((2 * (q.den : ℤ) * (q.den : ℤ) : ℤ) : ℚ) := by
        push_cast
        have hq : (q.num : ℚ) = q * (q.den : ℚ) := by
          conv_rhs => lhs; rw [← Rat.num_div_den q]
          rw [div_mul_cancel₀ _ hd]
        rw [hq]
        linear_combination (q.den : ℚ) ^ 2 * hq2
      exact Int.cast_injective hcast
    have hnat : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
      have h1 : ((q.num.natAbs * q.num.natAbs : ℕ) : ℤ) = ((2 * (q.den * q.den) : ℕ) : ℤ) := by
        push_cast
        rw [abs_mul_abs_self]
        linear_combination hnum_eq
      exact Int.ofNat.inj h1
    have h2num : 2 ∣ q.num.natAbs := by
      have hdvd : 2 ∣ q.num.natAbs * q.num.natAbs := ⟨q.den * q.den, hnat⟩
      exact (Nat.prime_two.dvd_mul.mp hdvd).elim id id
    rcases h2num with ⟨k, hk⟩
    have hden_eq : q.den * q.den = 2 * (k * k) := by
      have hmul : 2 * (q.den * q.den) = 2 * (2 * (k * k)) := by
        rw [← hnat, hk]; ring
      omega
    have h2den : 2 ∣ q.den := by
      have hdvd : 2 ∣ q.den * q.den := ⟨k * k, hden_eq⟩
      exact (Nat.prime_two.dvd_mul.mp hdvd).elim id id
    have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h2den
    rw [q.reduced] at hgcd
    omega
  refine ⟨hp1, hn1, hp2, hn2, hnc, ?_⟩
  intro K _ _ _ ε hε
  let A : Matrix (Fin 2) (Fin 2) K := !![ε, (1 : K); 1, 0]
  let P : Matrix (Fin 2) (Fin 2) K := !![(1 : K), -ε⁻¹; 0, 1]
  have hPdet : IsUnit P.det := by
    rw [Matrix.det_fin_two_of]
    simp
  have hPeq : P.transpose * A * P = Matrix.diagonal ![ε, -ε⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [P, A, Matrix.mul_apply, Fin.sum_univ_two]
    · change (P.transpose * A * P) 0 1 = Matrix.diagonal ![ε, -ε⁻¹] 0 1
      have h01 : (P.transpose * A * P) 0 1 = ε * (-ε⁻¹) + 1 := by
        simp [P, A, Matrix.mul_apply, Fin.sum_univ_two]
      have hr : Matrix.diagonal ![ε, -ε⁻¹] 0 1 = 0 := by simp
      rw [h01, hr]; field_simp [hε.ne']; ring
    · change (P.transpose * A * P) 1 0 = Matrix.diagonal ![ε, -ε⁻¹] 1 0
      have h10 : (P.transpose * A * P) 1 0 = -ε⁻¹ * ε + 1 := by
        simp [P, A, Matrix.mul_apply, Fin.sum_univ_two]
      have hr : Matrix.diagonal ![ε, -ε⁻¹] 1 0 = 0 := by simp
      rw [h10, hr]; field_simp [hε.ne']; ring
    · change (P.transpose * A * P) 1 1 = Matrix.diagonal ![ε, -ε⁻¹] 1 1
      have h11 : (P.transpose * A * P) 1 1 = (-ε⁻¹ * ε + 1) * -ε⁻¹ - ε⁻¹ := by
        simp [P, A, Matrix.mul_apply, Fin.sum_univ_two]; ring
      have hr : Matrix.diagonal ![ε, -ε⁻¹] 1 1 = -ε⁻¹ := by simp
      rw [h11, hr]; field_simp [hε.ne']; ring
  have hS := sylvester_law_of_inertia ⟨P, hPdet, hPeq⟩
  have hneg_inv : -ε⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hε)
  have hfilt_p : (Finset.univ.filter fun i : Fin 2 => 0 < (![ε, -ε⁻¹] : Fin 2 → K) i) = {0} := by
    ext i; fin_cases i <;> simp [hε, not_lt_of_gt hneg_inv]
  have hfilt_n : (Finset.univ.filter fun i : Fin 2 => (![ε, -ε⁻¹] : Fin 2 → K) i < 0) = {1} := by
    ext i; fin_cases i <;> simp [not_lt_of_gt hε, hneg_inv]
  exact ⟨by rw [← hS.left, hfilt_p, Finset.card_singleton],
    by rw [← hS.right.left, hfilt_n, Finset.card_singleton]⟩

/-! ### 4. C. Chevalley (1935) / L. E. Dickson odd-finite-field quadratic classification -/

private theorem two_mul_card_squares_finiteField {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) :
    2 * (Finset.univ.image fun x : F => x * x).card = Fintype.card F + 1 := by
  set S : Finset F := Finset.univ.image fun x : F => x * x
  have h0S : (0 : F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, mul_zero 0⟩
  have hfib : (Finset.univ : Finset F).card =
      ∑ s ∈ S, (Finset.univ.filter fun x : F => x * x = s).card :=
    Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hfib0 : (Finset.univ.filter fun x : F => x * x = 0).card = 1 := by
    have heq : (Finset.univ.filter fun x : F => x * x = 0) = {0} := by
      ext x; simp [mul_eq_zero]
    rw [heq, Finset.card_singleton]
  have hfib_nz : ∀ s ∈ S.erase 0, (Finset.univ.filter fun x : F => x * x = s).card = 2 := by
    intro s hs
    have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).left
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).right
    have hr0 : r ≠ 0 := fun h => hs0 (by simp [h])
    have hr_neg : r ≠ -r := fun h => by
      have : (2 : F) * r = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).elim h2 hr0
    have heq : (Finset.univ.filter fun x : F => x * x = r * r) = {r, -r} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        have hfac : (x - r) * (x + r) = 0 := by linear_combination h
        rcases mul_eq_zero.mp hfac with h1 | h1
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h1
      · rintro (rfl | rfl) <;> ring
    rw [heq, Finset.card_pair hr_neg]
  rw [Finset.card_univ, ← Finset.add_sum_erase S _ h0S, hfib0,
    Finset.sum_congr rfl hfib_nz, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem h0S] at hfib
  have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0S⟩
  omega

private theorem exists_weighted_sum_two_squares {F : Type u} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (c : F) :
    ∃ x y : F, a * (x * x) + b * (y * y) = c := by
  classical
  cases nonempty_fintype F
  set S : Finset F := Finset.univ.image fun x : F => x * x
  have h2S : 2 * S.card = Fintype.card F + 1 := two_mul_card_squares_finiteField h2
  let A : Finset F := S.image fun s => a * s
  let B : Finset F := S.image fun s => c - b * s
  have hA : A.card = S.card :=
    Finset.card_image_of_injective S fun s₁ s₂ h => mul_left_cancel₀ ha h
  have hB : B.card = S.card :=
    Finset.card_image_of_injective S fun s₁ s₂ h => by
      have : b * s₁ = b * s₂ := by linear_combination -h
      exact mul_left_cancel₀ hb this
  have hnotdisj : ¬ Disjoint A B := by
    intro hdisj
    have hle : (A ∪ B).card ≤ Fintype.card F := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, hA, hB] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnotdisj
  obtain ⟨z, hzA, hzB⟩ := hnotdisj
  obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hzA
  obtain ⟨s₂, hs₂, hzB'⟩ := Finset.mem_image.mp hzB
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs₁
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hs₂
  exact ⟨x, y, by linear_combination -hzB'⟩

private theorem isSquare_mul_of_not_isSquare_finiteField {F : Type u} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {u v : F} (hu : ¬ IsSquare u) (hv : ¬ IsSquare v) :
    IsSquare (u * v) := by
  classical
  cases nonempty_fintype F
  set S : Finset F := Finset.univ.image fun x : F => x * x
  have h2S : 2 * S.card = Fintype.card F + 1 := two_mul_card_squares_finiteField h2
  have h0S : (0 : F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, mul_zero 0⟩
  have hu0 : u ≠ 0 := fun h0 => hu ⟨0, by simp [h0]⟩
  let T : Finset F := (S.erase 0).image fun s => u * s
  have hT_card : T.card = S.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun s₁ s₂ h => mul_left_cancel₀ hu0 h),
      Finset.card_erase_of_mem h0S]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro z hzS hzT
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hzS
    obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp hzT
    have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).left
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).right
    have hr0 : r ≠ 0 := fun h => hs0 (by simp [h])
    exact hu ⟨t * r⁻¹, by field_simp [hr0]; linear_combination hEq⟩
  have hST : S ∪ T = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hT_card]
    have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0S⟩
    omega
  have hv_mem : v ∈ S ∪ T := hST ▸ Finset.mem_univ v
  rcases Finset.mem_union.mp hv_mem with hvS | hvT
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hvS
    exact absurd ⟨r, rfl⟩ hv
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hvT
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).right
    exact ⟨u * r, by ring⟩

private theorem isSquare_mul_iff_finiteField {F : Type u} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  constructor
  · rintro ⟨r, hr⟩
    constructor
    · rintro ⟨s, rfl⟩
      have hs : s ≠ 0 := fun h => ha (by simp [h])
      exact ⟨r * s⁻¹, by field_simp [hs]; linear_combination hr⟩
    · rintro ⟨s, rfl⟩
      have hs : s ≠ 0 := fun h => hb (by simp [h])
      exact ⟨r * s⁻¹, by field_simp [hs]; linear_combination hr⟩
  · intro hiff
    by_cases hsa : IsSquare a
    · rcases hsa with ⟨r, rfl⟩
      rcases hiff.mp ⟨r, rfl⟩ with ⟨s, rfl⟩
      exact ⟨r * s, by ring⟩
    · exact isSquare_mul_of_not_isSquare_finiteField h2 hsa (mt hiff.mpr hsa)

/-- **C. Chevalley (1935) isotropy for `n ≥ 3`** over odd-characteristic finite fields, paired with
the existence of a nondegenerate anisotropic binary form in dimension `2`. -/
theorem chevalley_exists_isotropic_and_binary_anisotropic {F : Type u} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) :
    (∀ {n : ℕ}, 3 ≤ n → ∀ {A : Matrix (Fin n) (Fin n) F}, A.IsSymm → IsUnit A.det →
      ∃ x : Fin n → F, x ≠ 0 ∧ symmQuad A x = 0) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) F, A.IsSymm ∧ IsUnit A.det ∧ IsAnisotropic A) := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  constructor
  · intro n hn A hA hAdet
    obtain ⟨d, P, hPdet, hPeq⟩ := exists_isMatCongruent_diagonal h2 hA
    have hd_ne := diag_entries_ne_zero_of_isMatCongruent hAdet ⟨P, hPdet, hPeq⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    obtain ⟨x0, x1, hxy⟩ :=
      exists_weighted_sum_two_squares h2 (hd_ne i0) (hd_ne i1) (-d i2)
    let y : Fin n → F := fun i =>
      if i = i0 then x0 else if i = i1 then x1 else if i = i2 then 1 else 0
    have hy_ne : y ≠ 0 := fun h0 => by
      have h2' := congrFun h0 i2
      have h20 : i2 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i2, i0] at this
      have h21 : i2 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i2, i1] at this
      simp [y, h20, h21] at h2'
    have hq_y : symmQuad (Matrix.diagonal d) y = 0 := by
      simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec_diagonal]
      have hsupp : ∀ i : Fin n, i ∉ ({i0, i1, i2} : Finset (Fin n)) → y i * (d i * y i) = 0 := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [y, hi.left, hi.right.left, hi.right.right]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1, i2} : Finset (Fin n)))
        (fun i _ hi => hsupp i hi)]
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
      have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp only [y, ↓reduceIte, h01.symm, h02.symm, h12.symm]
      linear_combination hxy
    refine ⟨P.mulVec y, ?_, ?_⟩
    · intro h0
      have h1 : y = 0 := by
        have := congrArg P⁻¹.mulVec h0
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
      exact hy_ne h1
    · rw [← symmQuad_conj, hPeq, hq_y]
  · cases nonempty_fintype F
    obtain ⟨u, hu_nsq⟩ := FiniteField.exists_nonsquare hchar
    have hu0 : u ≠ 0 := fun h => hu_nsq (h ▸ IsSquare.zero)
    refine ⟨Matrix.diagonal ![1, -u], Matrix.isSymm_diagonal _, ?_, ?_⟩
    · rw [Matrix.det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero]
      simp [hu0]
    · intro x hx hq
      simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hq
      by_cases hx1 : x 1 = 0
      · rw [hx1, mul_zero, mul_zero, add_zero, one_mul] at hq
        have hx0 : x 0 = 0 := mul_self_eq_zero.mp hq
        exact hx (funext fun i => by fin_cases i <;> assumption)
      · exact hu_nsq ⟨x 0 * (x 1)⁻¹, by field_simp [hx1]; linear_combination -hq⟩

private theorem diag_two_congr_one_mul_finiteField {F : Type u} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsMatCongruent (Matrix.diagonal ![a, b]) (Matrix.diagonal ![1, a * b]) := by
  obtain ⟨x, y, hxy⟩ := exists_weighted_sum_two_squares h2 ha hb 1
  let P : Matrix (Fin 2) (Fin 2) F := !![x, -b * y; y, a * x]
  have hPdet : IsUnit P.det := by
    rw [Matrix.det_fin_two_of]
    have : x * (a * x) - -b * y * y = 1 := by linear_combination hxy
    rw [this]; exact isUnit_one
  refine ⟨P, hPdet, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hxy
  · ring
  · ring
  · linear_combination a * b * hxy

private theorem diag_congr_ones_last_finiteField {F : Type u} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) :
    ∀ {m : ℕ} (d : Fin (m + 1) → F), (∀ i, d i ≠ 0) →
      IsMatCongruent (Matrix.diagonal d)
        (Matrix.diagonal (fun i : Fin (m + 1) =>
          if i.val = m then ∏ j : Fin (m + 1), d j else 1)) := by
  intro m
  induction m with
  | zero =>
    intro d _
    have heq : Matrix.diagonal d =
        Matrix.diagonal (fun i : Fin 1 => if i.val = 0 then ∏ j : Fin 1, d j else 1) := by
      congr 1; ext i; fin_cases i; simp
    rw [heq]
    exact isMatCongruent_equiv_and_det.left _
  | succ m ih =>
    intro d hd
    -- Split `d` into first `2` entries and remaining `m` entries; reduce `(d 0, d 1)`.
    let d_tail : Fin (m + 1) → F := Fin.cons (d 0 * d 1) (fun i : Fin m => d i.succ.succ)
    have hdt_ne : ∀ i : Fin (m + 1), d_tail i ≠ 0 :=
      Fin.cases (mul_ne_zero (hd 0) (hd 1)) (fun i => hd i.succ.succ)
    let e2 : Fin (2 + m) ≃ Fin (m + 2) := finCongr (by omega)
    let e1 : Fin (1 + (m + 1)) ≃ Fin (m + 2) := finCongr (by omega)
    let d_rest : Fin m → F := fun i => d i.succ.succ
    have hsplit2 : Matrix.diagonal d =
        (matBlockDiag (Matrix.diagonal ![d 0, d 1]) (Matrix.diagonal d_rest)).submatrix
          e2.symm e2.symm := by
      ext i j
      simp only [matBlockDiag, Matrix.submatrix_apply]
      by_cases hi : i.val < 2
      · have hsi : finSumFinEquiv.symm (e2.symm i) = Sum.inl ⟨i.val, hi⟩ := by
          apply finSumFinEquiv.injective; apply Fin.ext; simp [e2]
        rw [hsi]
        by_cases hj : j.val < 2
        · have hsj : finSumFinEquiv.symm (e2.symm j) = Sum.inl ⟨j.val, hj⟩ := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp [e2]
          rw [hsj, Matrix.fromBlocks_apply₁₁]
          by_cases hij : i = j
          · subst hij
            have h01 : i.val = 0 ∨ i.val = 1 := by omega
            rcases h01 with h0 | h1
            · have hi0 : i = 0 := Fin.ext h0; subst hi0; simp
            · have hi1 : i = 1 := Fin.ext h1; subst hi1; simp
          · have hne : (⟨i.val, hi⟩ : Fin 2) ≠ ⟨j.val, hj⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
            simp [hij, hne]
        · have hsj : finSumFinEquiv.symm (e2.symm j) = Sum.inr ⟨j.val - 2, by omega⟩ := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp [e2]; omega
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          rw [hsj]; simp [hij]
      · have hsi : finSumFinEquiv.symm (e2.symm i) = Sum.inr ⟨i.val - 2, by omega⟩ := by
          apply finSumFinEquiv.injective; apply Fin.ext; simp [e2]; omega
        rw [hsi]
        by_cases hj : j.val < 2
        · have hsj : finSumFinEquiv.symm (e2.symm j) = Sum.inl ⟨j.val, hj⟩ := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp [e2]
          have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
          rw [hsj]; simp [hij]
        · have hsj : finSumFinEquiv.symm (e2.symm j) = Sum.inr ⟨j.val - 2, by omega⟩ := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp [e2]; omega
          rw [hsj, Matrix.fromBlocks_apply₂₂]
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, d_rest]
            congr 1; apply Fin.ext; simp; omega
          · have hne : (⟨i.val - 2, by omega⟩ : Fin m) ≠ ⟨j.val - 2, by omega⟩ := fun h =>
              hij (Fin.ext (by have := Fin.mk.inj h; omega))
            simp [hij, hne]
    have hstep1 : IsMatCongruent (Matrix.diagonal d)
        ((matBlockDiag (Matrix.diagonal ![1, d 0 * d 1]) (Matrix.diagonal d_rest)).submatrix
          e2.symm e2.symm) := by
      rw [hsplit2]
      have hbl := matBlockDiag_congr (diag_two_congr_one_mul_finiteField h2 (hd 0) (hd 1))
        (isMatCongruent_equiv_and_det.left (Matrix.diagonal d_rest))
      rcases hbl with ⟨Q, hQ, hQeq⟩
      refine ⟨Q.submatrix e2.symm e2.symm, by rwa [Matrix.det_submatrix_equiv_self], ?_⟩
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hQeq]
    have hmid_eq :
        (matBlockDiag (Matrix.diagonal ![1, d 0 * d 1]) (Matrix.diagonal d_rest)).submatrix
          e2.symm e2.symm =
        (matBlockDiag (Matrix.diagonal ![(1 : F)]) (Matrix.diagonal d_tail)).submatrix
          e1.symm e1.symm := by
      ext i j
      simp only [matBlockDiag, Matrix.submatrix_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi0 : i.val = 0
        · have hsi2 : finSumFinEquiv.symm (e2.symm i) = Sum.inl 0 := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp [e2, hi0]
          have hsi1 : finSumFinEquiv.symm (e1.symm i) = Sum.inl 0 := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp [e1, hi0]
          rw [hsi2, hsi1]; simp
        · by_cases hi1 : i.val = 1
          · have hsi2 : finSumFinEquiv.symm (e2.symm i) = Sum.inl 1 := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [e2, hi1]
            have hsi1 : finSumFinEquiv.symm (e1.symm i) = Sum.inr 0 := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [e1, hi1]
            rw [hsi2, hsi1]; simp [d_tail]
          · have hsi2 : finSumFinEquiv.symm (e2.symm i) = Sum.inr ⟨i.val - 2, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [e2]; omega
            have hsi1 : finSumFinEquiv.symm (e1.symm i) =
                Sum.inr (Fin.succ ⟨i.val - 2, by omega⟩) := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp [e1]; omega
            rw [hsi2, hsi1, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂,
              Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
            dsimp only [d_rest, d_tail]
            rw [Fin.cons_succ]
      · -- Off-diagonal entries are zero on both sides.
        have hzero : ∀ {p q : ℕ} (a : Fin p → F) (b : Fin q → F) (e : Fin (p + q) ≃ Fin (m + 2)),
            Matrix.fromBlocks (Matrix.diagonal a) 0 0 (Matrix.diagonal b)
              (finSumFinEquiv.symm (e.symm i)) (finSumFinEquiv.symm (e.symm j)) = 0 := by
          intro p q a b e
          have hne : finSumFinEquiv.symm (e.symm i) ≠ finSumFinEquiv.symm (e.symm j) :=
            fun h => hij (e.symm.injective (finSumFinEquiv.symm.injective h))
          cases hi : finSumFinEquiv.symm (e.symm i) with
          | inl r =>
            cases hj : finSumFinEquiv.symm (e.symm j) with
            | inl s =>
              have hne' : r ≠ s := fun h => hne (by rw [hi, hj, h])
              simp [hne']
            | inr s => simp
          | inr r =>
            cases hj : finSumFinEquiv.symm (e.symm j) with
            | inl s => simp
            | inr s =>
              have hne' : r ≠ s := fun h => hne (by rw [hi, hj, h])
              simp [hne']
        rw [hzero, hzero]
    have hstep2 : IsMatCongruent
        ((matBlockDiag (Matrix.diagonal ![(1 : F)]) (Matrix.diagonal d_tail)).submatrix
          e1.symm e1.symm)
        ((matBlockDiag (Matrix.diagonal ![(1 : F)])
          (Matrix.diagonal fun i : Fin (m + 1) =>
            if i.val = m then ∏ j : Fin (m + 1), d_tail j else 1)).submatrix
          e1.symm e1.symm) := by
      have hbl := matBlockDiag_congr
        (isMatCongruent_equiv_and_det.left (Matrix.diagonal ![(1 : F)]))
        (ih d_tail hdt_ne)
      rcases hbl with ⟨Q, hQ, hQeq⟩
      refine ⟨Q.submatrix e1.symm e1.symm, by rwa [Matrix.det_submatrix_equiv_self], ?_⟩
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hQeq]
    have hprod_eq : (∏ j : Fin (m + 1), d_tail j) = ∏ j : Fin (m + 2), d j := by
      rw [Fin.prod_univ_succ]
      conv_rhs => rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [d_tail, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, mul_assoc]
    have hfinal_eq :
        (matBlockDiag (Matrix.diagonal ![(1 : F)])
          (Matrix.diagonal fun i : Fin (m + 1) =>
            if i.val = m then ∏ j : Fin (m + 1), d_tail j else 1)).submatrix
          e1.symm e1.symm =
        Matrix.diagonal (fun i : Fin (m + 2) =>
          if i.val = m + 1 then ∏ j : Fin (m + 2), d j else 1) := by
      ext i j
      simp only [matBlockDiag, Matrix.submatrix_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi0 : i.val = 0
        · have hsi : finSumFinEquiv.symm (e1.symm i) = Sum.inl 0 := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp [e1, hi0]
          rw [hsi]; simp [hi0]
        · have hsi : finSumFinEquiv.symm (e1.symm i) = Sum.inr ⟨i.val - 1, by omega⟩ := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp [e1]; omega
          rw [hsi, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
            hprod_eq]
          have hiff : i.val - 1 = m ↔ i.val = m + 1 := by omega
          simp [hiff]
      · have hne : finSumFinEquiv.symm (e1.symm i) ≠ finSumFinEquiv.symm (e1.symm j) :=
          fun h => hij (e1.symm.injective (finSumFinEquiv.symm.injective h))
        rw [Matrix.diagonal_apply_ne _ hij]
        cases hi : finSumFinEquiv.symm (e1.symm i) with
        | inl r =>
          cases hj : finSumFinEquiv.symm (e1.symm j) with
          | inl s =>
            have hne' : r ≠ s := fun h => hne (by rw [hi, hj, h])
            simp [hne']
          | inr s => simp
        | inr r =>
          cases hj : finSumFinEquiv.symm (e1.symm j) with
          | inl s => simp
          | inr s =>
            have hne' : r ≠ s := fun h => hne (by rw [hi, hj, h])
            simp [hne']
    rw [hmid_eq] at hstep1
    rw [hfinal_eq] at hstep2
    exact isMatCongruent_equiv_and_det.right.right.left hstep1 hstep2

/-- **Chevalley–Dickson complete classification (`iff`)**: two nondegenerate symmetric matrices over
an odd-characteristic finite field are congruent iff the product of their determinants is a
square. -/
theorem chevalley_dickson_isMatCongruent_iff {F : Type u} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {n : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) (hB : B.IsSymm) (hBdet : IsUnit B.det) :
    IsMatCongruent A B ↔ IsSquare (A.det * B.det) := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  constructor
  · intro hAB
    exact (isMatCongruent_equiv_and_det.right.right.right hA hAB).right
  · intro hsq
    cases n with
    | zero =>
      have hAB : A = B := by ext i; exact i.elim0
      rw [hAB]; exact isMatCongruent_equiv_and_det.left B
    | succ m =>
      have hcan : ∀ {X : Matrix (Fin (m + 1)) (Fin (m + 1)) F}, X.IsSymm → IsUnit X.det →
          IsMatCongruent X (Matrix.diagonal fun i : Fin (m + 1) =>
            if i.val = m then X.det else 1) := by
        intro X hX hXdet
        obtain ⟨d, P, hPdet, hPeq⟩ := exists_isMatCongruent_diagonal h2 hX
        have hdet_d : (∏ j : Fin (m + 1), d j) = P.det * P.det * X.det := by
          rw [← Matrix.det_diagonal, ← hPeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
          ring
        have hd_ne : ∀ i, d i ≠ 0 := by
          intro i hi
          have h0 : (∏ j : Fin (m + 1), d j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) hi
          rw [hdet_d] at h0
          exact mul_ne_zero (mul_ne_zero hPdet.ne_zero hPdet.ne_zero) hXdet.ne_zero h0
        have h1 : IsMatCongruent X (Matrix.diagonal fun i : Fin (m + 1) =>
            if i.val = m then ∏ j : Fin (m + 1), d j else 1) :=
          isMatCongruent_equiv_and_det.right.right.left ⟨P, hPdet, hPeq⟩
            (diag_congr_ones_last_finiteField h2 d hd_ne)
        let s : Fin (m + 1) → F := fun i => if i.val = m then P.det⁻¹ else 1
        have hscale : IsMatCongruent
            (Matrix.diagonal fun i : Fin (m + 1) =>
              if i.val = m then ∏ j : Fin (m + 1), d j else 1)
            (Matrix.diagonal fun i : Fin (m + 1) => if i.val = m then X.det else 1) := by
          refine ⟨Matrix.diagonal s, ?_, ?_⟩
          · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
            refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
            by_cases hi : i.val = m <;> simp [s, hi, hPdet.ne_zero]
          · ext i j
            simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_apply, s]
            by_cases hij : i = j
            · subst hij
              by_cases hi : i.val = m
              · simp only [↓reduceIte, hi, hdet_d]
                field_simp [hPdet.ne_zero]
              · simp [hi]
            · simp [hij]
        exact isMatCongruent_equiv_and_det.right.right.left h1 hscale
      have hA_can := hcan hA hAdet
      have hB_can := hcan hB hBdet
      obtain ⟨r, hr⟩ := hsq
      have hr_ne : r ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hr
        exact mul_ne_zero hAdet.ne_zero hBdet.ne_zero hr
      let c : F := r * A.det⁻¹
      have hc_ne : c ≠ 0 := mul_ne_zero hr_ne (inv_ne_zero hAdet.ne_zero)
      have hc_eq : c * c * A.det = B.det := by
        dsimp only [c]
        have : A.det * B.det = r * r := hr
        field_simp [hAdet.ne_zero]
        linear_combination -this
      let s : Fin (m + 1) → F := fun i => if i.val = m then c else 1
      have hAB_can : IsMatCongruent
          (Matrix.diagonal fun i : Fin (m + 1) => if i.val = m then A.det else 1)
          (Matrix.diagonal fun i : Fin (m + 1) => if i.val = m then B.det else 1) := by
        refine ⟨Matrix.diagonal s, ?_, ?_⟩
        · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
          refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
          by_cases hi : i.val = m <;> simp [s, hi, hc_ne]
        · ext i j
          simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_apply, s]
          by_cases hij : i = j
          · subst hij
            by_cases hi : i.val = m
            · simp only [↓reduceIte, hi]
              linear_combination hc_eq
            · simp [hi]
          · simp [hij]
      exact isMatCongruent_equiv_and_det.right.right.left hA_can
        (isMatCongruent_equiv_and_det.right.right.left hAB_can
          (isMatCongruent_equiv_and_det.right.left hB_can))

private theorem card_symmQuad_eq_zero_of_congr {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) F} (hAB : IsMatCongruent A B) :
    (Finset.univ.filter fun x : Fin n → F => symmQuad A x = 0).card =
      (Finset.univ.filter fun x : Fin n → F => symmQuad B x = 0).card := by
  rcases hAB with ⟨P, hPdet, rfl⟩
  refine Finset.card_bij (fun x _ => P⁻¹.mulVec x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [symmQuad_conj, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec]
    exact hx
  · intro x₁ _ x₂ _ h
    have := congrArg P.mulVec h
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet,
      Matrix.one_mulVec, Matrix.one_mulVec] at this
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨P.mulVec y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← symmQuad_conj]⟩, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec]

private theorem card_symmQuad_eq_zero_submatrix {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (A : Matrix (Fin m) (Fin m) F) (e : Fin n ≃ Fin m) :
    (Finset.univ.filter fun x : Fin n → F => symmQuad (A.submatrix e e) x = 0).card =
      (Finset.univ.filter fun y : Fin m → F => symmQuad A y = 0).card := by
  have hq : ∀ x : Fin n → F, symmQuad (A.submatrix e e) x = symmQuad A (x ∘ e.symm) := by
    intro x
    simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec, Matrix.submatrix_apply,
      Function.comp_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => by simp
  refine Finset.card_bij (fun x _ => x ∘ e.symm) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rwa [← hq x]
  · intro x₁ _ x₂ _ h
    ext i
    have := congrFun h (e i)
    simpa using this
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y ∘ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hq]; have : (y ∘ e) ∘ e.symm = y := by ext j; simp
      rwa [this]
    · ext j; simp

private theorem card_symmQuad_eq_zero_hyperbolic_cons {F : Type u} [Field F] [Fintype F]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) {m : ℕ} (B : Matrix (Fin m) (Fin m) F) :
    (Finset.univ.filter fun x : Fin (2 + m) → F =>
      symmQuad (matBlockDiag !![(0 : F), 1; 1, 0] B) x = 0).card =
      Fintype.card F * (Finset.univ.filter fun y : Fin m → F => symmQuad B y = 0).card +
        (Fintype.card F - 1) * Fintype.card F ^ m := by
  set Z := Finset.univ.filter fun x : Fin (2 + m) → F =>
    symmQuad (matBlockDiag !![(0 : F), 1; 1, 0] B) x = 0
  set ZB := Finset.univ.filter fun y : Fin m → F => symmQuad B y = 0
  let splitVec : (Fin (2 + m) → F) ≃ (F × F × (Fin m → F)) :=
    { toFun := fun x =>
        (x (finSumFinEquiv (Sum.inl 0)), x (finSumFinEquiv (Sum.inl 1)),
          fun j => x (finSumFinEquiv (Sum.inr j)))
      invFun := fun ⟨u, v, y⟩ i =>
        match finSumFinEquiv.symm i with
        | Sum.inl r => if r = 0 then u else v
        | Sum.inr j => y j
      left_inv := fun x => by
        ext i
        cases hi : finSumFinEquiv.symm i with
        | inl r =>
          have h : i = finSumFinEquiv (Sum.inl r) := by rw [← hi, Equiv.apply_symm_apply]
          fin_cases r <;> simp [h]
        | inr j =>
          have h : i = finSumFinEquiv (Sum.inr j) := by rw [← hi, Equiv.apply_symm_apply]
          simp [h]
      right_inv := fun ⟨u, v, y⟩ => by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Equiv.symm_apply_apply, ↓reduceIte, h10] }
  have hquad_split : ∀ (u v : F) (y : Fin m → F),
      symmQuad (matBlockDiag !![(0 : F), 1; 1, 0] B) (splitVec.symm (u, v, y)) =
        2 * u * v + symmQuad B y := by
    intro u v y
    simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec, matBlockDiag, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinner : ∀ s : Fin 2 ⊕ Fin m,
        ∑ j : Fin (2 + m),
          Matrix.fromBlocks !![(0 : F), 1; 1, 0] 0 0 B s (finSumFinEquiv.symm j) *
            splitVec.symm (u, v, y) j =
        match s with
        | Sum.inl 0 => v
        | Sum.inl 1 => u
        | Sum.inr i => ∑ k : Fin m, B i k * y k := by
      intro s
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Fin.sum_univ_two]
      cases s with
      | inl r =>
        fin_cases r <;> simp [splitVec]
      | inr i =>
        simp [splitVec]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Equiv.symm_apply_apply, hinner]
    simp only [splitVec, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, ↓reduceIte, h10]
    ring
  -- Split `Z` into `u = 0` (`q * ZB.card` solutions) and `u ≠ 0` (`(q - 1) * q^m` solutions).
  let Z0 := Z.filter fun x => x (finSumFinEquiv (Sum.inl 0)) = 0
  let Z1 := Z.filter fun x => x (finSumFinEquiv (Sum.inl 0)) ≠ 0
  have hcard_split : Z.card = Z0.card + Z1.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [Finset.mem_union, Z0, Z1, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_filter]; intro x _ h1 h2'; exact h2' h1
  have hZ0 : Z0.card = Fintype.card F * ZB.card := by
    have hprod : (Finset.univ ×ˢ ZB : Finset (F × (Fin m → F))).card =
        Fintype.card F * ZB.card := by
      rw [Finset.card_product, Finset.card_univ]
    rw [← hprod]
    refine Finset.card_bij (fun x _ => ((splitVec x).snd.fst, (splitVec x).snd.snd)) ?_ ?_ ?_
    · intro x hx
      simp only [Z0, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hq := hx.left
      rw [← splitVec.symm_apply_apply x, hquad_split,
        show (splitVec x).fst = 0 from hx.right, mul_zero, zero_mul, zero_add] at hq
      exact Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h10 : (splitVec x₁).fst = 0 := (Finset.mem_filter.mp hx₁).right
      have h20 : (splitVec x₂).fst = 0 := (Finset.mem_filter.mp hx₂).right
      apply splitVec.injective
      exact Prod.ext (h10.trans h20.symm) heq
    · rintro ⟨v, y⟩ hvy
      have hy : symmQuad B y = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hvy).right).right
      refine ⟨splitVec.symm (0, v, y), ?_, by simp⟩
      simp only [Z0, Z, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by simp [splitVec]⟩
      rw [hquad_split, hy]; ring
  have hZ1 : Z1.card = (Fintype.card F - 1) * Fintype.card F ^ m := by
    have hprod : ((Finset.univ.erase (0 : F)) ×ˢ (Finset.univ : Finset (Fin m → F))).card =
        (Fintype.card F - 1) * Fintype.card F ^ m := by
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [← hprod]
    refine Finset.card_bij (fun x _ => ((splitVec x).fst, (splitVec x).snd.snd)) ?_ ?_ ?_
    · intro x hx
      simp only [Z1, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hx.right, Finset.mem_univ _⟩,
        Finset.mem_univ _⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).left).right
      have hq2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).left).right
      have hu1 : (splitVec x₁).fst ≠ 0 := (Finset.mem_filter.mp hx₁).right
      rw [← splitVec.symm_apply_apply x₁, hquad_split] at hq1
      rw [← splitVec.symm_apply_apply x₂, hquad_split] at hq2
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
      have hv_eq : (splitVec x₁).snd.fst = (splitVec x₂).snd.fst := by
        have hdiff : (2 * (splitVec x₁).fst) *
            ((splitVec x₁).snd.fst - (splitVec x₂).snd.fst) = 0 := by
          rw [hfst, hsnd] at hq1
          rw [hfst]
          linear_combination hq1 - hq2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h2 hu1))
      apply splitVec.injective
      exact Prod.ext hfst (Prod.ext hv_eq hsnd)
    · rintro ⟨u, y⟩ huy
      have hu : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp huy).left).left
      let v : F := -(2 * u)⁻¹ * symmQuad B y
      refine ⟨splitVec.symm (u, v, y), ?_, by simp⟩
      simp only [Z1, Z, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by simp [splitVec, hu]⟩
      rw [hquad_split]
      dsimp only [v]
      field_simp [h2, hu]; ring
  rw [hcard_split, hZ0, hZ1]

private theorem card_symmQuad_eq_zero_hyperbolicSum_block {F : Type u} [Field F] [Fintype F]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) {r : ℕ} (C : Matrix (Fin r) (Fin r) F)
    (hC : IsAnisotropic C) :
    ∀ w : ℕ,
      (r = 0 → w = 0 →
        (Finset.univ.filter fun x : Fin (2 * w + r) → F =>
          symmQuad (matBlockDiag (hyperbolicSum F w) C) x = 0).card = 1) ∧
      (r = 0 → 1 ≤ w →
        (Finset.univ.filter fun x : Fin (2 * w + r) → F =>
          symmQuad (matBlockDiag (hyperbolicSum F w) C) x = 0).card =
          Fintype.card F ^ (2 * w - 1) + (Fintype.card F - 1) * Fintype.card F ^ (w - 1)) ∧
      (r = 1 →
        (Finset.univ.filter fun x : Fin (2 * w + r) → F =>
          symmQuad (matBlockDiag (hyperbolicSum F w) C) x = 0).card =
          Fintype.card F ^ (2 * w)) ∧
      (r = 2 →
        (Finset.univ.filter fun x : Fin (2 * w + r) → F =>
          symmQuad (matBlockDiag (hyperbolicSum F w) C) x = 0).card =
          Fintype.card F ^ (2 * w + 1) - (Fintype.card F - 1) * Fintype.card F ^ w) := by
  have hZC : (Finset.univ.filter fun y : Fin r → F => symmQuad C y = 0).card = 1 := by
    have heq : (Finset.univ.filter fun y : Fin r → F => symmQuad C y = 0) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hq; by_contra hy; exact hC y hy hq
      · rintro rfl; simp [symmQuad, symmPair]
    rw [heq, Finset.card_singleton]
  have hstep : ∀ w : ℕ,
      (Finset.univ.filter fun x : Fin (2 * (w + 1) + r) → F =>
        symmQuad (matBlockDiag (hyperbolicSum F (w + 1)) C) x = 0).card =
      Fintype.card F *
          (Finset.univ.filter fun x : Fin (2 * w + r) → F =>
            symmQuad (matBlockDiag (hyperbolicSum F w) C) x = 0).card +
        (Fintype.card F - 1) * Fintype.card F ^ (2 * w + r) := by
    intro w
    -- Permute the last hyperbolic plane of `H_{w+1}` to the front to match `H_1 ⊕ (H_w ⊕ C)`.
    let σ : Fin (2 * (w + 1) + r) ≃ Fin (2 + (2 * w + r)) :=
      { toFun := fun i =>
          if h1 : i.val < 2 * w then ⟨i.val + 2, by omega⟩
          else if h2' : i.val < 2 * (w + 1) then ⟨i.val - 2 * w, by omega⟩
          else ⟨i.val, by omega⟩
        invFun := fun i =>
          if h1 : i.val < 2 then ⟨i.val + 2 * w, by omega⟩
          else if h2' : i.val < 2 * (w + 1) then ⟨i.val - 2, by omega⟩
          else ⟨i.val, by omega⟩
        left_inv := fun i => by
          apply Fin.ext
          by_cases h1 : i.val < 2 * w
          · simp only [h1, ↓reduceDIte, show ¬ i.val + 2 < 2 by omega,
              show i.val + 2 < 2 * (w + 1) by omega]; omega
          · by_cases h2' : i.val < 2 * (w + 1)
            · simp only [h1, h2', ↓reduceDIte, show i.val - 2 * w < 2 by omega]; omega
            · simp only [h1, h2', ↓reduceDIte, show ¬ i.val < 2 by omega]
        right_inv := fun i => by
          apply Fin.ext
          by_cases h1 : i.val < 2
          · simp only [h1, ↓reduceDIte, show ¬ i.val + 2 * w < 2 * w by omega,
              show i.val + 2 * w < 2 * (w + 1) by omega]; omega
          · by_cases h2' : i.val < 2 * (w + 1)
            · simp only [h1, h2', ↓reduceDIte, show i.val - 2 < 2 * w by omega]; omega
            · simp only [h1, h2', ↓reduceDIte, show ¬ i.val < 2 * w by omega] }
    have hmat_eq : matBlockDiag (hyperbolicSum F (w + 1)) C =
        (matBlockDiag !![(0 : F), 1; 1, 0] (matBlockDiag (hyperbolicSum F w) C)).submatrix σ σ := by
      ext i j
      simp only [matBlockDiag, Matrix.submatrix_apply]
      have hlhs : ∀ a b : Fin (2 * (w + 1) + r),
          Matrix.fromBlocks (hyperbolicSum F (w + 1)) 0 0 C
            (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) =
          if ha : a.val < 2 * (w + 1) then
            if hb : b.val < 2 * (w + 1) then
              if a.val / 2 = b.val / 2 ∧ a.val ≠ b.val then 1 else 0
            else 0
          else
            if hb : b.val < 2 * (w + 1) then 0
            else C ⟨a.val - 2 * (w + 1), by omega⟩ ⟨b.val - 2 * (w + 1), by omega⟩ := by
        intro a b
        by_cases ha : a.val < 2 * (w + 1)
        · have hsa : finSumFinEquiv.symm a = Sum.inl ⟨a.val, ha⟩ := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp
          rw [hsa, dite_eq_left ha]
          by_cases hb : b.val < 2 * (w + 1)
          · have hsb : finSumFinEquiv.symm b = Sum.inl ⟨b.val, hb⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp
            rw [hsb, dite_eq_left hb]; simp [hyperbolicSum]
          · have hsb : finSumFinEquiv.symm b = Sum.inr ⟨b.val - 2 * (w + 1), by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
            rw [hsb, dite_eq_right hb]; simp
        · have hsa : finSumFinEquiv.symm a = Sum.inr ⟨a.val - 2 * (w + 1), by omega⟩ := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
          rw [hsa, dite_eq_right ha]
          by_cases hb : b.val < 2 * (w + 1)
          · have hsb : finSumFinEquiv.symm b = Sum.inl ⟨b.val, hb⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp
            rw [hsb, dite_eq_left hb]; simp
          · have hsb : finSumFinEquiv.symm b = Sum.inr ⟨b.val - 2 * (w + 1), by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
            rw [hsb, dite_eq_right hb]; simp
      have hrhs : ∀ a b : Fin (2 + (2 * w + r)),
          Matrix.fromBlocks !![(0 : F), 1; 1, 0] 0 0
            ((Matrix.fromBlocks (hyperbolicSum F w) 0 0 C).submatrix
              finSumFinEquiv.symm finSumFinEquiv.symm)
            (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) =
          if ha : a.val < 2 then
            if hb : b.val < 2 then if a.val ≠ b.val then 1 else 0 else 0
          else if ha2 : a.val < 2 * (w + 1) then
            if hb : b.val < 2 then 0
            else if hb2 : b.val < 2 * (w + 1) then
              if (a.val - 2) / 2 = (b.val - 2) / 2 ∧ a.val ≠ b.val then 1 else 0
            else 0
          else
            if hb : b.val < 2 * (w + 1) then 0
            else C ⟨a.val - 2 * (w + 1), by omega⟩ ⟨b.val - 2 * (w + 1), by omega⟩ := by
        intro a b
        by_cases ha : a.val < 2
        · have hsa : finSumFinEquiv.symm a = Sum.inl ⟨a.val, ha⟩ := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp
          rw [hsa, dite_eq_left ha]
          by_cases hb : b.val < 2
          · have hsb : finSumFinEquiv.symm b = Sum.inl ⟨b.val, hb⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp
            rw [hsb, dite_eq_left hb]
            have ha01 : a.val = 0 ∨ a.val = 1 := by omega
            have hb01 : b.val = 0 ∨ b.val = 1 := by omega
            rcases ha01 with ha0 | ha1 <;> rcases hb01 with hb0 | hb1
            · simp [ha0, hb0]
            · simp [ha0, hb1]
            · simp [ha1, hb0]
            · simp [ha1, hb1]
          · have hsb : finSumFinEquiv.symm b = Sum.inr ⟨b.val - 2, by omega⟩ := by
              apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
            rw [hsb, dite_eq_right hb]; simp
        · have hsa : finSumFinEquiv.symm a = Sum.inr ⟨a.val - 2, by omega⟩ := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
          rw [hsa, dite_eq_right ha]
          by_cases ha2 : a.val < 2 * (w + 1)
          · rw [dite_eq_left ha2]
            by_cases hb : b.val < 2
            · have hsb : finSumFinEquiv.symm b = Sum.inl ⟨b.val, hb⟩ := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp
              rw [hsb, dite_eq_left hb]; simp
            · have hsb : finSumFinEquiv.symm b = Sum.inr ⟨b.val - 2, by omega⟩ := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
              rw [hsb, dite_eq_right hb, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply]
              have hsa2 : finSumFinEquiv.symm (⟨a.val - 2, by omega⟩ : Fin (2 * w + r)) =
                  Sum.inl ⟨a.val - 2, by omega⟩ := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp
              rw [hsa2]
              by_cases hb2 : b.val < 2 * (w + 1)
              · have hsb2 : finSumFinEquiv.symm (⟨b.val - 2, by omega⟩ : Fin (2 * w + r)) =
                    Sum.inl ⟨b.val - 2, by omega⟩ := by
                  apply finSumFinEquiv.injective; apply Fin.ext; simp
                rw [hsb2, dite_eq_left hb2, Matrix.fromBlocks_apply₁₁, hyperbolicSum,
                  Matrix.of_apply]
                have hneq : (a.val - 2 ≠ b.val - 2) ↔ (a.val ≠ b.val) := by omega
                simp [hneq]
              · have hsb2 : finSumFinEquiv.symm (⟨b.val - 2, by omega⟩ : Fin (2 * w + r)) =
                    Sum.inr ⟨b.val - 2 * (w + 1), by omega⟩ := by
                  apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
                rw [hsb2, dite_eq_right hb2]; simp
          · rw [dite_eq_right ha2]
            by_cases hb : b.val < 2
            · have hsb : finSumFinEquiv.symm b = Sum.inl ⟨b.val, hb⟩ := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp
              rw [hsb, dite_eq_left (by omega : b.val < 2 * (w + 1))]; simp
            · have hsb : finSumFinEquiv.symm b = Sum.inr ⟨b.val - 2, by omega⟩ := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
              rw [hsb, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply]
              have hsa2 : finSumFinEquiv.symm (⟨a.val - 2, by omega⟩ : Fin (2 * w + r)) =
                  Sum.inr ⟨a.val - 2 * (w + 1), by omega⟩ := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
              rw [hsa2]
              by_cases hb2 : b.val < 2 * (w + 1)
              · have hsb2 : finSumFinEquiv.symm (⟨b.val - 2, by omega⟩ : Fin (2 * w + r)) =
                    Sum.inl ⟨b.val - 2, by omega⟩ := by
                  apply finSumFinEquiv.injective; apply Fin.ext; simp
                rw [hsb2, dite_eq_left hb2]; simp
              · have hsb2 : finSumFinEquiv.symm (⟨b.val - 2, by omega⟩ : Fin (2 * w + r)) =
                    Sum.inr ⟨b.val - 2 * (w + 1), by omega⟩ := by
                  apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
                rw [hsb2, dite_eq_right hb2]; simp
      rw [hlhs i j, hrhs (σ i) (σ j)]
      by_cases hi1 : i.val < 2 * w
      · have hσi : (σ i).val = i.val + 2 := by simp [σ, hi1]
        by_cases hj1 : j.val < 2 * w
        · have hσj : (σ j).val = j.val + 2 := by simp [σ, hj1]
          rw [dite_eq_left (by omega), dite_eq_left (by omega),
            dite_eq_right (by omega), dite_eq_left (by omega),
            dite_eq_right (by omega), dite_eq_left (by omega)]
          have hcond : (i.val / 2 = j.val / 2 ∧ i.val ≠ j.val) ↔
              ((σ i).val - 2) / 2 = ((σ j).val - 2) / 2 ∧ (σ i).val ≠ (σ j).val := by omega
          simp [hcond]
        · by_cases hj2 : j.val < 2 * (w + 1)
          · have hσj : (σ j).val = j.val - 2 * w := by simp [σ, hj1, hj2]
            rw [dite_eq_left (by omega), dite_eq_left hj2, dite_eq_right (by omega),
              dite_eq_left (by omega), dite_eq_left (by omega)]
            have hnot : ¬ (i.val / 2 = j.val / 2 ∧ i.val ≠ j.val) := by omega
            simp [hnot]
          · have hσj : (σ j).val = j.val := by simp [σ, hj1, hj2]
            rw [dite_eq_left (by omega), dite_eq_right hj2, dite_eq_right (by omega),
              dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      · by_cases hi2 : i.val < 2 * (w + 1)
        · have hσi : (σ i).val = i.val - 2 * w := by simp [σ, hi1, hi2]
          by_cases hj1 : j.val < 2 * w
          · have hσj : (σ j).val = j.val + 2 := by simp [σ, hj1]
            rw [dite_eq_left hi2, dite_eq_left (by omega), dite_eq_left (by omega),
              dite_eq_right (by omega)]
            have hnot : ¬ (i.val / 2 = j.val / 2 ∧ i.val ≠ j.val) := by omega
            simp [hnot]
          · by_cases hj2 : j.val < 2 * (w + 1)
            · have hσj : (σ j).val = j.val - 2 * w := by simp [σ, hj1, hj2]
              rw [dite_eq_left hi2, dite_eq_left hj2, dite_eq_left (by omega),
                dite_eq_left (by omega)]
              have hcond : (i.val / 2 = j.val / 2 ∧ i.val ≠ j.val) ↔ (σ i).val ≠ (σ j).val := by
                omega
              simp [hcond]
            · have hσj : (σ j).val = j.val := by simp [σ, hj1, hj2]
              rw [dite_eq_left hi2, dite_eq_right hj2, dite_eq_left (by omega),
                dite_eq_right (by omega)]
        · have hσi : (σ i).val = i.val := by simp [σ, hi1, hi2]
          by_cases hj2 : j.val < 2 * (w + 1)
          · have hσj : (σ j).val < 2 * (w + 1) := by
              by_cases hj1 : j.val < 2 * w <;> simp [σ, hj1, hj2] <;> omega
            rw [dite_eq_right hi2, dite_eq_left hj2, dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_left hσj]
          · have hσj : (σ j).val = j.val := by simp [σ, show ¬ j.val < 2 * w by omega, hj2]
            rw [dite_eq_right hi2, dite_eq_right hj2, dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega)]
            congr 1 <;> apply Fin.ext <;> dsimp <;> omega
    rw [hmat_eq, card_symmQuad_eq_zero_submatrix _ σ, card_symmQuad_eq_zero_hyperbolic_cons h2]
  have hbase : (Finset.univ.filter fun x : Fin (2 * 0 + r) → F =>
      symmQuad (matBlockDiag (hyperbolicSum F 0) C) x = 0).card = 1 := by
    let e0 : Fin (2 * 0 + r) ≃ Fin r := finCongr (by omega)
    have heq : matBlockDiag (hyperbolicSum F 0) C = C.submatrix e0 e0 := by
      ext i j
      simp only [matBlockDiag, Matrix.submatrix_apply]
      have hsi : finSumFinEquiv.symm i = Sum.inr (e0 i) := by
        apply finSumFinEquiv.injective; apply Fin.ext; simp [e0]
      have hsj : finSumFinEquiv.symm j = Sum.inr (e0 j) := by
        apply finSumFinEquiv.injective; apply Fin.ext; simp [e0]
      rw [hsi, hsj]; simp
    rw [heq, card_symmQuad_eq_zero_submatrix C e0, hZC]
  have hq_pos : 1 ≤ Fintype.card F := Fintype.card_pos
  intro w
  induction w with
  | zero =>
    refine ⟨fun _ _ => hbase, fun _ h1 => by omega, fun _ => by simpa using hbase, fun _ => ?_⟩
    rw [hbase]; simp; omega
  | succ w ih =>
    rw [hstep w]
    refine ⟨fun _ h0 => by omega, fun hr _ => ?_, fun hr => ?_, fun hr => ?_⟩
    · subst hr
      cases w with
      | zero =>
        rw [ih.left rfl rfl]
        simp
      | succ w =>
        rw [ih.right.left rfl (by omega)]
        set q := Fintype.card F
        have h1 : 2 * (w + 1 + 1) - 1 = (2 * (w + 1) - 1) + 2 := by omega
        have h2' : 2 * (w + 1) + 0 = (2 * (w + 1) - 1) + 1 := by omega
        have h3 : w + 1 + 1 - 1 = (w + 1 - 1) + 1 := by omega
        rw [h1, h2', h3, pow_add, pow_add, pow_add, pow_one, pow_two]
        zify [hq_pos]; ring
    · subst hr
      rw [ih.right.right.left rfl]
      set q := Fintype.card F
      have h1 : 2 * (w + 1) = 2 * w + 2 := by omega
      rw [h1, pow_add, pow_add, pow_one, pow_two]
      zify [hq_pos]; ring
    · subst hr
      rw [ih.right.right.right rfl]
      set q := Fintype.card F
      have hle : (q - 1) * q ^ w ≤ q ^ (2 * w + 1) := by
        have h1 : q - 1 ≤ q := Nat.sub_le q 1
        have h2' : q ^ w ≤ q ^ (2 * w) := Nat.pow_le_pow_right hq_pos (by omega)
        calc (q - 1) * q ^ w ≤ q * q ^ (2 * w) := Nat.mul_le_mul h1 h2'
          _ = q ^ (2 * w + 1) := by rw [pow_succ']
      have hle2 : (q - 1) * q ^ (w + 1) ≤ q ^ (2 * (w + 1) + 1) := by
        have h1 : q - 1 ≤ q := Nat.sub_le q 1
        have h2' : q ^ (w + 1) ≤ q ^ (2 * (w + 1)) := Nat.pow_le_pow_right hq_pos (by omega)
        calc (q - 1) * q ^ (w + 1) ≤ q * q ^ (2 * (w + 1)) := Nat.mul_le_mul h1 h2'
          _ = q ^ (2 * (w + 1) + 1) := by rw [pow_succ']
      zify [hq_pos, hle, hle2]
      have h1 : 2 * (w + 1) + 1 = (2 * w + 1) + 2 := by omega
      have h2' : 2 * w + 2 = (2 * w + 1) + 1 := by omega
      rw [h1, h2']
      simp only [pow_add, pow_one, pow_two]
      ring

/-- **Exact finite-field quadric zero-locus cardinalities and Witt indices**: over every odd-
characteristic finite field `F`, gives the exact cardinality of `{x | symmQuad A x = 0}` and
`wittIndex A` in all four parity/discriminant regimes. -/
theorem card_symmQuad_eq_zero_finiteField {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : A.IsSymm) (hAdet : IsUnit A.det) :
    (n = 0 →
      (Finset.univ.filter fun x : Fin n → F => symmQuad A x = 0).card = 1 ∧
      wittIndex A = 0) ∧
    (Odd n →
      (Finset.univ.filter fun x : Fin n → F => symmQuad A x = 0).card =
        Fintype.card F ^ (n - 1) ∧
      wittIndex A = n / 2) ∧
    (Even n → 2 ≤ n → IsSquare ((-1 : F) ^ (n / 2) * A.det) →
      (Finset.univ.filter fun x : Fin n → F => symmQuad A x = 0).card =
        Fintype.card F ^ (n - 1) + (Fintype.card F - 1) * Fintype.card F ^ (n / 2 - 1) ∧
      wittIndex A = n / 2) ∧
    (Even n → 2 ≤ n → ¬ IsSquare ((-1 : F) ^ (n / 2) * A.det) →
      (Finset.univ.filter fun x : Fin n → F => symmQuad A x = 0).card =
        Fintype.card F ^ (n - 1) - (Fintype.card F - 1) * Fintype.card F ^ (n / 2 - 1) ∧
      wittIndex A = n / 2 - 1) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  obtain ⟨hw, _, _, C, hCsymm, hCdet, hCan, hsplit⟩ := witt_hyperbolic_decomposition h2 hA hAdet
  let w : ℕ := wittIndex A
  let r : ℕ := n - 2 * w
  have hr_le : r ≤ 2 := by
    by_contra hgt
    obtain ⟨x, hx_ne, hxq⟩ :=
      (chevalley_exists_isotropic_and_binary_anisotropic hchar).left (by omega) hCsymm hCdet
    exact hCan x hx_ne hxq
  have hZ_eq : (Finset.univ.filter fun x : Fin n → F => symmQuad A x = 0).card =
      (Finset.univ.filter fun x : Fin (2 * w + r) → F =>
        symmQuad (matBlockDiag (hyperbolicSum F w) C) x = 0).card := by
    rw [card_symmQuad_eq_zero_of_congr hsplit, card_symmQuad_eq_zero_submatrix]
  have hcount := card_symmQuad_eq_zero_hyperbolicSum_block h2 C hCan w
  have hdet_sq : IsSquare (A.det * ((-1 : F) ^ w * C.det)) := by
    have hsq := (isMatCongruent_equiv_and_det.right.right.right hA hsplit).right
    rwa [Matrix.det_submatrix_equiv_self, matBlockDiag_det, (hyperbolicSum_spec F w).right.left] at
      hsq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hn
    have hw0 : w = 0 := by omega
    have hr0 : r = 0 := by omega
    exact ⟨by rw [hZ_eq]; exact hcount.left hr0 hw0, hw0⟩
  · intro hodd
    have hr1 : r = 1 := by obtain ⟨k, hk⟩ := hodd; omega
    have hw_eq : w = n / 2 := by omega
    have h2w : 2 * w = n - 1 := by omega
    refine ⟨?_, hw_eq⟩
    rw [hZ_eq, hcount.right.right.left hr1, h2w]
  · intro heven hn2 hsq_disc
    have hr_even : r = 0 ∨ r = 2 := by obtain ⟨k, hk⟩ := heven; omega
    have hnot_r2 : r ≠ 2 := by
      intro hr2
      have hw_eq : w = n / 2 - 1 := by omega
      -- Show `¬ IsSquare (-C.det)` since `C` is `2 × 2` anisotropic.
      have hC_nsq : ¬ IsSquare (-C.det) := by
        obtain ⟨d, P, hPdet, hPeq⟩ := exists_isMatCongruent_diagonal h2 hCsymm
        have hdetC : (Matrix.diagonal d).det = P.det * P.det * C.det := by
          rw [← hPeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
        have hdet_prod : (Matrix.diagonal d).det =
            d ⟨0, by omega⟩ * d ⟨1, by omega⟩ := by
          rw [Matrix.det_diagonal]
          have hfin2 : (Finset.univ : Finset (Fin r)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext i
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            have : i.val = 0 ∨ i.val = 1 := by omega
            rcases this with h0 | h1
            · left; exact Fin.ext h0
            · right; exact Fin.ext h1
          have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          rw [hfin2, Finset.prod_pair h01]
        have hd0 : d ⟨0, by omega⟩ ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hdet_prod
          rw [hdet_prod] at hdetC
          exact mul_ne_zero (mul_ne_zero hPdet.ne_zero hPdet.ne_zero) hCdet.ne_zero hdetC.symm
        rintro ⟨t, ht⟩
        let y : Fin r → F := fun i => if i.val = 0 then P.det * t * (d ⟨0, by omega⟩)⁻¹ else 1
        have hy_ne : y ≠ 0 := fun h0 => by
          have := congrFun h0 ⟨1, by omega⟩; simp [y] at this
        have hy_q : symmQuad (Matrix.diagonal d) y = 0 := by
          simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec_diagonal]
          have hfin2 : (Finset.univ : Finset (Fin r)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext i
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            have : i.val = 0 ∨ i.val = 1 := by omega
            rcases this with h0 | h1
            · left; exact Fin.ext h0
            · right; exact Fin.ext h1
          have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          rw [hfin2, Finset.sum_pair h01]
          simp only [y, ↓reduceIte, Nat.one_ne_zero, one_mul, mul_one]
          have hprod' : d ⟨0, by omega⟩ * d ⟨1, by omega⟩ = -(P.det * P.det * (t * t)) := by
            rw [← ht] at *
            linear_combination hdetC - hdet_prod
          field_simp [hd0]
          linear_combination hprod'
        have hPy_ne : P.mulVec y ≠ 0 := fun h0 => hy_ne (by
          have := congrArg P⁻¹.mulVec h0
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this)
        exact hCan (P.mulVec y) hPy_ne (by rw [← symmQuad_conj, hPeq, hy_q])
      have hpow : (-1 : F) ^ (n / 2) = -((-1 : F) ^ w) := by
        have : n / 2 = w + 1 := by omega
        rw [this, pow_succ]; ring
      have hmul_sq : IsSquare (((-1 : F) ^ (n / 2) * A.det) * (-C.det)) := by
        have heq : ((-1 : F) ^ (n / 2) * A.det) * (-C.det) = A.det * ((-1 : F) ^ w * C.det) := by
          rw [hpow]; ring
        rw [heq]; exact hdet_sq
      have hdisc_ne : (-1 : F) ^ (n / 2) * A.det ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hAdet.ne_zero
      have hC_ne : -C.det ≠ 0 := neg_ne_zero.mpr hCdet.ne_zero
      exact hC_nsq (((isSquare_mul_iff_finiteField h2 hdisc_ne hC_ne).mp hmul_sq).mp hsq_disc)
    have hr0 : r = 0 := hr_even.resolve_right hnot_r2
    have hw_eq : w = n / 2 := by omega
    have hw1 : 1 ≤ w := by omega
    have h2w : 2 * w = n := by omega
    refine ⟨?_, hw_eq⟩
    rw [hZ_eq, hcount.right.left hr0 hw1, h2w, hw_eq]
  · intro heven hn2 hnsq_disc
    have hr_even : r = 0 ∨ r = 2 := by obtain ⟨k, hk⟩ := heven; omega
    have hnot_r0 : r ≠ 0 := by
      intro hr0
      have hw_eq : w = n / 2 := by omega
      have hCdet1 : C.det = 1 := by
        have : IsEmpty (Fin r) := ⟨fun i => by have := i.isLt; omega⟩
        exact Matrix.det_isEmpty
      rw [hw_eq, hCdet1, mul_one, mul_comm] at hdet_sq
      exact hnsq_disc hdet_sq
    have hr2 : r = 2 := hr_even.resolve_left hnot_r0
    have hw_eq : w = n / 2 - 1 := by omega
    have h2w1 : 2 * w + 1 = n - 1 := by omega
    refine ⟨?_, hw_eq⟩
    rw [hZ_eq, hcount.right.right.right hr2, h2w1, hw_eq]

end Cslib.LinearAlgebra.WittAndCartanDieudonne

