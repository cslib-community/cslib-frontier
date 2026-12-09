/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Shared Kronecker–Frobenius Matrix-Pencil Decomposition Infrastructure

Strictly zero-`Real`, self-contained structural lemmas for `2 × M × N` matrix pencils over
arbitrary fields and commutative semirings, shared by
`CslibFrontier.Foundations.LinearAlgebra.Tensor.PencilRankAndTripartitionCeiling` and
`CslibFrontier.Computability.Circuit.Arithmetic.BilinearCircuitAndOrderDPincer`.

## Main definitions

* `Cslib.Tensor.pencil`: matrix pencil `(A, B)` as a `2 × M × N` tensor.
* `Cslib.Tensor.polyPencilMat`: polynomial matrix `A - X • B` over `Polynomial K`.

## Main results

* `Cslib.Tensor.rank_pencil_mul`, `Cslib.Tensor.rank_pencil_swap_slices`,
  `Cslib.Tensor.rank_pencil_transpose`, `Cslib.Tensor.rank_pencil_of_sum`,
  `Cslib.Tensor.rank_pencil_blockDiag`, `Cslib.Tensor.rank_pencil_of_split`: congruence,
  transposition, direct-sum, and complementary-subspace splitting bounds for matrix pencils.
* `Cslib.Tensor.poly_pull_irred_pow`, `Cslib.Tensor.rank_pencil_eye_endomorphism_le`:
  parametric Frobenius primary-cyclic decomposition lifting any superadditive companion-pencil
  bound to arbitrary endomorphism pencils `(I_d, C)`.
* `Cslib.Tensor.polyPencilMat_mulVec_coeff`,
  `Cslib.Tensor.card_le_of_polyPencilMat_right_ker_zero`,
  `Cslib.Tensor.polyPencilMat_det_ne_zero_of_right_ker_zero`: polynomial-kernel dimension and
  determinant criteria over `FractionRing (Polynomial K)`.
* `Cslib.Tensor.exists_pencil_right_ker_shift`, `Cslib.Tensor.rank_pencil_right_ker_le`:
  parametric Kronecker minimal-index right-kernel splitting along singular blocks `L_ε`.
-/

assert_not_exists Real

public section

namespace Cslib.Tensor

open Finset

/-! ### Matrix-pencil congruence, block-diagonal, and subspace-splitting lemmas -/

/-- The `2 × M × N` matrix pencil `(A, B)` as a `Tensor R (Fin 2) (Fin M) (Fin N)`. -/
@[expose] def pencil {R : Type*} {M N : ℕ} (A B : Matrix (Fin M) (Fin N) R) :
    Tensor R (Fin 2) (Fin M) (Fin N) :=
  fun s i j => if s = 0 then A i j else B i j

/-- Multiplying both slices of a pencil on the left by `P` and right by `Q` preserves rank. -/
theorem rank_pencil_mul {R : Type*} [CommSemiring R] {M N M' N' r : ℕ}
    (P : Matrix (Fin M) (Fin M') R) (Q : Matrix (Fin N') (Fin N) R)
    {A B : Matrix (Fin M') (Fin N') R} (h : Rank r (pencil A B)) :
    Rank r (pencil (P * A * Q) (P * B * Q)) := by
  have hres : IsRestriction (pencil (P * A * Q) (P * B * Q)) (pencil A B) := by
    refine ⟨1, P.transpose, Q.transpose, ?_⟩
    funext s i j
    simp only [restrict, Matrix.one_apply, Matrix.transpose_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, pencil, Matrix.mul_apply, Finset.sum_mul]
    split_ifs <;>
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by ring
  exact hres.trans h

/-- Swapping the two slices of a pencil preserves CP-rank. -/
theorem rank_pencil_swap_slices {R : Type*} [CommSemiring R] {M N r : ℕ}
    {A B : Matrix (Fin M) (Fin N) R} (h : Rank r (pencil A B)) :
    Rank r (pencil B A) := by
  have heq : pencil B A =
      reindex (Equiv.swap (0 : Fin 2) 1) (Equiv.refl _) (Equiv.refl _) (pencil A B) := by
    funext s i j
    fin_cases s <;> simp [pencil, reindex]
  rw [heq]
  exact h.reindex _ _ _

/-- Transposing both slices of a pencil preserves CP-rank. -/
theorem rank_pencil_transpose {R : Type*} [CommSemiring R] {M N r : ℕ}
    {A B : Matrix (Fin M) (Fin N) R} (h : Rank r (pencil A B)) :
    Rank r (pencil A.transpose B.transpose) := by
  have heq : pencil A.transpose B.transpose = swap23 (pencil A B) := by
    funext s i j
    fin_cases s <;> rfl
  rw [heq]
  exact h.swap23

/-- Explicit rank-`r` decomposition of a matrix pencil from factor vectors. -/
theorem rank_pencil_of_sum {R : Type*} [CommSemiring R] {M N r : ℕ}
    (c d : Fin r → R) (u : Fin r → Fin M → R) (v : Fin r → Fin N → R)
    {A B : Matrix (Fin M) (Fin N) R}
    (hA : ∀ i j, A i j = ∑ k : Fin r, c k * u k i * v k j)
    (hB : ∀ i j, B i j = ∑ k : Fin r, d k * u k i * v k j) :
    Rank r (pencil A B) := by
  refine ⟨Matrix.of fun k s => if s = 0 then c k else d k,
    Matrix.of fun k i => u k i, Matrix.of fun j k => v k j, ?_⟩
  funext s i j
  rw [restrict_unit]
  fin_cases s
  · simpa [pencil] using (hA i j).symm
  · simpa [pencil] using (hB i j).symm

/-- Block-diagonal direct sum of two matrix pencils has rank at most the sum of their ranks. -/
theorem rank_pencil_blockDiag {R : Type*} [CommSemiring R]
    {M₁ M₂ N₁ N₂ r₁ r₂ : ℕ}
    {A₁ B₁ : Matrix (Fin M₁) (Fin N₁) R} {A₂ B₂ : Matrix (Fin M₂) (Fin N₂) R}
    (h₁ : Rank r₁ (pencil A₁ B₁)) (h₂ : Rank r₂ (pencil A₂ B₂)) :
    Rank (r₁ + r₂)
      (pencil
        ((Matrix.fromBlocks A₁ 0 0 A₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        ((Matrix.fromBlocks B₁ 0 0 B₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)) := by
  let P₁ : Matrix (Fin (M₁ + M₂)) (Fin M₁) R :=
    Matrix.of fun i i' => if i.val = i'.val then 1 else 0
  let Q₁ : Matrix (Fin N₁) (Fin (N₁ + N₂)) R :=
    Matrix.of fun j' j => if j'.val = j.val then 1 else 0
  let P₂ : Matrix (Fin (M₁ + M₂)) (Fin M₂) R :=
    Matrix.of fun i i' => if i.val = M₁ + i'.val then 1 else 0
  let Q₂' : Matrix (Fin N₂) (Fin (N₁ + N₂)) R :=
    Matrix.of fun j' j => if N₁ + j'.val = j.val then 1 else 0
  have hb1 := rank_pencil_mul P₁ Q₁ h₁
  have hb2 := rank_pencil_mul P₂ Q₂' h₂
  have hsum :
      pencil
        ((Matrix.fromBlocks A₁ 0 0 A₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        ((Matrix.fromBlocks B₁ 0 0 B₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) =
      pencil (P₁ * A₁ * Q₁) (P₁ * B₁ * Q₁) + pencil (P₂ * A₂ * Q₂') (P₂ * B₂ * Q₂') := by
    have hmat : ∀ (X₁ : Matrix (Fin M₁) (Fin N₁) R) (X₂ : Matrix (Fin M₂) (Fin N₂) R)
        (i : Fin (M₁ + M₂)) (j : Fin (N₁ + N₂)),
        (Matrix.fromBlocks X₁ 0 0 X₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm i j =
          (P₁ * X₁ * Q₁) i j + (P₂ * X₂ * Q₂') i j := by
      intro X₁ X₂ i j
      have hmul1 : (P₁ * X₁ * Q₁) i j =
          if hi : i.val < M₁ then
            if hj : j.val < N₁ then X₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
          else 0 := by
        simp only [Matrix.mul_apply, P₁, Q₁, Matrix.of_apply, Finset.sum_mul]
        by_cases hi : i.val < M₁
        · simp only [hi, ↓reduceDIte]
          by_cases hj : j.val < N₁
          · simp only [hj, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨j.val, hj⟩]
            · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
              · simp
              · intro i' _ hi'
                have hne : i.val ≠ i'.val := fun h => hi' (Fin.ext h.symm)
                simp [hne]
              · simp
            · intro j' _ hj'
              have hne : j'.val ≠ j.val := fun h => hj' (Fin.ext h)
              simp [hne]
            · simp
          · simp only [hj, ↓reduceDIte]
            refine Finset.sum_eq_zero fun j' _ => ?_
            have hne : j'.val ≠ j.val := by omega
            simp [hne]
        · simp only [hi, ↓reduceDIte]
          refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun i' _ => ?_
          have hne : i.val ≠ i'.val := by omega
          simp [hne]
      have hmul2 : (P₂ * X₂ * Q₂') i j =
          if hi : M₁ ≤ i.val then
            if hj : N₁ ≤ j.val then
              X₂ ⟨i.val - M₁, by have := i.isLt; omega⟩ ⟨j.val - N₁, by have := j.isLt; omega⟩
            else 0
          else 0 := by
        simp only [Matrix.mul_apply, P₂, Q₂', Matrix.of_apply, Finset.sum_mul]
        by_cases hi : M₁ ≤ i.val
        · simp only [hi, ↓reduceDIte]
          by_cases hj : N₁ ≤ j.val
          · simp only [hj, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨j.val - N₁, by have := j.isLt; omega⟩]
            · rw [Finset.sum_eq_single ⟨i.val - M₁, by have := i.isLt; omega⟩]
              · simp [show M₁ + (i.val - M₁) = i.val by omega,
                  show N₁ + (j.val - N₁) = j.val by omega]
              · intro i' _ hi'
                have hne : i.val ≠ M₁ + i'.val := fun h => hi' (Fin.ext (by dsimp only; omega))
                simp only [hne, ↓reduceIte, zero_mul]
              · simp
            · intro j' _ hj'
              have hne : N₁ + j'.val ≠ j.val := fun h => hj' (Fin.ext (by dsimp only; omega))
              simp only [hne, ↓reduceIte, mul_zero, Finset.sum_const_zero]
            · simp
          · simp only [hj, ↓reduceDIte]
            refine Finset.sum_eq_zero fun j' _ => ?_
            have hne : N₁ + j'.val ≠ j.val := by omega
            simp only [hne, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        · simp only [hi, ↓reduceDIte]
          refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun i' _ => ?_
          have hne : i.val ≠ M₁ + i'.val := by omega
          simp only [hne, ↓reduceIte, zero_mul]
      rw [hmul1, hmul2]
      simp only [Matrix.submatrix_apply]
      rcases lt_or_ge i.val M₁ with hi | hi <;> rcases lt_or_ge j.val N₁ with hj | hj
      · have hsi : finSumFinEquiv.symm i = Sum.inl ⟨i.val, hi⟩ := by
          apply finSumFinEquiv.injective
          simp [finSumFinEquiv_apply_left]
        have hsj : finSumFinEquiv.symm j = Sum.inl ⟨j.val, hj⟩ := by
          apply finSumFinEquiv.injective
          simp [finSumFinEquiv_apply_left]
        rw [hsi, hsj]
        simp [hi, hj, not_le.mpr hi]
      · have hsi : finSumFinEquiv.symm i = Sum.inl ⟨i.val, hi⟩ := by
          apply finSumFinEquiv.injective
          simp [finSumFinEquiv_apply_left]
        have hsj : finSumFinEquiv.symm j = Sum.inr ⟨j.val - N₁, by have := j.isLt; omega⟩ := by
          apply finSumFinEquiv.injective
          simp [finSumFinEquiv_apply_right, show N₁ + (j.val - N₁) = j.val by omega]
        rw [hsi, hsj]
        simp [hi, not_lt.mpr hj, not_le.mpr hi]
      · have hsi : finSumFinEquiv.symm i = Sum.inr ⟨i.val - M₁, by have := i.isLt; omega⟩ := by
          apply finSumFinEquiv.injective
          simp [finSumFinEquiv_apply_right, show M₁ + (i.val - M₁) = i.val by omega]
        have hsj : finSumFinEquiv.symm j = Sum.inl ⟨j.val, hj⟩ := by
          apply finSumFinEquiv.injective
          simp [finSumFinEquiv_apply_left]
        rw [hsi, hsj]
        simp [hi, not_lt.mpr hi, not_le.mpr hj]
      · have hsi : finSumFinEquiv.symm i = Sum.inr ⟨i.val - M₁, by have := i.isLt; omega⟩ := by
          apply finSumFinEquiv.injective
          simp [finSumFinEquiv_apply_right, show M₁ + (i.val - M₁) = i.val by omega]
        have hsj : finSumFinEquiv.symm j = Sum.inr ⟨j.val - N₁, by have := j.isLt; omega⟩ := by
          apply finSumFinEquiv.injective
          simp [finSumFinEquiv_apply_right, show N₁ + (j.val - N₁) = j.val by omega]
        rw [hsi, hsj]
        simp [hi, hj, not_lt.mpr hi]
    funext s i j
    fin_cases s
    · simpa [pencil] using hmat A₁ A₂ i j
    · simpa [pencil] using hmat B₁ B₂ i j
  rw [hsum]
  exact hb1.add hb2

/-- Block-splitting rank bound for a matrix pencil along complementary domain subspaces. -/
theorem rank_pencil_of_split {K : Type*} [Field K] {M N m₁ m₂ n₁ n₂ r₁ r₂ : ℕ}
    {A B : Matrix (Fin M) (Fin N) K}
    {V₁ V₂ : Submodule K (Fin N → K)} (hV : IsCompl V₁ V₂)
    {W₁ W₂ : Submodule K (Fin M → K)}
    (bV₁ : Module.Basis (Fin n₁) K V₁) (bV₂ : Module.Basis (Fin n₂) K V₂)
    (bW₁ : Module.Basis (Fin m₁) K W₁) (bW₂ : Module.Basis (Fin m₂) K W₂)
    {A₁ B₁ : Matrix (Fin m₁) (Fin n₁) K} {A₂ B₂ : Matrix (Fin m₂) (Fin n₂) K}
    (hA₁ : ∀ k : Fin n₁, A.mulVecLin (bV₁ k).val = ∑ i : Fin m₁, A₁ i k • (bW₁ i).val)
    (hB₁ : ∀ k : Fin n₁, B.mulVecLin (bV₁ k).val = ∑ i : Fin m₁, B₁ i k • (bW₁ i).val)
    (hA₂ : ∀ k : Fin n₂, A.mulVecLin (bV₂ k).val = ∑ i : Fin m₂, A₂ i k • (bW₂ i).val)
    (hB₂ : ∀ k : Fin n₂, B.mulVecLin (bV₂ k).val = ∑ i : Fin m₂, B₂ i k • (bW₂ i).val)
    (hr₁ : Rank r₁ (pencil A₁ B₁)) (hr₂ : Rank r₂ (pencil A₂ B₂)) :
    Rank (r₁ + r₂) (pencil A B) := by
  let eV : (V₁ × V₂) ≃ₗ[K] (Fin N → K) := Submodule.prodEquivOfIsCompl V₁ V₂ hV
  let bV_sum : Module.Basis (Fin n₁ ⊕ Fin n₂) K (Fin N → K) :=
    (bV₁.prod bV₂).map eV
  let bV : Module.Basis (Fin (n₁ + n₂)) K (Fin N → K) :=
    bV_sum.reindex finSumFinEquiv
  let P : Matrix (Fin M) (Fin (m₁ + m₂)) K :=
    Matrix.of fun i l =>
      match finSumFinEquiv.symm l with
      | Sum.inl l₁ => (bW₁ l₁).val i
      | Sum.inr l₂ => (bW₂ l₂).val i
  let Q : Matrix (Fin (n₁ + n₂)) (Fin N) K :=
    Matrix.of fun k j => bV.repr (Pi.single j 1) k
  let Ablk : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) K :=
    (Matrix.fromBlocks A₁ 0 0 A₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let Bblk : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) K :=
    (Matrix.fromBlocks B₁ 0 0 B₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hQx : ∀ x : Fin N → K, Q.mulVecLin x = fun k => bV.repr x k := by
    intro x
    funext k
    have hx : x = ∑ j : Fin N, x j • Pi.single j (1 : K) := by
      funext j'; simp [Pi.single_apply]
    have hrep : bV.repr x k = ∑ j : Fin N, x j * bV.repr (Pi.single j 1) k := by
      change bV.coord k x = _
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      rfl
    rw [hrep]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hQbV : ∀ k : Fin (n₁ + n₂), Q.mulVecLin (bV k) = Pi.single k 1 := by
    intro k
    rw [hQx]
    funext k'
    simp [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hfact : ∀ (X : Matrix (Fin M) (Fin N) K)
      (X₁ : Matrix (Fin m₁) (Fin n₁) K) (X₂ : Matrix (Fin m₂) (Fin n₂) K),
      (∀ k : Fin n₁, X.mulVecLin (bV₁ k).val = ∑ i : Fin m₁, X₁ i k • (bW₁ i).val) →
      (∀ k : Fin n₂, X.mulVecLin (bV₂ k).val = ∑ i : Fin m₂, X₂ i k • (bW₂ i).val) →
      X = P * ((Matrix.fromBlocks X₁ 0 0 X₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) *
        Q := by
    intro X X₁ X₂ hX₁ hX₂
    let Xblk := (Matrix.fromBlocks X₁ 0 0 X₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    have hlin : X.mulVecLin = (P * Xblk * Q).mulVecLin := by
      refine bV.ext fun k => ?_
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.comp_apply,
        hQbV]
      have hblk_col : Xblk.mulVecLin (Pi.single k 1) = fun l => Xblk l k := by
        funext l
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hblk_col]
      cases hks : finSumFinEquiv.symm k with
      | inl k₁ =>
        have hbVk : bV k = (bV₁ k₁).val := by
          have h1 : bV k = eV ((bV₁.prod bV₂) (Sum.inl k₁)) := by
            simp [bV, bV_sum, hks, Module.Basis.reindex_apply, Module.Basis.map_apply]
          rw [h1, Module.Basis.prod_apply]
          change (bV₁ k₁).val + 0 = (bV₁ k₁).val
          exact add_zero _
        rw [hbVk, hX₁ k₁]
        funext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        symm
        refine (Fintype.sum_equiv finSumFinEquiv.symm _
          (fun s : Fin m₁ ⊕ Fin m₂ =>
            (match s with | Sum.inl l₁ => (bW₁ l₁).val i | Sum.inr l₂ => (bW₂ l₂).val i) *
            Matrix.fromBlocks X₁ 0 0 X₂ s (Sum.inl k₁))
          (fun l => by simp [P, Xblk, hks])).trans ?_
        rw [Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          mul_zero, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun l₁ _ => by ring
      | inr k₂ =>
        have hbVk : bV k = (bV₂ k₂).val := by
          have h1 : bV k = eV ((bV₁.prod bV₂) (Sum.inr k₂)) := by
            simp [bV, bV_sum, hks, Module.Basis.reindex_apply, Module.Basis.map_apply]
          rw [h1, Module.Basis.prod_apply]
          change 0 + (bV₂ k₂).val = (bV₂ k₂).val
          exact zero_add _
        rw [hbVk, hX₂ k₂]
        funext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        symm
        refine (Fintype.sum_equiv finSumFinEquiv.symm _
          (fun s : Fin m₁ ⊕ Fin m₂ =>
            (match s with | Sum.inl l₁ => (bW₁ l₁).val i | Sum.inr l₂ => (bW₂ l₂).val i) *
            Matrix.fromBlocks X₁ 0 0 X₂ s (Sum.inr k₂))
          (fun l => by simp [P, Xblk, hks])).trans ?_
        rw [Fintype.sum_sum_type]
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
          mul_zero, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun l₂ _ => by ring
    ext i j
    have h := congrFun (congrArg (fun g => g (Pi.single j 1)) hlin) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, Xblk] at h
    exact h
  have hA_eq := hfact A A₁ A₂ hA₁ hA₂
  have hB_eq := hfact B B₁ B₂ hB₁ hB₂
  rw [hA_eq, hB_eq]
  exact rank_pencil_mul P Q (rank_pencil_blockDiag hr₁ hr₂)

/-! ### Parametric Frobenius primary-cyclic decomposition for `(I_d, C)` -/

/-- Factor out the highest power of an irreducible polynomial `p` dividing `q ≠ 0`. -/
theorem poly_pull_irred_pow {K : Type*} [Field K] {p : Polynomial K} (hp : Irreducible p) :
    ∀ (n : ℕ) (q : Polynomial K), q.natDegree ≤ n → q ≠ 0 →
      ∃ e : ℕ, ∃ h : Polynomial K, q = p ^ e * h ∧ ¬ p ∣ h := by
  intro n
  induction n with
  | zero =>
    intro q hdeg hq0
    have hp_pos : 0 < p.natDegree := Irreducible.natDegree_pos hp
    refine ⟨0, q, by simp, fun hdvd => ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hq0
    omega
  | succ n ih =>
    intro q hdeg hq0
    by_cases hdvd : p ∣ q
    · obtain ⟨q', rfl⟩ := hdvd
      have hp0 : p ≠ 0 := hp.ne_zero
      have hq'0 : q' ≠ 0 := right_ne_zero_of_mul hq0
      have hp_pos : 0 < p.natDegree := Irreducible.natDegree_pos hp
      have hdeg' : q'.natDegree ≤ n := by
        rw [Polynomial.natDegree_mul hp0 hq'0] at hdeg
        omega
      obtain ⟨e, h, heq, hndvd⟩ := ih q' hdeg' hq'0
      refine ⟨e + 1, h, ?_, hndvd⟩
      rw [heq, pow_succ']; ring
    · exact ⟨0, q, by simp, hdvd⟩

/-- **Parametric Frobenius primary-cyclic pencil rank bound:** if every companion pencil
`(I_k, C(a))` over `K` has rank at most `f k` for a superadditive function `f : ℕ → ℕ`, then
every endomorphism pencil `(I_d, C)` has rank at most `f d`. -/
theorem rank_pencil_eye_endomorphism_le (K : Type*) [Field K] (fBound : ℕ → ℕ)
    (hf_add : ∀ a b, fBound a + fBound b ≤ fBound (a + b))
    (hcomp : ∀ (k : ℕ) (a : Fin k → K),
      Rank (fBound k)
        (pencil 1 (Matrix.of fun (i j : Fin k) =>
          if j.val + 1 = k then a i else if i.val = j.val + 1 then 1 else 0))) :
    ∀ (d : ℕ) (C : Matrix (Fin d) (Fin d) K), Rank (fBound d) (pencil 1 C) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro C
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have h0 : pencil (1 : Matrix (Fin 0) (Fin 0) K) C = 0 :=
        funext fun _ => funext fun i => Fin.elim0 i
      rw [h0]
      exact (Rank.zero (R := K)).mono (Nat.zero_le _)
    · let f : Module.End K (Fin d → K) := C.mulVecLin
      have hint : IsIntegral K f := Algebra.IsIntegral.isIntegral f
      let μ : Polynomial K := minpoly K f
      have hμ_monic : μ.Monic := minpoly.monic hint
      have hμ_ne0 : μ ≠ 0 := hμ_monic.ne_zero
      have hμ_aeval : Polynomial.aeval f μ = 0 := minpoly.aeval K f
      have hμ_deg_pos : 0 < μ.natDegree := by
        have hnt : Nontrivial (Module.End K (Fin d → K)) := by
          refine ⟨⟨1, 0, fun h => ?_⟩⟩
          have hv := congrFun (congrArg (fun g : Module.End K (Fin d → K) =>
            g (Pi.single ⟨0, hd_pos⟩ 1)) h) ⟨0, hd_pos⟩
          simp at hv
        exact minpoly.natDegree_pos hint
      have hμ_not_unit : ¬ IsUnit μ := fun hu => by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      obtain ⟨p, hp_irred, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hμ_not_unit hμ_ne0
      have hp_pos : 0 < p.natDegree := Irreducible.natDegree_pos hp_irred
      obtain ⟨e, h, hμ_eq, hp_ndvd_h⟩ := poly_pull_irred_pow hp_irred μ.natDegree μ le_rfl hμ_ne0
      have he_pos : 1 ≤ e := by
        by_contra he0
        have hez : e = 0 := by omega
        rw [hez, pow_zero, one_mul] at hμ_eq
        exact hp_ndvd_h (hμ_eq ▸ hp_dvd)
      have hpe_ne0 : p ^ e ≠ 0 := pow_ne_zero e hp_irred.ne_zero
      have hh_ne0 : h ≠ 0 := by
        intro hh0
        rw [hh0, mul_zero] at hμ_eq
        exact hμ_ne0 hμ_eq
      by_cases hh_pos : 0 < h.natDegree
      · -- Split `K^d = ker(p^e(f)) ⊕ ker(h(f))` via Bézout coprimality.
        have hcop : IsCoprime (p ^ e) h :=
          (hp_irred.coprime_iff_not_dvd.mpr hp_ndvd_h).pow_left
        obtain ⟨u, w, huw⟩ := hcop
        let V₁ : Submodule K (Fin d → K) := LinearMap.ker (Polynomial.aeval f (p ^ e))
        let V₂ : Submodule K (Fin d → K) := LinearMap.ker (Polynomial.aeval f h)
        have hdisj : Disjoint V₁ V₂ := by
          rw [Submodule.disjoint_def]
          intro x hx1 hx2
          have h1 := congrArg (fun g : Module.End K (Fin d → K) => g x)
            (congrArg (Polynomial.aeval f) huw)
          simp only [map_add, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
            one_apply_eq_self] at h1
          rw [LinearMap.mem_ker.mp hx1, LinearMap.mem_ker.mp hx2, map_zero, map_zero, add_zero]
            at h1
          exact h1.symm
        have hcodisj : Codisjoint V₁ V₂ := by
          rw [codisjoint_iff, eq_top_iff]
          intro x _
          rw [Submodule.mem_sup]
          refine ⟨Polynomial.aeval f (w * h) x, ?_, Polynomial.aeval f (u * p ^ e) x, ?_, ?_⟩
          · rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
              show p ^ e * (w * h) = w * μ by rw [hμ_eq]; ring, map_mul, hμ_aeval, mul_zero,
              LinearMap.zero_apply]
          · rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
              show h * (u * p ^ e) = u * μ by rw [hμ_eq]; ring, map_mul, hμ_aeval, mul_zero,
              LinearMap.zero_apply]
          · have h1 := congrArg (fun g : Module.End K (Fin d → K) => g x)
              (congrArg (Polynomial.aeval f) huw)
            simp only [map_add, map_one, LinearMap.add_apply, one_apply_eq_self] at h1
            rw [add_comm]
            exact h1
        have hV : IsCompl V₁ V₂ := ⟨hdisj, hcodisj⟩
        have hcomm : ∀ (q : Polynomial K) (x : Fin d → K),
            Polynomial.aeval f q (f x) = f (Polynomial.aeval f q x) := by
          intro q x
          have hc : Polynomial.aeval f q * f = f * Polynomial.aeval f q := by
            calc Polynomial.aeval f q * f
                = Polynomial.aeval f q * Polynomial.aeval f (Polynomial.X : Polynomial K) := by
                  simp
              _ = Polynomial.aeval f (q * Polynomial.X) := (map_mul _ _ _).symm
              _ = Polynomial.aeval f (Polynomial.X * q) := by rw [mul_comm]
              _ = f * Polynomial.aeval f q := by simp
          exact congrArg (fun g : Module.End K (Fin d → K) => g x) hc
        have hV₁_inv : ∀ x ∈ V₁, f x ∈ V₁ := by
          intro x hx
          rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp hx, map_zero]
        have hV₂_inv : ∀ x ∈ V₂, f x ∈ V₂ := by
          intro x hx
          rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp hx, map_zero]
        have hV₁_ne : V₁ ≠ ⊥ := by
          have hh_lt : h.natDegree < μ.natDegree := by
            rw [hμ_eq, Polynomial.natDegree_mul hpe_ne0 hh_ne0, Polynomial.natDegree_pow]
            have : 1 ≤ e * p.natDegree := Nat.mul_pos he_pos hp_pos
            omega
          have hh_ne : Polynomial.aeval f h ≠ 0 := by
            intro h0
            have hdvd_h : μ ∣ h := minpoly.dvd K f h0
            have hle := Polynomial.natDegree_le_of_dvd hdvd_h hh_ne0
            omega
          obtain ⟨x, hx⟩ : ∃ x, Polynomial.aeval f h x ≠ 0 := by
            by_contra hall; push Not at hall
            exact hh_ne (LinearMap.ext hall)
          intro hbot
          have hmem : Polynomial.aeval f h x ∈ V₁ := by
            rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul, ← hμ_eq, hμ_aeval,
              LinearMap.zero_apply]
          rw [hbot, Submodule.mem_bot] at hmem
          exact hx hmem
        have hV₂_ne : V₂ ≠ ⊥ := by
          have hpe_lt : (p ^ e).natDegree < μ.natDegree := by
            rw [hμ_eq, Polynomial.natDegree_mul hpe_ne0 hh_ne0]
            omega
          have hpe_ne : Polynomial.aeval f (p ^ e) ≠ 0 := by
            intro h0
            have hdvd_pe : μ ∣ p ^ e := minpoly.dvd K f h0
            have hle := Polynomial.natDegree_le_of_dvd hdvd_pe hpe_ne0
            omega
          obtain ⟨x, hx⟩ : ∃ x, Polynomial.aeval f (p ^ e) x ≠ 0 := by
            by_contra hall; push Not at hall
            exact hpe_ne (LinearMap.ext hall)
          intro hbot
          have hmem : Polynomial.aeval f (p ^ e) x ∈ V₂ := by
            rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul, mul_comm, ← hμ_eq, hμ_aeval,
              LinearMap.zero_apply]
          rw [hbot, Submodule.mem_bot] at hmem
          exact hx hmem
        set d₁ := Module.finrank K V₁
        set d₂ := Module.finrank K V₂
        have hd_sum : d₁ + d₂ = d := by
          have h := Submodule.finrank_add_eq_of_isCompl hV
          simpa [Module.finrank_fin_fun] using h
        have hd₁_pos : 0 < d₁ :=
          Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hV₁_ne)
        have hd₂_pos : 0 < d₂ :=
          Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hV₂_ne)
        let b₁ : Module.Basis (Fin d₁) K V₁ := Module.finBasis K V₁
        let b₂ : Module.Basis (Fin d₂) K V₂ := Module.finBasis K V₂
        let C₁ : Matrix (Fin d₁) (Fin d₁) K :=
          Matrix.of fun i j => b₁.repr ⟨f (b₁ j).val, hV₁_inv _ (b₁ j).property⟩ i
        let C₂ : Matrix (Fin d₂) (Fin d₂) K :=
          Matrix.of fun i j => b₂.repr ⟨f (b₂ j).val, hV₂_inv _ (b₂ j).property⟩ i
        have hI₁ : ∀ k : Fin d₁, (1 : Matrix (Fin d) (Fin d) K).mulVecLin (b₁ k).val =
            ∑ i : Fin d₁, (1 : Matrix (Fin d₁) (Fin d₁) K) i k • (b₁ i).val := by
          intro k
          simp [Matrix.one_apply]
        have hI₂ : ∀ k : Fin d₂, (1 : Matrix (Fin d) (Fin d) K).mulVecLin (b₂ k).val =
            ∑ i : Fin d₂, (1 : Matrix (Fin d₂) (Fin d₂) K) i k • (b₂ i).val := by
          intro k
          simp [Matrix.one_apply]
        have hC₁ : ∀ k : Fin d₁, C.mulVecLin (b₁ k).val =
            ∑ i : Fin d₁, C₁ i k • (b₁ i).val := by
          intro k
          have hr := congrArg Subtype.val
            (b₁.sum_repr ⟨f (b₁ k).val, hV₁_inv _ (b₁ k).property⟩).symm
          simp only [Submodule.coe_sum, SetLike.val_smul] at hr
          exact hr
        have hC₂ : ∀ k : Fin d₂, C.mulVecLin (b₂ k).val =
            ∑ i : Fin d₂, C₂ i k • (b₂ i).val := by
          intro k
          have hr := congrArg Subtype.val
            (b₂.sum_repr ⟨f (b₂ k).val, hV₂_inv _ (b₂ k).property⟩).symm
          simp only [Submodule.coe_sum, SetLike.val_smul] at hr
          exact hr
        have hr₁ := ih d₁ (by omega) C₁
        have hr₂ := ih d₂ (by omega) C₂
        have htot := rank_pencil_of_split hV b₁ b₂ b₁ b₂ hI₁ hC₁ hI₂ hC₂ hr₁ hr₂
        exact htot.mono (by rw [← hd_sum]; exact hf_add d₁ d₂)
      · -- Primary case (`h.natDegree = 0`, so `μ` is associated to `p ^ e`).
        have hh_deg0 : h.natDegree = 0 := by omega
        have hh_unit : IsUnit h := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hh_deg0]
          have hc0 : h.coeff 0 ≠ 0 := by
            intro h0
            apply hh_ne0
            rw [Polynomial.eq_C_of_natDegree_eq_zero hh_deg0, h0, map_zero]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
        let q : Polynomial K := p ^ (e - 1)
        have hq_ne0 : q ≠ 0 := pow_ne_zero _ hp_irred.ne_zero
        have hq_lt : q.natDegree < μ.natDegree := by
          rw [hμ_eq, Polynomial.natDegree_mul hpe_ne0 hh_ne0, hh_deg0, add_zero,
            Polynomial.natDegree_pow, Polynomial.natDegree_pow]
          exact Nat.mul_lt_mul_of_pos_right (by omega) hp_pos
        have hq_aeval_ne : Polynomial.aeval f q ≠ 0 := by
          intro h0
          have hdvd_q : μ ∣ q := minpoly.dvd K f h0
          have hle := Polynomial.natDegree_le_of_dvd hdvd_q hq_ne0
          omega
        obtain ⟨v, hv⟩ : ∃ v : Fin d → K, Polynomial.aeval f q v ≠ 0 := by
          by_contra hall; push Not at hall
          exact hq_aeval_ne (LinearMap.ext hall)
        set k := μ.natDegree
        have hk_pos : 1 ≤ k := hμ_deg_pos
        have hind : LinearIndependent K (fun i : Fin k => (f ^ i.val) v) := by
          rw [Fintype.linearIndependent_iff]
          intro α hα
          by_contra hne
          push Not at hne
          obtain ⟨i₀, hi₀⟩ := hne
          let g : Polynomial K := ∑ i : Fin k, Polynomial.C (α i) * Polynomial.X ^ i.val
          have hg_coeff : ∀ j : ℕ, g.coeff j = if hj : j < k then α ⟨j, hj⟩ else 0 := by
            intro j
            change Polynomial.lcoeff K j g = _
            simp only [g, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow]
            by_cases hj : j < k
            · rw [dite_eq_left hj, Finset.sum_eq_single (⟨j, hj⟩ : Fin k)]
              · simp
              · intro i _ hi
                have hneq : j ≠ i.val := fun h => hi (Fin.ext h.symm)
                simp [hneq]
              · simp
            · rw [dite_eq_right hj]
              refine Finset.sum_eq_zero fun i _ => ?_
              have hi := i.isLt
              have hneq : j ≠ i.val := by omega
              simp [hneq]
          have hg_ne0 : g ≠ 0 := by
            intro h0
            have := hg_coeff i₀.val
            rw [h0, Polynomial.coeff_zero, dite_eq_left i₀.isLt] at this
            exact hi₀ this.symm
          have hg_deg : g.natDegree < k := by
            rw [Polynomial.natDegree_lt_iff_degree_lt hg_ne0, Polynomial.degree_lt_iff_coeff_zero]
            intro j hj
            rw [hg_coeff j, dite_eq_right (by omega)]
          have hg_aeval : Polynomial.aeval f g v = 0 := by
            have h1 : Polynomial.aeval f g v = ∑ i : Fin k, α i • (f ^ i.val) v := by
              simp [g, map_sum, map_mul]
            rw [h1, hα]
          let g₀ : Polynomial K := EuclideanDomain.gcd g μ
          have hg₀_dvd_g : g₀ ∣ g := EuclideanDomain.gcd_dvd_left g μ
          have hg₀_dvd_μ : g₀ ∣ μ := EuclideanDomain.gcd_dvd_right g μ
          have hg₀_ne0 : g₀ ≠ 0 := fun h0 => hg_ne0 (zero_dvd_iff.mp (h0 ▸ hg₀_dvd_g))
          have hg₀_aeval : Polynomial.aeval f g₀ v = 0 := by
            have hbez := EuclideanDomain.gcd_eq_gcd_ab g μ
            have hclean : Polynomial.aeval f g₀ v =
                Polynomial.aeval f (EuclideanDomain.gcdA g μ) (Polynomial.aeval f g v) +
                Polynomial.aeval f (EuclideanDomain.gcdB g μ) (Polynomial.aeval f μ v) := by
              rw [show g₀ = EuclideanDomain.gcdA g μ * g + EuclideanDomain.gcdB g μ * μ by
                dsimp only [g₀]; rw [hbez]; ring]
              simp [map_add, map_mul]
            rw [hclean, hg_aeval, hμ_aeval, LinearMap.zero_apply, map_zero, map_zero, add_zero]
          obtain ⟨j, u₀, hg₀_eq, hp_ndvd_u₀⟩ :=
            poly_pull_irred_pow hp_irred g₀.natDegree g₀ le_rfl hg₀_ne0
          have hu₀_dvd_h : u₀ ∣ h := by
            have hu₀_dvd_μ : u₀ ∣ p ^ e * h :=
              hμ_eq ▸ dvd_trans ⟨p ^ j, by rw [hg₀_eq]; ring⟩ hg₀_dvd_μ
            have hcop_u : IsCoprime u₀ (p ^ e) :=
              (hp_irred.coprime_iff_not_dvd.mpr hp_ndvd_u₀).symm.pow_right
            exact hcop_u.dvd_of_dvd_mul_left hu₀_dvd_μ
          have hu₀_unit : IsUnit u₀ := isUnit_of_dvd_unit hu₀_dvd_h hh_unit
          have hj_lt_e : j < e := by
            by_contra hj_ge
            have hpe_dvd_g₀ : p ^ e ∣ g₀ := by
              rw [hg₀_eq]
              exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) u₀
            have hμ_dvd_g₀ : μ ∣ g₀ := by
              rw [hμ_eq]
              obtain ⟨hinv, hhinv⟩ := hh_unit.exists_right_inv
              obtain ⟨r₀, hr₀⟩ := hpe_dvd_g₀
              refine ⟨hinv * r₀, ?_⟩
              calc g₀ = p ^ e * r₀ := hr₀
                _ = (p ^ e * (h * hinv)) * r₀ := by rw [hhinv, mul_one]
                _ = p ^ e * h * (hinv * r₀) := by ring
            have hle := Polynomial.natDegree_le_of_dvd (dvd_trans hμ_dvd_g₀ hg₀_dvd_g) hg_ne0
            omega
          have hg₀_dvd_q : g₀ ∣ q := by
            obtain ⟨u₀inv, hu₀inv⟩ := hu₀_unit.exists_right_inv
            have hpow : p ^ j ∣ p ^ (e - 1) := pow_dvd_pow p (by omega)
            obtain ⟨w₀, hw₀⟩ := hpow
            refine ⟨u₀inv * w₀, ?_⟩
            calc q = p ^ (e - 1) := rfl
              _ = p ^ j * w₀ := hw₀
              _ = (p ^ j * (u₀ * u₀inv)) * w₀ := by rw [hu₀inv, mul_one]
              _ = (p ^ j * u₀) * (u₀inv * w₀) := by ring
              _ = g₀ * (u₀inv * w₀) := by rw [← hg₀_eq]
          obtain ⟨w₁, hw₁⟩ := hg₀_dvd_q
          apply hv
          rw [hw₁, mul_comm, map_mul, mul_apply_eq_comp, hg₀_aeval, map_zero]
        -- Build the cyclic subspace `V₁ = span {v, f v, ..., f^{k-1} v}` and `f`-invariant
        -- complement `V₂ = {x | ∀ i < k, φ (f^i x) = 0}`.
        let V₁ : Submodule K (Fin d → K) :=
          Submodule.span K (Set.range fun i : Fin k => (f ^ i.val) v)
        have hmem_V₁ (i : Fin k) : (f ^ i.val) v ∈ V₁ :=
          Submodule.subset_span ⟨i, rfl⟩
        have hind_V₁ :
            LinearIndependent K (fun i : Fin k => (⟨(f ^ i.val) v, hmem_V₁ i⟩ : V₁)) := by
          rw [Fintype.linearIndependent_iff]
          intro α hα
          exact Fintype.linearIndependent_iff.mp hind α
            (by simpa [Submodule.coe_sum] using congrArg Subtype.val hα)
        have hspan_V₁ : ⊤ ≤ Submodule.span K
            (Set.range fun i : Fin k => (⟨(f ^ i.val) v, hmem_V₁ i⟩ : V₁)) := by
          intro x _
          have heq : (Submodule.span K
              (Set.range fun i : Fin k => (⟨(f ^ i.val) v, hmem_V₁ i⟩ : V₁))).map V₁.subtype =
              V₁ := by
            rw [Submodule.map_span, ← Set.range_comp]
            rfl
          have hx : x.val ∈ (Submodule.span K
              (Set.range fun i : Fin k => (⟨(f ^ i.val) v, hmem_V₁ i⟩ : V₁))).map V₁.subtype := by
            rw [heq]; exact x.property
          obtain ⟨y, hy, hyx⟩ := hx
          have : y = x := Subtype.ext hyx
          exact this ▸ hy
        let b₁ : Module.Basis (Fin k) K V₁ := Module.Basis.mk hind_V₁ hspan_V₁
        have hb₁_val (i : Fin k) : (b₁ i).val = (f ^ i.val) v := by
          simp [b₁]
        have hfk : ∀ x : Fin d → K,
            (f ^ k) x = ∑ j : Fin k, (-μ.coeff j.val) • (f ^ j.val) x := by
          intro x
          have hμ_sum : μ = Polynomial.X ^ k +
              ∑ j : Fin k, Polynomial.C (μ.coeff j.val) * Polynomial.X ^ j.val := by
            ext m
            change μ.coeff m = (Polynomial.X ^ k).coeff m +
              Polynomial.lcoeff K m
                (∑ j : Fin k, Polynomial.C (μ.coeff j.val) * Polynomial.X ^ j.val)
            simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow]
            rcases lt_trichotomy m k with hlt | rfl | hgt
            · have hne : m ≠ k := ne_of_lt hlt
              simp only [hne, ↓reduceIte, zero_add]
              rw [Finset.sum_eq_single (⟨m, hlt⟩ : Fin k)]
              · simp
              · intro j _ hj
                have hneq : m ≠ j.val := fun h => hj (Fin.ext h.symm)
                simp [hneq]
              · simp
            · have hsum0 : (∑ j : Fin k, μ.coeff j.val * if k = j.val then 1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                have hne : k ≠ j.val := by have := j.isLt; omega
                simp [hne]
              rw [hsum0, add_zero]
              simp only [↓reduceIte]
              exact hμ_monic.coeff_natDegree
            · have hne : m ≠ k := ne_of_gt hgt
              have hsum0 : (∑ j : Fin k, μ.coeff j.val * if m = j.val then 1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                have hne' : m ≠ j.val := by have := j.isLt; omega
                simp [hne']
              rw [hsum0, add_zero]
              simp only [hne, ↓reduceIte]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
          have h0 := congrArg (fun r : Polynomial K => Polynomial.aeval f r x) hμ_sum
          rw [hμ_aeval, LinearMap.zero_apply] at h0
          simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul,
            Polynomial.aeval_C, LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp,
            Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self] at h0
          have hneg : (f ^ k) x = -(∑ j : Fin k, μ.coeff j.val • (f ^ j.val) x) :=
            eq_neg_of_add_eq_zero_left h0.symm
          rw [hneg, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by rw [neg_smul]
        let a : Fin k → K := fun j => -μ.coeff j.val
        let C₁ : Matrix (Fin k) (Fin k) K :=
          Matrix.of fun i j =>
            if j.val + 1 = k then a i else if i.val = j.val + 1 then 1 else 0
        have hC₁ : ∀ j : Fin k, C.mulVecLin (b₁ j).val = ∑ i : Fin k, C₁ i j • (b₁ i).val := by
          intro j
          change f (b₁ j).val = _
          rw [hb₁_val j]
          have hstep : f ((f ^ j.val) v) = (f ^ (j.val + 1)) v := by
            rw [pow_succ', mul_apply_eq_comp]
          rw [hstep]
          by_cases hlast : j.val + 1 = k
          · rw [hlast, hfk v]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [C₁, hlast, a, hb₁_val]
          · have hlt : j.val + 1 < k := by have := j.isLt; omega
            rw [Finset.sum_eq_single (⟨j.val + 1, hlt⟩ : Fin k)]
            · simp [C₁, hlast, hb₁_val]
            · intro i _ hi
              have hne : i.val ≠ j.val + 1 := fun h => hi (Fin.ext h)
              simp [C₁, hlast, hne]
            · simp
        -- Construct `φ : (Fin d → K) →ₗ[K] K` projecting onto the top Krylov coordinate.
        obtain ⟨U₀, hU₀⟩ := Submodule.exists_isCompl V₁
        let φ₀ : V₁ →ₗ[K] K :=
          b₁.constr K fun i => if i.val + 1 = k then (1 : K) else 0
        let φ : (Fin d → K) →ₗ[K] K := φ₀.comp (V₁.projectionOnto U₀ hU₀)
        have hφ_b₁ (i : Fin k) : φ (b₁ i).val = if i.val + 1 = k then 1 else 0 := by
          have hp := Submodule.projectionOnto_apply_left hU₀ (b₁ i)
          have h1 : φ (b₁ i).val = φ₀ (b₁ i) := congrArg φ₀ hp
          rw [h1]
          simp only [φ₀, Module.Basis.constr_basis]
        let ψ : (Fin d → K) →ₗ[K] (Fin k → K) :=
          LinearMap.pi fun i : Fin k => φ.comp (f ^ i.val)
        let V₂ : Submodule K (Fin d → K) := LinearMap.ker ψ
        have hV₂_mem (x : Fin d → K) : x ∈ V₂ ↔ ∀ i : Fin k, φ ((f ^ i.val) x) = 0 := by
          simp [V₂, ψ, funext_iff]
        have hV₂_inv : ∀ x ∈ V₂, f x ∈ V₂ := by
          intro x hx
          rw [hV₂_mem] at hx ⊢
          intro i
          have hpow : (f ^ i.val) (f x) = (f ^ (i.val + 1)) x := by
            rw [pow_succ, mul_apply_eq_comp]
          rw [hpow]
          by_cases hlast : i.val + 1 = k
          · rw [hlast, hfk x, map_sum]
            exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hx j, smul_zero]
          · exact hx ⟨i.val + 1, by have := i.isLt; omega⟩
        have hdisj : Disjoint V₁ V₂ := by
          rw [Submodule.disjoint_def]
          intro x hx1 hx2
          let c : Fin k → K := fun i => b₁.repr ⟨x, hx1⟩ i
          have hx_eq : x = ∑ i : Fin k, c i • (f ^ i.val) v := by
            have hr := congrArg Subtype.val (b₁.sum_repr ⟨x, hx1⟩).symm
            simp only [Submodule.coe_sum, SetLike.val_smul, hb₁_val] at hr
            exact hr
          have hc_zero : ∀ r : ℕ, r ≤ k → ∀ j : Fin k, k - r ≤ j.val → c j = 0 := by
            intro r
            induction r with
            | zero =>
              intro _ j hj
              have := j.isLt; omega
            | succ r ihr =>
              intro hr j hj
              by_cases hgt : k - r ≤ j.val
              · exact ihr (by omega) j hgt
              · have hj_eq : j.val = k - 1 - r := by omega
                have hφ0 : φ ((f ^ r) x) = 0 := (hV₂_mem x).mp hx2 ⟨r, by omega⟩
                have hfx : (f ^ r) x = ∑ i : Fin k, if i.val ≤ j.val then
                    c i • (f ^ (i.val + r)) v else 0 := by
                  rw [hx_eq, map_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  by_cases hle : i.val ≤ j.val
                  · simp only [hle, ↓reduceIte, map_smul]
                    congr 1
                    rw [← mul_apply_eq_comp, ← pow_add, Nat.add_comm]
                  · have hci0 : c i = 0 := ihr (by omega) i (by omega)
                    simp [hle, hci0]
                rw [hfx, map_sum] at hφ0
                rw [Finset.sum_eq_single j] at hφ0
                · simp only [le_refl, ↓reduceIte, map_smul] at hφ0
                  have hjr : j.val + r = k - 1 := by omega
                  have hfin_eq : (f ^ (j.val + r)) v = (b₁ ⟨k - 1, by omega⟩).val := by
                    rw [hb₁_val, hjr]
                  rw [hfin_eq, hφ_b₁ ⟨k - 1, by omega⟩] at hφ0
                  have hk1 : k - 1 + 1 = k := by omega
                  simp only [hk1, ↓reduceIte, smul_eq_mul, mul_one] at hφ0
                  exact hφ0
                · intro i _ hij
                  by_cases hle : i.val ≤ j.val
                  · simp only [hle, ↓reduceIte, map_smul]
                    have hir : i.val + r < k := by omega
                    have hfin_eq : (f ^ (i.val + r)) v = (b₁ ⟨i.val + r, hir⟩).val := by
                      rw [hb₁_val]
                    rw [hfin_eq, hφ_b₁ ⟨i.val + r, hir⟩]
                    have hne_k : i.val + r + 1 ≠ k := by
                      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
                      omega
                    simp [hne_k]
                  · simp [hle]
                · simp
          rw [hx_eq]
          exact Finset.sum_eq_zero fun j _ => by rw [hc_zero k le_rfl j (by omega), zero_smul]
        have hV₁_dim : Module.finrank K V₁ = k :=
          (Module.finrank_eq_card_basis b₁).trans (Fintype.card_fin k)
        have hV₂_ge : d ≤ k + Module.finrank K V₂ := by
          have hrn := LinearMap.finrank_range_add_finrank_ker ψ
          rw [Module.finrank_fin_fun] at hrn
          have hrg : Module.finrank K (LinearMap.range ψ) ≤ k := by
            calc Module.finrank K (LinearMap.range ψ)
                ≤ Module.finrank K (Fin k → K) := Submodule.finrank_le _
              _ = k := Module.finrank_fin_fun K
          change Module.finrank K (LinearMap.range ψ) + Module.finrank K V₂ = d at hrn
          omega
        have hV : IsCompl V₁ V₂ := by
          refine ⟨hdisj, ?_⟩
          rw [codisjoint_iff]
          have hfin_sup := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
          rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hV₁_dim] at hfin_sup
          have hle_d : Module.finrank K ↥(V₁ ⊔ V₂) ≤ d := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le (V₁ ⊔ V₂)
          have heq_d : Module.finrank K ↥(V₁ ⊔ V₂) = Module.finrank K (Fin d → K) := by
            rw [Module.finrank_fin_fun]; omega
          exact Submodule.eq_top_of_finrank_eq heq_d
        set d₂ := Module.finrank K V₂
        have hd_sum : k + d₂ = d := by
          have h := Submodule.finrank_add_eq_of_isCompl hV
          rw [hV₁_dim, Module.finrank_fin_fun] at h
          exact h
        let b₂ : Module.Basis (Fin d₂) K V₂ := Module.finBasis K V₂
        let C₂ : Matrix (Fin d₂) (Fin d₂) K :=
          Matrix.of fun i j => b₂.repr ⟨f (b₂ j).val, hV₂_inv _ (b₂ j).property⟩ i
        have hI₁ : ∀ j : Fin k, (1 : Matrix (Fin d) (Fin d) K).mulVecLin (b₁ j).val =
            ∑ i : Fin k, (1 : Matrix (Fin k) (Fin k) K) i j • (b₁ i).val := by
          intro j; simp [Matrix.one_apply]
        have hI₂ : ∀ j : Fin d₂, (1 : Matrix (Fin d) (Fin d) K).mulVecLin (b₂ j).val =
            ∑ i : Fin d₂, (1 : Matrix (Fin d₂) (Fin d₂) K) i j • (b₂ i).val := by
          intro j; simp [Matrix.one_apply]
        have hC₂ : ∀ j : Fin d₂, C.mulVecLin (b₂ j).val =
            ∑ i : Fin d₂, C₂ i j • (b₂ i).val := by
          intro j
          have hr := congrArg Subtype.val
            (b₂.sum_repr ⟨f (b₂ j).val, hV₂_inv _ (b₂ j).property⟩).symm
          simp only [Submodule.coe_sum, SetLike.val_smul] at hr
          exact hr
        have hr₁ : Rank (fBound k) (pencil 1 C₁) := hcomp k a
        have hr₂ : Rank (fBound d₂) (pencil 1 C₂) := ih d₂ (by omega) C₂
        have htot := rank_pencil_of_split hV b₁ b₂ b₁ b₂ hI₁ hC₁ hI₂ hC₂ hr₁ hr₂
        exact htot.mono (by rw [← hd_sum]; exact hf_add k d₂)

/-! ### Polynomial pencil matrix, kernel dimension, and determinant -/

/-- The polynomial matrix `A - X • B` over `Polynomial K` associated to the pencil `(A, B)`. -/
@[expose] noncomputable def polyPencilMat {K : Type*} [Field K] {M N : ℕ}
    (A B : Matrix (Fin M) (Fin N) K) : Matrix (Fin M) (Fin N) (Polynomial K) :=
  Matrix.map A Polynomial.C - (Polynomial.X : Polynomial K) • Matrix.map B Polynomial.C

/-- Coefficient formula for `(polyPencilMat A B).mulVec v`. -/
theorem polyPencilMat_mulVec_coeff {K : Type*} [Field K] {M N : ℕ}
    (A B : Matrix (Fin M) (Fin N) K) (v : Fin N → Polynomial K) (i : Fin M) (k : ℕ) :
    ((polyPencilMat A B).mulVec v i).coeff k =
      A.mulVec (fun j => (v j).coeff k) i -
        if k = 0 then 0 else B.mulVec (fun j => (v j).coeff (k - 1)) i := by
  change Polynomial.lcoeff K k (∑ j : Fin N, (polyPencilMat A B i j) * v j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, polyPencilMat, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    mul_assoc, Matrix.mulVec, dotProduct]
  rw [Finset.sum_sub_distrib]
  congr 1
  rcases k with _ | k
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => by simp [Polynomial.coeff_C_mul]

private theorem polyPencilMat_map_mulVecLin_injective {K : Type*} [Field K] {M N : ℕ}
    {A B : Matrix (Fin M) (Fin N) K}
    (hker : ∀ v : Fin N → Polynomial K, (polyPencilMat A B).mulVec v = 0 → v = 0) :
    Function.Injective
      (Matrix.map (polyPencilMat A B)
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).mulVecLin := by
  let F := FractionRing (Polynomial K)
  let ι : Polynomial K →+* F := algebraMap (Polynomial K) F
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial K) F
  let MF : Matrix (Fin M) (Fin N) F := Matrix.map (polyPencilMat A B) ι
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hsurj : ∀ j : Fin N, ∃ num : Polynomial K, ∃ den : nonZeroDivisors (Polynomial K),
      u j * ι den.val = ι num := by
    intro j
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial K)) (u j)
    exact ⟨num, den, h⟩
  choose num den hden using hsurj
  let D : Polynomial K := ∏ j : Fin N, (den j).val
  have hD_ne0 : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => mem_nonZeroDivisors_iff_ne_zero.mp (den j).property
  let v : Fin N → Polynomial K := fun j =>
    num j * ∏ k ∈ Finset.univ.erase j, (den k).val
  have hιv : ∀ j : Fin N, ι (v j) = ι D * u j := by
    intro j
    have hD_split : D = (den j).val * ∏ k ∈ Finset.univ.erase j, (den k).val :=
      (Finset.mul_prod_erase Finset.univ (fun k => (den k).val) (Finset.mem_univ j)).symm
    rw [hD_split, map_mul, map_mul]
    calc ι (num j) * ι (∏ k ∈ Finset.univ.erase j, (den k).val)
        = (u j * ι (den j).val) * ι (∏ k ∈ Finset.univ.erase j, (den k).val) := by
          rw [hden j]
      _ = ι (den j).val * ι (∏ k ∈ Finset.univ.erase j, (den k).val) * u j := by ring
  have hv0 : (polyPencilMat A B).mulVec v = 0 := by
    funext i
    apply hι_inj
    simp only [Pi.zero_apply, map_zero]
    have hcalc : ι ((polyPencilMat A B).mulVec v i) = ι D * (MF.mulVec u i) := by
      simp only [Matrix.mulVec, dotProduct, MF, Matrix.map_apply, map_sum, map_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hιv j]; ring
    rw [hcalc, show MF.mulVec u i = 0 from congrFun hu i, mul_zero]
  have hv_zero := hker v hv0
  have hιD_ne0 : ι D ≠ 0 := fun h => hD_ne0 (hι_inj (h.trans (map_zero ι).symm))
  funext j
  have hmul0 : ι D * u j = 0 := by
    rw [← hιv j, congrFun hv_zero j, Pi.zero_apply, map_zero]
  exact (mul_eq_zero.mp hmul0).resolve_left hιD_ne0

/-- If `polyPencilMat A B` has trivial right polynomial kernel, then `N ≤ M`. -/
theorem card_le_of_polyPencilMat_right_ker_zero {K : Type*} [Field K] {M N : ℕ}
    {A B : Matrix (Fin M) (Fin N) K}
    (hker : ∀ v : Fin N → Polynomial K, (polyPencilMat A B).mulVec v = 0 → v = 0) :
    N ≤ M := by
  let F := FractionRing (Polynomial K)
  let MF : Matrix (Fin M) (Fin N) F :=
    Matrix.map (polyPencilMat A B) (algebraMap (Polynomial K) F)
  have hinj : Function.Injective MF.mulVecLin := polyPencilMat_map_mulVecLin_injective hker
  have hrn := LinearMap.finrank_range_add_finrank_ker MF.mulVecLin
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
  have hle : Module.finrank F (LinearMap.range MF.mulVecLin) ≤ M := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range MF.mulVecLin)
  omega

/-- If a square `polyPencilMat A B` has trivial right polynomial kernel, its determinant is
nonzero in `Polynomial K`. -/
theorem polyPencilMat_det_ne_zero_of_right_ker_zero {K : Type*} [Field K] {M : ℕ}
    {A B : Matrix (Fin M) (Fin M) K}
    (hker : ∀ v : Fin M → Polynomial K, (polyPencilMat A B).mulVec v = 0 → v = 0) :
    (polyPencilMat A B).det ≠ 0 := by
  let F := FractionRing (Polynomial K)
  let ι : Polynomial K →+* F := algebraMap (Polynomial K) F
  let MF : Matrix (Fin M) (Fin M) F := Matrix.map (polyPencilMat A B) ι
  have hinj : Function.Injective MF.mulVecLin := polyPencilMat_map_mulVecLin_injective hker
  have hsurj : Function.Surjective MF.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  choose cols hcols using fun j : Fin M => hsurj (Pi.single j 1)
  let MFinv : Matrix (Fin M) (Fin M) F := Matrix.of fun i j => cols j i
  have hmul : MF * MFinv = 1 := by
    ext i j
    have h := congrFun (hcols j) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] at h
    simp only [Matrix.mul_apply, MFinv, Matrix.of_apply, Matrix.one_apply]
    exact h.trans (by by_cases hij : i = j <;> simp [hij])
  have hMFdet : MF.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  intro h0
  apply hMFdet
  have hmap : MF.det = ι (polyPencilMat A B).det := (RingHom.map_det ι (polyPencilMat A B)).symm
  rw [hmap, h0, map_zero]

/-! ### Parametric Kronecker minimal-index right-kernel splitting -/

private noncomputable def polyVecDeg {K : Type*} [Field K] {N : ℕ}
    (v : Fin N → Polynomial K) : ℕ :=
  Finset.univ.sup fun j => (v j).natDegree

private theorem polyVecDeg_le_of_coeff_zero {K : Type*} [Field K] {N : ℕ}
    {v : Fin N → Polynomial K} {d : ℕ}
    (h : ∀ j : Fin N, ∀ k : ℕ, d < k → (v j).coeff k = 0) :
    polyVecDeg v ≤ d :=
  Finset.sup_le fun j _ => Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (h j)

private theorem coeff_eq_zero_of_polyVecDeg_lt {K : Type*} [Field K] {N : ℕ}
    {v : Fin N → Polynomial K} {k : ℕ} (hk : polyVecDeg v < k) (j : Fin N) :
    (v j).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt
    ((Finset.le_sup (f := fun i => (v i).natDegree) (Finset.mem_univ j)).trans_lt hk)

private theorem exists_coeff_polyVecDeg_ne_zero {K : Type*} [Field K] {N : ℕ}
    {v : Fin N → Polynomial K} (hv : v ≠ 0) :
    ∃ j : Fin N, (v j).coeff (polyVecDeg v) ≠ 0 := by
  by_contra h
  push Not at h
  rcases Nat.eq_zero_or_pos (polyVecDeg v) with h0 | hpos
  · apply hv
    funext j
    have hdeg0 : (v j).natDegree = 0 :=
      Nat.eq_zero_of_le_zero
        ((Finset.le_sup (f := fun i => (v i).natDegree) (Finset.mem_univ j)).trans_eq h0)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, ← h0, h j, map_zero]; rfl
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hv
      funext j
      exact absurd (hempty ▸ Finset.mem_univ j) (Finset.notMem_empty j)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i => (v i).natDegree)
    have hvj : v j ≠ 0 := by
      intro hz
      rw [hz, Polynomial.natDegree_zero] at hj
      change polyVecDeg v = 0 at hj
      omega
    have hlc : (v j).coeff (polyVecDeg v) = (v j).leadingCoeff := by
      change (v j).coeff (Finset.univ.sup fun i => (v i).natDegree) = _
      rw [hj, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hvj (hlc ▸ h j)

/-- Surjectivity-duality shift functionals decoupling a minimal-index Kronecker right-kernel
block from its complementary subpencil. -/
theorem exists_pencil_right_ker_shift {K : Type*} [Field K] {M N ε : ℕ}
    {A B : Matrix (Fin M) (Fin N) K} (hεpos : 0 < ε)
    {vVec : ℕ → (Fin N → K)} (hAv0 : A.mulVecLin (vVec 0) = 0)
    (hBv_top : B.mulVecLin (vVec ε) = 0)
    {wVec : Fin ε → (Fin M → K)}
    (hwVec_A : ∀ j : Fin ε, A.mulVecLin (vVec (j.val + 1)) = wVec j)
    (hwVec_B : ∀ j : Fin ε, B.mulVecLin (vVec j.val) = wVec j)
    (hv_zero_of_lt : ∀ w : Fin N → Polynomial K,
      (∀ j : Fin N, ∀ k : ℕ, ε ≤ k → (w j).coeff k = 0) →
      (polyPencilMat A B).mulVec w = 0 → w = 0)
    {V20 : Submodule K (Fin N → K)} {W20 : Submodule K (Fin M → K)}
    (hV0_inf : Submodule.span K (Set.range (fun k : Fin (ε + 1) => vVec k.val)) ⊓ V20 = ⊥)
    (A₂₂ B₂₂ : V20 →ₗ[K] W20) (f g : Fin ε → (V20 →ₗ[K] K))
    (hA_decomp : ∀ x : V20, A.mulVecLin x.val = (A₂₂ x).val + ∑ j : Fin ε, f j x • wVec j)
    (hB_decomp : ∀ x : V20, B.mulVecLin x.val = (B₂₂ x).val + ∑ j : Fin ε, g j x • wVec j) :
    ∃ s : Fin ε → (W20 →ₗ[K] K),
      ∀ (m : Fin (ε - 1)) (x : V20),
        s ⟨m.val, by have := m.isLt; omega⟩ (A₂₂ x) -
          s ⟨m.val + 1, by have := m.isLt; omega⟩ (B₂₂ x) =
          g ⟨m.val + 1, by have := m.isLt; omega⟩ x -
          f ⟨m.val, by have := m.isLt; omega⟩ x := by
  classical
  by_cases hε1 : ε = 1
  · refine ⟨fun _ => 0, fun m => ?_⟩
    exact absurd m.isLt (by omega)
  · have hε2 : 2 ≤ ε := by omega
    let Ψ : (Fin (ε - 1) → V20) →ₗ[K] (Fin ε → W20) :=
      { toFun := fun u j =>
          (if h1 : j.val < ε - 1 then A₂₂ (u ⟨j.val, h1⟩) else 0) -
          (if h2 : 0 < j.val then B₂₂ (u ⟨j.val - 1, by have := j.isLt; omega⟩) else 0)
        map_add' := fun u₁ u₂ => funext fun j => by
          simp only [Pi.add_apply]
          split_ifs <;> simp only [map_add, add_zero, sub_zero, zero_sub] <;> abel
        map_smul' := fun a u => funext fun j => by
          simp only [Pi.smul_apply, RingHom.id_apply]
          split_ifs <;>
            simp only [map_smul, smul_zero, sub_zero, zero_sub, smul_sub, smul_neg] }
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      let xPoly : Fin N → Polynomial K := fun i =>
        ∑ m : Fin (ε - 1), Polynomial.C ((u m).val i) * Polynomial.X ^ m.val
      have hxPoly_coeff : ∀ (i : Fin N) (k : ℕ),
          (xPoly i).coeff k =
            if hk : k < ε - 1 then (u ⟨k, hk⟩).val i else 0 := by
        intro i k
        change Polynomial.lcoeff K k (xPoly i) = _
        simp only [xPoly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hk : k < ε - 1
        · simp only [hk, ↓reduceDIte]
          rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (ε - 1))]
          · simp
          · intro m _ hm; simp [show k ≠ m.val from fun h => hm (Fin.ext h.symm)]
          · simp
        · simp only [hk, ↓reduceDIte]
          refine Finset.sum_eq_zero fun m _ => by
            have := m.isLt; simp [show k ≠ m.val by omega]
      let q : Fin ε → Polynomial K := fun j =>
        (∑ m : Fin (ε - 1), Polynomial.C (f j (u m)) * Polynomial.X ^ m.val) -
        Polynomial.X * (∑ m : Fin (ε - 1), Polynomial.C (g j (u m)) * Polynomial.X ^ m.val)
      have hq_coeff : ∀ (j : Fin ε) (k : ℕ),
          (q j).coeff k =
            (if h1 : k < ε - 1 then f j (u ⟨k, h1⟩) else 0) -
            (if h2 : 0 < k ∧ k - 1 < ε - 1 then g j (u ⟨k - 1, h2.right⟩) else 0) := by
        intro j k
        have hsum_coeff : ∀ (φ : V20 →ₗ[K] K) (t : ℕ),
            (∑ m : Fin (ε - 1), Polynomial.C (φ (u m)) * Polynomial.X ^ m.val).coeff t =
              if ht : t < ε - 1 then φ (u ⟨t, ht⟩) else 0 := by
          intro φ t
          change Polynomial.lcoeff K t _ = _
          simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow]
          by_cases ht : t < ε - 1
          · simp only [ht, ↓reduceDIte]
            rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin (ε - 1))]
            · simp
            · intro m _ hm; simp [show t ≠ m.val from fun h => hm (Fin.ext h.symm)]
            · simp
          · simp only [ht, ↓reduceDIte]
            refine Finset.sum_eq_zero fun m _ => by
              have := m.isLt; simp [show t ≠ m.val by omega]
        rw [Polynomial.coeff_sub, hsum_coeff (f j)]
        congr 1
        rcases k with _ | k
        · simp
        · rw [Polynomial.coeff_X_mul, hsum_coeff (g j)]
          simp only [Nat.succ_pos, Nat.add_sub_cancel, true_and]
      have hq_zero : ∀ (j : Fin ε) (k : ℕ), ε ≤ k → (q j).coeff k = 0 := by
        intro j k hk
        rw [hq_coeff]
        have h1 : ¬ (k < ε - 1) := by omega
        have h2 : ¬ (0 < k ∧ k - 1 < ε - 1) := by omega
        rw [dite_eq_right h1, dite_eq_right h2, sub_self]
      have hAx_eq : (polyPencilMat A B).mulVec xPoly =
          fun i => ∑ j : Fin ε, q j * Polynomial.C (wVec j i) := by
        funext i; ext k
        rw [polyPencilMat_mulVec_coeff]
        have hrhs : (∑ j : Fin ε, q j * Polynomial.C (wVec j i)).coeff k =
            ∑ j : Fin ε, (q j).coeff k * wVec j i := by
          change Polynomial.lcoeff K k _ = _
          simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_mul_C]
        rw [hrhs]
        have hcol (t : ℕ) : (fun l => (xPoly l).coeff t) =
            if ht : t < ε - 1 then (u ⟨t, ht⟩).val else 0 := by
          funext l; rw [hxPoly_coeff]; split_ifs <;> rfl
        by_cases hk : k < ε
        · have huj : Ψ u ⟨k, hk⟩ = 0 := congrFun hu ⟨k, hk⟩
          have huj_val : (if h1 : k < ε - 1 then (A₂₂ (u ⟨k, h1⟩)).val else 0) -
              (if h2 : 0 < k then (B₂₂ (u ⟨k - 1, by omega⟩)).val else 0) = 0 := by
            have h := congrArg Subtype.val huj
            simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sub,
              ZeroMemClass.coe_zero] at h
            convert h using 2 <;> split_ifs <;> rfl
          have hterm1 : A.mulVec (fun l => (xPoly l).coeff k) i =
              (if h1 : k < ε - 1 then (A₂₂ (u ⟨k, h1⟩)).val i else 0) +
              ∑ j : Fin ε, (if h1 : k < ε - 1 then f j (u ⟨k, h1⟩) else 0) * wVec j i := by
            rw [hcol k]
            by_cases h1 : k < ε - 1
            · rw [dite_eq_left h1, dite_eq_left h1]
              have hd := congrFun (hA_decomp (u ⟨k, h1⟩)) i
              simp only [Matrix.mulVecLin_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul] at hd
              rw [hd]; congr 1
              refine Finset.sum_congr rfl fun j _ => by rw [dite_eq_left h1]
            · rw [dite_eq_right h1, dite_eq_right h1, Matrix.mulVec_zero, Pi.zero_apply,
                zero_add]
              symm; refine Finset.sum_eq_zero fun j _ => by rw [dite_eq_right h1, zero_mul]
          have hterm2 : (if k = 0 then 0 else B.mulVec (fun l => (xPoly l).coeff (k - 1)) i) =
              (if h2 : 0 < k then (B₂₂ (u ⟨k - 1, by omega⟩)).val i else 0) +
              ∑ j : Fin ε, (if h2 : 0 < k ∧ k - 1 < ε - 1 then g j (u ⟨k - 1, h2.right⟩)
                else 0) * wVec j i := by
            rcases Nat.eq_zero_or_pos k with hk0 | hkpos
            · subst hk0
              simp only [↓reduceIte, lt_irrefl, ↓reduceDIte, false_and, zero_mul,
                Finset.sum_const_zero, add_zero]
            · have hk_ne0 : k ≠ 0 := by omega
              have hk_sub : k - 1 < ε - 1 := by omega
              have h2 : 0 < k ∧ k - 1 < ε - 1 := ⟨hkpos, hk_sub⟩
              simp only [hk_ne0, ↓reduceIte]
              rw [dite_eq_left hkpos, hcol (k - 1), dite_eq_left hk_sub]
              have hd := congrFun (hB_decomp (u ⟨k - 1, hk_sub⟩)) i
              simp only [Matrix.mulVecLin_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul] at hd
              rw [hd]; congr 1
              refine Finset.sum_congr rfl fun j _ => by rw [dite_eq_left h2]
          rw [hterm1, hterm2]
          have hv0 : (if h1 : k < ε - 1 then (A₂₂ (u ⟨k, h1⟩)).val i else 0) -
              (if h2 : 0 < k then (B₂₂ (u ⟨k - 1, by omega⟩)).val i else 0) = 0 := by
            have h := congrFun huj_val i
            simp only [Pi.sub_apply, Pi.zero_apply] at h
            convert h using 2 <;> split_ifs <;> rfl
          simp_rw [hq_coeff, sub_mul, Finset.sum_sub_distrib]
          linear_combination hv0
        · have hge : ε ≤ k := not_lt.mp hk
          have h1 : ¬ (k < ε - 1) := by omega
          have h2 : ¬ (k - 1 < ε - 1) := by omega
          have hk0 : k ≠ 0 := by omega
          rw [hcol k, dite_eq_right h1, Matrix.mulVec_zero, Pi.zero_apply]
          simp only [hk0, ↓reduceIte]
          rw [hcol (k - 1), dite_eq_right h2, Matrix.mulVec_zero, Pi.zero_apply, sub_self]
          symm
          refine Finset.sum_eq_zero fun j _ => by rw [hq_zero j k hge, zero_mul]
      let Ppoly : Polynomial K :=
        ∑ j : Fin ε, Polynomial.X ^ (ε - 1 - j.val) * q j
      have hP_zero : ∀ t : ℕ, 2 * ε ≤ t → Ppoly.coeff t = 0 := by
        intro t ht
        change Polynomial.lcoeff K t Ppoly = 0
        simp only [Ppoly, map_sum, Polynomial.lcoeff_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have ht_eq : t = (t - (ε - 1 - j.val)) + (ε - 1 - j.val) := by omega
        rw [ht_eq, Polynomial.coeff_X_pow_mul]
        exact hq_zero j _ (by omega)
      let yEps : Polynomial K :=
        ∑ t : Fin ε, Polynomial.C (Ppoly.coeff t.val) * Polynomial.X ^ t.val
      let y0 : Polynomial K :=
        - ∑ t : Fin ε, Polynomial.C (Ppoly.coeff (ε + t.val)) * Polynomial.X ^ t.val
      have hyEps_coeff : ∀ t : ℕ, yEps.coeff t = if t < ε then Ppoly.coeff t else 0 := by
        intro t
        change Polynomial.lcoeff K t yEps = _
        simp only [yEps, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases ht : t < ε
        · simp only [ht, ↓reduceIte]
          rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin ε)]
          · simp
          · intro r _ hr; simp [show t ≠ r.val from fun h => hr (Fin.ext h.symm)]
          · simp
        · simp only [ht, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => by have := r.isLt; simp [show t ≠ r.val by omega]
      have hy0_coeff : ∀ t : ℕ, y0.coeff t = if t < ε then -Ppoly.coeff (ε + t) else 0 := by
        intro t
        change Polynomial.lcoeff K t y0 = _
        simp only [y0, map_neg, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases ht : t < ε
        · simp only [ht, ↓reduceIte]
          rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin ε)]
          · simp
          · intro r _ hr; simp [show t ≠ r.val from fun h => hr (Fin.ext h.symm)]
          · simp
        · simp only [ht, ↓reduceIte, neg_eq_zero]
          refine Finset.sum_eq_zero fun r _ => by have := r.isLt; simp [show t ≠ r.val by omega]
      have hP_split : Polynomial.X ^ ε * y0 + Ppoly = yEps := by
        ext t
        rw [Polynomial.coeff_add, hyEps_coeff]
        by_cases ht : t < ε
        · simp only [ht, ↓reduceIte]
          rw [Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h => by omega), zero_add]
        · simp only [ht, ↓reduceIte]
          have ht_eq : t = (t - ε) + ε := by omega
          rw [ht_eq, Polynomial.coeff_X_pow_mul, hy0_coeff]
          by_cases ht2 : t - ε < ε
          · simp only [ht2, ↓reduceIte, show ε + (t - ε) = t - ε + ε by omega, neg_add_cancel]
          · simp only [ht2, ↓reduceIte, zero_add]
            exact hP_zero (t - ε + ε) (by omega)
      let yPoly : ℕ → Polynomial K := fun k =>
        Polynomial.X ^ k * y0 +
          ∑ j : Fin ε, if j.val < k then Polynomial.X ^ (k - 1 - j.val) * q j else 0
      have hyPoly_step : ∀ j : Fin ε,
          yPoly (j.val + 1) - Polynomial.X * yPoly j.val = q j := by
        intro j
        dsimp only [yPoly]
        rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum]
        have hsub : (Polynomial.X ^ (j.val + 1) * y0 +
            ∑ r : Fin ε, if r.val < j.val + 1 then Polynomial.X ^ (j.val + 1 - 1 - r.val) * q r
              else 0) -
            (Polynomial.X ^ (j.val + 1) * y0 +
            ∑ r : Fin ε, Polynomial.X *
              (if r.val < j.val then Polynomial.X ^ (j.val - 1 - r.val) * q r else 0)) =
            ∑ r : Fin ε, ((if r.val < j.val + 1 then Polynomial.X ^ (j.val - r.val) * q r
              else 0) -
              (if r.val < j.val then Polynomial.X ^ (j.val - r.val) * q r else 0)) := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Nat.add_sub_cancel]
          congr 1
          by_cases hr : r.val < j.val
          · simp only [hr, ↓reduceIte, ← mul_assoc, ← pow_succ',
              show j.val - 1 - r.val + 1 = j.val - r.val by omega]
          · simp [hr]
        rw [hsub, Finset.sum_eq_single j]
        · simp
        · intro r _ hne_r
          by_cases hr : r.val < j.val
          · simp [hr, show r.val < j.val + 1 by omega]
          · have hnot : ¬ (r.val < j.val + 1) := by
              have : r.val ≠ j.val := fun h => hne_r (Fin.ext h); omega
            simp [hr, hnot]
        · simp
      have hyPoly_zero : ∀ k : ℕ, k ≤ ε → ∀ m : ℕ, ε ≤ m → (yPoly k).coeff m = 0 := by
        intro k hk m hm
        have hident : Polynomial.X ^ (ε - k) * yPoly k =
            yEps - ∑ j : Fin ε, if k ≤ j.val then Polynomial.X ^ (ε - 1 - j.val) * q j
              else 0 := by
          rw [← hP_split]
          dsimp only [yPoly, Ppoly]
          rw [mul_add, ← mul_assoc, ← pow_add, show ε - k + k = ε by omega, Finset.mul_sum]
          rw [add_sub_assoc]
          congr 1
          rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val < k
          · simp only [hj, show ¬ (k ≤ j.val) by omega, ↓reduceIte, add_zero, ← mul_assoc,
              ← pow_add, show ε - k + (k - 1 - j.val) = ε - 1 - j.val by omega]
          · simp only [hj, show k ≤ j.val by omega, ↓reduceIte, mul_zero, zero_add]
        rw [← Polynomial.coeff_X_pow_mul (yPoly k) (ε - k) m, hident, Polynomial.coeff_sub,
          hyEps_coeff, ite_eq_right_iff.mpr (fun h => by omega), zero_sub, neg_eq_zero]
        change Polynomial.lcoeff K (m + (ε - k)) _ = 0
        simp only [map_sum, Polynomial.lcoeff_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : k ≤ j.val
        · simp only [hj, ↓reduceIte]
          have hteq : m + (ε - k) = (m + (j.val - k) + 1) + (ε - 1 - j.val) := by
            have := j.isLt; omega
          rw [hteq, Polynomial.coeff_X_pow_mul]
          exact hq_zero j _ (by omega)
        · simp [hj]
      let yVec : Fin N → Polynomial K := fun i =>
        ∑ k : Fin (ε + 1), yPoly k.val * Polynomial.C (vVec k.val i)
      have hAy_eq : (polyPencilMat A B).mulVec yVec =
          fun i => ∑ j : Fin ε, q j * Polynomial.C (wVec j i) := by
        funext i
        have hlin : (polyPencilMat A B).mulVec yVec i =
            ∑ k : Fin (ε + 1), yPoly k.val *
              (Polynomial.C (A.mulVec (vVec k.val) i) -
                Polynomial.X * Polynomial.C (B.mulVec (vVec k.val) i)) := by
          simp only [Matrix.mulVec, dotProduct, yVec, polyPencilMat, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.mul_sum,
            map_sum, map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hlin]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hsumA : (∑ k : Fin (ε + 1), yPoly k.val *
            Polynomial.C (A.mulVec (vVec k.val) i)) =
            ∑ j : Fin ε, yPoly (j.val + 1) * Polynomial.C (wVec j i) := by
          rw [Fin.sum_univ_succ]
          have h0 : A.mulVec (vVec 0) i = 0 := congrFun hAv0 i
          simp only [Fin.val_zero, h0, map_zero, mul_zero, zero_add, Fin.val_succ]
          refine Finset.sum_congr rfl fun j _ => by
            rw [show A.mulVec (vVec (j.val + 1)) i = wVec j i from congrFun (hwVec_A j) i]
        have hsumB : (∑ k : Fin (ε + 1), yPoly k.val *
            (Polynomial.X * Polynomial.C (B.mulVec (vVec k.val) i))) =
            ∑ j : Fin ε, (Polynomial.X * yPoly j.val) * Polynomial.C (wVec j i) := by
          rw [Fin.sum_univ_castSucc]
          have hlast : B.mulVec (vVec ε) i = 0 := congrFun hBv_top i
          simp only [Fin.val_last, hlast, map_zero, mul_zero, add_zero, Fin.val_castSucc]
          refine Finset.sum_congr rfl fun j _ => by
            rw [show B.mulVec (vVec j.val) i = wVec j i from congrFun (hwVec_B j) i]
            ring
        rw [hsumA, hsumB, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [← sub_mul, hyPoly_step j]
      let zPoly : Fin N → Polynomial K := fun i => xPoly i - yVec i
      have hz_ker : (polyPencilMat A B).mulVec zPoly = 0 := by
        have hsub : (polyPencilMat A B).mulVec zPoly =
            (polyPencilMat A B).mulVec xPoly - (polyPencilMat A B).mulVec yVec := by
          funext i
          simp only [zPoly, Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub,
            Finset.sum_sub_distrib]
        rw [hsub, hAx_eq, hAy_eq, sub_self]
      have hz_lt : ∀ (i : Fin N) (k : ℕ), ε ≤ k → (zPoly i).coeff k = 0 := by
        intro i k hk
        rw [show (zPoly i).coeff k = (xPoly i).coeff k - (yVec i).coeff k from
          Polynomial.coeff_sub _ _ _]
        rw [hxPoly_coeff, dite_eq_right (by omega), zero_sub, neg_eq_zero]
        change Polynomial.lcoeff K k (yVec i) = 0
        simp only [yVec, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_mul_C]
        refine Finset.sum_eq_zero fun r _ => by
          rw [hyPoly_zero r.val (by have := r.isLt; omega) k hk, zero_mul]
      have hz0 : zPoly = 0 := hv_zero_of_lt zPoly hz_lt hz_ker
      funext m
      apply Subtype.ext
      have hm_eq : (u m).val = ∑ k : Fin (ε + 1), (yPoly k.val).coeff m.val • vVec k.val := by
        funext i
        have hz_i := congrArg (fun p : Polynomial K => p.coeff m.val) (congrFun hz0 i)
        rw [Pi.zero_apply, Polynomial.coeff_zero,
          show (zPoly i).coeff m.val = (xPoly i).coeff m.val - (yVec i).coeff m.val from
            Polynomial.coeff_sub _ _ _] at hz_i
        have hx_i : (xPoly i).coeff m.val = (u m).val i := by
          rw [hxPoly_coeff, dite_eq_left m.isLt]
        have hy_i : (yVec i).coeff m.val =
            ∑ k : Fin (ε + 1), (yPoly k.val).coeff m.val * vVec k.val i := by
          change Polynomial.lcoeff K m.val (yVec i) = _
          simp only [yVec, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_mul_C]
        rw [hx_i, hy_i] at hz_i
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using sub_eq_zero.mp hz_i
      have hmemV₁ : (u m).val ∈ Submodule.span K (Set.range fun k : Fin (ε + 1) => vVec k.val) := by
        rw [hm_eq]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have hbot : (u m).val ∈
          Submodule.span K (Set.range fun k : Fin (ε + 1) => vVec k.val) ⊓ V20 :=
        ⟨hmemV₁, (u m).property⟩
      rw [hV0_inf, Submodule.mem_bot] at hbot
      exact hbot
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective Ψ
      (LinearMap.ker_eq_bot.mpr hΨ_inj)
    let Λ : (Fin (ε - 1) → V20) →ₗ[K] K :=
      { toFun := fun u =>
          ∑ m : Fin (ε - 1),
            (g ⟨m.val + 1, by have := m.isLt; omega⟩ (u m) -
             f ⟨m.val, by have := m.isLt; omega⟩ (u m))
        map_add' := fun u₁ u₂ => by
          simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        map_smul' := fun a u => by
          simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring }
    have hΛ_apply : ∀ u : Fin (ε - 1) → V20,
        Λ u = ∑ m : Fin (ε - 1),
          (g ⟨m.val + 1, by have := m.isLt; omega⟩ (u m) -
           f ⟨m.val, by have := m.isLt; omega⟩ (u m)) := fun _ => rfl
    let sTilde : (Fin ε → W20) →ₗ[K] K := Λ.comp L
    let s : Fin ε → (W20 →ₗ[K] K) := fun j =>
      sTilde.comp (LinearMap.single K (fun _ : Fin ε => W20) j)
    refine ⟨s, fun m x => ?_⟩
    have hΨ_single : Ψ (Pi.single m x) =
        Pi.single (⟨m.val, by have := m.isLt; omega⟩ : Fin ε) (A₂₂ x) -
        Pi.single (⟨m.val + 1, by have := m.isLt; omega⟩ : Fin ε) (B₂₂ x) := by
      funext j
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
      congr 1
      · by_cases h1 : j.val < ε - 1
        · rw [dite_eq_left h1]
          by_cases hj : j.val = m.val
          · have hjm : (⟨j.val, h1⟩ : Fin (ε - 1)) = m := Fin.ext hj
            have hje : j = ⟨m.val, by have := m.isLt; omega⟩ := Fin.ext hj
            rw [hjm, hje, Pi.single_eq_same, Pi.single_eq_same]
          · have hjm : (⟨j.val, h1⟩ : Fin (ε - 1)) ≠ m := fun h => hj (congrArg Fin.val h)
            have hje : j ≠ ⟨m.val, by have := m.isLt; omega⟩ := fun h => hj (congrArg Fin.val h)
            rw [Pi.single_eq_of_ne hjm, Pi.single_eq_of_ne hje, map_zero]
        · rw [dite_eq_right h1]
          have hje : j ≠ ⟨m.val, by have := m.isLt; omega⟩ := by
            intro h
            have hval : j.val = m.val := congrArg Fin.val h
            have := m.isLt
            omega
          rw [Pi.single_eq_of_ne hje]
      · by_cases h2 : 0 < j.val
        · rw [dite_eq_left h2]
          by_cases hj : j.val = m.val + 1
          · have hjm : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (ε - 1)) = m :=
              Fin.ext (by dsimp only; omega)
            have hje : j = ⟨m.val + 1, by have := m.isLt; omega⟩ := Fin.ext hj
            rw [hjm, hje, Pi.single_eq_same, Pi.single_eq_same]
          · have hjm : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (ε - 1)) ≠ m := by
              intro h
              have hval : j.val - 1 = m.val := congrArg Fin.val h
              omega
            have hje : j ≠ ⟨m.val + 1, by have := m.isLt; omega⟩ :=
              fun h => hj (congrArg Fin.val h)
            rw [Pi.single_eq_of_ne hjm, Pi.single_eq_of_ne hje, map_zero]
        · rw [dite_eq_right h2]
          have hje : j ≠ ⟨m.val + 1, by have := m.isLt; omega⟩ := by
            intro h
            have hval : j.val = m.val + 1 := congrArg Fin.val h
            omega
          rw [Pi.single_eq_of_ne hje]
    have hs_eval : sTilde (Ψ (Pi.single m x)) = Λ (Pi.single m x) := by
      change Λ (L (Ψ (Pi.single m x))) = Λ (Pi.single m x)
      rw [show L (Ψ (Pi.single m x)) = (L.comp Ψ) (Pi.single m x) from rfl, hL,
        LinearMap.id_apply]
    have hΛ_eval : Λ (Pi.single m x) =
        g ⟨m.val + 1, by have := m.isLt; omega⟩ x -
        f ⟨m.val, by have := m.isLt; omega⟩ x := by
      rw [hΛ_apply, Finset.sum_eq_single m]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · simp
    rw [hΨ_single, map_sub] at hs_eval
    simpa [s, LinearMap.single_apply] using hs_eval.trans hΛ_eval

/-- **Parametric Kronecker right-kernel minimal-index splitting:** given a singular-block rank
bound `sBound : ℕ → ℕ` and a ceiling `gBound : ℕ → ℕ → ℕ` satisfying
`gBound m n ≤ gBound m (n + 1)` and `sBound ε + gBound (m - ε) (n - (ε + 1)) ≤ gBound m n`, any
pencil `(A, B)` with a nontrivial right polynomial kernel satisfies `Rank (gBound M N) (pencil A B)`
whenever strictly smaller subpencils satisfy `gBound`. -/
theorem rank_pencil_right_ker_le {K : Type*} [Field K] {M N : ℕ}
    (sBound : ℕ → ℕ) (gBound : ℕ → ℕ → ℕ)
    (hg_mono_right : ∀ m n, gBound m n ≤ gBound m (n + 1))
    (hsing : ∀ ε : ℕ, 1 ≤ ε →
      Rank (sBound ε)
        (pencil
          (Matrix.of fun (i : Fin ε) (j : Fin (ε + 1)) => if i.val = j.val then (1 : K) else 0)
          (Matrix.of fun (i : Fin ε) (j : Fin (ε + 1)) =>
            if i.val + 1 = j.val then (1 : K) else 0)))
    (hg_step : ∀ m n ε : ℕ, 1 ≤ ε → ε ≤ m → ε + 1 ≤ n →
      sBound ε + gBound (m - ε) (n - (ε + 1)) ≤ gBound m n)
    (A B : Matrix (Fin M) (Fin N) K)
    (hker : ∃ v : Fin N → Polynomial K, v ≠ 0 ∧ (polyPencilMat A B).mulVec v = 0)
    (hIH : ∀ M' N' : ℕ, M' + N' < M + N →
      ∀ (A' B' : Matrix (Fin M') (Fin N') K), Rank (gBound M' N') (pencil A' B')) :
    Rank (gBound M N) (pencil A B) := by
  classical
  let P : ℕ → Prop := fun d =>
    ∃ v : Fin N → Polynomial K, v ≠ 0 ∧ (polyPencilMat A B).mulVec v = 0 ∧ polyVecDeg v ≤ d
  have hexP : ∃ d : ℕ, P d := by
    obtain ⟨v, hvne, hvker⟩ := hker
    exact ⟨polyVecDeg v, v, hvne, hvker, le_rfl⟩
  let ε := Nat.find hexP
  obtain ⟨v, hv_ne, hv_ker, hv_deg_le⟩ := Nat.find_spec hexP
  have hv_min : ∀ w : Fin N → Polynomial K,
      w ≠ 0 → (polyPencilMat A B).mulVec w = 0 → ε ≤ polyVecDeg w := by
    intro w hwne hwker
    by_contra hlt
    exact Nat.find_min hexP (not_le.mp hlt) ⟨w, hwne, hwker, le_rfl⟩
  have hv_deg : polyVecDeg v = ε := le_antisymm hv_deg_le (hv_min v hv_ne hv_ker)
  let vVec : ℕ → (Fin N → K) := fun k j => (v j).coeff k
  have hvVec_gt : ∀ k : ℕ, ε < k → vVec k = 0 := by
    intro k hk; funext j
    exact coeff_eq_zero_of_polyVecDeg_lt (by omega) j
  have hvVec_top_ne : vVec ε ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_coeff_polyVecDeg_ne_zero hv_ne
    rw [hv_deg] at hj
    intro hz
    exact hj (congrFun hz j)
  have hAv0 : A.mulVecLin (vVec 0) = 0 := by
    funext i
    have h0 := congrArg (fun p : Polynomial K => p.coeff 0) (congrFun hv_ker i)
    rw [polyPencilMat_mulVec_coeff] at h0
    simpa [Matrix.mulVecLin_apply, vVec] using h0
  have hAv_succ : ∀ k : ℕ, A.mulVecLin (vVec (k + 1)) = B.mulVecLin (vVec k) := by
    intro k; funext i
    have hk := congrArg (fun p : Polynomial K => p.coeff (k + 1)) (congrFun hv_ker i)
    rw [polyPencilMat_mulVec_coeff] at hk
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Pi.zero_apply, Polynomial.coeff_zero] at hk
    exact sub_eq_zero.mp hk
  have hBv_top : B.mulVecLin (vVec ε) = 0 := by
    rw [← hAv_succ ε, hvVec_gt (ε + 1) (Nat.lt_succ_self ε), map_zero]
  rcases Nat.eq_zero_or_pos ε with hε0 | hεpos
  · have hv0_ne : vVec 0 ≠ 0 := hε0 ▸ hvVec_top_ne
    have hBv0 : B.mulVecLin (vVec 0) = 0 := hε0 ▸ hBv_top
    have hN_pos : 1 ≤ N := by
      by_contra hN0
      have hNz : N = 0 := by omega
      subst hNz
      exact hv0_ne (funext fun j => Fin.elim0 j)
    let v0Fun : Fin 1 → (Fin N → K) := fun _ => vVec 0
    have hv0_ind : LinearIndependent K v0Fun := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      rw [Fin.sum_univ_one] at hc
      rw [Fin.eq_zero k]
      exact (smul_eq_zero.mp hc).resolve_right hv0_ne
    let V₁ : Submodule K (Fin N → K) := Submodule.span K (Set.range v0Fun)
    let bV₁ : Module.Basis (Fin 1) K V₁ := Module.Basis.span hv0_ind
    obtain ⟨V₂, hV⟩ := Submodule.exists_isCompl V₁
    have hV₁_dim : Module.finrank K V₁ = 1 := by
      simpa using (Module.finrank_eq_card_basis bV₁)
    have hV₂_dim : Module.finrank K V₂ = N - 1 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
      rw [hV.sup_eq_top, hV.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun, hV₁_dim] at hsup
      omega
    let bV₂ : Module.Basis (Fin (N - 1)) K V₂ :=
      (Module.finBasis K V₂).reindex (finCongr hV₂_dim)
    have hW : IsCompl (⊥ : Submodule K (Fin M → K)) ⊤ := isCompl_bot_top
    have hW₁_dim : Module.finrank K (⊥ : Submodule K (Fin M → K)) = 0 := finrank_bot K _
    have hW₂_dim : Module.finrank K (⊤ : Submodule K (Fin M → K)) = M := by
      rw [finrank_top, Module.finrank_fin_fun]
    let bW₁ : Module.Basis (Fin 0) K (⊥ : Submodule K (Fin M → K)) :=
      (Module.finBasis K (⊥ : Submodule K (Fin M → K))).reindex (finCongr hW₁_dim)
    let bW₂ : Module.Basis (Fin M) K (⊤ : Submodule K (Fin M → K)) :=
      (Module.finBasis K (⊤ : Submodule K (Fin M → K))).reindex (finCongr hW₂_dim)
    let A₁ : Matrix (Fin 0) (Fin 1) K := 0
    let B₁ : Matrix (Fin 0) (Fin 1) K := 0
    let A₂ : Matrix (Fin M) (Fin (N - 1)) K :=
      Matrix.of fun i k => bW₂.repr ⟨A.mulVecLin (bV₂ k).val, Submodule.mem_top⟩ i
    let B₂ : Matrix (Fin M) (Fin (N - 1)) K :=
      Matrix.of fun i k => bW₂.repr ⟨B.mulVecLin (bV₂ k).val, Submodule.mem_top⟩ i
    have hA₁ : ∀ k : Fin 1, A.mulVecLin (bV₁ k).val = ∑ i : Fin 0, A₁ i k • (bW₁ i).val := by
      intro k
      have hb : (bV₁ k).val = vVec 0 := congrArg Subtype.val (Module.Basis.span_apply hv0_ind k)
      rw [hb, hAv0]; simp
    have hB₁ : ∀ k : Fin 1, B.mulVecLin (bV₁ k).val = ∑ i : Fin 0, B₁ i k • (bW₁ i).val := by
      intro k
      have hb : (bV₁ k).val = vVec 0 := congrArg Subtype.val (Module.Basis.span_apply hv0_ind k)
      rw [hb, hBv0]; simp
    have hA₂ : ∀ k : Fin (N - 1), A.mulVecLin (bV₂ k).val = ∑ i : Fin M, A₂ i k • (bW₂ i).val := by
      intro k
      have hr := congrArg Subtype.val
        (bW₂.sum_repr ⟨A.mulVecLin (bV₂ k).val, Submodule.mem_top⟩).symm
      simp only [Submodule.coe_sum, SetLike.val_smul] at hr; exact hr
    have hB₂ : ∀ k : Fin (N - 1), B.mulVecLin (bV₂ k).val = ∑ i : Fin M, B₂ i k • (bW₂ i).val := by
      intro k
      have hr := congrArg Subtype.val
        (bW₂.sum_repr ⟨B.mulVecLin (bV₂ k).val, Submodule.mem_top⟩).symm
      simp only [Submodule.coe_sum, SetLike.val_smul] at hr; exact hr
    have hr₁ : Rank 0 (pencil A₁ B₁) := by
      have h0 : pencil A₁ B₁ = 0 := funext fun _ => funext fun i => Fin.elim0 i
      rw [h0]; exact Rank.zero
    have hr₂ : Rank (gBound M (N - 1)) (pencil A₂ B₂) := hIH M (N - 1) (by omega) A₂ B₂
    have hle_g : 0 + gBound M (N - 1) ≤ gBound M N := by
      rw [zero_add, show N = (N - 1) + 1 by omega]
      exact hg_mono_right M (N - 1)
    exact (rank_pencil_of_split hV bV₁ bV₂ bW₁ bW₂ hA₁ hB₁ hA₂ hB₂ hr₁ hr₂).mono hle_g
  · have hv_zero_of_lt : ∀ w : Fin N → Polynomial K,
        (∀ j : Fin N, ∀ k : ℕ, ε ≤ k → (w j).coeff k = 0) →
        (polyPencilMat A B).mulVec w = 0 → w = 0 := by
      intro w hcoeff hwker
      by_contra hne
      have hle : polyVecDeg w ≤ ε - 1 :=
        polyVecDeg_le_of_coeff_zero fun j k hk => hcoeff j k (by omega)
      have hge := hv_min w hne hwker
      omega
    let wVec : Fin ε → (Fin M → K) := fun j => B.mulVecLin (vVec j.val)
    have hwVec_A : ∀ j : Fin ε, A.mulVecLin (vVec (j.val + 1)) = wVec j :=
      fun j => hAv_succ j.val
    have hw_ind : LinearIndependent K wVec := by
      rw [Fintype.linearIndependent_iff]
      intro c hcsum
      by_contra hne
      push Not at hne
      obtain ⟨j_ex, hj_ex⟩ := hne
      let S_nz : Finset (Fin ε) := Finset.univ.filter fun j => c j ≠ 0
      have hS_ne : S_nz.Nonempty := ⟨j_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ex⟩⟩
      let j₀ := S_nz.min' hS_ne
      have hcj0 : c j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S_nz hS_ne)).right
      let rPoly : Fin ε → (Fin N → Polynomial K) := fun j i =>
        ∑ s : Fin (ε - j.val), Polynomial.C (vVec (j.val + 1 + s.val) i) * Polynomial.X ^ s.val
      have hrPoly_coeff : ∀ (j : Fin ε) (i : Fin N) (k : ℕ),
          (rPoly j i).coeff k = if k < ε - j.val then vVec (j.val + 1 + k) i else 0 := by
        intro j i k
        change Polynomial.lcoeff K k (rPoly j i) = _
        simp only [rPoly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hk : k < ε - j.val
        · simp only [hk, ↓reduceIte]
          rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (ε - j.val))]
          · simp
          · intro s _ hs; simp [show k ≠ s.val from fun h => hs (Fin.ext h.symm)]
          · simp
        · simp only [hk, ↓reduceIte]
          refine Finset.sum_eq_zero fun s _ => by have := s.isLt; simp [show k ≠ s.val by omega]
      have hrPoly_eq : ∀ j : Fin ε,
          (polyPencilMat A B).mulVec (rPoly j) = fun i => Polynomial.C (wVec j i) := by
        intro j; funext i; ext k
        rw [polyPencilMat_mulVec_coeff]
        have hcol (m : ℕ) : (fun l => (rPoly j l).coeff m) =
            if m < ε - j.val then vVec (j.val + 1 + m) else 0 := by
          funext l; rw [hrPoly_coeff]; split_ifs <;> rfl
        rcases k with _ | k
        · simp only [↓reduceIte, sub_zero, Polynomial.coeff_C_zero]
          rw [hcol 0]
          simp only [show 0 < ε - j.val by have := j.isLt; omega, ↓reduceIte, Nat.add_zero]
          exact congrFun (hwVec_A j) i
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            Polynomial.coeff_C_succ]
          rw [hcol (k + 1), hcol k]
          by_cases hk1 : k + 1 < ε - j.val
          · simp only [hk1, show k < ε - j.val by omega, ↓reduceIte]
            have hstep := congrFun (hAv_succ (j.val + 1 + k)) i
            rw [show j.val + 1 + (k + 1) = j.val + 1 + k + 1 by omega]
            exact sub_eq_zero.mpr hstep
          · by_cases hk0 : k < ε - j.val
            · simp only [hk1, hk0, ↓reduceIte, Matrix.mulVec_zero, Pi.zero_apply, zero_sub,
                neg_eq_zero]
              rw [show j.val + 1 + k = ε by omega]
              exact congrFun hBv_top i
            · simp only [hk1, hk0, ↓reduceIte, Matrix.mulVec_zero, Pi.zero_apply, sub_self]
      let p : Fin N → Polynomial K := fun i => ∑ j : Fin ε, Polynomial.C (c j) * rPoly j i
      have hp_coeff : ∀ (i : Fin N) (k : ℕ),
          (p i).coeff k = ∑ j : Fin ε, c j * (rPoly j i).coeff k := by
        intro i k
        change Polynomial.lcoeff K k (p i) = _
        simp only [p, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
      have hp_lt : ∀ (i : Fin N) (k : ℕ), ε ≤ k → (p i).coeff k = 0 := by
        intro i k hk
        rw [hp_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hrPoly_coeff]
        have hnot : ¬ (k < ε - j.val) := by omega
        simp [hnot]
      have hp_ker : (polyPencilMat A B).mulVec p = 0 := by
        funext i
        have hlin : (polyPencilMat A B).mulVec p i =
            ∑ j : Fin ε, Polynomial.C (c j) * ((polyPencilMat A B).mulVec (rPoly j) i) := by
          simp only [Matrix.mulVec, dotProduct, p, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
        rw [hlin]
        simp_rw [hrPoly_eq]
        rw [show (∑ j : Fin ε, Polynomial.C (c j) * Polynomial.C (wVec j i)) =
            Polynomial.C (∑ j : Fin ε, c j * wVec j i) by simp [map_sum, map_mul]]
        have hci : ∑ j : Fin ε, c j * wVec j i = 0 := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcsum i
        rw [hci, map_zero]; rfl
      have hp0 : p = 0 := hv_zero_of_lt p hp_lt hp_ker
      have hp_top : (fun i => (p i).coeff (ε - 1 - j₀.val)) = c j₀ • vVec ε := by
        funext i
        rw [hp_coeff, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j₀]
        · rw [hrPoly_coeff]
          have hlt : ε - 1 - j₀.val < ε - j₀.val := by have := j₀.isLt; omega
          simp only [hlt, ↓reduceIte, show j₀.val + 1 + (ε - 1 - j₀.val) = ε by omega]
        · intro j _ hne_j
          by_cases hjlt : j.val < j₀.val
          · have hcj : c j = 0 := by
              by_contra hnj
              have hle : j₀ ≤ j :=
                Finset.min'_le S_nz j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnj⟩)
              have : j₀.val ≤ j.val := hle; omega
            simp [hcj]
          · have hnot : ¬ (ε - 1 - j₀.val < ε - j.val) := by
              have : j.val ≠ j₀.val := fun h => hne_j (Fin.ext h); omega
            rw [hrPoly_coeff]; simp [hnot]
        · simp
      apply smul_ne_zero hcj0 hvVec_top_ne
      rw [← hp_top]
      funext i
      rw [congrFun hp0 i, Pi.zero_apply, Polynomial.coeff_zero]; rfl
    let vVecFin : Fin (ε + 1) → (Fin N → K) := fun k => vVec k.val
    have hv_ind : LinearIndependent K vVecFin := by
      rw [Fintype.linearIndependent_iff]
      intro c hcsum
      have hBsum : ∑ j : Fin ε, c j.castSucc • wVec j = 0 := by
        have hB := congrArg B.mulVecLin hcsum
        rw [map_sum, map_zero, Fin.sum_univ_castSucc] at hB
        simp only [map_smul, vVecFin, Fin.val_last, hBv_top, smul_zero, add_zero] at hB
        exact hB
      have hc_lt : ∀ j : Fin ε, c j.castSucc = 0 :=
        Fintype.linearIndependent_iff.mp hw_ind (fun j => c j.castSucc) hBsum
      have hlast : c (Fin.last ε) • vVec ε = 0 := by
        rw [Fin.sum_univ_castSucc] at hcsum
        have hzero : ∑ j : Fin ε, c j.castSucc • vVecFin j.castSucc = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hc_lt j, zero_smul]
        rw [hzero, zero_add] at hcsum
        exact hcsum
      have hc_last : c (Fin.last ε) = 0 := (smul_eq_zero.mp hlast).resolve_right hvVec_top_ne
      intro k
      refine Fin.lastCases hc_last (fun j => hc_lt j) k
    let V₁ : Submodule K (Fin N → K) := Submodule.span K (Set.range vVecFin)
    let W₁ : Submodule K (Fin M → K) := Submodule.span K (Set.range wVec)
    let bV₁ : Module.Basis (Fin (ε + 1)) K V₁ := Module.Basis.span hv_ind
    let bW₁ : Module.Basis (Fin ε) K W₁ := Module.Basis.span hw_ind
    have hbV₁_val : ∀ k : Fin (ε + 1), (bV₁ k).val = vVec k.val := fun k =>
      congrArg Subtype.val (Module.Basis.span_apply hv_ind k)
    have hbW₁_val : ∀ j : Fin ε, (bW₁ j).val = wVec j := fun j =>
      congrArg Subtype.val (Module.Basis.span_apply hw_ind j)
    obtain ⟨V20, hV0⟩ := Submodule.exists_isCompl V₁
    obtain ⟨W20, hW0⟩ := Submodule.exists_isCompl W₁
    have hV₁_dim : Module.finrank K V₁ = ε + 1 := by simpa using Module.finrank_eq_card_basis bV₁
    have hW₁_dim : Module.finrank K W₁ = ε := by simpa using Module.finrank_eq_card_basis bW₁
    have hV20_sum : ε + 1 + Module.finrank K V20 = N := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V₁ V20
      rw [hV0.sup_eq_top, hV0.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun, hV₁_dim] at hsup
      exact hsup.symm
    have hW20_sum : ε + Module.finrank K W20 = M := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₁ W20
      rw [hW0.sup_eq_top, hW0.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun, hW₁_dim] at hsup
      exact hsup.symm
    let eV0 : (V₁ × V20) ≃ₗ[K] (Fin N → K) := V₁.prodEquivOfIsCompl V20 hV0
    let eW0 : (W₁ × W20) ≃ₗ[K] (Fin M → K) := W₁.prodEquivOfIsCompl W20 hW0
    have heV0_apply : ∀ p : V₁ × V20, eV0 p = p.fst.val + p.snd.val := fun _ => rfl
    have heW0_apply : ∀ p : W₁ × W20, eW0 p = p.fst.val + p.snd.val := fun _ => rfl
    let πW₁ : (Fin M → K) →ₗ[K] W₁ := (LinearMap.fst K W₁ W20).comp eW0.symm.toLinearMap
    let πW₂ : (Fin M → K) →ₗ[K] W20 := (LinearMap.snd K W₁ W20).comp eW0.symm.toLinearMap
    have hπW_add : ∀ y : Fin M → K, (πW₁ y).val + (πW₂ y).val = y := by
      intro y
      have h := eW0.apply_symm_apply y
      rw [heW0_apply] at h
      exact h
    let A₂₂ : V20 →ₗ[K] W20 := πW₂.comp (A.mulVecLin.comp V20.subtype)
    let B₂₂ : V20 →ₗ[K] W20 := πW₂.comp (B.mulVecLin.comp V20.subtype)
    let f : Fin ε → (V20 →ₗ[K] K) := fun j =>
      (bW₁.coord j).comp (πW₁.comp (A.mulVecLin.comp V20.subtype))
    let g : Fin ε → (V20 →ₗ[K] K) := fun j =>
      (bW₁.coord j).comp (πW₁.comp (B.mulVecLin.comp V20.subtype))
    have hA_decomp : ∀ x : V20,
        A.mulVecLin x.val = (A₂₂ x).val + ∑ j : Fin ε, f j x • wVec j := by
      intro x
      have h1 : (πW₁ (A.mulVecLin x.val)).val = ∑ j : Fin ε, f j x • wVec j := by
        have hr := congrArg Subtype.val (bW₁.sum_repr (πW₁ (A.mulVecLin x.val))).symm
        simp only [Submodule.coe_sum, SetLike.val_smul, hbW₁_val] at hr
        exact hr
      rw [← h1, add_comm]
      exact (hπW_add (A.mulVecLin x.val)).symm
    have hB_decomp : ∀ x : V20,
        B.mulVecLin x.val = (B₂₂ x).val + ∑ j : Fin ε, g j x • wVec j := by
      intro x
      have h1 : (πW₁ (B.mulVecLin x.val)).val = ∑ j : Fin ε, g j x • wVec j := by
        have hr := congrArg Subtype.val (bW₁.sum_repr (πW₁ (B.mulVecLin x.val))).symm
        simp only [Submodule.coe_sum, SetLike.val_smul, hbW₁_val] at hr
        exact hr
      rw [← h1, add_comm]
      exact (hπW_add (B.mulVecLin x.val)).symm
    obtain ⟨s, hs⟩ := exists_pencil_right_ker_shift hεpos hAv0 hBv_top hwVec_A (fun _ => rfl)
      hv_zero_of_lt hV0.inf_eq_bot A₂₂ B₂₂ f g hA_decomp hB_decomp
    let h : Fin (ε + 1) → (V20 →ₗ[K] K) := fun k =>
      Fin.cases (g ⟨0, hεpos⟩ + (s ⟨0, hεpos⟩).comp B₂₂)
        (fun j => f j + (s j).comp A₂₂) k
    have hh_succ : ∀ (j : Fin ε) (x : V20), h j.succ x = f j x + s j (A₂₂ x) := fun j x => by
      simp [h]
    have hh_cast : ∀ (j : Fin ε) (x : V20), h j.castSucc x = g j x + s j (B₂₂ x) := by
      intro j x
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · have hj_eq : j = ⟨0, hεpos⟩ := Fin.ext hj0
        subst hj_eq
        simp [h]
      · have hm_lt : j.val - 1 < ε - 1 := by have := j.isLt; omega
        let m : Fin (ε - 1) := ⟨j.val - 1, hm_lt⟩
        have hcast_eq : j.castSucc = (⟨m.val, by have := m.isLt; omega⟩ : Fin ε).succ :=
          Fin.ext (by simp [m]; omega)
        have hj_m1 : j = ⟨m.val + 1, by have := m.isLt; omega⟩ := Fin.ext (by simp [m]; omega)
        rw [hcast_eq, hh_succ]
        have hsm := hs m x
        have hgj : g j = g ⟨m.val + 1, by have := m.isLt; omega⟩ := congrArg g hj_m1
        have hsj : s j = s ⟨m.val + 1, by have := m.isLt; omega⟩ := congrArg s hj_m1
        rw [hgj, hsj]
        linear_combination hsm
    let φV : V20 →ₗ[K] (Fin N → K) :=
      { toFun := fun x => x.val - ∑ k : Fin (ε + 1), h k x • vVec k.val
        map_add' := fun x y => by
          simp only [Submodule.coe_add, map_add, add_smul, Finset.sum_add_distrib]; abel
        map_smul' := fun a x => by
          simp only [SetLike.val_smul, map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum,
            RingHom.id_apply, smul_sub] }
    let φW : W20 →ₗ[K] (Fin M → K) :=
      { toFun := fun y => y.val - ∑ j : Fin ε, s j y • wVec j
        map_add' := fun x y => by
          simp only [Submodule.coe_add, map_add, add_smul, Finset.sum_add_distrib]; abel
        map_smul' := fun a y => by
          simp only [SetLike.val_smul, map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum,
            RingHom.id_apply, smul_sub] }
    have hφV_inj : Function.Injective φV := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx_eq : x.val = ∑ k : Fin (ε + 1), h k x • vVec k.val := sub_eq_zero.mp hx
      have hmemV₁ : x.val ∈ V₁ := by
        rw [hx_eq]
        exact Submodule.sum_mem V₁ fun k _ =>
          Submodule.smul_mem V₁ _ (Submodule.subset_span ⟨k, rfl⟩)
      have hbot : x.val ∈ V₁ ⊓ V20 := ⟨hmemV₁, x.property⟩
      rw [hV0.inf_eq_bot, Submodule.mem_bot] at hbot
      exact Subtype.ext hbot
    have hφW_inj : Function.Injective φW := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hy_eq : y.val = ∑ j : Fin ε, s j y • wVec j := sub_eq_zero.mp hy
      have hmemW₁ : y.val ∈ W₁ := by
        rw [hy_eq]
        exact Submodule.sum_mem W₁ fun j _ =>
          Submodule.smul_mem W₁ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hbot : y.val ∈ W₁ ⊓ W20 := ⟨hmemW₁, y.property⟩
      rw [hW0.inf_eq_bot, Submodule.mem_bot] at hbot
      exact Subtype.ext hbot
    let V₂ : Submodule K (Fin N → K) := LinearMap.range φV
    let W₂ : Submodule K (Fin M → K) := LinearMap.range φW
    have hφV_apply : ∀ x : V20, φV x = x.val - ∑ k : Fin (ε + 1), h k x • vVec k.val :=
      fun _ => rfl
    have hφW_apply : ∀ y : W20, φW y = y.val - ∑ j : Fin ε, s j y • wVec j :=
      fun _ => rfl
    have hV : IsCompl V₁ V₂ := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        rintro z hz₁ ⟨x, rfl⟩
        have hx_eq : x.val = φV x + ∑ k : Fin (ε + 1), h k x • vVec k.val := by
          rw [hφV_apply]; abel
        have hmemV₁ : x.val ∈ V₁ := by
          rw [hx_eq]
          exact Submodule.add_mem V₁ hz₁
            (Submodule.sum_mem V₁ fun k _ =>
              Submodule.smul_mem V₁ _ (Submodule.subset_span ⟨k, rfl⟩))
        have hbot : x.val ∈ V₁ ⊓ V20 := ⟨hmemV₁, x.property⟩
        rw [hV0.inf_eq_bot, Submodule.mem_bot] at hbot
        rw [show x = 0 from Subtype.ext hbot, map_zero]
      · rw [codisjoint_iff, eq_top_iff]
        intro z _
        let p := eV0.symm z
        have hz_eq : z = (p.fst.val + ∑ k : Fin (ε + 1), h k p.snd • vVec k.val) + φV p.snd := by
          have h1 : p.fst.val + p.snd.val = z := by rw [← heV0_apply, eV0.apply_symm_apply]
          rw [hφV_apply, ← h1]; abel
        rw [hz_eq]
        refine Submodule.add_mem_sup
          (Submodule.add_mem V₁ p.fst.property
            (Submodule.sum_mem V₁ fun k _ => Submodule.smul_mem V₁ _
              (Submodule.subset_span ⟨k, rfl⟩)))
          ⟨p.snd, rfl⟩
    have hW : IsCompl W₁ W₂ := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        rintro z hz₁ ⟨y, rfl⟩
        have hy_eq : y.val = φW y + ∑ j : Fin ε, s j y • wVec j := by
          rw [hφW_apply]; abel
        have hmemW₁ : y.val ∈ W₁ := by
          rw [hy_eq]
          exact Submodule.add_mem W₁ hz₁
            (Submodule.sum_mem W₁ fun j _ =>
              Submodule.smul_mem W₁ _ (Submodule.subset_span ⟨j, rfl⟩))
        have hbot : y.val ∈ W₁ ⊓ W20 := ⟨hmemW₁, y.property⟩
        rw [hW0.inf_eq_bot, Submodule.mem_bot] at hbot
        rw [show y = 0 from Subtype.ext hbot, map_zero]
      · rw [codisjoint_iff, eq_top_iff]
        intro z _
        let p := eW0.symm z
        have hz_eq : z = (p.fst.val + ∑ j : Fin ε, s j p.snd • wVec j) + φW p.snd := by
          have h1 : p.fst.val + p.snd.val = z := by rw [← heW0_apply, eW0.apply_symm_apply]
          rw [hφW_apply, ← h1]; abel
        rw [hz_eq]
        refine Submodule.add_mem_sup
          (Submodule.add_mem W₁ p.fst.property
            (Submodule.sum_mem W₁ fun j _ => Submodule.smul_mem W₁ _
              (Submodule.subset_span ⟨j, rfl⟩)))
          ⟨p.snd, rfl⟩
    have hA_φ : ∀ x : V20, A.mulVecLin (φV x) = φW (A₂₂ x) := by
      intro x
      rw [hφV_apply, hφW_apply, map_sub, map_sum, hA_decomp x, Fin.sum_univ_succ]
      simp only [map_smul, Fin.val_zero, hAv0, smul_zero, zero_add, Fin.val_succ, hwVec_A, hh_succ]
      simp_rw [add_smul, Finset.sum_add_distrib]
      abel
    have hB_φ : ∀ x : V20, B.mulVecLin (φV x) = φW (B₂₂ x) := by
      intro x
      rw [hφV_apply, hφW_apply, map_sub, map_sum, hB_decomp x, Fin.sum_univ_castSucc]
      simp only [map_smul, Fin.val_last, hBv_top, smul_zero, add_zero, Fin.val_castSucc, hh_cast]
      change (B₂₂ x).val + (∑ j : Fin ε, g j x • wVec j) -
        ∑ j : Fin ε, (g j x + s j (B₂₂ x)) • wVec j = _
      simp_rw [add_smul, Finset.sum_add_distrib]
      abel
    have hV20_dim : Module.finrank K V20 = N - (ε + 1) := by omega
    have hW20_dim : Module.finrank K W20 = M - ε := by omega
    let bV20 : Module.Basis (Fin (N - (ε + 1))) K V20 :=
      (Module.finBasis K V20).reindex (finCongr hV20_dim)
    let bW20 : Module.Basis (Fin (M - ε)) K W20 :=
      (Module.finBasis K W20).reindex (finCongr hW20_dim)
    let eV₂ : V20 ≃ₗ[K] V₂ := LinearEquiv.ofInjective φV hφV_inj
    let eW₂ : W20 ≃ₗ[K] W₂ := LinearEquiv.ofInjective φW hφW_inj
    let bV₂ : Module.Basis (Fin (N - (ε + 1))) K V₂ := bV20.map eV₂
    let bW₂ : Module.Basis (Fin (M - ε)) K W₂ := bW20.map eW₂
    have hbV₂_val : ∀ k : Fin (N - (ε + 1)), (bV₂ k).val = φV (bV20 k) := fun k => by
      simp only [bV₂, eV₂, Module.Basis.map_apply]; rfl
    have hbW₂_val : ∀ i : Fin (M - ε), (bW₂ i).val = φW (bW20 i) := fun i => by
      simp only [bW₂, eW₂, Module.Basis.map_apply]; rfl
    let A₁ : Matrix (Fin ε) (Fin (ε + 1)) K :=
      Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0
    let B₁ : Matrix (Fin ε) (Fin (ε + 1)) K :=
      Matrix.of fun i j => if i.val = j.val then 1 else 0
    let A₂ : Matrix (Fin (M - ε)) (Fin (N - (ε + 1))) K :=
      Matrix.of fun i k => bW20.repr (A₂₂ (bV20 k)) i
    let B₂ : Matrix (Fin (M - ε)) (Fin (N - (ε + 1))) K :=
      Matrix.of fun i k => bW20.repr (B₂₂ (bV20 k)) i
    have hA₁ : ∀ k : Fin (ε + 1),
        A.mulVecLin (bV₁ k).val = ∑ i : Fin ε, A₁ i k • (bW₁ i).val := by
      intro k
      rw [hbV₁_val]
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [Fin.val_zero, hAv0]
        symm
        refine Finset.sum_eq_zero fun i _ => by simp [A₁]
      · simp only [Fin.val_succ, hwVec_A j]
        symm
        rw [Finset.sum_eq_single j]
        · simp [A₁, hbW₁_val]
        · intro i _ hij
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp [A₁, hne]
        · simp
    have hB₁ : ∀ k : Fin (ε + 1),
        B.mulVecLin (bV₁ k).val = ∑ i : Fin ε, B₁ i k • (bW₁ i).val := by
      intro k
      rw [hbV₁_val]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [Fin.val_last, hBv_top]
        symm
        refine Finset.sum_eq_zero fun i _ => by
          have hne : i.val ≠ ε := by have := i.isLt; omega
          simp [B₁, hne]
      · simp only [Fin.val_castSucc]
        symm
        rw [Finset.sum_eq_single j]
        · simp [B₁, hbW₁_val, wVec]
        · intro i _ hij
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp [B₁, hne]
        · simp
    have hA₂ : ∀ k : Fin (N - (ε + 1)),
        A.mulVecLin (bV₂ k).val = ∑ i : Fin (M - ε), A₂ i k • (bW₂ i).val := by
      intro k
      rw [hbV₂_val, hA_φ]
      conv_lhs => rw [← bW20.sum_repr (A₂₂ (bV20 k))]
      simp only [map_sum, map_smul, hbW₂_val, A₂, Matrix.of_apply]
    have hB₂ : ∀ k : Fin (N - (ε + 1)),
        B.mulVecLin (bV₂ k).val = ∑ i : Fin (M - ε), B₂ i k • (bW₂ i).val := by
      intro k
      rw [hbV₂_val, hB_φ]
      conv_lhs => rw [← bW20.sum_repr (B₂₂ (bV20 k))]
      simp only [map_sum, map_smul, hbW₂_val, B₂, Matrix.of_apply]
    have hr₁ : Rank (sBound ε) (pencil A₁ B₁) := rank_pencil_swap_slices (hsing ε hεpos)
    have hr₂ : Rank (gBound (M - ε) (N - (ε + 1))) (pencil A₂ B₂) :=
      hIH (M - ε) (N - (ε + 1)) (by omega) A₂ B₂
    exact (rank_pencil_of_split hV bV₁ bV₂ bW₁ bW₂ hA₁ hB₁ hA₂ hB₂ hr₁ hr₂).mono
      (hg_step M N ε hεpos (by omega) (by omega))

end Cslib.Tensor
