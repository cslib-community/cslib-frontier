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
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Degree.Defs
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
arbitrary fields and commutative semirings, providing Frobenius primary-cyclic and Kronecker
minimal-index decompositions for matrix-pencil rank and bilinear circuit bounds.

## Main definitions

* `Cslib.Tensor.pencil`: matrix pencil `(A, B)` as a `2 × M × N` tensor.
* `Cslib.Tensor.polyPencilMat`: polynomial matrix `A - X • B` over `Polynomial K`.

## Main results

* `Cslib.Tensor.rank_pencil_mul`, `Cslib.Tensor.rank_pencil_swap_slices`,
  `Cslib.Tensor.rank_pencil_transpose`, `Cslib.Tensor.rank_pencil_of_sum`,
  `Cslib.Tensor.rank_pencil_blockDiag`, `Cslib.Tensor.rank_pencil_of_split`: congruence,
  transposition, direct-sum, and complementary-subspace splitting bounds for matrix pencils.
* `Cslib.Tensor.isCompl_ker_aeval_of_isCoprime`,
  `Cslib.Tensor.exists_primary_cyclic_vector`,
  `Cslib.Tensor.exists_cyclic_invariant_compl`,
  `Cslib.Tensor.rank_pencil_eye_endomorphism_le`:
  Bézout coprime kernel splitting, primary-cyclic Frobenius summand splitting, and parametric
  lifting of any superadditive companion-pencil bound to arbitrary endomorphism pencils `(I_d, C)`.
* `Cslib.Tensor.polyPencilMat_mulVec_coeff`,
  `Cslib.Tensor.card_le_of_polyPencilMat_right_ker_zero`,
  `Cslib.Tensor.polyPencilMat_det_ne_zero_of_right_ker_zero`: polynomial-kernel dimension and
  determinant criteria over `FractionRing (Polynomial K)`.
* `Cslib.Tensor.rank_pencil_right_ker_le`:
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
    Matrix.of fun i i' => if finSumFinEquiv.symm i = Sum.inl i' then 1 else 0
  let Q₁ : Matrix (Fin N₁) (Fin (N₁ + N₂)) R :=
    Matrix.of fun j' j => if finSumFinEquiv.symm j = Sum.inl j' then 1 else 0
  let P₂ : Matrix (Fin (M₁ + M₂)) (Fin M₂) R :=
    Matrix.of fun i i' => if finSumFinEquiv.symm i = Sum.inr i' then 1 else 0
  let Q₂ : Matrix (Fin N₂) (Fin (N₁ + N₂)) R :=
    Matrix.of fun j' j => if finSumFinEquiv.symm j = Sum.inr j' then 1 else 0
  have hmat : ∀ (X₁ : Matrix (Fin M₁) (Fin N₁) R) (X₂ : Matrix (Fin M₂) (Fin N₂) R)
      (i : Fin (M₁ + M₂)) (j : Fin (N₁ + N₂)),
      (Matrix.fromBlocks X₁ 0 0 X₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm i j =
        (P₁ * X₁ * Q₁) i j + (P₂ * X₂ * Q₂) i j := by
    intro X₁ X₂ i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P₁, Q₁, P₂, Q₂, Matrix.of_apply,
      Finset.sum_mul]
    rcases hsi : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases hsj : finSumFinEquiv.symm j with j₁ | j₂ <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  have hsum :
      pencil
        ((Matrix.fromBlocks A₁ 0 0 A₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        ((Matrix.fromBlocks B₁ 0 0 B₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) =
      pencil (P₁ * A₁ * Q₁) (P₁ * B₁ * Q₁) + pencil (P₂ * A₂ * Q₂) (P₂ * B₂ * Q₂) := by
    funext s i j
    fin_cases s
    · simpa [pencil] using hmat A₁ A₂ i j
    · simpa [pencil] using hmat B₁ B₂ i j
  rw [hsum]
  exact (rank_pencil_mul P₁ Q₁ h₁).add (rank_pencil_mul P₂ Q₂ h₂)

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
  have hQx : ∀ x : Fin N → K, Q.mulVecLin x = fun k => bV.repr x k := by
    intro x
    funext k
    have hx : x = ∑ j : Fin N, x j • Pi.single j (1 : K) := by
      funext j'
      simp [Pi.single_apply]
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

private theorem coeff_sum_C_mul_X_pow {K : Type*} [Semiring K] {n : ℕ} (a : Fin n → K) (k : ℕ) :
    (∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val).coeff k =
      if hk : k < n then a ⟨k, hk⟩ else 0 := by
  change Polynomial.lcoeff K k _ = _
  simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < n
  · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp
    · intro i _ hi
      simp [show k ≠ i.val from fun h => hi (Fin.ext h.symm)]
    · simp
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := i.isLt
    simp [show k ≠ i.val by omega]

private theorem poly_pull_irred_pow {K : Type*} [Field K] {p : Polynomial K} (hp : Irreducible p) :
    ∀ q : Polynomial K, q ≠ 0 → ∃ e : ℕ, ∃ h : Polynomial K, q = p ^ e * h ∧ ¬ p ∣ h := by
  intro q
  induction hdeg : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    intro hq0
    by_cases hdvd : p ∣ q
    · obtain ⟨q', rfl⟩ := hdvd
      have hq'0 : q' ≠ 0 := right_ne_zero_of_mul hq0
      have hp_pos : 0 < p.natDegree := Irreducible.natDegree_pos hp
      have hlt : q'.natDegree < n := by
        rw [Polynomial.natDegree_mul hp.ne_zero hq'0] at hdeg
        omega
      obtain ⟨e, h, heq, hndvd⟩ := ih q'.natDegree hlt q' rfl hq'0
      refine ⟨e + 1, h, ?_, hndvd⟩
      rw [heq, pow_succ']
      ring
    · exact ⟨0, q, by simp, hdvd⟩

private theorem mulVecLin_eq_sum_basis_of_invariant {K : Type*} [Field K] {d m : ℕ}
    {C : Matrix (Fin d) (Fin d) K} {V : Submodule K (Fin d → K)}
    (hV_inv : ∀ x ∈ V, C.mulVecLin x ∈ V) (b : Module.Basis (Fin m) K V) (k : Fin m) :
    C.mulVecLin (b k).val =
      ∑ i : Fin m,
        (Matrix.of fun r c => b.repr ⟨C.mulVecLin (b c).val, hV_inv _ (b c).property⟩ r)
          i k • (b i).val := by
  have hr := congrArg Subtype.val
    (b.sum_repr ⟨C.mulVecLin (b k).val, hV_inv _ (b k).property⟩).symm
  simp only [Submodule.coe_sum, SetLike.val_smul] at hr
  exact hr

private theorem rank_pencil_eye_of_invariant_split {K : Type*} [Field K] {d d₁ d₂ r₁ r₂ : ℕ}
    {C : Matrix (Fin d) (Fin d) K}
    {V₁ V₂ : Submodule K (Fin d → K)} (hV : IsCompl V₁ V₂)
    (b₁ : Module.Basis (Fin d₁) K V₁) (b₂ : Module.Basis (Fin d₂) K V₂)
    {C₁ : Matrix (Fin d₁) (Fin d₁) K} {C₂ : Matrix (Fin d₂) (Fin d₂) K}
    (hC₁ : ∀ j : Fin d₁, C.mulVecLin (b₁ j).val = ∑ i : Fin d₁, C₁ i j • (b₁ i).val)
    (hC₂ : ∀ j : Fin d₂, C.mulVecLin (b₂ j).val = ∑ i : Fin d₂, C₂ i j • (b₂ i).val)
    (hr₁ : Rank r₁ (pencil 1 C₁)) (hr₂ : Rank r₂ (pencil 1 C₂)) :
    Rank (r₁ + r₂) (pencil 1 C) :=
  rank_pencil_of_split hV b₁ b₂ b₁ b₂
    (fun k => by simp [Matrix.one_apply]) hC₁
    (fun k => by simp [Matrix.one_apply]) hC₂ hr₁ hr₂

/-- **Bézout coprime kernel splitting:** if coprime polynomials `p₁, p₂` annihilate an
endomorphism `f` via `p₁ * p₂`, then `ker (p₁(f))` and `ker (p₂(f))` are complementary
`f`-invariant submodules. -/
theorem isCompl_ker_aeval_of_isCoprime {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] (f : Module.End K V) {p₁ p₂ : Polynomial K}
    (hcop : IsCoprime p₁ p₂) (hann : Polynomial.aeval f (p₁ * p₂) = 0) :
    IsCompl (LinearMap.ker (Polynomial.aeval f p₁)) (LinearMap.ker (Polynomial.aeval f p₂)) ∧
      (∀ x ∈ LinearMap.ker (Polynomial.aeval f p₁),
        f x ∈ LinearMap.ker (Polynomial.aeval f p₁)) ∧
      (∀ x ∈ LinearMap.ker (Polynomial.aeval f p₂),
        f x ∈ LinearMap.ker (Polynomial.aeval f p₂)) := by
  obtain ⟨u, w, huw⟩ := hcop
  have hcomm (q : Polynomial K) (x : V) :
      Polynomial.aeval f q (f x) = f (Polynomial.aeval f q x) := by
    have hc : Polynomial.aeval f q * f = f * Polynomial.aeval f q := by
      calc Polynomial.aeval f q * f
          = Polynomial.aeval f (q * Polynomial.X) := by simp [map_mul]
        _ = Polynomial.aeval f (Polynomial.X * q) := by rw [mul_comm]
        _ = f * Polynomial.aeval f q := by simp [map_mul]
    exact congrArg (fun g : Module.End K V => g x) hc
  have hinv (q : Polynomial K) :
      ∀ x ∈ LinearMap.ker (Polynomial.aeval f q), f x ∈ LinearMap.ker (Polynomial.aeval f q) := by
    intro x hx
    rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp hx, map_zero]
  refine ⟨⟨?_, ?_⟩, hinv p₁, hinv p₂⟩
  · rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have h1 := congrArg (fun g : Module.End K V => g x) (congrArg (Polynomial.aeval f) huw)
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
      one_apply_eq_self] at h1
    rw [LinearMap.mem_ker.mp hx1, LinearMap.mem_ker.mp hx2, map_zero, map_zero, add_zero] at h1
    exact h1.symm
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨Polynomial.aeval f (w * p₂) x, ?_, Polynomial.aeval f (u * p₁) x, ?_, ?_⟩
    · rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
        show p₁ * (w * p₂) = w * (p₁ * p₂) by ring, map_mul, hann, mul_zero, LinearMap.zero_apply]
    · rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
        show p₂ * (u * p₁) = u * (p₁ * p₂) by ring, map_mul, hann, mul_zero, LinearMap.zero_apply]
    · have h1 := congrArg (fun g : Module.End K V => g x) (congrArg (Polynomial.aeval f) huw)
      simp only [map_add, map_one, LinearMap.add_apply, one_apply_eq_self] at h1
      rw [add_comm]
      exact h1

/-- **Primary-cyclic vector existence:** if `μ = p ^ e * h` (`p` irreducible, `e ≥ 1`, `h` a
unit) is a monic polynomial of degree `k` (`μ.coeff k = 1` and `μ.coeff j = 0` for `j > k`)
that divides every annihilating polynomial of `f`, then there exists `v` whose Krylov orbit
`v, f v, ..., f^{k-1} v` is linearly independent. -/
theorem exists_primary_cyclic_vector {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V]
    (f : Module.End K V) {μ p h : Polynomial K} {e k : ℕ}
    (hp : Irreducible p) (he : 1 ≤ e) (hh : IsUnit h)
    (hμ_eq : μ = p ^ e * h) (hμ_aeval : Polynomial.aeval f μ = 0)
    (hμ_min : ∀ q : Polynomial K, Polynomial.aeval f q = 0 → μ ∣ q)
    (hμ_top : μ.coeff k = 1) (hμ_hi : ∀ j, k < j → μ.coeff j = 0) :
    ∃ v : V, LinearIndependent K (fun i : Fin k => (f ^ i.val) v) := by
  classical
  have hμ_deg : μ.natDegree = k :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hμ_hi)
      (Polynomial.le_natDegree_of_ne_zero (hμ_top ▸ one_ne_zero))
  have hp_pos : 0 < p.natDegree := Irreducible.natDegree_pos hp
  have hpe_ne0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have hh_deg0 : h.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hh
  let q : Polynomial K := p ^ (e - 1)
  have hq_ne0 : q ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hq_lt : q.natDegree < k := by
    rw [← hμ_deg, hμ_eq, Polynomial.natDegree_mul hpe_ne0 hh.ne_zero, hh_deg0, add_zero,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp_pos
  have hq_aeval_ne : Polynomial.aeval f q ≠ 0 := fun h0 => by
    have hle := Polynomial.natDegree_le_of_dvd (hμ_min q h0) hq_ne0
    omega
  obtain ⟨v, hv⟩ : ∃ v : V, Polynomial.aeval f q v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq_aeval_ne (LinearMap.ext hall)
  refine ⟨v, Fintype.linearIndependent_iff.mpr fun α hα => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  let g : Polynomial K := ∑ i : Fin k, Polynomial.C (α i) * Polynomial.X ^ i.val
  have hg_ne0 : g ≠ 0 := fun h0 => by
    have hc := coeff_sum_C_mul_X_pow α i₀.val
    rw [show (∑ i : Fin k, Polynomial.C (α i) * Polynomial.X ^ i.val) = g from rfl,
      h0, Polynomial.coeff_zero, dite_eq_left i₀.isLt] at hc
    exact hi₀ hc.symm
  have hg_deg : g.natDegree < k := by
    rw [Polynomial.natDegree_lt_iff_degree_lt hg_ne0, Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_sum_C_mul_X_pow, dite_eq_right (by omega)]
  have hg_aeval : Polynomial.aeval f g v = 0 := by
    have h1 : Polynomial.aeval f g v = ∑ i : Fin k, α i • (f ^ i.val) v := by
      simp [g, map_sum, map_mul]
    rw [h1, hα]
  let g₀ : Polynomial K := EuclideanDomain.gcd g μ
  have hg₀_dvd_g : g₀ ∣ g := EuclideanDomain.gcd_dvd_left g μ
  have hg₀_dvd_μ : g₀ ∣ μ := EuclideanDomain.gcd_dvd_right g μ
  have hg₀_ne0 : g₀ ≠ 0 := fun h0 => hg_ne0 (zero_dvd_iff.mp (h0 ▸ hg₀_dvd_g))
  have hg₀_aeval : Polynomial.aeval f g₀ v = 0 := by
    have hclean : Polynomial.aeval f g₀ v =
        Polynomial.aeval f (EuclideanDomain.gcdA g μ) (Polynomial.aeval f g v) +
        Polynomial.aeval f (EuclideanDomain.gcdB g μ) (Polynomial.aeval f μ v) := by
      rw [show g₀ = EuclideanDomain.gcdA g μ * g + EuclideanDomain.gcdB g μ * μ by
        dsimp only [g₀]
        rw [EuclideanDomain.gcd_eq_gcd_ab g μ]
        ring]
      simp [map_add, map_mul]
    rw [hclean, hg_aeval, hμ_aeval, LinearMap.zero_apply, map_zero, map_zero, add_zero]
  obtain ⟨j, u₀, hg₀_eq, hp_ndvd_u₀⟩ := poly_pull_irred_pow hp g₀ hg₀_ne0
  have hu₀_dvd_h : u₀ ∣ h := by
    have hu₀_dvd_μ : u₀ ∣ p ^ e * h :=
      hμ_eq ▸ dvd_trans ⟨p ^ j, by rw [hg₀_eq]; ring⟩ hg₀_dvd_μ
    exact ((hp.coprime_iff_not_dvd.mpr hp_ndvd_u₀).symm.pow_right).dvd_of_dvd_mul_left hu₀_dvd_μ
  have hu₀_unit : IsUnit u₀ := isUnit_of_dvd_unit hu₀_dvd_h hh
  have hj_lt_e : j < e := by
    by_contra hj_ge
    have hpe_dvd_g₀ : p ^ e ∣ g₀ := hg₀_eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) u₀
    obtain ⟨hinv, hhinv⟩ := hh.exists_right_inv
    obtain ⟨r₀, hr₀⟩ := hpe_dvd_g₀
    have hμ_dvd_g₀ : μ ∣ g₀ := ⟨hinv * r₀, by
      rw [hμ_eq, hr₀]
      calc p ^ e * r₀ = p ^ e * (h * hinv) * r₀ := by rw [hhinv, mul_one]
        _ = p ^ e * h * (hinv * r₀) := by ring⟩
    have hle := Polynomial.natDegree_le_of_dvd (dvd_trans hμ_dvd_g₀ hg₀_dvd_g) hg_ne0
    omega
  obtain ⟨u₀inv, hu₀inv⟩ := hu₀_unit.exists_right_inv
  obtain ⟨w₀, hw₀⟩ := pow_dvd_pow p (show j ≤ e - 1 by omega)
  have hg₀_dvd_q : g₀ ∣ q := ⟨u₀inv * w₀, by
    calc q = p ^ j * w₀ := hw₀
      _ = p ^ j * (u₀ * u₀inv) * w₀ := by rw [hu₀inv, mul_one]
      _ = (p ^ j * u₀) * (u₀inv * w₀) := by ring
      _ = g₀ * (u₀inv * w₀) := by rw [← hg₀_eq]⟩
  obtain ⟨w₁, hw₁⟩ := hg₀_dvd_q
  apply hv
  rw [hw₁, mul_comm, map_mul, mul_apply_eq_comp, hg₀_aeval, map_zero]

/-- **Cyclic direct-summand splitting (Frobenius):** if `f` satisfies a monic degree-`k`
recurrence `(f ^ k) x = ∑ j, a j • (f ^ j) x` on all of `V` and `v` has linearly independent
Krylov orbit `v, f v, ..., f^{k-1} v`, then `V₁ = span {f^i v}` admits an `f`-invariant
complementary submodule `V₂`, and `f` acts on `V₁` as the companion matrix with last column `a`. -/
theorem exists_cyclic_invariant_compl {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) {k : ℕ} (a : Fin k → K)
    (hfk : ∀ x : V, (f ^ k) x = ∑ j : Fin k, a j • (f ^ j.val) x)
    {v : V} (hind : LinearIndependent K (fun i : Fin k => (f ^ i.val) v)) :
    ∃ (V₁ V₂ : Submodule K V) (b₁ : Module.Basis (Fin k) K V₁),
      IsCompl V₁ V₂ ∧
      (∀ x ∈ V₂, f x ∈ V₂) ∧
      (∀ j : Fin k,
        f (b₁ j).val =
          ∑ i : Fin k,
            (if j.val + 1 = k then a i else if i.val = j.val + 1 then 1 else 0) •
              (b₁ i).val) := by
  classical
  let V₁ : Submodule K V := Submodule.span K (Set.range fun i : Fin k => (f ^ i.val) v)
  let b₁ : Module.Basis (Fin k) K V₁ := Module.Basis.span hind
  have hb₁_val (i : Fin k) : (b₁ i).val = (f ^ i.val) v :=
    congrArg Subtype.val (Module.Basis.span_apply hind i)
  have hC₁ (j : Fin k) : f (b₁ j).val =
      ∑ i : Fin k,
        (if j.val + 1 = k then a i else if i.val = j.val + 1 then 1 else 0) •
          (b₁ i).val := by
    rw [hb₁_val j, ← mul_apply_eq_comp, ← pow_succ']
    by_cases hlast : j.val + 1 = k
    · rw [hlast, hfk v]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hb₁_val]
    · have hlt : j.val + 1 < k := by
        have := j.isLt
        omega
      rw [Finset.sum_eq_single (⟨j.val + 1, hlt⟩ : Fin k)]
      · simp [hlast, hb₁_val]
      · intro i _ hi
        simp [hlast, show i.val ≠ j.val + 1 from fun h => hi (Fin.ext h)]
      · simp
  obtain ⟨U₀, hU₀⟩ := Submodule.exists_isCompl V₁
  let φ₀ : V₁ →ₗ[K] K := b₁.constr K fun i => if i.val + 1 = k then (1 : K) else 0
  let φ : V →ₗ[K] K := φ₀.comp (V₁.projectionOnto U₀ hU₀)
  have hφ_b₁ (i : Fin k) : φ (b₁ i).val = if i.val + 1 = k then 1 else 0 := by
    have h1 : φ (b₁ i).val = φ₀ (b₁ i) := congrArg φ₀ (Submodule.projectionOnto_apply_left hU₀ _)
    rw [h1]
    simp only [φ₀, Module.Basis.constr_basis]
  let ψ : V →ₗ[K] (Fin k → K) := LinearMap.pi fun i : Fin k => φ.comp (f ^ i.val)
  let V₂ : Submodule K V := LinearMap.ker ψ
  have hV₂_mem (x : V) : x ∈ V₂ ↔ ∀ i : Fin k, φ ((f ^ i.val) x) = 0 := by
    simp [V₂, ψ, funext_iff]
  have hV₂_inv : ∀ x ∈ V₂, f x ∈ V₂ := by
    intro x hx
    rw [hV₂_mem] at hx ⊢
    intro i
    rw [← mul_apply_eq_comp, ← pow_succ]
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
        have := j.isLt
        omega
      | succ r ihr =>
        intro hr j hj
        by_cases hgt : k - r ≤ j.val
        · exact ihr (by omega) j hgt
        · have hφ0 : φ ((f ^ r) x) = 0 := (hV₂_mem x).mp hx2 ⟨r, by omega⟩
          rw [hx_eq, map_sum, map_sum] at hφ0
          rw [Finset.sum_eq_single j] at hφ0
          · have hjr : j.val + r = k - 1 := by omega
            rw [map_smul, map_smul, ← mul_apply_eq_comp, ← pow_add, Nat.add_comm r,
              ← hb₁_val ⟨j.val + r, by omega⟩, hφ_b₁] at hφ0
            simpa [show j.val + r + 1 = k by omega] using hφ0
          · intro i _ hij
            rw [map_smul, map_smul]
            by_cases hle : i.val ≤ j.val
            · have hir : i.val + r < k := by omega
              have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
              have hneqk : i.val + r + 1 ≠ k := by omega
              rw [← mul_apply_eq_comp, ← pow_add, Nat.add_comm r,
                ← hb₁_val ⟨i.val + r, hir⟩, hφ_b₁, ite_eq_right hneqk, smul_zero]
            · rw [ihr (by omega) i (by omega), zero_smul]
          · simp
    rw [hx_eq]
    exact Finset.sum_eq_zero fun j _ => by rw [hc_zero k le_rfl j (by omega), zero_smul]
  have hV : IsCompl V₁ V₂ := by
    refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
    have hV₁_dim : Module.finrank K V₁ = k :=
      (Module.finrank_eq_card_basis b₁).trans (Fintype.card_fin k)
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hrg : Module.finrank K (LinearMap.range ψ) ≤ k :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun K)
    have hfin_sup := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hV₁_dim] at hfin_sup
    have hle := Submodule.finrank_le (V₁ ⊔ V₂)
    change Module.finrank K (LinearMap.range ψ) + Module.finrank K V₂ = Module.finrank K V at hrn
    omega
  exact ⟨V₁, V₂, b₁, hV, hV₂_inv, hC₁⟩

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
        have : Nontrivial (Module.End K (Fin d → K)) := ⟨⟨1, 0, fun h => by
          have hv := congrFun (congrArg (fun g : Module.End K (Fin d → K) =>
            g (Pi.single ⟨0, hd_pos⟩ 1)) h) ⟨0, hd_pos⟩
          simp at hv⟩⟩
        exact minpoly.natDegree_pos hint
      have hμ_not_unit : ¬ IsUnit μ := fun hu => by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      obtain ⟨p, hp_irred, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hμ_not_unit hμ_ne0
      have hp_pos : 0 < p.natDegree := Irreducible.natDegree_pos hp_irred
      obtain ⟨e, h, hμ_eq, hp_ndvd_h⟩ := poly_pull_irred_pow hp_irred μ hμ_ne0
      have he_pos : 1 ≤ e := by
        by_contra he0
        have hez : e = 0 := by omega
        rw [hez, pow_zero, one_mul] at hμ_eq
        exact hp_ndvd_h (hμ_eq ▸ hp_dvd)
      have hpe_ne0 : p ^ e ≠ 0 := pow_ne_zero e hp_irred.ne_zero
      have hh_ne0 : h ≠ 0 := fun hh0 => hμ_ne0 (by rw [hμ_eq, hh0, mul_zero])
      by_cases hh_pos : 0 < h.natDegree
      · have hcop : IsCoprime (p ^ e) h :=
          (hp_irred.coprime_iff_not_dvd.mpr hp_ndvd_h).pow_left
        obtain ⟨hV, hV₁_inv, hV₂_inv⟩ :=
          isCompl_ker_aeval_of_isCoprime f hcop (hμ_eq ▸ hμ_aeval)
        let V₁ := LinearMap.ker (Polynomial.aeval f (p ^ e))
        let V₂ := LinearMap.ker (Polynomial.aeval f h)
        have hker_ne (q₁ q₂ : Polynomial K) (hprod : q₁ * q₂ = μ) (hq₂_ne : q₂ ≠ 0)
            (hq₂_lt : q₂.natDegree < μ.natDegree) :
            LinearMap.ker (Polynomial.aeval f q₁) ≠ ⊥ := by
          have hne : Polynomial.aeval f q₂ ≠ 0 := fun h0 => by
            have hdvd : μ ∣ q₂ := minpoly.dvd K f h0
            have hle := Polynomial.natDegree_le_of_dvd hdvd hq₂_ne
            omega
          obtain ⟨x, hx⟩ : ∃ x, Polynomial.aeval f q₂ x ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hne (LinearMap.ext hall)
          intro hbot
          have hmem : Polynomial.aeval f q₂ x ∈ LinearMap.ker (Polynomial.aeval f q₁) := by
            rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul, hprod, hμ_aeval,
              LinearMap.zero_apply]
          rw [hbot, Submodule.mem_bot] at hmem
          exact hx hmem
        have hV₁_ne : V₁ ≠ ⊥ := hker_ne (p ^ e) h hμ_eq.symm hh_ne0 (by
          rw [hμ_eq, Polynomial.natDegree_mul hpe_ne0 hh_ne0, Polynomial.natDegree_pow]
          have : 1 ≤ e * p.natDegree := Nat.mul_pos he_pos hp_pos
          omega)
        have hV₂_ne : V₂ ≠ ⊥ := hker_ne h (p ^ e) (by rw [mul_comm, hμ_eq]) hpe_ne0 (by
          rw [hμ_eq, Polynomial.natDegree_mul hpe_ne0 hh_ne0]
          omega)
        set d₁ := Module.finrank K V₁
        set d₂ := Module.finrank K V₂
        have hd_sum : d₁ + d₂ = d := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hV
        have hd₁_pos : 0 < d₁ :=
          Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hV₁_ne)
        have hd₂_pos : 0 < d₂ :=
          Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hV₂_ne)
        let b₁ := Module.finBasis K V₁
        let b₂ := Module.finBasis K V₂
        exact (rank_pencil_eye_of_invariant_split hV b₁ b₂
          (mulVecLin_eq_sum_basis_of_invariant hV₁_inv b₁)
          (mulVecLin_eq_sum_basis_of_invariant hV₂_inv b₂)
          (ih d₁ (by omega) _) (ih d₂ (by omega) _)).mono (by rw [← hd_sum]; exact hf_add d₁ d₂)
      · have hh_deg0 : h.natDegree = 0 := by omega
        have hh_unit : IsUnit h := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hh_deg0]
          have hc0 : h.coeff 0 ≠ 0 := fun h0 => hh_ne0 (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hh_deg0, h0, map_zero])
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
        set k := μ.natDegree
        have hk_pos : 0 < k := hμ_deg_pos
        obtain ⟨v, hv⟩ := exists_primary_cyclic_vector f hp_irred he_pos hh_unit hμ_eq hμ_aeval
          (fun q => minpoly.dvd K f) hμ_monic.coeff_natDegree
          (fun _ hj => Polynomial.coeff_eq_zero_of_natDegree_lt hj)
        have hfk (x : Fin d → K) : (f ^ k) x = ∑ j : Fin k, (-μ.coeff j.val) • (f ^ j.val) x := by
          have hμ_sum : μ = Polynomial.X ^ k +
              ∑ j : Fin k, Polynomial.C (μ.coeff j.val) * Polynomial.X ^ j.val := by
            ext m
            rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_sum_C_mul_X_pow]
            rcases lt_trichotomy m k with hlt | rfl | hgt
            · simp [ne_of_lt hlt, hlt]
            · rw [ite_eq_left rfl, dite_eq_right (lt_irrefl k), add_zero]
              exact hμ_monic.coeff_natDegree
            · rw [ite_eq_right (ne_of_gt hgt), dite_eq_right (not_lt.mpr (le_of_lt hgt)), add_zero]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
          have h0 := congrArg (fun r : Polynomial K => Polynomial.aeval f r x) hμ_sum
          rw [hμ_aeval, LinearMap.zero_apply] at h0
          simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C,
            LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp,
            Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self] at h0
          rw [eq_neg_of_add_eq_zero_left h0.symm, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => (neg_smul _ _).symm
        obtain ⟨V₁, V₂, b₁, hV, hV₂_inv, hC₁⟩ :=
          exists_cyclic_invariant_compl f (fun i => -μ.coeff i.val) hfk hv
        set d₂ := Module.finrank K V₂
        have hd_sum : k + d₂ = d := by
          have h := Submodule.finrank_add_eq_of_isCompl hV
          rw [(Module.finrank_eq_card_basis b₁).trans (Fintype.card_fin k),
            Module.finrank_fin_fun] at h
          exact h
        let b₂ := Module.finBasis K V₂
        exact (rank_pencil_eye_of_invariant_split hV b₁ b₂ hC₁
          (mulVecLin_eq_sum_basis_of_invariant hV₂_inv b₂)
          (hcomp k fun i => -μ.coeff i.val)
          (ih d₂ (by omega) _)).mono (by rw [← hd_sum]; exact hf_add k d₂)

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

private theorem polyPencilMat_mulVec_C {K : Type*} [Field K] {M N : ℕ}
    (A B : Matrix (Fin M) (Fin N) K) (u : Fin N → K) :
    (polyPencilMat A B).mulVec (fun j => Polynomial.C (u j)) =
      fun i => Polynomial.C (A.mulVec u i) - Polynomial.X * Polynomial.C (B.mulVec u i) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, polyPencilMat, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, map_sum, map_mul,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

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
      rw [hιv j]
      ring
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
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, ← h0, h j, map_zero]
    rfl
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

private theorem exists_pencil_right_ker_shift {K : Type*} [Field K] {M N ε : ℕ}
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
        s ⟨m.val, by omega⟩ (A₂₂ x) -
          s ⟨m.val + 1, by omega⟩ (B₂₂ x) =
          g ⟨m.val + 1, by omega⟩ x -
          f ⟨m.val, by omega⟩ x := by
  classical
  by_cases hε1 : ε = 1
  · exact ⟨fun _ => 0, fun m => absurd m.isLt (by omega)⟩
  · have hε2 : 2 ≤ ε := by omega
    let Ψ : (Fin (ε - 1) → V20) →ₗ[K] (Fin ε → W20) :=
      LinearMap.pi fun j : Fin ε =>
        (if h1 : j.val < ε - 1 then A₂₂.comp (LinearMap.proj ⟨j.val, h1⟩) else 0) -
        (if h2 : 0 < j.val then B₂₂.comp (LinearMap.proj ⟨j.val - 1, by omega⟩) else 0)
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      let xPoly : Fin N → Polynomial K := fun i =>
        ∑ m : Fin (ε - 1), Polynomial.C ((u m).val i) * Polynomial.X ^ m.val
      have hxPoly_coeff (i : Fin N) (k : ℕ) :
          (xPoly i).coeff k = if hk : k < ε - 1 then (u ⟨k, hk⟩).val i else 0 :=
        coeff_sum_C_mul_X_pow (fun m : Fin (ε - 1) => (u m).val i) k
      let q : Fin ε → Polynomial K := fun j =>
        (∑ m : Fin (ε - 1), Polynomial.C (f j (u m)) * Polynomial.X ^ m.val) -
        Polynomial.X * (∑ m : Fin (ε - 1), Polynomial.C (g j (u m)) * Polynomial.X ^ m.val)
      have hq_coeff (j : Fin ε) (k : ℕ) :
          (q j).coeff k =
            (if h1 : k < ε - 1 then f j (u ⟨k, h1⟩) else 0) -
            (if h2 : 0 < k ∧ k - 1 < ε - 1 then g j (u ⟨k - 1, h2.right⟩) else 0) := by
        rw [Polynomial.coeff_sub, coeff_sum_C_mul_X_pow]
        congr 1
        rcases k with _ | k
        · simp
        · rw [Polynomial.coeff_X_mul, coeff_sum_C_mul_X_pow]
          simp only [Nat.succ_pos, Nat.add_sub_cancel, true_and]
      have hq_zero (j : Fin ε) (k : ℕ) (hk : ε ≤ k) : (q j).coeff k = 0 := by
        rw [hq_coeff, dite_eq_right (by omega), dite_eq_right (by omega), sub_self]
      have hAx_eq : (polyPencilMat A B).mulVec xPoly =
          fun i => ∑ j : Fin ε, q j * Polynomial.C (wVec j i) := by
        funext i
        ext k
        rw [polyPencilMat_mulVec_coeff]
        have hrhs : (∑ j : Fin ε, q j * Polynomial.C (wVec j i)).coeff k =
            ∑ j : Fin ε, (q j).coeff k * wVec j i := by
          change Polynomial.lcoeff K k _ = _
          simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_mul_C]
        rw [hrhs]
        have hcol (t : ℕ) : (fun l => (xPoly l).coeff t) =
            if ht : t < ε - 1 then (u ⟨t, ht⟩).val else 0 := by
          funext l
          rw [hxPoly_coeff]
          split_ifs <;> rfl
        have hterm (X : Matrix (Fin M) (Fin N) K) (X₂₂ : V20 →ₗ[K] W20)
            (hfn : Fin ε → (V20 →ₗ[K] K))
            (hX : ∀ x : V20, X.mulVecLin x.val = (X₂₂ x).val + ∑ j : Fin ε, hfn j x • wVec j)
            (t : ℕ) :
            X.mulVec (fun l => (xPoly l).coeff t) i =
              (if ht : t < ε - 1 then (X₂₂ (u ⟨t, ht⟩)).val i else 0) +
              ∑ j : Fin ε, (if ht : t < ε - 1 then hfn j (u ⟨t, ht⟩) else 0) * wVec j i := by
          rw [hcol t]
          by_cases ht : t < ε - 1
          · rw [dite_eq_left ht, dite_eq_left ht]
            have hd := congrFun (hX (u ⟨t, ht⟩)) i
            simp only [Matrix.mulVecLin_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul] at hd
            rw [hd]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by rw [dite_eq_left ht]
          · simp [ht, Matrix.mulVec_zero]
        rw [hterm A A₂₂ f hA_decomp k]
        by_cases hk : k < ε
        · have hv0 : (if h1 : k < ε - 1 then (A₂₂ (u ⟨k, h1⟩)).val i else 0) -
              (if h2 : 0 < k then (B₂₂ (u ⟨k - 1, by omega⟩)).val i else 0) = 0 := by
            have h := congrFun (congrArg Subtype.val (congrFun hu ⟨k, hk⟩)) i
            simp only [Ψ, LinearMap.pi_apply, LinearMap.sub_apply, Submodule.coe_sub,
              ZeroMemClass.coe_zero, Pi.sub_apply, Pi.zero_apply] at h
            convert h using 2 <;> split_ifs <;> rfl
          have htermB : (if k = 0 then 0 else B.mulVec (fun l => (xPoly l).coeff (k - 1)) i) =
              (if h2 : 0 < k then (B₂₂ (u ⟨k - 1, by omega⟩)).val i else 0) +
              ∑ j : Fin ε,
                (if h2 : 0 < k ∧ k - 1 < ε - 1 then g j (u ⟨k - 1, h2.right⟩) else 0) *
                  wVec j i := by
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · simp
            · rw [ite_eq_right (by omega), hterm B B₂₂ g hB_decomp (k - 1), dite_eq_left hkpos,
                dite_eq_left (by omega)]
              congr 1
              exact Finset.sum_congr rfl fun j _ => by simp [hkpos, show k - 1 < ε - 1 by omega]
          rw [htermB]
          simp_rw [hq_coeff, sub_mul, Finset.sum_sub_distrib]
          linear_combination hv0
        · rw [ite_eq_right (by omega), hterm B B₂₂ g hB_decomp (k - 1)]
          simp only [show ¬ k < ε - 1 by omega, show ¬ k - 1 < ε - 1 by omega, ↓reduceDIte,
            zero_mul, Finset.sum_const_zero, add_zero, sub_self]
          exact (Finset.sum_eq_zero fun j _ => by rw [hq_zero j k (not_lt.mp hk), zero_mul]).symm
      let Ppoly : Polynomial K := ∑ j : Fin ε, Polynomial.X ^ (ε - 1 - j.val) * q j
      have hP_zero (t : ℕ) (ht : 2 * ε ≤ t) : Ppoly.coeff t = 0 := by
        change Polynomial.lcoeff K t Ppoly = 0
        simp only [Ppoly, map_sum, Polynomial.lcoeff_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [show t = (t - (ε - 1 - j.val)) + (ε - 1 - j.val) by omega, Polynomial.coeff_X_pow_mul]
        exact hq_zero j _ (by omega)
      let yEps : Polynomial K :=
        ∑ t : Fin ε, Polynomial.C (Ppoly.coeff t.val) * Polynomial.X ^ t.val
      let y0 : Polynomial K :=
        - ∑ t : Fin ε, Polynomial.C (Ppoly.coeff (ε + t.val)) * Polynomial.X ^ t.val
      have hyEps_coeff (t : ℕ) : yEps.coeff t = if t < ε then Ppoly.coeff t else 0 := by
        rw [coeff_sum_C_mul_X_pow]
        split_ifs <;> rfl
      have hy0_coeff (t : ℕ) : y0.coeff t = if t < ε then -Ppoly.coeff (ε + t) else 0 := by
        rw [Polynomial.coeff_neg, coeff_sum_C_mul_X_pow]
        split_ifs <;> simp
      have hP_split : Polynomial.X ^ ε * y0 + Ppoly = yEps := by
        ext t
        rw [Polynomial.coeff_add, hyEps_coeff]
        by_cases ht : t < ε
        · rw [ite_eq_left ht, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), zero_add]
        · rw [ite_eq_right ht, show t = (t - ε) + ε by omega, Polynomial.coeff_X_pow_mul, hy0_coeff]
          by_cases ht2 : t - ε < ε
          · simp [ht2, show ε + (t - ε) = t - ε + ε by omega]
          · rw [ite_eq_right ht2, zero_add]
            exact hP_zero (t - ε + ε) (by omega)
      let yPoly : ℕ → Polynomial K := fun k =>
        Polynomial.X ^ k * y0 +
          ∑ j : Fin ε, if j.val < k then Polynomial.X ^ (k - 1 - j.val) * q j else 0
      have hyPoly_step (j : Fin ε) : yPoly (j.val + 1) - Polynomial.X * yPoly j.val = q j := by
        dsimp only [yPoly]
        rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum, add_sub_add_left_eq_sub,
          ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · simp
        · intro r _ hne
          by_cases hr : r.val < j.val
          · simp only [hr, show r.val < j.val + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
              ← mul_assoc, ← pow_succ', show j.val - 1 - r.val + 1 = j.val - r.val by omega,
              sub_self]
          · have hnot : ¬ r.val < j.val + 1 := by
              have : r.val ≠ j.val := fun h => hne (Fin.ext h)
              omega
            simp [hr, hnot]
        · simp
      have hyPoly_zero (k : ℕ) (hk : k ≤ ε) (m : ℕ) (hm : ε ≤ m) : (yPoly k).coeff m = 0 := by
        have hident : Polynomial.X ^ (ε - k) * yPoly k =
            yEps - ∑ j : Fin ε, if k ≤ j.val then Polynomial.X ^ (ε - 1 - j.val) * q j else 0 := by
          rw [← hP_split]
          dsimp only [yPoly, Ppoly]
          rw [mul_add, ← mul_assoc, ← pow_add, show ε - k + k = ε by omega, Finset.mul_sum,
            add_sub_assoc]
          congr 1
          rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val < k
          · simp only [hj, show ¬ k ≤ j.val by omega, ↓reduceIte, add_zero, ← mul_assoc,
              ← pow_add, show ε - k + (k - 1 - j.val) = ε - 1 - j.val by omega]
          · simp [hj, show k ≤ j.val by omega]
        rw [← Polynomial.coeff_X_pow_mul (yPoly k) (ε - k) m, hident, Polynomial.coeff_sub,
          hyEps_coeff, ite_eq_right (by omega), zero_sub, neg_eq_zero]
        change Polynomial.lcoeff K (m + (ε - k)) _ = 0
        simp only [map_sum, Polynomial.lcoeff_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : k ≤ j.val
        · rw [ite_eq_left hj,
            show m + (ε - k) = (m + (j.val - k) + 1) + (ε - 1 - j.val) by omega,
            Polynomial.coeff_X_pow_mul]
          exact hq_zero j _ (by omega)
        · simp [hj]
      let yVec : Fin N → Polynomial K :=
        ∑ k : Fin (ε + 1), yPoly k.val • fun i => Polynomial.C (vVec k.val i)
      have hyVec_apply (i : Fin N) :
          yVec i = ∑ r : Fin (ε + 1), yPoly r.val * Polynomial.C (vVec r.val i) := by
        simp [yVec]
      have hAy_eq : (polyPencilMat A B).mulVec yVec =
          fun i => ∑ j : Fin ε, q j * Polynomial.C (wVec j i) := by
        change (polyPencilMat A B).mulVecLin yVec = _
        rw [map_sum]
        simp_rw [map_smul, Matrix.mulVecLin_apply, polyPencilMat_mulVec_C]
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have h0 : A.mulVec (vVec 0) i = 0 := congrFun hAv0 i
        have hlast : B.mulVec (vVec ε) i = 0 := congrFun hBv_top i
        simp only [Fin.val_zero, h0, map_zero, mul_zero, zero_add, Fin.val_succ, Fin.val_last,
          hlast, add_zero, Fin.val_castSucc, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show A.mulVec (vVec (j.val + 1)) i = wVec j i from congrFun (hwVec_A j) i,
          show B.mulVec (vVec j.val) i = wVec j i from congrFun (hwVec_B j) i, ← hyPoly_step j]
        ring
      have hz_ker : (polyPencilMat A B).mulVec (xPoly - yVec) = 0 := by
        rw [Matrix.mulVec_sub, hAx_eq, hAy_eq, sub_self]
      have hz_lt (i : Fin N) (k : ℕ) (hk : ε ≤ k) : ((xPoly - yVec) i).coeff k = 0 := by
        rw [Pi.sub_apply, Polynomial.coeff_sub, hxPoly_coeff, dite_eq_right (by omega), zero_sub,
          neg_eq_zero, hyVec_apply]
        change Polynomial.lcoeff K k _ = 0
        simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_mul_C]
        exact Finset.sum_eq_zero fun r _ => by
          rw [hyPoly_zero r.val (by omega) k hk, zero_mul]
      have hz0 : xPoly - yVec = 0 := hv_zero_of_lt (xPoly - yVec) hz_lt hz_ker
      funext m
      apply Subtype.ext
      have hm_eq : (u m).val = ∑ k : Fin (ε + 1), (yPoly k.val).coeff m.val • vVec k.val := by
        funext i
        have hxy : xPoly i = yVec i := sub_eq_zero.mp (congrFun hz0 i)
        have hc := congrArg (fun p : Polynomial K => p.coeff m.val) hxy
        rw [hxPoly_coeff, dite_eq_left m.isLt, hyVec_apply] at hc
        rw [hc]
        change Polynomial.lcoeff K m.val _ = _
        simp [map_sum, Polynomial.coeff_mul_C]
      have hbot : (u m).val ∈
          Submodule.span K (Set.range fun k : Fin (ε + 1) => vVec k.val) ⊓ V20 :=
        ⟨hm_eq ▸ Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), (u m).property⟩
      rwa [hV0_inf, Submodule.mem_bot] at hbot
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective Ψ
      (LinearMap.ker_eq_bot.mpr hΨ_inj)
    let Λ : (Fin (ε - 1) → V20) →ₗ[K] K :=
      ∑ m : Fin (ε - 1),
        (g ⟨m.val + 1, by omega⟩ - f ⟨m.val, by omega⟩).comp (LinearMap.proj m)
    let s : Fin ε → (W20 →ₗ[K] K) := fun j =>
      (Λ.comp L).comp (LinearMap.single K (fun _ : Fin ε => W20) j)
    refine ⟨s, fun m x => ?_⟩
    have hΨ_single : Ψ (Pi.single m x) =
        Pi.single (⟨m.val, by omega⟩ : Fin ε) (A₂₂ x) -
        Pi.single (⟨m.val + 1, by omega⟩ : Fin ε) (B₂₂ x) := by
      funext j
      simp only [Ψ, LinearMap.pi_apply, LinearMap.sub_apply, Pi.sub_apply]
      congr 1
      · by_cases h1 : j.val < ε - 1
        · rw [dite_eq_left h1, LinearMap.comp_apply, LinearMap.proj_apply]
          by_cases hj : j.val = m.val
          · rw [show (⟨j.val, h1⟩ : Fin (ε - 1)) = m from Fin.ext hj,
              show j = ⟨m.val, by omega⟩ from Fin.ext hj,
              Pi.single_eq_same, Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne (fun h => hj (congrArg Fin.val h)),
              Pi.single_eq_of_ne (fun h => hj (congrArg Fin.val h)), map_zero]
        · rw [dite_eq_right h1, LinearMap.zero_apply,
            Pi.single_eq_of_ne fun h => h1 (by
              have hval : j.val = m.val := congrArg Fin.val h
              omega)]
      · by_cases h2 : 0 < j.val
        · rw [dite_eq_left h2, LinearMap.comp_apply, LinearMap.proj_apply]
          by_cases hj : j.val = m.val + 1
          · rw [show (⟨j.val - 1, by omega⟩ : Fin (ε - 1)) = m from
                Fin.ext (by
                  dsimp only
                  omega),
              show j = ⟨m.val + 1, by omega⟩ from Fin.ext hj,
              Pi.single_eq_same, Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne (fun h => hj (by
                have hval : j.val - 1 = m.val := congrArg Fin.val h
                omega)),
              Pi.single_eq_of_ne (fun h => hj (congrArg Fin.val h)), map_zero]
        · rw [dite_eq_right h2, LinearMap.zero_apply,
            Pi.single_eq_of_ne fun h => h2 (by
              have hval : j.val = m.val + 1 := congrArg Fin.val h
              omega)]
    have hs_eval : (Λ.comp L) (Ψ (Pi.single m x)) = Λ (Pi.single m x) := by
      change Λ ((L.comp Ψ) (Pi.single m x)) = _
      rw [hL, LinearMap.id_apply]
    have hΛ_eval : Λ (Pi.single m x) =
        g ⟨m.val + 1, by omega⟩ x - f ⟨m.val, by omega⟩ x := by
      simp only [Λ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.sub_apply]
      rw [Finset.sum_eq_single m]
      · simp
      · intro r _ hr
        simp [Pi.single_eq_of_ne hr]
      · simp
    rw [hΨ_single, map_sub] at hs_eval
    simpa [s, LinearMap.single_apply] using hs_eval.trans hΛ_eval

private theorem shear_compl_injective_and_isCompl {K : Type*} [Field K] {E : Type*}
    [AddCommGroup E] [Module K E] {U₁ U₂ : Submodule K E} (hU : IsCompl U₁ U₂)
    (φ : U₂ →ₗ[K] E) (hφ : ∀ x : U₂, x.val - φ x ∈ U₁) :
    Function.Injective φ ∧ IsCompl U₁ (LinearMap.range φ) := by
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx_mem : x.val ∈ U₁ := by
      have h0 := hφ x
      rwa [hx, sub_zero] at h0
    have hmem : x.val ∈ U₁ ⊓ U₂ := ⟨hx_mem, x.property⟩
    rw [hU.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  refine ⟨hinj, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro z hz₁ ⟨x, rfl⟩
    have hx_mem : x.val ∈ U₁ := by
      have h := Submodule.add_mem U₁ hz₁ (hφ x)
      rwa [add_sub_cancel] at h
    have hmem : x.val ∈ U₁ ⊓ U₂ := ⟨hx_mem, x.property⟩
    rw [hU.inf_eq_bot, Submodule.mem_bot] at hmem
    rw [show x = 0 from Subtype.ext hmem, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    have htop : z ∈ U₁ ⊔ U₂ := hU.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp htop
    have hEq : u₁ + u₂ = (u₁ + (u₂ - φ ⟨u₂, hu₂⟩)) + φ ⟨u₂, hu₂⟩ := by abel
    rw [hEq]
    exact Submodule.add_mem_sup (Submodule.add_mem U₁ hu₁ (hφ ⟨u₂, hu₂⟩)) ⟨⟨u₂, hu₂⟩, rfl⟩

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
  have hexP : ∃ d : ℕ, P d :=
    hker.elim fun v ⟨hvne, hvker⟩ => ⟨polyVecDeg v, v, hvne, hvker, le_rfl⟩
  let ε := Nat.find hexP
  obtain ⟨v, hv_ne, hv_ker, hv_deg_le⟩ := Nat.find_spec hexP
  have hv_min (w : Fin N → Polynomial K) (hwne : w ≠ 0)
      (hwker : (polyPencilMat A B).mulVec w = 0) : ε ≤ polyVecDeg w :=
    by_contra fun hlt => Nat.find_min hexP (not_le.mp hlt) ⟨w, hwne, hwker, le_rfl⟩
  have hv_deg : polyVecDeg v = ε := le_antisymm hv_deg_le (hv_min v hv_ne hv_ker)
  let vVec : ℕ → (Fin N → K) := fun k j => (v j).coeff k
  have hvVec_gt (k : ℕ) (hk : ε < k) : vVec k = 0 :=
    funext fun j => coeff_eq_zero_of_polyVecDeg_lt (by omega) j
  have hvVec_top_ne : vVec ε ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_coeff_polyVecDeg_ne_zero hv_ne
    rw [hv_deg] at hj
    exact fun hz => hj (congrFun hz j)
  have hAv0 : A.mulVecLin (vVec 0) = 0 := by
    funext i
    have h0 := congrArg (fun p : Polynomial K => p.coeff 0) (congrFun hv_ker i)
    rw [polyPencilMat_mulVec_coeff] at h0
    simpa [Matrix.mulVecLin_apply, vVec] using h0
  have hAv_succ (k : ℕ) : A.mulVecLin (vVec (k + 1)) = B.mulVecLin (vVec k) := by
    funext i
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
    have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero fun h =>
      hv0_ne (funext fun j => Fin.elim0 (h ▸ j))
    let V₁ : Submodule K (Fin N → K) := K ∙ vVec 0
    obtain ⟨V₂, hV⟩ := Submodule.exists_isCompl V₁
    have hV₂_dim : Module.finrank K V₂ = N - 1 := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hV
      rw [finrank_span_singleton hv0_ne, Module.finrank_fin_fun] at h1
      omega
    let bV₂ : Module.Basis (Fin (N - 1)) K V₂ :=
      (Module.finBasis K V₂).reindex (finCongr hV₂_dim)
    let incl : (Fin (N - 1) → K) →ₗ[K] (Fin N → K) :=
      V₂.subtype.comp bV₂.equivFun.symm.toLinearMap
    let proj : (Fin N → K) →ₗ[K] (Fin (N - 1) → K) :=
      bV₂.equivFun.toLinearMap.comp (V₂.projectionOnto V₁ hV.symm)
    let Q : Matrix (Fin N) (Fin (N - 1)) K := LinearMap.toMatrix' incl
    let Pmat : Matrix (Fin (N - 1)) (Fin N) K := LinearMap.toMatrix' proj
    have hfact (X : Matrix (Fin M) (Fin N) K) (hX0 : X.mulVecLin (vVec 0) = 0) :
        X = (1 : Matrix (Fin M) (Fin M) K) * (X * Q) * Pmat := by
      have hlin : X.mulVecLin = (X * Q * Pmat).mulVecLin := by
        refine LinearMap.ext fun x => ?_
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ :=
          Submodule.mem_sup.mp (hV.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ V₁ ⊔ V₂)
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
        simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.mulVecLin_toMatrix',
          Q, Pmat, map_add, map_smul, hX0, smul_zero, zero_add]
        have hp1 : proj (vVec 0) = 0 := by
          simp [proj, Submodule.projectionOnto_apply_right hV.symm
            ⟨vVec 0, Submodule.mem_span_singleton_self _⟩]
        have hp2 : incl (proj u₂) = u₂ := by
          simp only [incl, proj, LinearMap.comp_apply, Submodule.coe_subtype,
            LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
          exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hV.symm ⟨u₂, hu₂⟩)
        rw [hp1, map_zero, map_zero, smul_zero, zero_add, hp2]
      rw [Matrix.one_mul]
      ext i j
      have h := congrFun (congrArg (fun g => g (Pi.single j 1)) hlin) i
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
        Matrix.col_apply] using h
    rw [hfact A hAv0, hfact B hBv0]
    have hle_g : gBound M (N - 1) ≤ gBound M N := by
      rw [show N = (N - 1) + 1 by omega]
      exact hg_mono_right M (N - 1)
    exact (rank_pencil_mul 1 Pmat (hIH M (N - 1) (by omega) (A * Q) (B * Q))).mono hle_g
  · have hv_zero_of_lt (w : Fin N → Polynomial K)
        (hcoeff : ∀ j : Fin N, ∀ k : ℕ, ε ≤ k → (w j).coeff k = 0)
        (hwker : (polyPencilMat A B).mulVec w = 0) : w = 0 := by
      by_contra hne
      have hle : polyVecDeg w ≤ ε - 1 :=
        polyVecDeg_le_of_coeff_zero fun j k hk => hcoeff j k (by omega)
      have hge := hv_min w hne hwker
      omega
    let wVec : Fin ε → (Fin M → K) := fun j => B.mulVecLin (vVec j.val)
    have hwVec_A (j : Fin ε) : A.mulVecLin (vVec (j.val + 1)) = wVec j := hAv_succ j.val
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
      have hrPoly_coeff (j : Fin ε) (i : Fin N) (k : ℕ) :
          (rPoly j i).coeff k = if k < ε - j.val then vVec (j.val + 1 + k) i else 0 := by
        rw [coeff_sum_C_mul_X_pow]
        split_ifs <;> rfl
      have hrPoly_eq (j : Fin ε) :
          (polyPencilMat A B).mulVec (rPoly j) = fun i => Polynomial.C (wVec j i) := by
        funext i
        ext k
        rw [polyPencilMat_mulVec_coeff]
        have hcol (m : ℕ) : (fun l => (rPoly j l).coeff m) =
            if m < ε - j.val then vVec (j.val + 1 + m) else 0 := by
          funext l
          rw [hrPoly_coeff]
          split_ifs <;> rfl
        rcases k with _ | k
        · rw [ite_eq_left rfl, sub_zero, Polynomial.coeff_C_zero, hcol 0,
            ite_eq_left (by omega), Nat.add_zero]
          exact congrFun (hwVec_A j) i
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            Polynomial.coeff_C_succ, hcol]
          by_cases h1 : k + 1 < ε - j.val
          · rw [ite_eq_left h1, ite_eq_left (by omega),
              show j.val + 1 + (k + 1) = j.val + 1 + k + 1 by omega]
            exact sub_eq_zero.mpr (congrFun (hAv_succ (j.val + 1 + k)) i)
          · by_cases h0 : k < ε - j.val
            · rw [ite_eq_right h1, ite_eq_left h0, Matrix.mulVec_zero, Pi.zero_apply, zero_sub,
                neg_eq_zero, show j.val + 1 + k = ε by omega]
              exact congrFun hBv_top i
            · simp [h1, h0, Matrix.mulVec_zero]
      let p : Fin N → Polynomial K := ∑ j : Fin ε, Polynomial.C (c j) • rPoly j
      have hp_coeff (i : Fin N) (k : ℕ) :
          (p i).coeff k = ∑ j : Fin ε, c j * (rPoly j i).coeff k := by
        rw [show p i = ∑ j : Fin ε, Polynomial.C (c j) * rPoly j i by simp [p]]
        change Polynomial.lcoeff K k _ = _
        simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
      have hp_lt (i : Fin N) (k : ℕ) (hk : ε ≤ k) : (p i).coeff k = 0 := by
        rw [hp_coeff]
        exact Finset.sum_eq_zero fun j _ => by rw [hrPoly_coeff, ite_eq_right (by omega), mul_zero]
      have hp_ker : (polyPencilMat A B).mulVec p = 0 := by
        change (polyPencilMat A B).mulVecLin p = 0
        rw [map_sum]
        funext i
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
          hrPoly_eq, Pi.zero_apply]
        have hci : ∑ j : Fin ε, c j * wVec j i = 0 := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcsum i
        rw [show (∑ j : Fin ε, Polynomial.C (c j) * Polynomial.C (wVec j i)) =
            Polynomial.C (∑ j : Fin ε, c j * wVec j i) by simp [map_sum, map_mul], hci, map_zero]
      have hp0 : p = 0 := hv_zero_of_lt p hp_lt hp_ker
      apply smul_ne_zero hcj0 hvVec_top_ne
      funext i
      have h0 : (p i).coeff (ε - 1 - j₀.val) = 0 := by
        rw [congrFun hp0 i, Pi.zero_apply, Polynomial.coeff_zero]
      rw [hp_coeff, Finset.sum_eq_single j₀] at h0
      · rw [hrPoly_coeff, ite_eq_left (by omega),
          show j₀.val + 1 + (ε - 1 - j₀.val) = ε by omega] at h0
        exact h0
      · intro j _ hne_j
        by_cases hjlt : j.val < j₀.val
        · have hcj : c j = 0 := by_contra fun hnj => by
            have hle : j₀.val ≤ j.val :=
              Finset.min'_le S_nz j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnj⟩)
            omega
          simp [hcj]
        · have hneq : j.val ≠ j₀.val := fun h => hne_j (Fin.ext h)
          rw [hrPoly_coeff, ite_eq_right (by omega), mul_zero]
      · simp
    let vVecFin : Fin (ε + 1) → (Fin N → K) := fun k => vVec k.val
    have hv_ind : LinearIndependent K vVecFin := by
      rw [Fintype.linearIndependent_iff]
      intro c hcsum
      have hBsum : ∑ j : Fin ε, c j.castSucc • wVec j = 0 := by
        have hB := congrArg B.mulVecLin hcsum
        rw [map_sum, map_zero, Fin.sum_univ_castSucc] at hB
        simpa [map_smul, vVecFin, hBv_top, wVec] using hB
      have hc_lt : ∀ j : Fin ε, c j.castSucc = 0 :=
        Fintype.linearIndependent_iff.mp hw_ind (fun j => c j.castSucc) hBsum
      have hlast : c (Fin.last ε) • vVec ε = 0 := by
        rw [Fin.sum_univ_castSucc] at hcsum
        have hzero : ∑ j : Fin ε, c j.castSucc • vVecFin j.castSucc = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hc_lt j, zero_smul]
        rwa [hzero, zero_add] at hcsum
      exact Fin.lastCases ((smul_eq_zero.mp hlast).resolve_right hvVec_top_ne) hc_lt
    let V₁ : Submodule K (Fin N → K) := Submodule.span K (Set.range vVecFin)
    let W₁ : Submodule K (Fin M → K) := Submodule.span K (Set.range wVec)
    let bV₁ : Module.Basis (Fin (ε + 1)) K V₁ := Module.Basis.span hv_ind
    let bW₁ : Module.Basis (Fin ε) K W₁ := Module.Basis.span hw_ind
    have hbV₁_val (k : Fin (ε + 1)) : (bV₁ k).val = vVec k.val :=
      congrArg Subtype.val (Module.Basis.span_apply hv_ind k)
    have hbW₁_val (j : Fin ε) : (bW₁ j).val = wVec j :=
      congrArg Subtype.val (Module.Basis.span_apply hw_ind j)
    obtain ⟨V20, hV0⟩ := Submodule.exists_isCompl V₁
    obtain ⟨W20, hW0⟩ := Submodule.exists_isCompl W₁
    have hV20_sum : ε + 1 + Module.finrank K V20 = N := by
      have h := Submodule.finrank_add_eq_of_isCompl hV0
      rw [(Module.finrank_eq_card_basis bV₁).trans (Fintype.card_fin _),
        Module.finrank_fin_fun] at h
      exact h
    have hW20_sum : ε + Module.finrank K W20 = M := by
      have h := Submodule.finrank_add_eq_of_isCompl hW0
      rw [(Module.finrank_eq_card_basis bW₁).trans (Fintype.card_fin _),
        Module.finrank_fin_fun] at h
      exact h
    let πW₁ : (Fin M → K) →ₗ[K] W₁ := W₁.projectionOnto W20 hW0
    let πW₂ : (Fin M → K) →ₗ[K] W20 := W20.projectionOnto W₁ hW0.symm
    let A₂₂ : V20 →ₗ[K] W20 := πW₂.comp (A.mulVecLin.comp V20.subtype)
    let B₂₂ : V20 →ₗ[K] W20 := πW₂.comp (B.mulVecLin.comp V20.subtype)
    let f : Fin ε → (V20 →ₗ[K] K) := fun j =>
      (bW₁.coord j).comp (πW₁.comp (A.mulVecLin.comp V20.subtype))
    let g : Fin ε → (V20 →ₗ[K] K) := fun j =>
      (bW₁.coord j).comp (πW₁.comp (B.mulVecLin.comp V20.subtype))
    have hdecomp (X : Matrix (Fin M) (Fin N) K) (x : V20) :
        X.mulVecLin x.val = (πW₂ (X.mulVecLin x.val)).val +
          ∑ j : Fin ε, bW₁.coord j (πW₁ (X.mulVecLin x.val)) • wVec j := by
      have h1 : (πW₁ (X.mulVecLin x.val)).val =
          ∑ j : Fin ε, bW₁.coord j (πW₁ (X.mulVecLin x.val)) • wVec j := by
        have hr := congrArg Subtype.val (bW₁.sum_repr (πW₁ (X.mulVecLin x.val))).symm
        simp only [Submodule.coe_sum, SetLike.val_smul, hbW₁_val] at hr
        exact hr
      rw [← h1, add_comm]
      obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp
        (hW0.sup_eq_top.symm ▸ Submodule.mem_top : X.mulVecLin x.val ∈ W₁ ⊔ W20)
      rw [← hsum]
      simp only [πW₁, πW₂, map_add,
        Submodule.projectionOnto_apply_left hW0 ⟨w₁, hw₁⟩,
        Submodule.projectionOnto_apply_right hW0 ⟨w₂, hw₂⟩,
        Submodule.projectionOnto_apply_right hW0.symm ⟨w₁, hw₁⟩,
        Submodule.projectionOnto_apply_left hW0.symm ⟨w₂, hw₂⟩,
        add_zero, zero_add]
    obtain ⟨s, hs⟩ := exists_pencil_right_ker_shift hεpos hAv0 hBv_top hwVec_A (fun _ => rfl)
      hv_zero_of_lt hV0.inf_eq_bot A₂₂ B₂₂ f g (hdecomp A) (hdecomp B)
    let h : Fin (ε + 1) → (V20 →ₗ[K] K) := fun k =>
      Fin.cases (g ⟨0, hεpos⟩ + (s ⟨0, hεpos⟩).comp B₂₂) (fun j => f j + (s j).comp A₂₂) k
    have hh_succ (j : Fin ε) (x : V20) : h j.succ x = f j x + s j (A₂₂ x) := by simp [h]
    have hh_cast (j : Fin ε) (x : V20) : h j.castSucc x = g j x + s j (B₂₂ x) := by
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · have hj_eq : j = ⟨0, hεpos⟩ := Fin.ext hj0
        subst hj_eq
        simp [h]
      · let m : Fin (ε - 1) := ⟨j.val - 1, by omega⟩
        have hj_m1 : j = ⟨m.val + 1, by omega⟩ := Fin.ext (Nat.sub_add_cancel hjpos).symm
        rw [show j.castSucc = (⟨m.val, by omega⟩ : Fin ε).succ from
          Fin.ext (Nat.sub_add_cancel hjpos).symm, hh_succ, congrArg g hj_m1, congrArg s hj_m1]
        linear_combination hs m x
    let φV : V20 →ₗ[K] (Fin N → K) :=
      V20.subtype - ∑ k : Fin (ε + 1), (h k).smulRight (vVec k.val)
    let φW : W20 →ₗ[K] (Fin M → K) :=
      W20.subtype - ∑ j : Fin ε, (s j).smulRight (wVec j)
    have hφV_apply (x : V20) : φV x = x.val - ∑ k : Fin (ε + 1), h k x • vVec k.val := by
      simp [φV]
    have hφW_apply (y : W20) : φW y = y.val - ∑ j : Fin ε, s j y • wVec j := by
      simp [φW]
    obtain ⟨hφV_inj, hV⟩ := shear_compl_injective_and_isCompl hV0 φV fun x => by
      rw [hφV_apply, sub_sub_cancel]
      exact Submodule.sum_mem V₁ fun k _ => Submodule.smul_mem V₁ _ (Submodule.subset_span ⟨k, rfl⟩)
    obtain ⟨hφW_inj, _⟩ := shear_compl_injective_and_isCompl hW0 φW fun y => by
      rw [hφW_apply, sub_sub_cancel]
      exact Submodule.sum_mem W₁ fun j _ => Submodule.smul_mem W₁ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hA_φ (x : V20) : A.mulVecLin (φV x) = φW (A₂₂ x) := by
      rw [hφV_apply, hφW_apply, map_sub, map_sum, hdecomp A x, Fin.sum_univ_succ]
      simp only [map_smul, Fin.val_zero, hAv0, smul_zero, zero_add, Fin.val_succ, hwVec_A, hh_succ]
      change (A₂₂ x).val + (∑ j : Fin ε, f j x • wVec j) - _ = _
      simp_rw [add_smul, Finset.sum_add_distrib]
      abel
    have hB_φ (x : V20) : B.mulVecLin (φV x) = φW (B₂₂ x) := by
      rw [hφV_apply, hφW_apply, map_sub, map_sum, hdecomp B x, Fin.sum_univ_castSucc]
      simp only [map_smul, Fin.val_last, hBv_top, smul_zero, add_zero, Fin.val_castSucc, hh_cast]
      change (B₂₂ x).val + (∑ j : Fin ε, g j x • wVec j) -
        ∑ j : Fin ε, (g j x + s j (B₂₂ x)) • wVec j = _
      simp_rw [add_smul, Finset.sum_add_distrib]
      abel
    let bV20 := (Module.finBasis K V20).reindex
      (finCongr (show Module.finrank K V20 = N - (ε + 1) by omega))
    let bW20 := (Module.finBasis K W20).reindex
      (finCongr (show Module.finrank K W20 = M - ε by omega))
    let bV₂ := bV20.map (LinearEquiv.ofInjective φV hφV_inj)
    let bW₂ := bW20.map (LinearEquiv.ofInjective φW hφW_inj)
    let A₁ : Matrix (Fin ε) (Fin (ε + 1)) K :=
      Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0
    let B₁ : Matrix (Fin ε) (Fin (ε + 1)) K := Matrix.of fun i j => if i.val = j.val then 1 else 0
    let A₂ : Matrix (Fin (M - ε)) (Fin (N - (ε + 1))) K :=
      Matrix.of fun i k => bW20.repr (A₂₂ (bV20 k)) i
    let B₂ : Matrix (Fin (M - ε)) (Fin (N - (ε + 1))) K :=
      Matrix.of fun i k => bW20.repr (B₂₂ (bV20 k)) i
    have hA₁ (k : Fin (ε + 1)) : A.mulVecLin (bV₁ k).val = ∑ i : Fin ε, A₁ i k • (bW₁ i).val := by
      rw [hbV₁_val]
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [hAv0, A₁]
      · rw [Fin.val_succ, hwVec_A j, Finset.sum_eq_single j]
        · simp [A₁, hbW₁_val]
        · intro i _ hij
          simp [A₁, show i.val ≠ j.val from fun h => hij (Fin.ext h)]
        · simp
    have hB₁ (k : Fin (ε + 1)) : B.mulVecLin (bV₁ k).val = ∑ i : Fin ε, B₁ i k • (bW₁ i).val := by
      rw [hbV₁_val]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Fin.val_last, hBv_top]
        exact (Finset.sum_eq_zero fun i _ => by simp [B₁, show i.val ≠ ε by omega]).symm
      · rw [Fin.val_castSucc, Finset.sum_eq_single j]
        · simp [B₁, hbW₁_val, wVec]
        · intro i _ hij
          simp [B₁, show i.val ≠ j.val from fun h => hij (Fin.ext h)]
        · simp
    have hX₂ (X : Matrix (Fin M) (Fin N) K) (X₂₂ : V20 →ₗ[K] W20)
        (hX : ∀ x : V20, X.mulVecLin (φV x) = φW (X₂₂ x)) (k : Fin (N - (ε + 1))) :
        X.mulVecLin (bV₂ k).val =
          ∑ i : Fin (M - ε), bW20.repr (X₂₂ (bV20 k)) i • (bW₂ i).val := by
      change X.mulVecLin (φV (bV20 k)) =
        ∑ i : Fin (M - ε), bW20.repr (X₂₂ (bV20 k)) i • φW (bW20 i)
      rw [hX]
      conv_lhs => rw [← bW20.sum_repr (X₂₂ (bV20 k))]
      simp only [map_sum, map_smul]
    exact (rank_pencil_of_split hV bV₁ bV₂ bW₁ bW₂ hA₁ hB₁ (hX₂ A A₂₂ hA_φ) (hX₂ B B₂₂ hB_φ)
      (rank_pencil_swap_slices (hsing ε hεpos))
      (hIH (M - ε) (N - (ε + 1)) (by omega) A₂ B₂)).mono
      (hg_step M N ε hεpos (by omega) (by omega))

end Cslib.Tensor
