/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearConcatenation
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CompanionMatrix
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductOrthogonal
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Foundations.Data.Code.LinearProjection

/-!
# Generator and parity-check matrices of linearly concatenated codes

Fix a basis `b` of the extension field `E` over `F` and a generator matrix `G` of the inner code.
The inner encoder sends a field element to the combination of the rows of `G` whose coefficients
are its coordinates. Multiplication by `a : E` acts on coordinates through the matrix
`Algebra.leftMulMatrix b a`, written `L(a)` below. Replacing every entry of an outer matrix by such
a block gives matrices of the concatenated code over `F`: the blocks are `L(g)ᵀ * G` for an outer
generator matrix, and `L(h) * Q` for an outer parity-check matrix, where `G * Qᵀ = 1`. The
parity-check matrix has in addition one copy of the inner checks for each block.

When `E = F[ξ] / P` with the basis of powers of `ξ`, the matrix `L(ξ)` is the companion matrix of
`P`, and `L(ξ ^ i)` is its power.

## Main definitions

* `Cslib.Code.coordinateEncoder`: the inner encoder of a generator matrix in a basis.
* `Cslib.Code.blockMatrix`: replace each entry `a` of a matrix over `E` by `L(a)`.
* `Cslib.Code.concatGeneratorMatrix`, `Cslib.Code.concatParityCheckMatrix`: the two matrices.

## Main results

* `Cslib.Code.range_vecMulLinear_concatGeneratorMatrix` and
  `Cslib.Code.linearIndependent_row_concatGeneratorMatrix`.
* `Cslib.Code.parityCheckCode_concatParityCheckMatrix`.
* `Cslib.Code.exists_mul_transpose_eq_one`, `Cslib.Code.existsUnique_mul_transpose_eq_one_iff`: the
  matrix `Q` exists, and is unique only when the inner code is the whole space.
* `Cslib.Code.leftMulMatrix_root_pow`: powers of `ξ` become powers of the companion matrix.
* `Cslib.Code.rank_blockMatrix`, `Cslib.Code.rank_blockMatrix_submatrix`: the rank of a block
  matrix, and its value on fewer columns than the dual distance.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problems 12.2 and 12.3(1), pp. 382–384][Roth2006]
-/

public section

namespace Cslib.Code

open Matrix Module

variable {F E ι κ ν μ ρ τ : Type*} [Field F] [Field E] [Algebra F E]
  [Fintype κ] [DecidableEq κ]

section Block

variable (b : Basis κ F E)

/-- Replace each entry `a` of a matrix over the extension field by the matrix `L(a)` of
multiplication by `a` in the basis `b`. -/
@[expose] noncomputable def blockMatrix (A : Matrix ρ τ E) : Matrix (ρ × κ) (τ × κ) F :=
  Matrix.comp ρ τ κ κ F (A.map (Algebra.leftMulMatrix b))

/-- Coordinates of a vector over the extension field. -/
@[expose] noncomputable def coordinates (τ : Type*) : (τ → E) ≃ₗ[F] (τ × κ → F) :=
  (LinearEquiv.piCongrRight fun _ : τ => b.equivFun).trans (LinearEquiv.curry F F τ κ).symm

omit [DecidableEq κ] in
@[simp]
theorem coordinates_apply (x : τ → E) (i : τ) (k : κ) :
    coordinates b τ x (i, k) = b.repr (x i) k := rfl

/-- The block matrix acts on coordinates as the original matrix acts on vectors. -/
theorem blockMatrix_mulVec_coordinates [Fintype τ] (A : Matrix ρ τ E) (x : τ → E) :
    blockMatrix b A *ᵥ coordinates b τ x = coordinates b ρ (A *ᵥ x) := by
  ext ⟨i, k⟩
  rw [coordinates_apply, mulVec, dotProduct, Fintype.sum_prod_type, mulVec, dotProduct, map_sum,
    sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Algebra.leftMulMatrix_mulVec_repr]
  rfl

/-- [Roth2006], hint to Problem 12.3(1), p. 384: replacing entries by multiplication blocks
multiplies the rank by the degree of the extension. -/
theorem rank_blockMatrix [Finite τ] (A : Matrix ρ τ E) :
    (blockMatrix b A).rank = Fintype.card κ * A.rank := by
  have := Fintype.ofFinite τ
  have h : (blockMatrix b A).mulVecLin =
      ((coordinates b ρ).toLinearMap ∘ₗ A.mulVecLin.restrictScalars F) ∘ₗ
        (coordinates b τ).symm.toLinearMap := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (coordinates b τ).surjective y
    simpa using blockMatrix_mulVec_coordinates b A x
  rw [← finrank_range_mulVecLin, h, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.range_comp, LinearEquiv.finrank_map_eq, ← finrank_eq_card_basis b,
    ← finrank_range_mulVecLin A, finrank_mul_finrank F E (LinearMap.range A.mulVecLin)]
  rfl

/-- [Roth2006], Problem 12.3(1), pp. 383–384: if `G` generates a code whose dual distance exceeds
the number of selected columns, then the blocks of the transposed selection have full row rank. -/
theorem rank_blockMatrix_submatrix [Fintype ι] [Fintype ρ] [Fintype τ] [DecidableEq E]
    (G : Matrix ρ ι E) (e : τ ↪ ι)
    (hd : (Fintype.card τ : ℕ∞) <
      minDist (Cslib.BitString.orthogonal (LinearMap.range G.vecMulLinear) : Set (ι → E))) :
    (blockMatrix b (G.submatrix id e)ᵀ).rank = Fintype.card κ * Fintype.card τ := by
  have htop := punctureLinear_eq_top_of_card_lt_minDist_orthogonal _ e hd
  have hrange : LinearMap.range (G.submatrix id e)ᵀ.mulVecLin = ⊤ := by
    rw [eq_top_iff, ← htop]
    intro y hy
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := mem_punctureLinear.mp hy
    refine ⟨x, ?_⟩
    rw [mulVecLin_apply, mulVec_transpose]
    rfl
  rw [rank_blockMatrix, ← finrank_range_mulVecLin, hrange, finrank_top, finrank_pi]

end Block

section Matrices

variable [Fintype ν] (b : Basis κ F E) (G : Matrix κ ν F)

/-- The inner encoder of a generator matrix `G`: the coordinates of a field element in the basis
`b` are the coefficients of the rows of `G`. -/
@[expose] noncomputable def coordinateEncoder : E →ₗ[F] (ν → F) :=
  G.vecMulLinear ∘ₗ b.equivFun.toLinearMap

omit [DecidableEq κ] [Fintype ν] in
@[simp]
theorem coordinateEncoder_apply (x : E) : coordinateEncoder b G x = b.repr x ᵥ* G := rfl

omit [DecidableEq κ] [Fintype ν] in
/-- The inner code is the row space of `G`. -/
theorem range_coordinateEncoder :
    LinearMap.range (coordinateEncoder b G) = LinearMap.range G.vecMulLinear :=
  LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)

omit [DecidableEq κ] [Fintype ν] in
/-- The encoder is injective when the rows of `G` are linearly independent. -/
theorem coordinateEncoder_injective (hG : LinearIndependent F G.row) :
    Function.Injective (coordinateEncoder b G) :=
  (Matrix.vecMul_injective_iff.mpr hG).comp b.equivFun.injective

/-- The generator matrix of [Roth2006], Problem 12.2(1), p. 382, for an outer generator matrix
`A`: the block in row `i` and column `j` is `L(A i j)ᵀ * G`. -/
@[expose] noncomputable def concatGeneratorMatrix (A : Matrix ρ ι E) :
    Matrix (ρ × κ) (ι × ν) F :=
  Matrix.of fun x y => ((Algebra.leftMulMatrix b (A x.1 y.1))ᵀ * G) x.2 y.2

omit [Fintype ν] in
private theorem coordinates_vecMul_concatGeneratorMatrix [Fintype ρ] (A : Matrix ρ ι E)
    (x : ρ → E) :
    coordinates b ρ x ᵥ* concatGeneratorMatrix b G A =
      linearConcat (fun _ : ι => coordinateEncoder b G) (x ᵥ* A) := by
  ext ⟨j, l⟩
  change _ = coordinateEncoder b G ((x ᵥ* A) j) l
  rw [vecMul, dotProduct, Fintype.sum_prod_type, vecMul, dotProduct, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordinateEncoder_apply, mul_comm (x i), ← Algebra.leftMulMatrix_mulVec_repr,
    ← vecMul_transpose, vecMul_vecMul]
  rfl

omit [Fintype ν] in
/-- [Roth2006], Problem 12.2(1), p. 382: the block matrix generates the concatenated code. -/
theorem range_vecMulLinear_concatGeneratorMatrix [Fintype ρ] (A : Matrix ρ ι E) :
    LinearMap.range (concatGeneratorMatrix b G A).vecMulLinear =
      linearConcatCode (fun _ : ι => coordinateEncoder b G) (LinearMap.range A.vecMulLinear) := by
  ext w
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (coordinates b ρ).surjective y
    exact ⟨x ᵥ* A, ⟨x, rfl⟩, (coordinates_vecMul_concatGeneratorMatrix b G A x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨coordinates b ρ x, coordinates_vecMul_concatGeneratorMatrix b G A x⟩

omit [Fintype ν] in
/-- The rows of the block generator matrix are linearly independent when the rows of both
generator matrices are, so there is no redundant row. -/
theorem linearIndependent_row_concatGeneratorMatrix [Finite ρ] {A : Matrix ρ ι E}
    (hG : LinearIndependent F G.row) (hA : LinearIndependent E A.row) :
    LinearIndependent F (concatGeneratorMatrix b G A).row := by
  have := Fintype.ofFinite ρ
  rw [← Matrix.vecMul_injective_iff]
  intro y y' h
  obtain ⟨x, rfl⟩ := (coordinates b ρ).surjective y
  obtain ⟨x', rfl⟩ := (coordinates b ρ).surjective y'
  simp only [coordinates_vecMul_concatGeneratorMatrix] at h
  have h' : x ᵥ* A = x' ᵥ* A := funext fun j => coordinateEncoder_injective b G hG
    (funext fun l => congrFun h (j, l))
  rw [Matrix.vecMul_injective_iff.mpr hA h']

omit [DecidableEq κ] [Fintype κ] in
/-- [Roth2006], Problem 12.2(2), p. 382: a generator matrix with independent rows has a matrix `Q`
with `G * Qᵀ = 1`. -/
theorem exists_mul_transpose_eq_one [Finite κ] [DecidableEq κ] (hG : LinearIndependent F G.row) :
    ∃ Q : Matrix κ ν F, G * Qᵀ = 1 := by
  have := Fintype.ofFinite κ
  have h : Function.Surjective G.mulVec := by
    rw [mulVec_surjective_iff_rank_eq_card]
    exact hG.rank_matrix
  obtain ⟨B, hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp h
  exact ⟨Bᵀ, by rwa [transpose_transpose]⟩

/-- [Roth2006], Problem 12.2(2), p. 382: the matrix `Q` is unique exactly when the inner code is the
whole space. Otherwise a nonzero vector orthogonal to the inner code can be added to a row. The
inner code is assumed to be nonzero. -/
theorem existsUnique_mul_transpose_eq_one_iff [Nonempty κ] (hG : LinearIndependent F G.row) :
    (∃! Q : Matrix κ ν F, G * Qᵀ = 1) ↔ Fintype.card κ = Fintype.card ν := by
  constructor
  · rintro ⟨Q, hQ, huniq⟩
    by_contra hne
    have hrank : G.rank = Fintype.card κ := hG.rank_matrix
    have hker : LinearMap.ker G.mulVecLin ≠ ⊥ := by
      intro h
      have h' := G.mulVecLin.finrank_range_add_finrank_ker
      rw [h, finrank_bot, add_zero, finrank_range_mulVecLin, hrank, finrank_pi] at h'
      exact hne h'
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hz' : G *ᵥ z = 0 := hz
    have h := huniq (Q + Matrix.of fun _ => z) (by
      change G * (Q + Matrix.of fun _ => z)ᵀ = 1
      have h0 : G * (Matrix.of fun _ : κ => z)ᵀ = 0 := by
        ext i j
        exact congrFun hz' i
      rw [transpose_add, Matrix.mul_add, hQ, h0, add_zero])
    refine hz0 (funext fun j => ?_)
    have h' := congrFun (congrFun h (Classical.arbitrary κ)) j
    simpa using h'
  · intro hcard
    obtain ⟨Q, hQ⟩ := exists_mul_transpose_eq_one G hG
    refine ⟨Q, hQ, fun Q' hQ' => ?_⟩
    have hinj : Function.Injective G.mulVecLin :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_pi, finrank_pi, hcard])).mpr
        (mulVec_surjective_iff_exists_right_inverse.mpr ⟨Qᵀ, hQ⟩)
    refine Matrix.ext fun i j => ?_
    have h : G *ᵥ Q' i = G *ᵥ Q i := funext fun l => by
      have h1 := congrFun (congrFun hQ' l) i
      have h2 := congrFun (congrFun hQ l) i
      exact h1.trans h2.symm
    exact congrFun (hinj h) j

/-- The parity-check matrix of [Roth2006], Problem 12.2(3), p. 382. The first rows apply the inner
checks `H` to every block. The row blocks that follow are `L(A i j) * Q` for an outer parity-check
matrix `A`. -/
@[expose] noncomputable def concatParityCheckMatrix [DecidableEq ι] (H : Matrix μ ν F)
    (Q : Matrix κ ν F) (A : Matrix τ ι E) : Matrix ((ι × μ) ⊕ (τ × κ)) (ι × ν) F :=
  Matrix.of (Sum.elim (fun x y => if x.1 = y.1 then H x.2 y.2 else 0)
    fun x y => (Algebra.leftMulMatrix b (A x.1 y.1) * Q) x.2 y.2)

/-- [Roth2006], Problem 12.2(3), p. 382: the block matrix is a parity-check matrix of the
concatenated code. It has `N * (n - k) + (N - K) * k = n * N - k * K` rows when the matrices `H`
and `A` have independent rows. -/
theorem parityCheckCode_concatParityCheckMatrix [Fintype ι] [DecidableEq ι] {H : Matrix μ ν F}
    {Q : Matrix κ ν F} (hH : parityCheckCode H = LinearMap.range G.vecMulLinear)
    (hQ : G * Qᵀ = 1) (A : Matrix τ ι E) :
    parityCheckCode (concatParityCheckMatrix b H Q A) =
      linearConcatCode (fun _ : ι => coordinateEncoder b G) (parityCheckCode A) := by
  have hinl (w : ι × ν → F) (i : ι) (a : μ) :
      (concatParityCheckMatrix b H Q A *ᵥ w) (.inl (i, a)) = (H *ᵥ fun l => w (i, l)) a := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [concatParityCheckMatrix, mulVec, dotProduct]
    · intro j _ hj
      simp [concatParityCheckMatrix, hj.symm]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hrepr (x : E) : Q *ᵥ coordinateEncoder b G x = b.repr x := by
    rw [coordinateEncoder_apply, ← mulVec_transpose, mulVec_mulVec, ← transpose_transpose Q,
      ← transpose_mul, hQ, transpose_one, one_mulVec]
  have hinr (x : ι → E) (i : τ) (k : κ) :
      (concatParityCheckMatrix b H Q A *ᵥ
        linearConcat (fun _ : ι => coordinateEncoder b G) x) (.inr (i, k)) =
        b.repr ((A *ᵥ x) i) k := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type, mulVec, dotProduct, map_sum,
      sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Algebra.leftMulMatrix_mulVec_repr, ← hrepr, mulVec_mulVec]
    rfl
  ext w
  rw [mem_parityCheckCode]
  constructor
  · intro hw
    have hblock (i : ι) : ∃ x : E, coordinateEncoder b G x = fun l => w (i, l) := by
      have h : (fun l => w (i, l)) ∈ parityCheckCode H := by
        rw [mem_parityCheckCode]
        exact funext fun a => (hinl w i a).symm.trans (congrFun hw _)
      rw [hH, ← range_coordinateEncoder b G] at h
      exact h
    choose x hx using hblock
    have hxw : linearConcat (fun _ : ι => coordinateEncoder b G) x = w :=
      funext fun y => congrFun (hx y.1) y.2
    refine ⟨x, ?_, hxw⟩
    change x ∈ parityCheckCode A
    rw [mem_parityCheckCode]
    refine funext fun i => b.repr.injective (Finsupp.ext fun k => ?_)
    rw [← hinr, hxw, hw]
    simp
  · rintro ⟨x, hx, rfl⟩
    have hx' : A *ᵥ x = 0 := mem_parityCheckCode.mp hx
    refine funext fun y => ?_
    rcases y with ⟨i, a⟩ | ⟨i, k⟩
    · rw [hinl]
      have h : coordinateEncoder b G (x i) ∈ parityCheckCode H := by
        rw [hH, ← range_coordinateEncoder b G]
        exact LinearMap.mem_range_self _ _
      exact congrFun (mem_parityCheckCode.mp h) a
    · rw [hinr, hx']
      simp

end Matrices

section Companion

open Polynomial
open Cslib.ForMathlib.Matrix (companionMatrix)

/-- [Roth2006], Problem 12.2(4), p. 383: `L(ξ ^ i)` is the `i`-th power of the companion matrix.
This holds for every exponent and every monic polynomial; for a primitive polynomial the powers
with `i < q ^ k - 1` give all nonzero field elements. -/
theorem leftMulMatrix_root_pow {P : F[X]} (hP : P.Monic) (i : ℕ) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hP).basis (AdjoinRoot.root P ^ i) =
      companionMatrix P ^ i := by
  rw [map_pow, Cslib.ForMathlib.Matrix.leftMulMatrix_adjoinRoot_root]
  rfl

end Companion

end Cslib.Code
