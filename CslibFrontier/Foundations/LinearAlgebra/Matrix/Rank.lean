/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate (Mathlib, subadditivity of matrix rank and rank factorization)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Subadditivity of matrix rank and rank factorization

Over a field, the column space of `A + B` lies in the sum of the column spaces of `A` and `B`, so
the rank of a sum of matrices is at most the sum of their ranks (`Matrix.rank_add_le`). Negation
does not change the rank (`Matrix.rank_neg`), and scaling does not increase it, over any commutative
semiring with the strong rank condition (`Matrix.rank_smul_le`). The natural matrix rank also
agrees with the cardinal rank of `Matrix.toLin'` (`Matrix.natCast_rank_eq_rank_toLin'`), and a
matrix of rank `r` factors through `r`-dimensional space (`Matrix.exists_eq_mul_rank`).

## Main results

* `Matrix.rank_add_le`, `Matrix.rank_sub_le`: rank is subadditive.
* `Matrix.rank_fromBlocks_zero_zero`: the rank of a block-diagonal rectangular matrix is the
  sum of the ranks of its diagonal blocks.
* `Matrix.card_le_rank_of_submatrix_eq_diagonal`: a diagonal submatrix with nonzero diagonal
  bounds the rank from below.
* `Matrix.rank_neg`: negation preserves rank.
* `Matrix.rank_smul_le`: scaling does not increase rank.
* `Matrix.natCast_rank_eq_rank_toLin'`: the natural matrix rank agrees with linear-map rank.
* `Matrix.exists_eq_mul_rank`: rank factorization `A = C * D` through `Fin A.rank`.
* `Matrix.exists_submatrix_det_ne_zero`: existence of a nonsingular `A.rank × A.rank` minor.
* `Matrix.rank_map_of_field`: the rank over a field is invariant under a change of scalars.
* `Matrix.rank_map_le_rank_map_of_injective`: general specialization-vs.-embedding rank
  lower-semicontinuity.
* `Matrix.rank_eq_zero_iff`: only the zero matrix has rank zero.

## References

These are standard facts of linear algebra; they are used to compare the ranks of communication
matrices in [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997].
`Matrix.natCast_rank_eq_rank_toLin'` is ported from LinearAlgebra/Rank.lean in
[S. Schlesinger, *Algebraic circuit formalizations in Complexitylib*][Schlesinger2026Algebraic].
-/

public section

namespace Matrix

variable {m n K : Type*} [Finite n]

/-- Negation does not change the rank of a matrix. -/
@[simp] theorem rank_neg {R : Type*} [CommRing R] (A : Matrix m n R) : (-A).rank = A.rank := by
  rw [← neg_one_smul R A]
  exact rank_smul_of_mem_nonZeroDivisors A isUnit_one.neg.mem_nonZeroDivisors

/-- Scaling a matrix does not increase its rank, over any commutative semiring with the strong rank
condition, such as a nontrivial commutative ring: `c • A = A (c • 1)`. -/
theorem rank_smul_le {R : Type*} [CommSemiring R] [StrongRankCondition R] (c : R)
    (A : Matrix m n R) : (c • A).rank ≤ A.rank := by
  classical
  have := Fintype.ofFinite n
  simpa [Matrix.mul_smul] using rank_mul_le_left A (c • (1 : Matrix n n R))

variable [Field K]

/-- **Subadditivity of rank**: the rank of a sum of matrices over a field is at most the sum of
their ranks. -/
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  have := Fintype.ofFinite n
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The rank of a difference of matrices over a field is at most the sum of their ranks. -/
theorem rank_sub_le (A B : Matrix m n K) : (A - B).rank ≤ A.rank + B.rank := by
  simpa [sub_eq_add_neg] using rank_add_le A (-B)

/-- The rank of a block-diagonal matrix is the sum of the ranks of its two rectangular blocks. -/
theorem rank_fromBlocks_zero_zero {i j : Type*} [Finite j] (A : Matrix m n K) (B : Matrix i j K) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  let := Fintype.ofFinite n
  let := Fintype.ofFinite j
  let e := LinearEquiv.sumArrowLequivProdArrow m i K K
  let f := LinearEquiv.sumArrowLequivProdArrow n j K K
  have h : e.toLinearMap.comp (fromBlocks A 0 0 B).mulVecLin =
      (A.mulVecLin.prodMap B.mulVecLin).comp f.toLinearMap := by
    apply LinearMap.ext
    intro x
    change e (fromBlocks A 0 0 B *ᵥ x) = _
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_add, add_zero]
    rfl
  rw [← finrank_range_mulVecLin, ← e.finrank_map_eq, ← LinearMap.range_comp, h,
    LinearEquiv.range_comp, LinearMap.range_prodMap, (Submodule.prodEquiv ..).finrank_eq,
    Module.finrank_prod, A.finrank_range_mulVecLin, B.finrank_range_mulVecLin]

/-- **A diagonal submatrix with nonzero diagonal bounds the rank from below**: if the rows `r` and
the columns `c` of `M` meet in a diagonal matrix with no zero on the diagonal, then there are at
most `M.rank` of them. -/
theorem card_le_rank_of_submatrix_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix m n K) (r : ι → m) (c : ι → n) {d : ι → K} (hd : ∀ i, d i ≠ 0)
    (h : M.submatrix r c = diagonal d) : Fintype.card ι ≤ M.rank := by
  classical
  refine le_of_eq_of_le ?_ (rank_submatrix_le M r c)
  rw [h, rank_diagonal]
  exact (Fintype.card_congr (Equiv.subtypeUnivEquiv hd)).symm

/-- **Rank factorization**: a matrix with finitely many columns is the product of a matrix with
`A.rank` columns and a matrix with `A.rank` rows. The first factor lists a basis of the column
space; the second records the coordinates of each column in that basis. -/
theorem exists_eq_mul_rank (A : Matrix m n K) :
    ∃ (C : Matrix m (Fin A.rank) K) (D : Matrix (Fin A.rank) n K), A = C * D := by
  classical
  have := Module.Finite.span_of_finite K (Set.finite_range A.col)
  let b := (Module.finBasis K (Submodule.span K (Set.range A.col))).reindex
    (finCongr A.finrank_span_range_col)
  let col (j : n) : Submodule.span K (Set.range A.col) :=
    ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨of fun i k => (b k : m → K) i, of fun k j => b.repr (col j) k, ?_⟩
  ext i j
  have h := congrArg (fun v : Submodule.span K (Set.range A.col) => (v : m → K) i)
    (b.sum_repr (col j))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  simpa [Matrix.mul_apply, col, mul_comm] using h.symm

omit [Finite n] in
/-- A matrix over a field whose rank is its number of rows has a right inverse. -/
theorem exists_mul_eq_one_of_rank_eq_card [Fintype n] [Fintype m] [DecidableEq m] {A : Matrix m n K}
    (h : A.rank = Fintype.card m) : ∃ B : Matrix n m K, A * B = 1 := by
  refine mulVec_surjective_iff_exists_right_inverse.1 fun y => ?_
  have hA : LinearMap.range A.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (A.finrank_range_mulVecLin.trans (h.trans (Module.finrank_fintype_fun_eq_card K).symm))
  exact LinearMap.range_eq_top.1 hA y

/-- The rank of a matrix over a field does not change when its entries are mapped along a ring
homomorphism, in particular under a field extension. Both directions use a rank factorization
`A = C * D`: its image factors `A.map f`, and one-sided inverses of `C` and `D` map to one-sided
inverses, so the identity of size `A.rank` factors through `A.map f`. -/
theorem rank_map_of_field [Finite m] {L : Type*} [CommSemiring L] [StrongRankCondition L]
    (f : K →+* L) (A : Matrix m n K) : (A.map f).rank = A.rank := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  obtain ⟨C, D, hA⟩ := A.exists_eq_mul_rank
  generalize hr : A.rank = r at C D hA ⊢
  have hD : D.rank = Fintype.card (Fin r) :=
    le_antisymm D.rank_le_card_height <| by
      rw [Fintype.card_fin]
      exact hr.symm.trans_le (congrArg rank hA ▸ rank_mul_le_right C D)
  have hC : Cᵀ.rank = Fintype.card (Fin r) := by
    rw [rank_transpose]
    exact le_antisymm C.rank_le_card_width <| by
      rw [Fintype.card_fin]
      exact hr.symm.trans_le (congrArg rank hA ▸ rank_mul_le_left C D)
  obtain ⟨D', hD'⟩ := exists_mul_eq_one_of_rank_eq_card hD
  obtain ⟨E, hE⟩ := exists_mul_eq_one_of_rank_eq_card hC
  have hE' : Eᵀ * C = 1 := by rw [← transpose_transpose C, ← transpose_mul, hE, transpose_one]
  have hone : Eᵀ.map f * A.map f * D'.map f = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hA, ← Matrix.mul_assoc, hE', Matrix.one_mul, hD',
      Matrix.map_one _ f.map_zero f.map_one]
  refine le_antisymm ?_ ?_
  · calc (A.map f).rank ≤ (C.map f).rank := by
          rw [hA, Matrix.map_mul]; exact rank_mul_le_left _ _
      _ ≤ r := by simpa using rank_le_card_width (C.map f)
  · calc r = (Eᵀ.map f * A.map f * D'.map f).rank := by rw [hone, rank_one, Fintype.card_fin]
      _ ≤ (A.map f).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- Every finite matrix `A` over a field contains an injective `A.rank × A.rank` submatrix with
nonzero determinant. -/
theorem exists_submatrix_det_ne_zero [Finite m] (A : Matrix m n K) :
    ∃ (r : Fin A.rank → m) (c : Fin A.rank → n),
      Function.Injective r ∧ Function.Injective c ∧ (A.submatrix r c).det ≠ 0 := by
  classical
  cases nonempty_fintype m
  obtain ⟨κ, c, hc, hspan_c, hli_c⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective c hc
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard_c : Fintype.card κ = A.rank := by
    rw [← finrank_span_range_col, ← hspan_c, finrank_span_eq_card hli_c]
  have hrank_sub : (A.submatrix id c).rank = Fintype.card κ := by
    rw [← finrank_span_range_col, show (A.submatrix id c).col = A.col ∘ c from rfl,
      finrank_span_eq_card hli_c]
  obtain ⟨μ, r, hr, hspan_r, hli_r⟩ := exists_linearIndependent' K (A.submatrix id c).row
  have : Finite μ := Finite.of_injective r hr
  let _ : Fintype μ := Fintype.ofFinite μ
  have hcard_r : Fintype.card μ = Fintype.card κ := by
    rw [← hrank_sub, ← finrank_span_range_row, ← hspan_r, finrank_span_eq_card hli_r]
  let ec : Fin A.rank ≃ κ := (Fintype.equivFinOfCardEq hcard_c).symm
  let er : Fin A.rank ≃ μ := (Fintype.equivFinOfCardEq (hcard_r.trans hcard_c)).symm
  refine ⟨r ∘ er, c ∘ ec, hr.comp er.injective, hc.comp ec.injective,
    IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp
      ((hli_r.comp er er.injective).map' (LinearEquiv.funCongrLeft K K ec).toLinearMap
        (LinearEquiv.ker _))))⟩

/-- **General matrix-rank lower-semicontinuity:** for any finite matrix `M` over a commutative
ring `R`, any specialization `φ : R →+* K` to a field `K`, and any injective ring homomorphism
`ψ : R →+* L` into a field `L`, the rank of `M.map φ` is at most the rank of `M.map ψ`. -/
theorem rank_map_le_rank_map_of_injective {R L : Type*} [Finite m] [CommRing R] [Field L]
    (M : Matrix m n R) (φ : R →+* K) (ψ : R →+* L) (hψ : Function.Injective ψ) :
    (M.map φ).rank ≤ (M.map ψ).rank := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  obtain ⟨f, g, _, _, hdet⟩ := exists_submatrix_det_ne_zero (M.map φ)
  have hdetR : (M.submatrix f g).det ≠ 0 := by
    intro h0
    apply hdet
    change (φ.mapMatrix (M.submatrix f g)).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hdetL : ((M.map ψ).submatrix f g).det ≠ 0 := by
    change (ψ.mapMatrix (M.submatrix f g)).det ≠ 0
    rw [← RingHom.map_det]
    intro h0
    exact hdetR (hψ (h0.trans (map_zero ψ).symm))
  have hsub : ((M.map ψ).submatrix f g).rank = (M.map φ).rank := by
    rw [Matrix.rank_of_det_ne_zero hdetL, Fintype.card_fin]
  exact hsub ▸ Matrix.rank_submatrix_le (M.map ψ) f g

omit [Finite n] in
/-- The natural rank of a finite matrix agrees with the cardinal rank of its linear map. -/
theorem natCast_rank_eq_rank_toLin' [Fintype n] [DecidableEq n] (M : Matrix m n K) :
    (M.rank : Cardinal) = M.toLin'.rank := by
  rw [← finrank_range_mulVecLin, Matrix.toLin'_apply']
  exact Module.finrank_eq_rank _ _

/-- A matrix over a field has rank zero exactly when it is zero. -/
theorem rank_eq_zero_iff {C : Matrix m n K} : C.rank = 0 ↔ C = 0 := by
  classical
  have := Fintype.ofFinite n
  refine ⟨fun h => Matrix.toLin'.injective ?_, fun h => h ▸ rank_zero⟩
  rw [map_zero, Matrix.toLin'_apply']
  exact LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 (C.finrank_range_mulVecLin.trans h))

end Matrix
