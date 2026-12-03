/-
Copyright (c) 2026 Aviv Bar Natan and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, geometric border rank in fixed tensor formats)

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Flattening
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Nullstellensatz
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Specialization

/-!
# Geometric border rank and flattening minors

A tensor has geometric border rank at most `r` if its image over the algebraic closure lies in
the affine Zariski closure of the tensors of rank at most `r`. Both the decompositions and
the polynomial equations are taken over the algebraic closure, including for a finite base field.

A nonzero minor gives a lower bound whenever the corresponding matrices of tensors in the rank
locus have rank at most `r`. For rectangular matrix multiplication the three choices of output leg
give the product of each pair of side lengths. These are the three flattening terms of
[OpenAI][OpenAI2026MatrixExponentNineFourths], Corollary 1.3 and §2.4, pp. 2 and 10.
The additional term `(abc) ^ (3/4)` in that corollary uses the square exponent lower bound.
-/

public section

namespace Cslib.Tensor

/-- Form a matrix by selecting a tensor coordinate for each of its entries. -/
@[expose] def coordinateMatrix {R X Y Z I J : Type*} (T : Tensor R X Y Z)
    (e : I → J → X × Y × Z) : Matrix I J R :=
  Matrix.of fun i j => let (x, y, z) := e i j; T x y z

variable {K X Y Z : Type*} [Field K]

/-- The geometric border rank is at most `r` when the tensor lies in the Zariski closure of the
rank-at-most-`r` locus after extending scalars to the algebraic closure. The body is exposed
so callers can apply `MvPolynomial.mem_zeroLocus_iff` to obtain the vanishing equations. -/
@[expose] def GeometricBorderRankLE (r : ℕ) (T : Tensor K X Y Z) : Prop :=
  (fun ⟨x, y, z⟩ => algebraMap K (AlgebraicClosure K) (T x y z)) ∈
    MvPolynomial.zeroLocus (AlgebraicClosure K) (MvPolynomial.vanishingIdeal (AlgebraicClosure K)
      {v : X × Y × Z → AlgebraicClosure K | Rank r (fun x y z => v (x, y, z))})

theorem Rank.geometricBorderRankLE {r : ℕ} {T : Tensor K X Y Z} (h : Rank r T) :
    GeometricBorderRankLE r T :=
  MvPolynomial.zeroLocus_vanishingIdeal_le _ (h.map (algebraMap K (AlgebraicClosure K)))

/-- A nonzero coordinate minor gives a geometric border-rank lower bound if the same coordinate
matrices have rank at most `r` on the rank-at-most-`r` locus over the algebraic closure. -/
theorem GeometricBorderRankLE.card_le_of_minor {r : ℕ} {T : Tensor K X Y Z}
    (h : GeometricBorderRankLE r T) {I : Type*} [Fintype I] [DecidableEq I]
    (e : I → I → X × Y × Z)
    (hdet : (coordinateMatrix T e).det ≠ 0)
    (hrank : ∀ S : Tensor (AlgebraicClosure K) X Y Z, Rank r S →
      (coordinateMatrix S e).rank ≤ r) :
    Fintype.card I ≤ r := by
  classical
  by_contra! hsmall
  let A : Matrix I I (MvPolynomial (X × Y × Z) (AlgebraicClosure K)) :=
    Matrix.of fun i j => MvPolynomial.X (e i j)
  have eval_det (v : X × Y × Z → AlgebraicClosure K) :
      MvPolynomial.aeval v A.det = (Matrix.of fun i j => v (e i j)).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    exact MvPolynomial.aeval_X _ _
  have hz := h A.det (by
    intro v hv
    rw [eval_det]
    by_contra hne
    have hle := hrank (fun x y z => v (x, y, z)) hv
    exact hsmall.not_ge ((Matrix.rank_of_det_ne_zero hne) ▸ hle))
  rw [eval_det] at hz
  apply hdet
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [map_zero, RingHom.map_det]
  exact hz

/-- Each pair of side lengths bounds the geometric border rank of rectangular matrix
multiplication from below whenever the third dimension is positive. -/
theorem pairProducts_le_of_geometricBorderRank_mm {p q t r : ℕ} (hp : 0 < p) (hq : 0 < q)
    (ht : 0 < t) (h : GeometricBorderRankLE r (mm p q t : Tensor K _ _ _)) :
    max (p * q) (max (q * t) (p * t)) ≤ r := by
  classical
  let i₀ : Fin p := ⟨0, hp⟩
  let j₀ : Fin q := ⟨0, hq⟩
  let k₀ : Fin t := ⟨0, ht⟩
  have minor {I : Type} [Fintype I] [DecidableEq I]
      (e : I → I → (Fin p × Fin q) × (Fin q × Fin t) × (Fin p × Fin t))
      (he : coordinateMatrix (mm p q t : Tensor K _ _ _) e = (1 : Matrix I I K))
      (hr : ∀ S : Tensor (AlgebraicClosure K) (Fin p × Fin q) (Fin q × Fin t) (Fin p × Fin t),
        Rank r S →
        (coordinateMatrix S e).rank ≤ r) :
      Fintype.card I ≤ r :=
    h.card_le_of_minor e (by rw [he, Matrix.det_one]; exact one_ne_zero) hr
  apply max_le _ (max_le _ _)
  · have hle := minor (fun i j : Fin p × Fin q => (i, (j.2, k₀), (j.1, k₀))) (by
      ext i j
      simp only [coordinateMatrix, Matrix.of_apply, mm_apply, Matrix.one_apply]
      grind [Prod.ext_iff]) fun S hr => hr.swap13.rank_flattening_submatrix_le id _ _
    simpa using hle
  · have hle := minor (fun i j : Fin q × Fin t => ((i₀, j.1), i, (i₀, j.2))) (by
      ext i j
      simp only [coordinateMatrix, Matrix.of_apply, mm_apply, Matrix.one_apply]
      grind [Prod.ext_iff]) fun S hr => hr.swap23.rank_flattening_submatrix_le id _ _
    simpa using hle
  · have hle := minor (fun i j : Fin p × Fin t => ((j.1, j₀), (j₀, j.2), i))
      (mm_output_minor p q t j₀) fun S hr => hr.rank_flattening_submatrix_le id _ _
    simpa using hle

end Cslib.Tensor
