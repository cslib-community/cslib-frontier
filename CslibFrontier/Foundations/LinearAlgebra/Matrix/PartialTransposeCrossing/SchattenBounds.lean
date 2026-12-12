/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.Triality
public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frobenius and Schatten-`∞` Crossing Lower Bounds and Projector Saturation

This module develops the real and complex (`[RCLike 𝕜]`) metric lower bounds for partial-transpose
crossing decompositions `X + partialTransposeRight Y = 1` with `X.rank ≤ RA`, `Y.rank ≤ RB`:

* **Trace–norm inequalities**: for any square matrix `A` over `ℝ` or `ℂ`,
  `‖A.trace‖ ≤ A.rank * opNorm A` (`norm_trace_le_rank_mul_opNorm`) and
  `‖A.trace‖ ^ 2 ≤ A.rank * frobSq A` (`norm_trace_sq_le_rank_mul_frobSq`).
* **Operator-norm (Schatten-`∞`) lower bounds**:
  `dX * dY ≤ RA * opNorm X + RB * opNorm Y ≤ max RA RB * (opNorm X + opNorm Y)`
  (`mul_le_rank_mul_opNorm_add`, `mul_le_max_mul_opNorm_add`).
* **Frobenius lower bound and exact saturation characterization**:
  `(dX * dY) ^ 2 ≤ (RA + RB) * (frobSq X + frobSq Y)` (`sq_mul_le_add_mul_frobSq_add`), with
  equality (for `0 < dX`, `0 < dY`) if and only if `X` and `Y` are `((dX * dY) / (RA + RB))` times
  Hermitian orthogonal projectors of ranks `RA` and `RB` (`sq_mul_eq_add_mul_frobSq_add_iff`).
* **Scaled orthogonal outer-product families**: `scaledOrthogonalOuterSum_props` packages all
  spectral, rank, trace, Frobenius, and operator-norm identities for sums of orthogonal rank-one
  outer products into the `Prop`-valued structure `IsScaledProjectorSpec`.

## Main definitions

* `Cslib.Matrix.PartialTransposeCrossing.frobSq`: squared Frobenius (Hilbert–Schmidt) norm.
* `Cslib.Matrix.PartialTransposeCrossing.opNorm`: Euclidean operator (Schatten-`∞`) norm.
* `Cslib.Matrix.PartialTransposeCrossing.IsHermitianProjector`: predicate that a square matrix is a
  Hermitian idempotent of a given rank.
* `Cslib.Matrix.PartialTransposeCrossing.scaledOrthogonalOuterSum`: scaled sum of rank-one
  Hermitian outer products `(s : 𝕜) • ∑ a, vecMulVec (v a) (star (v a))`.
* `Cslib.Matrix.PartialTransposeCrossing.IsScaledProjectorSpec`: bundled PSD, Hermiticity,
  scaled-idempotence, trace, Frobenius, rank, and operator-norm specification.

## Main results

* `Cslib.Matrix.PartialTransposeCrossing.norm_trace_le_rank_mul_opNorm`,
  `Cslib.Matrix.PartialTransposeCrossing.norm_trace_sq_le_rank_mul_frobSq`:
  trace–operator-norm and trace–Frobenius Cauchy–Schwarz inequalities.
* `Cslib.Matrix.PartialTransposeCrossing.mul_le_rank_mul_opNorm_add`,
  `Cslib.Matrix.PartialTransposeCrossing.mul_le_max_mul_opNorm_add`:
  asymmetric and symmetric Schatten-`∞` crossing lower bounds.
* `Cslib.Matrix.PartialTransposeCrossing.sq_mul_le_add_mul_frobSq_add`,
  `Cslib.Matrix.PartialTransposeCrossing.sq_mul_eq_add_mul_frobSq_add_iff`:
  Frobenius lower bound and exact Hermitian-projector saturation characterization.
* `Cslib.Matrix.PartialTransposeCrossing.scaledOrthogonalOuterSum_props`:
  exact spectral specification of scaled orthogonal outer-product sums.

## Implementation notes

Trace and Frobenius norms are evaluated in an orthonormal basis of `EuclideanSpace 𝕜 ι` adapted to
`range A.toEuclideanLin ⊕ (range A.toEuclideanLin)ᗮ`, keeping proofs uniform over `ℝ` and `ℂ` via
`[RCLike 𝕜]`. Bundled `Prop`-valued structures (`IsHermitianProjector`, `IsScaledProjectorSpec`)
replace nested conjunction tuples so saturation proofs project fields by name.
-/

public section

namespace Cslib.Matrix.PartialTransposeCrossing

open Finset
open scoped BigOperators ComplexOrder _root_.Matrix

/-! ### Section 1: Frobenius norm, operator norm, and projector predicates -/

section Norms

variable {ι κ 𝕜 : Type*} [RCLike 𝕜]

/-- Squared Frobenius (Hilbert–Schmidt) norm `∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
@[expose] noncomputable def frobSq [Fintype ι] [Fintype κ] (A : Matrix ι κ 𝕜) : ℝ :=
  ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ 2

/-- Euclidean operator norm (Schatten-`∞` norm) `‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖`. -/
@[expose] noncomputable def opNorm [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖

/-- Scaled sum of rank-one Hermitian outer products
`(s : 𝕜) • ∑ a : Fin r, vecMulVec (v a) (star (v a))`. -/
@[expose] def scaledOrthogonalOuterSum {r : ℕ} (s : ℝ) (v : Fin r → ι → 𝕜) : Matrix ι ι 𝕜 :=
  (s : 𝕜) • ∑ a : Fin r, Matrix.vecMulVec (v a) (star (v a))

@[simp] theorem scaledOrthogonalOuterSum_apply {r : ℕ} (s : ℝ) (v : Fin r → ι → 𝕜) (x y : ι) :
    scaledOrthogonalOuterSum s v x y = (s : 𝕜) * ∑ a : Fin r, v a x * star (v a y) := by
  simp only [scaledOrthogonalOuterSum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]

/-- A square matrix `P` over `ℝ` or `ℂ` is a Hermitian orthogonal projector of rank `r` when
`Pᴴ = P`, `P * P = P`, and `P.rank = r`. -/
structure IsHermitianProjector [Fintype ι] (P : Matrix ι ι 𝕜) (r : ℕ) : Prop where
  /-- `P` is Hermitian (`Pᴴ = P`). -/
  isHermitian : P.IsHermitian
  /-- `P` is idempotent (`P * P = P`). -/
  mul_self : P * P = P
  /-- `P` has matrix rank `r`. -/
  rank_eq : P.rank = r

/-- Spectral, rank, trace, Frobenius, and operator-norm specification of a positive-semidefinite
matrix `M` equal to `μ` times a rank-`r` Hermitian orthogonal projector. -/
structure IsScaledProjectorSpec [Fintype ι] [DecidableEq ι] (M : Matrix ι ι 𝕜) (r : ℕ) (μ : ℝ) :
    Prop where
  /-- `M` is positive semidefinite. -/
  posSemidef : M.PosSemidef
  /-- `M` is Hermitian. -/
  isHermitian : M.IsHermitian
  /-- `M` satisfies the scaled-idempotent equation `M * M = μ • M`. -/
  mul_self : M * M = (μ : 𝕜) • M
  /-- `M.trace = r * μ`. -/
  trace_eq : M.trace = (((r : ℝ) * μ : ℝ) : 𝕜)
  /-- `frobSq M = r * μ ^ 2`. -/
  frobSq_eq : frobSq M = (r : ℝ) * μ ^ 2
  /-- `M` has matrix rank `r`. -/
  rank_eq : M.rank = r
  /-- When `0 < r`, the Euclidean operator norm of `M` equals `μ`. -/
  opNorm_eq : 0 < r → opNorm M = μ

theorem frobSq_nonneg [Fintype ι] [Fintype κ] (A : Matrix ι κ 𝕜) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem opNorm_nonneg [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) :
    0 ≤ opNorm A :=
  norm_nonneg _

theorem frobSq_eq_zero_iff [Fintype ι] [Fintype κ] (A : Matrix ι κ 𝕜) :
    frobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => sq_nonneg ‖A x y‖).mp h i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      sq_nonneg ‖A i y‖).mp h1 j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · rintro rfl
    simp [frobSq]

theorem frobSq_eq_re_trace_conjTranspose_mul_self [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) :
    frobSq A = RCLike.re (Aᴴ * A).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h1 : star (A i j) * A i j = ((‖A i j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← starRingEnd_apply, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [h1, RCLike.ofReal_re]

end Norms

/-! ### Section 2: Orthonormal-basis trace and Frobenius inequalities -/

section TraceInequalities

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- Trace of `A : Matrix ι ι 𝕜` equals `∑ k, inner 𝕜 (b k) (A.toEuclideanLin (b k))` for any
orthonormal basis `b` of `EuclideanSpace 𝕜 ι`. -/
private theorem trace_eq_sum_inner_orthonormalBasis [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α]
    (b : OrthonormalBasis α 𝕜 (EuclideanSpace 𝕜 ι)) (A : Matrix ι ι 𝕜) :
    A.trace = ∑ k : α, inner 𝕜 (b k) (A.toEuclideanLin (b k)) := by
  classical
  have h1 : A.trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 ι) A.toEuclideanLin := by
    have htoLin : A.toEuclideanLin =
        Matrix.toLin (EuclideanSpace.basisFun ι 𝕜).toBasis
          (EuclideanSpace.basisFun ι 𝕜).toBasis A :=
      congrFun (congrArg DFunLike.coe Matrix.toEuclideanLin_eq_toLin_orthonormal) A
    rw [htoLin, LinearMap.trace_eq_matrix_trace 𝕜 (EuclideanSpace.basisFun ι 𝕜).toBasis,
      LinearMap.toMatrix_toLin]
  rw [h1, LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]

/-- Squared Frobenius norm equals `∑ k, ‖A.toEuclideanLin (b k)‖ ^ 2` for any orthonormal
basis `b`. -/
private theorem frobSq_eq_sum_norm_sq_orthonormalBasis [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α]
    (b : OrthonormalBasis α 𝕜 (EuclideanSpace 𝕜 ι)) (A : Matrix ι ι 𝕜) :
    frobSq A = ∑ k : α, ‖A.toEuclideanLin (b k)‖ ^ 2 := by
  classical
  rw [frobSq_eq_re_trace_conjTranspose_mul_self, trace_eq_sum_inner_orthonormalBasis b, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmul : (Aᴴ * A).toEuclideanLin (b k) =
      (Aᴴ).toEuclideanLin (A.toEuclideanLin (b k)) := by
    ext i
    change ((Aᴴ * A) *ᵥ (b k).ofLp) i = (Aᴴ *ᵥ (A *ᵥ (b k).ofLp)) i
    rw [Matrix.mulVec_mulVec]
  rw [hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq]

/-- Helper constructing an orthonormal basis of `EuclideanSpace 𝕜 ι` adapted to
`range A.toEuclideanLin ⊕ (range A.toEuclideanLin)ᗮ`. -/
private theorem exists_orthonormalBasis_range [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) :
    ∃ (b₁ : OrthonormalBasis (Fin A.rank) 𝕜 (LinearMap.range A.toEuclideanLin))
      (b₂ : OrthonormalBasis (Fin (Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin)ᗮ)) 𝕜
        (LinearMap.range A.toEuclideanLin)ᗮ)
      (b : OrthonormalBasis
        (Fin A.rank ⊕ Fin (Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin)ᗮ)) 𝕜
        (EuclideanSpace 𝕜 ι)),
      (∀ i, b (Sum.inl i) = (b₁ i : EuclideanSpace 𝕜 ι)) ∧
      (∀ j, b (Sum.inr j) = (b₂ j : EuclideanSpace 𝕜 ι)) := by
  set S := LinearMap.range A.toEuclideanLin
  have hrank : Module.finrank 𝕜 S = A.rank := by
    set e : (ι → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 ι := (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm
    have hcomp : A.toEuclideanLin = e.toLinearMap.comp (A.mulVecLin.comp e.symm.toLinearMap) :=
      LinearMap.ext fun _ => rfl
    have hmap : S = (LinearMap.range A.mulVecLin).map e.toLinearMap := by
      ext y
      simp only [S, hcomp, LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
        LinearMap.comp_apply]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨A.mulVecLin (e.symm x), ⟨e.symm x, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
        exact ⟨e w, by simp only [LinearEquiv.symm_apply_apply]⟩
    rw [hmap, LinearEquiv.finrank_map_eq, Matrix.finrank_range_mulVecLin]
  -- Combine orthonormal bases of `S` and `Sᗮ` into a full orthonormal basis of `EuclideanSpace`.
  set b₁ : OrthonormalBasis (Fin A.rank) 𝕜 S := (stdOrthonormalBasis 𝕜 S).reindex (finCongr hrank)
  set b₂ : OrthonormalBasis (Fin (Module.finrank 𝕜 Sᗮ)) 𝕜 Sᗮ := stdOrthonormalBasis 𝕜 Sᗮ
  set v : Fin A.rank ⊕ Fin (Module.finrank 𝕜 Sᗮ) → EuclideanSpace 𝕜 ι :=
    Sum.elim (fun i => (b₁ i : EuclideanSpace 𝕜 ι)) (fun j => (b₂ j : EuclideanSpace 𝕜 ι))
  have horth : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · simpa only [v, Sum.elim_inl, Sum.inl.injEq, Submodule.coe_inner] using
        (orthonormal_iff_ite.mp b₁.orthonormal) i i'
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (b₁ i).property (b₂ j').property
    · simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal (b₁ i').property (b₂ j).property
    · simpa only [v, Sum.elim_inr, Sum.inr.injEq, Submodule.coe_inner] using
        (orthonormal_iff_ite.mp b₂.orthonormal) j j'
  have hspan : ⊤ ≤ Submodule.span 𝕜 (Set.range v) := by
    have hcard : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) =
        Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) := by
      rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, ← hrank, Submodule.finrank_add_finrank_orthogonal]
    exact (Submodule.eq_top_of_finrank_eq hcard).ge
  set b : OrthonormalBasis (Fin A.rank ⊕ Fin (Module.finrank 𝕜 Sᗮ)) 𝕜 (EuclideanSpace 𝕜 ι) :=
    (Module.Basis.mk horth.linearIndependent hspan).toOrthonormalBasis
      (by simpa only [Module.Basis.coe_mk] using horth)
  refine ⟨b₁, b₂, b, fun i => ?_, fun j => ?_⟩
  · simp only [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk, v, Sum.elim_inl]
  · simp only [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk, v, Sum.elim_inr]

/-- **Trace–operator-norm inequality**: `‖A.trace‖ ≤ A.rank * opNorm A` for any square matrix
over `ℝ` or `ℂ`. -/
theorem norm_trace_le_rank_mul_opNorm [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) :
    ‖A.trace‖ ≤ (A.rank : ℝ) * opNorm A := by
  obtain ⟨_, b₂, b, _, hb₂⟩ := exists_orthonormalBasis_range A
  rw [trace_eq_sum_inner_orthonormalBasis b, Fintype.sum_sum_type]
  have hzero : ∑ j, inner 𝕜 (b (Sum.inr j)) (A.toEuclideanLin (b (Sum.inr j))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hb₂ j]
    exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) (b₂ j).property
  rw [hzero, add_zero]
  calc ‖∑ i : Fin A.rank, inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖
      ≤ ∑ i : Fin A.rank, ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin A.rank, opNorm A := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hbn : ‖b (Sum.inl i)‖ = 1 := b.orthonormal.1 (Sum.inl i)
        calc ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖
            ≤ ‖b (Sum.inl i)‖ * ‖A.toEuclideanLin (b (Sum.inl i))‖ := norm_inner_le_norm _ _
          _ = ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) A) (b (Sum.inl i))‖ := by
              rw [hbn, one_mul]
              rfl
          _ ≤ opNorm A * ‖b (Sum.inl i)‖ := (Matrix.toEuclideanCLM (𝕜 := 𝕜) A).le_opNorm _
          _ = opNorm A := by rw [hbn, mul_one]
    _ = (A.rank : ℝ) * opNorm A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Trace–Frobenius Cauchy–Schwarz inequality**: `‖A.trace‖ ^ 2 ≤ A.rank * frobSq A` for any
square matrix over `ℝ` or `ℂ`. -/
theorem norm_trace_sq_le_rank_mul_frobSq [Fintype ι] (A : Matrix ι ι 𝕜) :
    ‖A.trace‖ ^ 2 ≤ (A.rank : ℝ) * frobSq A := by
  classical
  obtain ⟨_, b₂, b, _, hb₂⟩ := exists_orthonormalBasis_range A
  rw [trace_eq_sum_inner_orthonormalBasis b, frobSq_eq_sum_norm_sq_orthonormalBasis b,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hzero : ∑ j, inner 𝕜 (b (Sum.inr j)) (A.toEuclideanLin (b (Sum.inr j))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hb₂ j]
    exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) (b₂ j).property
  rw [hzero, add_zero]
  have h1 : ‖∑ i : Fin A.rank, inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖ ^ 2 ≤
      (∑ i : Fin A.rank, ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h2 : (∑ i : Fin A.rank, ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖) ^ 2 ≤
      (A.rank : ℝ) * ∑ i : Fin A.rank,
        ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖ ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin A.rank =>
          ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖))
  have h3 : ∑ i : Fin A.rank,
      ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖ ^ 2 ≤
      ∑ i : Fin A.rank, ‖A.toEuclideanLin (b (Sum.inl i))‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hbn : ‖b (Sum.inl i)‖ = 1 := b.orthonormal.1 (Sum.inl i)
    calc ‖inner 𝕜 (b (Sum.inl i)) (A.toEuclideanLin (b (Sum.inl i)))‖ ^ 2
        ≤ (‖b (Sum.inl i)‖ * ‖A.toEuclideanLin (b (Sum.inl i))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖A.toEuclideanLin (b (Sum.inl i))‖ ^ 2 := by rw [hbn, one_mul]
  have h4 : ∑ i : Fin A.rank, ‖A.toEuclideanLin (b (Sum.inl i))‖ ^ 2 ≤
      (∑ i : Fin A.rank, ‖A.toEuclideanLin (b (Sum.inl i))‖ ^ 2) +
        ∑ j, ‖A.toEuclideanLin (b (Sum.inr j))‖ ^ 2 :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) (Nat.cast_nonneg _)))

/-- Monotone rank bound `‖A.trace‖ ^ 2 ≤ R * frobSq A` from `A.rank ≤ R`. -/
private theorem norm_trace_sq_le_of_rank_le [Fintype ι] {R : ℕ}
    {A : Matrix ι ι 𝕜} (hA : A.rank ≤ R) :
    ‖A.trace‖ ^ 2 ≤ (R : ℝ) * frobSq A :=
  (norm_trace_sq_le_rank_mul_frobSq A).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) (frobSq_nonneg A))

end TraceInequalities

/-! ### Section 3: Crossing lower bounds and scaled orthogonal outer sums -/

section CrossingBounds

variable {𝕜 : Type*} [RCLike 𝕜] {dX dY RA RB : ℕ}

/-- Trace identity for `X + partialTransposeRight Y = 1`: `X.trace + Y.trace = dX * dY`. -/
theorem trace_add_trace_of_partialTranspose_eq_one
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hEq : X + partialTransposeRight Y = 1) :
    X.trace + Y.trace = ((dX * dY : ℕ) : 𝕜) := by
  have htr := congrArg Matrix.trace hEq
  rw [Matrix.trace_add, partialTransposeRight_trace, Matrix.trace_one, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at htr
  exact htr

/-- Triangle-inequality bound `dX * dY ≤ ‖X.trace‖ + ‖Y.trace‖` from `X + Y^{T₂} = 1`. -/
private theorem mul_le_norm_trace_add_norm_trace
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ≤ ‖X.trace‖ + ‖Y.trace‖ := by
  have htr := trace_add_trace_of_partialTranspose_eq_one hEq
  have h1 : ‖((dX * dY : ℕ) : 𝕜)‖ = ((dX * dY : ℕ) : ℝ) := RCLike.norm_natCast _
  rw [← h1, ← htr]
  exact norm_add_le _ _

/-- **Asymmetric operator-norm (Schatten-`∞`) lower bound**:
if `X + partialTransposeRight Y = 1` over `ℝ` or `ℂ` with `X.rank ≤ RA`, `Y.rank ≤ RB`, then
`dX * dY ≤ RA * opNorm X + RB * opNorm Y`. -/
theorem mul_le_rank_mul_opNorm_add
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hX : X.rank ≤ RA) (hY : Y.rank ≤ RB) (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ≤ (RA : ℝ) * opNorm X + (RB : ℝ) * opNorm Y := by
  have hnorm := mul_le_norm_trace_add_norm_trace hEq
  have h1 : ‖X.trace‖ ≤ (RA : ℝ) * opNorm X :=
    (norm_trace_le_rank_mul_opNorm X).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hX) (opNorm_nonneg X))
  have h2 : ‖Y.trace‖ ≤ (RB : ℝ) * opNorm Y :=
    (norm_trace_le_rank_mul_opNorm Y).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hY) (opNorm_nonneg Y))
  linarith

/-- **Operator-norm (Schatten-`∞`) lower bound**:
`dX * dY ≤ max RA RB * (opNorm X + opNorm Y)` whenever `X + partialTransposeRight Y = 1`
with `X.rank ≤ RA` and `Y.rank ≤ RB`. -/
theorem mul_le_max_mul_opNorm_add
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hX : X.rank ≤ RA) (hY : Y.rank ≤ RB) (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ≤ (max RA RB : ℝ) * (opNorm X + opNorm Y) := by
  have h := mul_le_rank_mul_opNorm_add hX hY hEq
  have hA : (RA : ℝ) ≤ (max RA RB : ℕ) := Nat.cast_le.mpr (le_max_left RA RB)
  have hB : (RB : ℝ) ≤ (max RA RB : ℕ) := Nat.cast_le.mpr (le_max_right RA RB)
  have h1 : (RA : ℝ) * opNorm X ≤ (max RA RB : ℝ) * opNorm X :=
    mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_max] using hA) (opNorm_nonneg X)
  have h2 : (RB : ℝ) * opNorm Y ≤ (max RA RB : ℝ) * opNorm Y :=
    mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_max] using hB) (opNorm_nonneg Y)
  linarith

/-- Cross-term AM–GM/Cauchy–Schwarz bound `2 * a * b ≤ r₁ * f₂ + r₂ * f₁` without square roots. -/
private theorem two_mul_le_add_of_sq_le {a b r₁ r₂ f₁ f₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (h1 : a ^ 2 ≤ r₁ * f₁) (h2 : b ^ 2 ≤ r₂ * f₂) :
    2 * a * b ≤ r₁ * f₂ + r₂ * f₁ := by
  have hprod : a ^ 2 * b ^ 2 ≤ (r₁ * f₁) * (r₂ * f₂) :=
    mul_le_mul h1 h2 (sq_nonneg b) (mul_nonneg hr₁ hf₁)
  have hcross_sq : (2 * a * b) ^ 2 ≤ (r₁ * f₂ + r₂ * f₁) ^ 2 := by
    nlinarith [sq_nonneg (r₁ * f₂ - r₂ * f₁)]
  nlinarith [mul_nonneg hr₁ hf₂, mul_nonneg hr₂ hf₁]

/-- Elementary two-term Cauchy–Schwarz inequality without square roots. -/
private theorem sq_add_le_add_mul_add {a b r₁ r₂ f₁ f₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (h1 : a ^ 2 ≤ r₁ * f₁) (h2 : b ^ 2 ≤ r₂ * f₂) :
    (a + b) ^ 2 ≤ (r₁ + r₂) * (f₁ + f₂) := by
  have hcross := two_mul_le_add_of_sq_le hr₁ hr₂ hf₁ hf₂ h1 h2
  nlinarith

/-- **Frobenius lower bound**:
`(dX * dY) ^ 2 ≤ (RA + RB) * (frobSq X + frobSq Y)` whenever `X + partialTransposeRight Y = 1`
with `X.rank ≤ RA` and `Y.rank ≤ RB`. -/
theorem sq_mul_le_add_mul_frobSq_add
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hX : X.rank ≤ RA) (hY : Y.rank ≤ RB) (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ^ 2 ≤ ((RA + RB : ℕ) : ℝ) * (frobSq X + frobSq Y) := by
  have hnorm := mul_le_norm_trace_add_norm_trace hEq
  have hsq := sq_add_le_add_mul_add (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (frobSq_nonneg _) (frobSq_nonneg _)
    (norm_trace_sq_le_of_rank_le hX) (norm_trace_sq_le_of_rank_le hY)
  rw [Nat.cast_add]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hnorm 2).trans hsq

end CrossingBounds

/-! ### Section 4: Scaled orthogonal outer sums and projector saturation -/

section ProjectorSaturation

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- General properties of a scaled orthogonal outer-product sum
`scaledOrthogonalOuterSum s v = (s : 𝕜) • ∑ a : Fin r, vecMulVec (v a) (star (v a))` when the
vectors `v a` are pairwise orthogonal with constant squared norm `c > 0`. -/
theorem scaledOrthogonalOuterSum_props [Fintype ι] [DecidableEq ι] {r : ℕ}
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (v : Fin r → ι → 𝕜)
    (horth : ∀ a b : Fin r, ∑ x : ι, star (v a x) * v b x = if a = b then (c : 𝕜) else 0) :
    IsScaledProjectorSpec (scaledOrthogonalOuterSum s v) r (s * c) := by
  set M : Matrix ι ι 𝕜 := scaledOrthogonalOuterSum s v
  set C : Matrix ι (Fin r) 𝕜 := Matrix.of fun x a => ((Real.sqrt s : ℝ) : 𝕜) * v a x
  have hsq : ((Real.sqrt s : ℝ) : 𝕜) * ((Real.sqrt s : ℝ) : 𝕜) = (s : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hs.le]
  -- Factor `M = C * Cᴴ` to establish PSD and Hermiticity.
  have hM_eq_CC : M = C * Cᴴ := by
    ext x y
    change scaledOrthogonalOuterSum s v x y = (C * Cᴴ) x y
    rw [scaledOrthogonalOuterSum_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [C, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_mul,
      RCLike.conj_ofReal]
    rw [← hsq]
    ring
  have hpsd : M.PosSemidef := hM_eq_CC ▸ Matrix.posSemidef_self_mul_conjTranspose C
  have hherm : M.IsHermitian := hpsd.isHermitian
  -- Compute the Gram matrix `Cᴴ * C = (s * c) • 1` to obtain `M * M = (s * c) • M`.
  have hmul : M * M = ((s * c : ℝ) : 𝕜) • M := by
    have hCtC : Cᴴ * C = ((s * c : ℝ) : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
      ext a b
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hsum : ∑ x : ι, (Cᴴ) a x * C x b = (s : 𝕜) * ∑ x : ι, star (v a x) * v b x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [C, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_mul,
          RCLike.conj_ofReal]
        rw [← hsq]
        ring
      rw [hsum, horth a b, RCLike.ofReal_mul]
      split_ifs <;> ring
    calc M * M = C * (Cᴴ * C) * Cᴴ := by
          rw [hM_eq_CC]
          simp only [Matrix.mul_assoc]
      _ = C * (((s * c : ℝ) : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜)) * Cᴴ := by rw [hCtC]
      _ = ((s * c : ℝ) : 𝕜) • (C * Cᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = ((s * c : ℝ) : 𝕜) • M := by rw [hM_eq_CC]
  -- Evaluate trace, squared Frobenius norm, rank, and operator norm from `M * M = (s * c) • M`.
  have htr : M.trace = (((r : ℝ) * (s * c) : ℝ) : 𝕜) := by
    simp only [M, scaledOrthogonalOuterSum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have htr1 : ∀ a : Fin r, (Matrix.vecMulVec (v a) (star (v a))).trace = (c : 𝕜) := fun a => by
      simpa only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        ↓reduceIte, mul_comm] using horth a a
    simp [htr1]
    ring
  have hfrob : frobSq M = (r : ℝ) * (s * c) ^ 2 := by
    rw [frobSq_eq_re_trace_conjTranspose_mul_self, hherm.eq, hmul, Matrix.trace_smul, htr,
      smul_eq_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    ring
  have hrank : M.rank = r := by
    refine le_antisymm ?_ ?_
    · rw [hM_eq_CC]
      exact (Matrix.rank_mul_le_left C Cᴴ).trans (by
        simpa only [Fintype.card_fin] using Matrix.rank_le_card_width C)
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact Nat.zero_le _
      · have hcs := norm_trace_sq_le_rank_mul_frobSq M
        rw [htr, hfrob, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at hcs
        have hpos : 0 < (r : ℝ) * (s * c) ^ 2 := by positivity
        exact Nat.cast_le.mp (by nlinarith : (r : ℝ) ≤ (M.rank : ℝ))
  have hop : 0 < r → opNorm M = s * c := by
    intro hr
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hs.le hc.le) fun u => ?_
      by_cases hMu : ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ = 0
      · rw [hMu]
        exact mul_nonneg (mul_nonneg hs.le hc.le) (norm_nonneg u)
      · have hpos : 0 < ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hMu)
        have hsq_u : ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ ^ 2 ≤
            (s * c) * ‖u‖ * ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ := by
          have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ ^ 2 =
              RCLike.re (inner 𝕜 u (((s * c : ℝ) : 𝕜) • (Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u)) := by
            rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
            congr 1
            change inner 𝕜 (M.toEuclideanLin u) (M.toEuclideanLin u) = _
            rw [← LinearMap.adjoint_inner_right M.toEuclideanLin,
              ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hherm.eq]
            have hMM : M.toEuclideanLin (M.toEuclideanLin u) =
                ((s * c : ℝ) : 𝕜) • (Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u := by
              ext i
              change (M *ᵥ (M *ᵥ u.ofLp)) i = (((s * c : ℝ) : 𝕜) • (M *ᵥ u.ofLp)) i
              rw [Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec]
            rw [hMM]
          rw [h1, inner_smul_right, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
          have hcs : RCLike.re (inner 𝕜 u ((Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u)) ≤
              ‖u‖ * ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) M) u‖ :=
            (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
          nlinarith [mul_nonneg hs.le hc.le]
        nlinarith
    · have htr_le := norm_trace_le_rank_mul_opNorm M
      rw [htr, hrank, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at htr_le
      have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      nlinarith
  exact ⟨hpsd, hherm, hmul, htr, hfrob, hrank, hop⟩

/-- Equality condition for the two-term Cauchy–Schwarz inequality. -/
private theorem sq_add_eq_add_mul_add_imp {a b r₁ r₂ f₁ f₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (h1 : a ^ 2 ≤ r₁ * f₁) (h2 : b ^ 2 ≤ r₂ * f₂)
    (heq : (a + b) ^ 2 = (r₁ + r₂) * (f₁ + f₂)) :
    r₁ * f₂ = r₂ * f₁ ∧ a ^ 2 = r₁ * f₁ ∧ b ^ 2 = r₂ * f₂ := by
  have hcross := two_mul_le_add_of_sq_le hr₁ hr₂ hf₁ hf₂ h1 h2
  have h2eq : 2 * a * b = r₁ * f₂ + r₂ * f₁ := by linarith
  have h1eq : a ^ 2 = r₁ * f₁ := by linarith
  have h2eq' : b ^ 2 = r₂ * f₂ := by linarith
  have hdiff : (r₁ * f₂ - r₂ * f₁) ^ 2 = 0 := by nlinarith
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff), h1eq, h2eq'⟩

private theorem eq_of_sq_eq_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

/-- Any matrix with `A.rank ≤ R`, `Re(tr A) = R * c`, and `frobSq A = R * c ^ 2` (`c > 0`) is
`c` times a rank-`R` Hermitian orthogonal projector. -/
private theorem eq_smul_projector_of_rank_trace_frobSq [Fintype ι]
    {R : ℕ} {c : ℝ} (hc : 0 < c) {A : Matrix ι ι 𝕜}
    (hA_rk : A.rank ≤ R) (hA_re : RCLike.re A.trace = (R : ℝ) * c)
    (hA_frob : frobSq A = (R : ℝ) * c ^ 2) :
    ∃ P : Matrix ι ι 𝕜, IsHermitianProjector P R ∧ A = (c : 𝕜) • P := by
  classical
  -- Step 1: force `A.rank = R` via trace–Frobenius Cauchy–Schwarz.
  have hRk_eq : A.rank = R := by
    rcases Nat.eq_zero_or_pos R with rfl | hRpos
    · exact Nat.le_zero.mp hA_rk
    · have hcsA := norm_trace_sq_le_rank_mul_frobSq A
      have hnorm_ge : (R : ℝ) * c ≤ ‖A.trace‖ := hA_re ▸ RCLike.re_le_norm A.trace
      have hsqA : ((R : ℝ) * c) ^ 2 ≤ (A.rank : ℝ) * ((R : ℝ) * c ^ 2) :=
        (pow_le_pow_left₀ (by positivity) hnorm_ge 2).trans (hA_frob ▸ hcsA)
      have hpos : 0 < (R : ℝ) * c ^ 2 := by positivity
      exact le_antisymm hA_rk (Nat.cast_le.mp (by nlinarith : (R : ℝ) ≤ (A.rank : ℝ)))
  -- Step 2: form the orthogonal projector `P` onto `range A.toEuclideanLin`.
  obtain ⟨b₁, _, _, _, _⟩ := exists_orthonormalBasis_range A
  set v : Fin A.rank → ι → 𝕜 := fun i => (b₁ i : EuclideanSpace 𝕜 ι).ofLp
  have horth : ∀ a b : Fin A.rank,
      ∑ x, star (v a x) * v b x = if a = b then ((1 : ℝ) : 𝕜) else 0 := by
    intro a b
    have hi := (orthonormal_iff_ite.mp b₁.orthonormal) a b
    simpa only [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, ← starRingEnd_apply,
      RCLike.ofReal_one, v, mul_comm] using hi
  have hPprops := scaledOrthogonalOuterSum_props zero_lt_one zero_lt_one v horth
  set P : Matrix ι ι 𝕜 := scaledOrthogonalOuterSum 1 v
  have hP_proj : IsHermitianProjector P R :=
    ⟨hPprops.isHermitian,
      by simpa only [mul_one, RCLike.ofReal_one, one_smul] using hPprops.mul_self,
      hPprops.rank_eq.trans hRk_eq⟩
  have hP_frob : frobSq P = (R : ℝ) := by
    simpa only [mul_one, one_pow, hRk_eq] using hPprops.frobSq_eq
  -- Step 3: verify `P * A = A` columnwise using the orthonormal expansion in `b₁`.
  have hPA : P * A = A := by
    ext p q
    have hcol : A.toEuclideanLin (EuclideanSpace.single q 1) ∈
        LinearMap.range A.toEuclideanLin := LinearMap.mem_range_self _ _
    set colS : LinearMap.range A.toEuclideanLin := ⟨_, hcol⟩
    have hcol_at : ∀ r : ι, (colS : EuclideanSpace 𝕜 ι).ofLp r = A r q := by
      intro r
      change (A *ᵥ (EuclideanSpace.single q (1 : 𝕜)).ofLp) r = A r q
      simp only [PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]
    have hrep := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val (b₁.sum_repr' colS))) p
    rw [hcol_at p] at hrep
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul] at hrep
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrep
    rw [← hrep]
    simp only [P, Matrix.mul_apply, scaledOrthogonalOuterSum_apply, RCLike.ofReal_one, one_mul, v]
    have hlhs : ∑ x : ι, (∑ a : Fin A.rank, (b₁ a : EuclideanSpace 𝕜 ι).ofLp p *
          star ((b₁ a : EuclideanSpace 𝕜 ι).ofLp x)) * A x q =
        ∑ x : ι, ∑ a : Fin A.rank, (b₁ a : EuclideanSpace 𝕜 ι).ofLp p *
          star ((b₁ a : EuclideanSpace 𝕜 ι).ofLp x) * A x q :=
      Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hcol_at r, RCLike.star_def]
    ring
  -- Step 4: expand `frobSq (A - c • P) = 0` to conclude `A = c • P`.
  have hdiff0 : frobSq (A - (c : 𝕜) • P) = 0 := by
    rw [frobSq_eq_re_trace_conjTranspose_mul_self]
    have hexp : (A - (c : 𝕜) • P)ᴴ * (A - (c : 𝕜) • P) =
        Aᴴ * A - (c : 𝕜) • (Aᴴ * P) - (c : 𝕜) • (Pᴴ * A) + ((c ^ 2 : ℝ) : 𝕜) • (Pᴴ * P) := by
      ext p q
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, RCLike.star_def,
        RCLike.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        RCLike.ofReal_pow]
      ring
    have hAP_re : RCLike.re (Aᴴ * P).trace = RCLike.re A.trace := by
      have h1 : (Aᴴ * P)ᴴ = P * A := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP_proj.isHermitian.eq]
      have h2 : (Aᴴ * P).trace = star A.trace := by
        calc (Aᴴ * P).trace = star ((Aᴴ * P)ᴴ).trace := by
              rw [Matrix.trace_conjTranspose, star_star]
          _ = star A.trace := by rw [h1, hPA]
      rw [h2, RCLike.star_def, RCLike.conj_re]
    have hsmul_re : ∀ (r : ℝ) (z : 𝕜), RCLike.re ((r : 𝕜) * z) = r * RCLike.re z := by
      intro r z
      rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, map_add, map_sub, map_sub, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hsmul_re, hsmul_re, hsmul_re,
      ← frobSq_eq_re_trace_conjTranspose_mul_self A,
      ← frobSq_eq_re_trace_conjTranspose_mul_self P, hP_proj.isHermitian.eq, hPA, hAP_re, hA_re,
      hA_frob, hP_frob]
    ring
  exact ⟨P, hP_proj, sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp hdiff0)⟩

/-- For any Hermitian orthogonal projector `P` of rank `r` and real scalar `c`,
`frobSq (c • P) = r * c ^ 2`. -/
private theorem frobSq_smul_projector [Fintype ι] {r : ℕ}
    {P : Matrix ι ι 𝕜} (hP : IsHermitianProjector P r) (c : ℝ) :
    frobSq ((c : 𝕜) • P) = (r : ℝ) * c ^ 2 := by
  classical
  have hPh := hP.isHermitian
  have hPi := hP.mul_self
  have hf1 : frobSq ((c : 𝕜) • P) = c ^ 2 * frobSq P := by
    simp only [frobSq, Matrix.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
      mul_pow, sq_abs, ← Finset.mul_sum]
  rw [hf1, frobSq_eq_re_trace_conjTranspose_mul_self, hPh.eq, hPi]
  -- Every eigenvalue of a Hermitian idempotent lies in `{0, 1}`, so `tr P = rank P`.
  have htr_eq : P.trace = (P.rank : 𝕜) := by
    rw [hPh.trace_eq_sum_eigenvalues, hPh.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have heig : ∀ i, hPh.eigenvalues i = 0 ∨ hPh.eigenvalues i = 1 := by
      intro i
      have hv := hPh.mulVec_eigenvectorBasis i
      have hv2 : (P * P) *ᵥ ⇑(hPh.eigenvectorBasis i) =
          (hPh.eigenvalues i * hPh.eigenvalues i) • ⇑(hPh.eigenvectorBasis i) := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
      rw [hPi, hv] at hv2
      have hne : (⇑(hPh.eigenvectorBasis i) : ι → 𝕜) ≠ 0 :=
        (WithLp.ofLp_eq_zero 2).ne.mpr (hPh.eigenvectorBasis.orthonormal.ne_zero i)
      have hsub : (hPh.eigenvalues i - hPh.eigenvalues i * hPh.eigenvalues i) •
          (⇑(hPh.eigenvectorBasis i) : ι → 𝕜) = 0 := by
        rw [sub_smul, hv2, sub_self]
      have hcoef : hPh.eigenvalues i - hPh.eigenvalues i * hPh.eigenvalues i = 0 := by
        rcases smul_eq_zero.mp hsub with h0 | h0
        · exact h0
        · exact (hne h0).elim
      have hfac : hPh.eigenvalues i * (1 - hPh.eigenvalues i) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    rw [← Finset.sum_filter_ne_zero]
    have h1 : ∑ x ∈ Finset.univ.filter (fun i => (hPh.eigenvalues i : 𝕜) ≠ 0),
        (hPh.eigenvalues x : 𝕜) =
        ∑ _x ∈ Finset.univ.filter (fun i => hPh.eigenvalues i ≠ 0), (1 : 𝕜) := by
      refine Finset.sum_congr ?_ fun x hx => ?_
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, RCLike.ofReal_eq_zero]
      · have hne : hPh.eigenvalues x ≠ 0 := (Finset.mem_filter.mp hx).2
        rcases heig x with h0 | h1
        · exact (hne h0).elim
        · simp only [h1, RCLike.ofReal_one]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [htr_eq, hP.rank_eq, RCLike.natCast_re, mul_comm]

/-- **Exact projector-saturation characterization of the Frobenius lower bound**:
for `0 < dX`, `0 < dY`, `X.rank ≤ RA`, `Y.rank ≤ RB`, and `X + partialTransposeRight Y = 1` over
`ℝ` or `ℂ`, equality `(dX * dY) ^ 2 = (RA + RB) * (frobSq X + frobSq Y)` holds iff `X` and `Y`
are `((dX * dY) / (RA + RB))` times Hermitian orthogonal projectors of ranks `RA` and `RB`. -/
theorem sq_mul_eq_add_mul_frobSq_add_iff {dX dY RA RB : ℕ}
    (hdX : 0 < dX) (hdY : 0 < dY)
    {X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜}
    (hX : X.rank ≤ RA) (hY : Y.rank ≤ RB) (hEq : X + partialTransposeRight Y = 1) :
    ((dX * dY : ℕ) : ℝ) ^ 2 = ((RA + RB : ℕ) : ℝ) * (frobSq X + frobSq Y) ↔
      ∃ PX PY : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜,
        IsHermitianProjector PX RA ∧ IsHermitianProjector PY RB ∧
        X = ((((dX * dY : ℕ) : ℝ) / ((RA + RB : ℕ) : ℝ) : ℝ) : 𝕜) • PX ∧
        Y = ((((dX * dY : ℕ) : ℝ) / ((RA + RB : ℕ) : ℝ) : ℝ) : 𝕜) • PY := by
  have hd_pos : (0 : ℝ) < ((dX * dY : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hdX hdY)
  have htr := trace_add_trace_of_partialTranspose_eq_one hEq
  have hR_pos : 0 < RA + RB := by
    by_contra h0
    have h0' : RA + RB = 0 := Nat.eq_zero_of_not_pos h0
    have hsq := sq_mul_le_add_mul_frobSq_add hX hY hEq
    rw [h0', Nat.cast_zero, zero_mul] at hsq
    nlinarith
  have hR_posR : (0 : ℝ) < ((RA + RB : ℕ) : ℝ) := Nat.cast_pos.mpr hR_pos
  set c : ℝ := ((dX * dY : ℕ) : ℝ) / ((RA + RB : ℕ) : ℝ)
  have hc_pos : 0 < c := div_pos hd_pos hR_posR
  constructor
  · -- Forward direction: pin down `Re(tr X)`, `Re(tr Y)`, `frobSq X`, and `frobSq Y`.
    intro heq
    have hXsq : ‖X.trace‖ ^ 2 ≤ (RA : ℝ) * frobSq X := norm_trace_sq_le_of_rank_le hX
    have hYsq : ‖Y.trace‖ ^ 2 ≤ (RB : ℝ) * frobSq Y := norm_trace_sq_le_of_rank_le hY
    have hre_sum : RCLike.re X.trace + RCLike.re Y.trace = ((dX * dY : ℕ) : ℝ) := by
      have := congrArg RCLike.re htr
      simpa only [map_add, RCLike.natCast_re] using this
    have hreX : RCLike.re X.trace ≤ ‖X.trace‖ := RCLike.re_le_norm _
    have hreY : RCLike.re Y.trace ≤ ‖Y.trace‖ := RCLike.re_le_norm _
    have hnorm_sum : ((dX * dY : ℕ) : ℝ) ≤ ‖X.trace‖ + ‖Y.trace‖ := by linarith
    have hcs := sq_add_le_add_mul_add (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (frobSq_nonneg _) (frobSq_nonneg _) hXsq hYsq
    have hnorm_eq : ‖X.trace‖ + ‖Y.trace‖ = ((dX * dY : ℕ) : ℝ) := by
      have hsq_le : ((dX * dY : ℕ) : ℝ) ^ 2 ≤ (‖X.trace‖ + ‖Y.trace‖) ^ 2 :=
        pow_le_pow_left₀ hd_pos.le hnorm_sum 2
      have hsq_ge : (‖X.trace‖ + ‖Y.trace‖) ^ 2 ≤ ((dX * dY : ℕ) : ℝ) ^ 2 := by
        rw [heq, Nat.cast_add]
        exact hcs
      exact eq_of_sq_eq_sq_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hd_pos.le
        (le_antisymm hsq_ge hsq_le)
    have hreX_eq : RCLike.re X.trace = ‖X.trace‖ := by linarith
    have hreY_eq : RCLike.re Y.trace = ‖Y.trace‖ := by linarith
    have hcs_eq : (‖X.trace‖ + ‖Y.trace‖) ^ 2 = ((RA : ℝ) + (RB : ℝ)) * (frobSq X + frobSq Y) := by
      rw [hnorm_eq, heq, Nat.cast_add]
    obtain ⟨hcross_eq, hX_sq_eq, hY_sq_eq⟩ := sq_add_eq_add_mul_add_imp
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (frobSq_nonneg _) (frobSq_nonneg _)
      hXsq hYsq hcs_eq
    have hfrob_sum : frobSq X + frobSq Y = ((RA : ℝ) + (RB : ℝ)) * c ^ 2 := by
      have hcR : ((RA + RB : ℕ) : ℝ) * c = ((dX * dY : ℕ) : ℝ) := mul_div_cancel₀ _ hR_posR.ne'
      have h1 : ((RA + RB : ℕ) : ℝ) * (frobSq X + frobSq Y) =
          ((RA + RB : ℕ) : ℝ) * (((RA + RB : ℕ) : ℝ) * c ^ 2) := by
        rw [← heq, ← hcR]
        ring
      simpa only [Nat.cast_add] using mul_left_cancel₀ hR_posR.ne' h1
    have hfrobX : frobSq X = (RA : ℝ) * c ^ 2 := by
      have h1 : ((RA : ℝ) + (RB : ℝ)) * frobSq X =
          ((RA : ℝ) + (RB : ℝ)) * ((RA : ℝ) * c ^ 2) := by
        calc ((RA : ℝ) + (RB : ℝ)) * frobSq X
            = (RA : ℝ) * frobSq X + (RB : ℝ) * frobSq X := by ring
          _ = (RA : ℝ) * frobSq X + (RA : ℝ) * frobSq Y := by rw [hcross_eq]
          _ = (RA : ℝ) * (frobSq X + frobSq Y) := by ring
          _ = (RA : ℝ) * (((RA : ℝ) + (RB : ℝ)) * c ^ 2) := by rw [hfrob_sum]
          _ = ((RA : ℝ) + (RB : ℝ)) * ((RA : ℝ) * c ^ 2) := by ring
      exact mul_left_cancel₀ (Nat.cast_add (R := ℝ) RA RB ▸ hR_posR.ne') h1
    have hfrobY : frobSq Y = (RB : ℝ) * c ^ 2 := by linarith [hfrobX, hfrob_sum]
    have hnormX : ‖X.trace‖ = (RA : ℝ) * c :=
      eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hc_pos.le) <| by
        rw [hX_sq_eq, hfrobX]
        ring
    have hnormY : ‖Y.trace‖ = (RB : ℝ) * c :=
      eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hc_pos.le) <| by
        rw [hY_sq_eq, hfrobY]
        ring
    -- Apply the single-matrix projector rigidity lemma to `X` and `Y`.
    obtain ⟨PX, hPX, hXeq⟩ :=
      eq_smul_projector_of_rank_trace_frobSq hc_pos hX (hreX_eq.trans hnormX) hfrobX
    obtain ⟨PY, hPY, hYeq⟩ :=
      eq_smul_projector_of_rank_trace_frobSq hc_pos hY (hreY_eq.trans hnormY) hfrobY
    exact ⟨PX, PY, hPX, hPY, hXeq, hYeq⟩
  · -- Reverse direction: compute `frobSq (c • PX) + frobSq (c • PY)` directly.
    rintro ⟨PX, PY, hPX, hPY, rfl, rfl⟩
    rw [frobSq_smul_projector hPX c, frobSq_smul_projector hPY c]
    have hcR : ((RA + RB : ℕ) : ℝ) * c = ((dX * dY : ℕ) : ℝ) := mul_div_cancel₀ _ hR_posR.ne'
    calc ((dX * dY : ℕ) : ℝ) ^ 2 = (((RA + RB : ℕ) : ℝ) * c) ^ 2 := by rw [hcR]
      _ = ((RA + RB : ℕ) : ℝ) * ((RA : ℝ) * c ^ 2 + (RB : ℝ) * c ^ 2) := by
          rw [Nat.cast_add]
          ring

end ProjectorSaturation

end Cslib.Matrix.PartialTransposeCrossing
