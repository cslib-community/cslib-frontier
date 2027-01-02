/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, dimension as the trace of an orthogonal projection)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.FinDist
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Dimension as the trace of an orthogonal projection

The dimension of a subspace `V` of `EuclideanSpace ℝ α` is the trace of the orthogonal projection
onto `V`, the sum of its diagonal entries `Cslib.ForMathlib.Submodule.projDiag V a`. If no vector
of `V` puts more than a fraction `K a` of its squared length on the coordinate `a`, the diagonal
entry at `a` is at most `K a`, so `V` has dimension at most `∑ a, K a`. A second moment method
bounds the squared length of the projection of a vector from below.

These are the linear-algebra steps of Section 4 of [AnthropicCryptoNotes2026OrProbabilisticDegree].

## Main definitions

* `Cslib.ForMathlib.Submodule.projDiag`: the diagonal entry at `a` of the orthogonal projection.

## Main results

* `Cslib.ForMathlib.Submodule.sum_projDiag`: the diagonal entries sum to the dimension.
* `Cslib.ForMathlib.Submodule.projDiag_orthogonal`: the entries of the projection onto the
  orthogonal complement are `1 - projDiag V a`.
* `Cslib.ForMathlib.Submodule.sq_apply_le_of_mem`: a vector of `V` has at most a fraction
  `projDiag V a` of its squared length on the coordinate `a`.
* `Cslib.ForMathlib.Submodule.finrank_le_sum`: **the trace bound**.
* `Cslib.ForMathlib.Submodule.le_mul_norm_starProjection_sq`: the second moment method for a
  random vector of `V`.

## References

* [Claude (Anthropic crypto-notes 000209), *The probabilistic degree of OR over the reals is
  logarithmic*, Section 4 and Lemma 4.3][AnthropicCryptoNotes2026OrProbabilisticDegree]
-/

public section

namespace Cslib.ForMathlib.Submodule

open Finset Module RealInnerProductSpace
open EuclideanSpace (basisFun basisFun_inner inner_basisFun_real)

variable {α : Type*} [Fintype α] {V : Submodule ℝ (EuclideanSpace ℝ α)} {u : EuclideanSpace ℝ α}

/-- The Cauchy–Schwarz inequality for a vector `u` of `V`: only the projection of `v` onto `V`
counts. -/
theorem sq_inner_le_of_mem (hu : u ∈ V) (v : EuclideanSpace ℝ α) :
    ⟪u, v⟫ ^ 2 ≤ ‖V.starProjection v‖ ^ 2 * ‖u‖ ^ 2 := by
  have same : ⟪V.starProjection v, u⟫ = ⟪u, v⟫ := by
    rw [V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.2 hu, real_inner_comm]
  simpa only [same, real_inner_self_eq_norm_sq, sq] using
    real_inner_mul_inner_self_le (V.starProjection v) u

variable (V) in
/-- The diagonal entry at `a` of the orthogonal projection onto `V`. -/
noncomputable def projDiag (a : α) : ℝ :=
  V.starProjection (basisFun α ℝ a) a

theorem projDiag_eq_norm_sq (a : α) :
    projDiag V a = ‖V.starProjection (basisFun α ℝ a)‖ ^ 2 := by
  rw [projDiag, ← inner_basisFun_real]
  exact V.re_inner_starProjection_eq_normSq _

theorem projDiag_nonneg (a : α) : 0 ≤ projDiag V a :=
  (sq_nonneg _).trans_eq (projDiag_eq_norm_sq a).symm

/-- The diagonal of the projection onto the orthogonal complement. -/
theorem projDiag_orthogonal (a : α) : projDiag Vᗮ a = 1 - projDiag V a := by
  classical
  simp [projDiag]

/-- A vector of `V` has at most a fraction `projDiag V a` of its squared length on the coordinate
`a`. -/
theorem sq_apply_le_of_mem (hu : u ∈ V) (a : α) : u a ^ 2 ≤ projDiag V a * ‖u‖ ^ 2 := by
  rw [projDiag_eq_norm_sq, ← inner_basisFun_real]
  exact sq_inner_le_of_mem hu _

variable (V)

/-- The diagonal entries of the projection onto `V` sum to the dimension of `V`. -/
theorem sum_projDiag : ∑ a, projDiag V a = finrank ℝ V := by
  have projection : LinearMap.IsProj V V.starProjection.toLinearMap :=
    ⟨V.starProjection_apply_mem, fun _ => V.starProjection_eq_self_iff.2⟩
  rw [← projection.trace, LinearMap.trace_eq_sum_inner _ (basisFun α ℝ)]
  simp only [basisFun_inner, projDiag, ContinuousLinearMap.coe_coe]

/-- **The trace bound.** If no vector of `V` has more than a fraction `K a` of its squared length
on the coordinate `a`, then `V` has dimension at most `∑ a, K a`. -/
theorem finrank_le_sum (K : α → ℝ) (nonneg : ∀ a, 0 ≤ K a)
    (h : ∀ u ∈ V, ∀ a, u a ^ 2 ≤ K a * ‖u‖ ^ 2) : finrank ℝ V ≤ ∑ a, K a := by
  rw [← sum_projDiag]
  gcongr with a
  have column := h _ (V.starProjection_apply_mem (basisFun α ℝ a)) a
  rw [← projDiag, ← projDiag_eq_norm_sq] at column
  nlinarith [nonneg a, projDiag_nonneg (V := V) a]

variable {V}

/-- **The second moment method.** If random vectors `z` of `V` have mean inner product `σ` with
`v`, and two independent ones have mean inner product at most `σ β` with each other, then
`σ ≤ β ‖Π v‖²`, where `Π` is the projection onto `V`. -/
theorem le_mul_norm_starProjection_sq {Ω : Type*} [Fintype Ω] (ν : Cslib.Probability.FinDist ℝ Ω)
    {z : Ω → EuclideanSpace ℝ α} {v : EuclideanSpace ℝ α} {σ β : ℝ} (hβ : 0 ≤ β)
    (mem : ∀ ω, z ω ∈ V) (first : (ν.expect fun ω => ⟪z ω, v⟫) = σ)
    (second : (ν.expect fun ω => ν.expect fun ω' => ⟪z ω, z ω'⟫) ≤ σ * β) :
    σ ≤ β * ‖V.starProjection v‖ ^ 2 := by
  let u := ∑ ω, ν.pmf ω • z ω
  have mean (w) : ⟪u, w⟫ = ν.expect fun ω => ⟪z ω, w⟫ := by
    simp only [u, Cslib.Probability.FinDist.expect, sum_inner, real_inner_smul_left]
  have short : ‖u‖ ^ 2 ≤ σ * β := by
    rw [← real_inner_self_eq_norm_sq, mean]
    refine le_trans (le_of_eq ?_) second
    refine ν.expect_congr fun ω => ?_
    rw [real_inner_comm, mean]
    exact ν.expect_congr fun ω' => real_inner_comm _ _
  have cauchy := sq_inner_le_of_mem (V.sum_mem fun ω _ => V.smul_mem _ (mem ω) : u ∈ V) v
  rw [mean v, first] at cauchy
  nlinarith [mul_le_mul_of_nonneg_left short (sq_nonneg ‖V.starProjection v‖),
    mul_nonneg hβ (sq_nonneg ‖V.starProjection v‖)]

end Cslib.ForMathlib.Submodule
