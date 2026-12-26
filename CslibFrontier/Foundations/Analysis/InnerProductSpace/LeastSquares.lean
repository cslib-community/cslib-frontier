/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/InnerProductSpace/GramMatrix.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Linear least squares

The best approximation of a vector `y` by a linear combination `∑ i, a i • v i` of given vectors is
the one whose error is orthogonal to every `v i`. In coordinates these are the normal equations
`gram 𝕜 v *ᵥ a = fun i => ⟪v i, y⟫`.

Mathlib has the orthogonal projection onto a complete subspace. This file is about the
coefficients. The vectors may be linearly dependent. The space may be seminormed.

## Main results

* `Cslib.ForMathlib.Matrix.gram_mulVec_eq_iff`: the normal equations say that the error is
  orthogonal to the `v i`.
* `Cslib.ForMathlib.Matrix.norm_sub_sum_sq_of_gram_mulVec_eq`: the squared error of any other
  coefficients.
* `Cslib.ForMathlib.Matrix.forall_norm_sub_sum_le_iff`: coefficients are optimal exactly if they
  solve the normal equations.
* `Cslib.ForMathlib.norm_sub_smul_sq`: the squared error of a multiple of one vector.
* `Cslib.ForMathlib.Matrix.exists_gram_mulVec_eq`: the normal equations always have a solution.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.2
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Cslib.ForMathlib

namespace Matrix

variable {𝕜 E ι : Type*} [RCLike 𝕜] [Fintype ι]

section Seminormed

variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {v : ι → E} {y : E} {a : ι → 𝕜}

/-- The Gram matrix times coefficients gives the inner products with the linear combination. -/
theorem gram_mulVec_apply (v : ι → E) (a : ι → 𝕜) (i : ι) :
    (gram 𝕜 v *ᵥ a) i = ⟪v i, ∑ j, a j • v j⟫_𝕜 := by
  simp [mulVec, dotProduct, inner_sum, inner_smul_right, mul_comm]

/-- The normal equations say that the error is orthogonal to every `v i`. -/
theorem gram_mulVec_eq_iff :
    gram 𝕜 v *ᵥ a = (fun i => ⟪v i, y⟫_𝕜) ↔ ∀ i, ⟪v i, y - ∑ j, a j • v j⟫_𝕜 = 0 := by
  simp only [funext_iff, gram_mulVec_apply, inner_sub_right, sub_eq_zero]
  exact forall_congr' fun _ => eq_comm

/-- **Pythagoras for least squares**: the squared error of any coefficients `b`, in terms of a
solution `a` of the normal equations. -/
theorem norm_sub_sum_sq_of_gram_mulVec_eq (ha : gram 𝕜 v *ᵥ a = fun i => ⟪v i, y⟫_𝕜)
    (b : ι → 𝕜) : ‖y - ∑ i, b i • v i‖ ^ 2 =
      ‖y - ∑ i, a i • v i‖ ^ 2 + ‖∑ i, (b i - a i) • v i‖ ^ 2 := by
  have h : ⟪∑ i, (b i - a i) • v i, y - ∑ i, a i • v i⟫_𝕜 = 0 := by
    simp [sum_inner, inner_smul_left, gram_mulVec_eq_iff.1 ha]
  have e : y - ∑ i, b i • v i = (y - ∑ i, a i • v i) - ∑ i, (b i - a i) • v i := by
    simp only [sub_smul, Finset.sum_sub_distrib]; abel
  rw [e, norm_sub_sq (𝕜 := 𝕜), inner_eq_zero_symm.1 h]
  simp

/-- The least squared error is the squared norm of `y` less that of the approximation. -/
theorem norm_sub_sum_sq_eq_sub_of_gram_mulVec_eq (ha : gram 𝕜 v *ᵥ a = fun i => ⟪v i, y⟫_𝕜) :
    ‖y - ∑ i, a i • v i‖ ^ 2 = ‖y‖ ^ 2 - ‖∑ i, a i • v i‖ ^ 2 := by
  have h := norm_sub_sum_sq_of_gram_mulVec_eq ha 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero, zero_sub, neg_smul,
    Finset.sum_neg_distrib, norm_neg] at h
  linarith

end Seminormed

end Matrix

section OneVector

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The coefficient `⟪v, y⟫ / ‖v‖ ^ 2` solves the normal equation of one vector, also if
`‖v‖ = 0`. -/
private theorem inner_div_mul_norm_sq (v y : E) :
    ⟪v, y⟫_𝕜 / ((‖v‖ ^ 2 : ℝ) : 𝕜) * ((‖v‖ ^ 2 : ℝ) : 𝕜) = ⟪v, y⟫_𝕜 := by
  by_cases hv : ‖v‖ = 0
  · rw [inner_eq_zero_of_left y hv, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ (RCLike.ofReal_ne_zero.2 (pow_ne_zero 2 hv))

/-- The squared error of a multiple of one vector `v`. The best multiple is `⟪v, y⟫ / ‖v‖ ^ 2`,
which is zero if `‖v‖ = 0`. -/
theorem norm_sub_smul_sq (v y : E) (c : 𝕜) :
    ‖y - c • v‖ ^ 2 = ‖y‖ ^ 2 + (‖c - ⟪v, y⟫_𝕜 / ((‖v‖ ^ 2 : ℝ) : 𝕜)‖ ^ 2 -
      ‖⟪v, y⟫_𝕜 / ((‖v‖ ^ 2 : ℝ) : 𝕜)‖ ^ 2) * ‖v‖ ^ 2 := by
  have h : gram 𝕜 (fun _ : Unit => v) *ᵥ (fun _ => ⟪v, y⟫_𝕜 / ((‖v‖ ^ 2 : ℝ) : 𝕜)) =
      fun _ => ⟪v, y⟫_𝕜 := by
    funext i
    rw [Matrix.gram_mulVec_apply, Fintype.sum_unique, inner_smul_right, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, inner_div_mul_norm_sq]
  have h₁ := Matrix.norm_sub_sum_sq_of_gram_mulVec_eq h fun _ => c
  have h₂ := Matrix.norm_sub_sum_sq_eq_sub_of_gram_mulVec_eq h
  simp only [Fintype.sum_unique, norm_smul, mul_pow] at h₁ h₂
  rw [h₁, h₂]
  ring

end OneVector

namespace Matrix

variable {𝕜 E ι : Type*} [RCLike 𝕜] [Fintype ι]

section Seminormed

variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {v : ι → E} {y : E} {a : ι → 𝕜}

/-- **The orthogonality principle**: coefficients have the least error exactly if they solve the
normal equations. -/
theorem forall_norm_sub_sum_le_iff :
    (∀ b : ι → 𝕜, ‖y - ∑ i, a i • v i‖ ≤ ‖y - ∑ i, b i • v i‖) ↔
      gram 𝕜 v *ᵥ a = fun i => ⟪v i, y⟫_𝕜 := by
  classical
  constructor
  · intro h
    refine gram_mulVec_eq_iff.2 fun i => ?_
    set e := y - ∑ j, a j • v j with he
    set c : 𝕜 := ⟪v i, e⟫_𝕜 / ((‖v i‖ ^ 2 : ℝ) : 𝕜) with hc
    have hb := h fun j => a j + if j = i then c else 0
    have e' : y - ∑ j, (a j + if j = i then c else 0) • v j = e - c • v i := by
      simp [he, add_smul, Finset.sum_add_distrib, ite_smul, sub_sub]
    rw [e', ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_smul_sq, ← hc, sub_self,
      norm_zero, zero_pow two_ne_zero, zero_sub, neg_mul] at hb
    have h0 : ‖c‖ ^ 2 * ‖v i‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    rw [← inner_div_mul_norm_sq (v i) e, ← hc]
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0), zero_mul]
    · rw [h0, RCLike.ofReal_zero, mul_zero]
  · intro h b
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sum_sq_of_gram_mulVec_eq h b]
    exact le_add_of_nonneg_right (sq_nonneg _)

end Seminormed

private theorem exists_gram_mulVec_eq_of_normed [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (v : ι → E) (y : E) : ∃ a : ι → 𝕜, gram 𝕜 v *ᵥ a = fun i => ⟪v i, y⟫_𝕜 := by
  let K := Submodule.span 𝕜 (Set.range v)
  have : FiniteDimensional 𝕜 K := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1
    (K.starProjection_apply_mem y)
  refine ⟨a, gram_mulVec_eq_iff.2 fun i => ?_⟩
  rw [ha]
  exact inner_eq_zero_symm.1
    (K.starProjection_inner_eq_zero y (v i) (Submodule.subset_span ⟨i, rfl⟩))

/-- The normal equations always have a solution, also for linearly dependent vectors. -/
theorem exists_gram_mulVec_eq [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] (v : ι → E)
    (y : E) : ∃ a : ι → 𝕜, gram 𝕜 v *ᵥ a = fun i => ⟪v i, y⟫_𝕜 := by
  obtain ⟨a, ha⟩ := exists_gram_mulVec_eq_of_normed (𝕜 := 𝕜)
    (fun i => SeparationQuotient.mk (v i)) (SeparationQuotient.mk y)
  refine ⟨a, ?_⟩
  simpa only [gram, SeparationQuotient.inner_mk_mk] using ha

end Matrix

end Cslib.ForMathlib
