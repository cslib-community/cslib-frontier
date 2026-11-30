/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Regular
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Tests for the learning coefficient of a regular minimum

Checks for `CslibFrontier/MachineLearning/SingularLearning/LearningCoefficient/Regular.lean`:

* the squared distance on `EuclideanSpace ℝ (Fin n)` has coefficient `n / 2`;
* in the zero-dimensional space the coefficient is `0`;
* on the real line the coefficient is `1 / 2`;
* `x ^ 2 + x ^ 4` lies between `x ^ 2` and `2 x ^ 2` near `0`, so its coefficient at `0` is
  `1 / 2` by the regular-minimum statement;
* `x ^ 2 + x ^ 3`, which is neither even nor a minimum on the whole line, has coefficient `1 / 2`
  at its zero critical point `0`, through `learningCoeff_eq_of_hasFDerivAt`;
* for any continuous bilinear form `B` with `0 < B v v` for `v ≠ 0`, not assumed symmetric,
  `w ↦ B (w - w₀) (w - w₀)` has coefficient `finrank ℝ E / 2`; with the inner product on
  `EuclideanSpace ℝ (Fin n)` this is `n / 2`;
* in the zero-dimensional space the hypotheses hold for every function vanishing at `w₀`, and the
  coefficient is `0`;
* a function that is `C²` at a zero critical point with positive definite second derivative
  satisfies the hypotheses, with `K' := fderiv ℝ K`.
-/

public section

namespace CslibFrontierTests.LearningCoefficientRegular

open Cslib.MachineLearning Filter MeasureTheory Module
open scoped Topology

/-- The squared distance on `EuclideanSpace ℝ (Fin n)` has coefficient `n / 2`. -/
example (n : ℕ) (w₀ : EuclideanSpace ℝ (Fin n)) :
    learningCoeff (fun w => ‖w - w₀‖ ^ 2) w₀ = (((n : ℝ) / 2 : ℝ) : EReal) := by
  rw [learningCoeff_norm_sub_sq, finrank_euclideanSpace_fin]

/-- In the zero-dimensional space the coefficient is `0`. -/
example (w₀ : EuclideanSpace ℝ (Fin 0)) :
    learningCoeff (fun w => ‖w - w₀‖ ^ 2) w₀ = 0 := by
  rw [learningCoeff_norm_sub_sq, finrank_euclideanSpace_fin]
  norm_num

/-- On the real line the coefficient is `1 / 2`. -/
example (x₀ : ℝ) : learningCoeff (fun x => ‖x - x₀‖ ^ 2) x₀ = ((1 / 2 : ℝ) : EReal) := by
  rw [learningCoeff_norm_sub_sq, finrank_self]
  norm_num

/-- `x ^ 2 + x ^ 4` lies between `x ^ 2` and `2 x ^ 2` for `|x| < 1`, so its coefficient at `0` is
`1 / 2`. -/
example : learningCoeff (fun x : ℝ => x ^ 2 + x ^ 4) 0 = ((1 / 2 : ℝ) : EReal) := by
  rw [learningCoeff_eq_of_sq_le_of_le_sq (c := 1) (C := 2) one_pos, finrank_self]
  · norm_num
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    simp only [sub_zero, Real.norm_eq_abs, sq_abs, one_mul]
    have hx2 : x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    constructor
    · nlinarith [pow_two_nonneg (x ^ 2)]
    · nlinarith [pow_two_nonneg x]

/-- `x ^ 2 + x ^ 3` has a zero critical point at `0` with second derivative `2`, so its coefficient
there is `1 / 2`. -/
example : learningCoeff (fun x : ℝ => x ^ 2 + x ^ 3) 0 = ((1 / 2 : ℝ) : EReal) := by
  have hK (x : ℝ) : HasFDerivAt (fun x : ℝ => x ^ 2 + x ^ 3)
      ((2 * x + 3 * x ^ 2) • (1 : ℝ →L[ℝ] ℝ)) x := by
    have h : HasDerivAt (fun x : ℝ => x ^ 2 + x ^ 3) (2 * x + 3 * x ^ 2) x := by
      convert HasDerivAt.add (hasDerivAt_pow 2 x) (hasDerivAt_pow 3 x) using 1
      norm_num
    refine HasFDerivAt.congr_fderiv h ?_
    ext
    simp
  have hg : HasDerivAt (fun x : ℝ => 2 * x + 3 * x ^ 2) 2 0 := by
    convert HasDerivAt.add (HasDerivAt.const_mul 2 (hasDerivAt_id' (0 : ℝ)))
      (HasDerivAt.const_mul 3 (hasDerivAt_pow 2 (0 : ℝ))) using 1
    norm_num
  rw [learningCoeff_eq_of_hasFDerivAt (Eventually.of_forall hK)
    (HasDerivAt.smul_const hg (1 : ℝ →L[ℝ] ℝ))
    (by norm_num) (by simp) ?_, finrank_self]
  · norm_num
  · intro v hv
    have hv2 := mul_self_pos.2 hv
    simp
    nlinarith

/-- Any continuous bilinear form `B` with `0 < B v v` for `v ≠ 0` gives coefficient
`finrank ℝ E / 2`; the second derivative of `w ↦ B (w - w₀) (w - w₀)` is `B + B.flip`. -/
theorem learningCoeff_bilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v, v ≠ 0 → 0 < B v v) (w₀ : E) :
    learningCoeff (fun w => B (w - w₀) (w - w₀)) w₀ = (((finrank ℝ E : ℝ) / 2 : ℝ) : EReal) := by
  have hsub (w : E) : HasFDerivAt (fun x => x - w₀) (ContinuousLinearMap.id ℝ E) w :=
    (hasFDerivAt_id w).sub_const w₀
  refine learningCoeff_eq_of_hasFDerivAt (K' := fun w => B (w - w₀) + B.flip (w - w₀))
    (H := B + B.flip) (Eventually.of_forall fun w => ?_) ?_ (by simp) (by simp) ?_
  · refine (B.hasFDerivAt_of_bilinear (hsub w) (hsub w)).congr_fderiv ?_
    ext v
    simp
  · have := (B + B.flip).hasFDerivAt.comp w₀ (hsub w₀)
    rwa [ContinuousLinearMap.comp_id] at this
  · intro v hv
    simpa using add_pos (hB v hv) (hB v hv)

/-- With the inner product on `EuclideanSpace ℝ (Fin n)` the form is the squared distance, and the
coefficient is `n / 2`. -/
example (n : ℕ) (w₀ : EuclideanSpace ℝ (Fin n)) :
    learningCoeff (fun w => innerSL ℝ (w - w₀) (w - w₀)) w₀ = (((n : ℝ) / 2 : ℝ) : EReal) := by
  rw [learningCoeff_bilinear _ (fun v hv => by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hv) 2) w₀, finrank_euclideanSpace_fin]

/-- In the zero-dimensional space every function vanishing at `w₀` satisfies the hypotheses, with
zero derivatives, and the coefficient is `0`. -/
example (K : EuclideanSpace ℝ (Fin 0) → ℝ) (w₀ : EuclideanSpace ℝ (Fin 0)) (h0 : K w₀ = 0) :
    learningCoeff K w₀ = 0 := by
  rw [learningCoeff_eq_of_hasFDerivAt (K' := fun _ => 0) (H := 0)
    (Eventually.of_forall fun w => hasFDerivAt_of_subsingleton K w) (hasFDerivAt_const 0 w₀) h0
    rfl (fun v hv => absurd (Subsingleton.elim v 0) hv), finrank_euclideanSpace_fin]
  norm_num

/-- The `C²` route: a function that is `C²` at a zero critical point with positive definite second
derivative there has coefficient `finrank ℝ E / 2`, with `K' := fderiv ℝ K`. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {K : E → ℝ} {w₀ : E} (hK : ContDiffAt ℝ 2 K w₀) (h0 : K w₀ = 0)
    (hcrit : fderiv ℝ K w₀ = 0) (hH : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ K) w₀ v v) :
    learningCoeff K w₀ = (((finrank ℝ E : ℝ) / 2 : ℝ) : EReal) := by
  refine learningCoeff_eq_of_hasFDerivAt (K' := fderiv ℝ K) ?_ ?_ h0 hcrit hH
  · obtain ⟨u, hu, h'u⟩ : ∃ u ∈ 𝓝 w₀, ContDiffOn ℝ 2 K u := hK.contDiffOn le_rfl (by simp)
    obtain ⟨v, vu, v_open, w₀v⟩ := mem_nhds_iff.1 hu
    filter_upwards [v_open.mem_nhds w₀v] with y hy
    exact (((h'u.mono vu) y hy).contDiffAt (v_open.mem_nhds hy)).differentiableAt
      two_ne_zero |>.hasFDerivAt
  · exact ((hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

end CslibFrontierTests.LearningCoefficientRegular
