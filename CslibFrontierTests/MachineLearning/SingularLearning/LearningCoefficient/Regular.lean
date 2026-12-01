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

/-!
# Tests for the learning coefficient of a regular minimum

Checks for `CslibFrontier/MachineLearning/SingularLearning/LearningCoefficient/Regular.lean`:

* the squared distance on `EuclideanSpace ℝ (Fin n)` has coefficient `n / 2`;
* in the zero-dimensional space the coefficient is `0`;
* on the real line the coefficient is `1 / 2`;
* `x ^ 2 + x ^ 3`, which is neither even nor a minimum on the whole line, has coefficient `1 / 2`
  at its zero critical point `0`, through `learningCoeff_eq_of_hasFDerivAt`; this shows that the
  hypotheses of the regular case can be met;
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
