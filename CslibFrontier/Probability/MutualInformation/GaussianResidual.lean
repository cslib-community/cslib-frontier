/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.PosteriorMoment
public import CslibFrontier.Probability.MutualInformation.GaussianShift
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Integrable bounds for Gaussian posterior residuals

The residual of a posterior draw has the Gaussian noise law, even when
the prior has heavy tails. This gives a fourth moment bound uniform over
smaller positive widths along a single noise sample.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {s : ℝ}

/-- The fourth posterior moment of the residual is integrable under the
independent law of the input and noise. -/
theorem integrable_gaussianPosterior_residual_four (hs : 0 < s) :
    let σ := s / Real.sqrt (2 * Real.pi)
    Integrable (fun p => ∫ u, ‖p.1 + σ • p.2 - u‖ ^ 4
      ∂gaussianPosterior μ s (p.1 + σ • p.2)) (μ.prod (stdGaussian E)) := by
  intro σ
  let Q := μ.prod (stdGaussian E)
  let Y := fun p : E × E => p.1 + σ • p.2
  let g := fun p : E × E => (Y p, p.1)
  let P := gaussianShift σ ∘ₘ μ
  have he : P ⊗ₘ gaussianPosterior μ s = Q.map g := compProd_gaussianPosterior_eq_map μ hs
  have hy : Measurable Y := by unfold Y; fun_prop
  have hp : Q.map Y = P := by
    have h := congrArg Measure.fst he
    rw [Measure.fst_compProd, Measure.fst, Measure.map_map measurable_fst
      (hy.prodMk measurable_fst)] at h
    exact h.symm
  have hF : Integrable (fun p : E × E => ‖p.1 - p.2‖ ^ 4) (P ⊗ₘ gaussianPosterior μ s) := by
    rw [he, integrable_map_measure (by fun_prop) (hy.prodMk measurable_fst).aemeasurable]
    have hz : MemLp Prod.snd (↑(4 : ℕ)) Q :=
      (IsGaussian.memLp_id (stdGaussian E) _ (by simp)).comp_measurePreserving measurePreserving_snd
    simpa only [Function.comp_def, g, Y, add_sub_cancel_left, Pi.smul_apply] using
      (hz.const_smul σ).integrable_norm_pow'
  have hi := ((Measure.integrable_compProd_iff hF.aestronglyMeasurable).mp hF).2
  rw [← hp] at hi
  simpa only [Function.comp_def, Real.norm_of_nonneg (by positivity : 0 ≤ ‖_ - _‖ ^ 4)]
    using hi.comp_measurable hy

end Cslib.Probability
