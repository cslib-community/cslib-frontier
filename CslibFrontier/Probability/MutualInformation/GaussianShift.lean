/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Posterior
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Foundations.Probability.SecondMomentBound
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Information in a Gaussian observation of a general input

Use the density of the posterior relative to the prior. The logarithm of
the normalizing factor grows at most quadratically by Jensen's inequality.
This is a step toward [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Theorem 3.14, p. 59.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open Cslib.ForMathlib.ProbabilityTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {s : ℝ}

/-- Realizing the Gaussian channel by a draw from the independent product. -/
theorem compProd_gaussianShift (μ : Measure E) [SFinite μ] (σ : ℝ) :
    μ ⊗ₘ gaussianShift σ =
      (μ.prod (stdGaussian E)).map (fun p => (p.1, p.1 + σ • p.2)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf, lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  apply lintegral_congr
  intro x
  rw [gaussianShift_apply]
  exact lintegral_map (hf.comp measurable_prodMk_left) (by fun_prop)

/-- Output law of a Gaussian channel as a sum with independent noise. -/
theorem gaussianShift_comp_eq_map (P : Measure E) [SFinite P] (s : ℝ) :
    gaussianShift s ∘ₘ P = (P.prod (stdGaussian E)).map (fun p => p.1 + s • p.2) := by
  have h := congrArg Measure.snd (compProd_gaussianShift P s)
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h

/-- The observation paired with a posterior draw has the same law as the
observation paired with the original input, for independent Gaussian noise. -/
theorem compProd_gaussianPosterior_eq_map (μ : Measure E) [IsProbabilityMeasure μ] (hs : 0 < s) :
    let σ := s / Real.sqrt (2 * Real.pi)
    (gaussianShift σ ∘ₘ μ) ⊗ₘ gaussianPosterior μ s =
      (μ.prod (stdGaussian E)).map (fun p => (p.1 + σ • p.2, p.1)) := by
  dsimp only
  rw [gaussianShift_comp μ hs, compProd_gaussianPosterior μ hs,
    compProd_gaussianShift, Measure.map_map measurable_swap (by fun_prop)]
  rfl

/-- Integrate a statistic of the observation and input by first conditioning
on the observation. Integrability is tested under independent sampling. -/
theorem integral_gaussianShift_posterior (hs : 0 < s) {f : E × E → ℝ}
    (hf : StronglyMeasurable f)
    (hi : Integrable (fun p => f (p.1 + (s / Real.sqrt (2 * Real.pi)) • p.2, p.1))
      (μ.prod (stdGaussian E))) :
    let σ := s / Real.sqrt (2 * Real.pi)
    Integrable (fun y => ∫ x, f (y, x) ∂gaussianPosterior μ s y) (gaussianShift σ ∘ₘ μ) ∧
    (∫ p, f (p.1 + σ • p.2, p.1) ∂μ.prod (stdGaussian E)) =
      ∫ y, ∫ x, f (y, x) ∂gaussianPosterior μ s y ∂(gaussianShift σ ∘ₘ μ) := by
  intro σ
  let g := fun p : E × E => (p.1 + σ • p.2, p.1)
  have hg : Measurable g := by unfold g; fun_prop
  have he : (gaussianShift σ ∘ₘ μ) ⊗ₘ gaussianPosterior μ s =
      (μ.prod (stdGaussian E)).map g := compProd_gaussianPosterior_eq_map μ hs
  have hint : Integrable f ((gaussianShift σ ∘ₘ μ) ⊗ₘ gaussianPosterior μ s) := by
    rw [he, integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable]
    exact hi
  have h := Measure.integral_compProd hint
  rw [he, integral_map hg.aemeasurable hf.aestronglyMeasurable] at h
  rw [Measure.compProd] at hint
  exact ⟨by simpa using hint.integral_compProd, h⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Quadratic control of the log normalizer for a finite-second-moment prior. -/
theorem norm_log_gaussianEvidence_le (hi : MemLp id 2 μ) (s : ℝ) (y : E) :
    ‖Real.log (gaussianEvidence μ s y)‖ ≤
      Real.pi / s ^ 2 * (2 * ‖y‖ ^ 2 + 2 * ∫ x, ‖x‖ ^ 2 ∂μ) := by
  have hv := integrable_gaussianWeight_sub μ s y
  have hu : gaussianEvidence μ s y ≤ 1 :=
    (integral_mono hv (integrable_const (1 : ℝ)) fun x =>
      Cslib.ForMathlib.ProbabilityTheory.gaussianWeight_le_one _ _).trans_eq (by simp)
  have hp := gaussianEvidence_pos μ s y
  have hsq : Integrable (fun x => ‖y - x‖ ^ 2) μ :=
    ((memLp_const y).sub hi).norm.integrable_sq
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    ((hsq.const_mul (-Real.pi)).div_const (s ^ 2)) hv
  change Real.exp _ ≤ gaussianEvidence μ s y at hj
  rw [integral_div, integral_const_mul, ← Real.le_log_iff_exp_le hp] at hj
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hp.le hu)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_sq_dist_le hi y)
    (by positivity : 0 ≤ Real.pi / s ^ 2))
  convert neg_le_neg hj using 1
  ring

private lemma gaussian_llr (μ : Measure E) [IsProbabilityMeasure μ] (hs : 0 < s) :
    let P := (μ ⊗ₘ gaussianShift (s / Real.sqrt (2 * Real.pi))).map Prod.swap
    P ≪ P.fst.prod P.snd ∧
      llr P (P.fst.prod P.snd) =ᵐ[P] fun p =>
        -Real.pi * ‖p.1 - p.2‖ ^ 2 / s ^ 2 - Real.log (gaussianEvidence μ s p.1) := by
  intro P
  let w := fun y x => ENNReal.ofReal (gaussianWeight s (y - x) / gaussianEvidence μ s y)
  have hm : Measurable (Function.uncurry w) := measurable_gaussianPosterior_weight μ s
  have he : P = (P.fst.prod P.snd).withDensity (Function.uncurry w) := by
    have h : P = P.fst ⊗ₘ gaussianPosterior μ s := by
      unfold P
      rw [Measure.fst_map_swap, Measure.snd_compProd, gaussianShift_comp μ hs,
        compProd_gaussianPosterior μ hs]
    have h' : P.snd = μ := by
      unfold P
      rw [Measure.snd_map_swap, Measure.fst_compProd]
    have hw : (Kernel.const E μ).withDensity w = gaussianPosterior μ s := by
      apply Kernel.ext
      intro y
      rw [Kernel.withDensity_apply _ hm, Kernel.const_apply, gaussianPosterior_apply]
    have : IsSFiniteKernel ((Kernel.const E μ).withDensity w) := by rw [hw]; infer_instance
    erw [h', ← Measure.compProd_const, ← Measure.compProd_withDensity
      (κ := Kernel.const E μ) hm, hw]
    exact h
  have ha : P ≪ P.fst.prod P.snd := by
    nth_rw 1 [he]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨ha, ?_⟩
  have hr : P.rnDeriv (P.fst.prod P.snd) =ᵐ[P.fst.prod P.snd] Function.uncurry w := by
    exact (congrArg (fun ρ => ρ.rnDeriv (P.fst.prod P.snd)) he) ▸
      Measure.rnDeriv_withDensity _ hm
  filter_upwards [ha.ae_eq hr] with p hp
  simp only [llr_def, hp, Function.uncurry, w]
  rw [ENNReal.toReal_ofReal (div_nonneg (gaussianWeight_pos _ _).le
    (gaussianEvidence_pos μ s _).le), Real.log_div (gaussianWeight_pos _ _).ne'
    (gaussianEvidence_pos μ s _).ne', gaussianWeight, Real.log_exp]

/-- The fixed-noise integrand of Gaussian information is integrable. -/
theorem integrable_gaussianShift_information (hi : MemLp id 2 μ) (s σ : ℝ) :
    Integrable (fun p => -‖p.2‖ ^ 2 / 2 -
      Real.log (gaussianEvidence μ s (p.1 + σ • p.2))) (μ.prod (stdGaussian E)) := by
  let Q := μ.prod (stdGaussian E)
  have hx : MemLp Prod.fst 2 Q := hi.comp_measurePreserving measurePreserving_fst
  have hz : MemLp Prod.snd 2 Q :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).comp_measurePreserving measurePreserving_snd
  have hy : MemLp (fun p => p.1 + σ • p.2) 2 Q := hx.add (hz.const_smul σ)
  refine (hz.norm.integrable_sq.neg.div_const 2).sub ?_
  refine (((hy.norm.integrable_sq.const_mul 2).add
    (integrable_const (2 * ∫ x, ‖x‖ ^ 2 ∂μ))).const_mul (Real.pi / s ^ 2)).mono' ?_ ?_
  · exact (Measurable.log ((measurable_gaussianEvidence μ s).comp
      (measurable_fst.add (measurable_const.smul measurable_snd)))).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p => norm_log_gaussianEvidence_le hi s _

/-- Information in a Gaussian observation is finite for every prior of
finite second moment. Its value in nats is a fixed-noise expectation, so
the integration law does not depend on the noise width. -/
theorem measureMutualInfo_gaussianShift (hi : MemLp id 2 μ) (hs : 0 < s) :
    let σ := s / Real.sqrt (2 * Real.pi)
    let I := measureMutualInfo (μ ⊗ₘ gaussianShift σ)
    I ≠ ⊤ ∧ I.toReal = ∫ p, -‖p.2‖ ^ 2 / 2 -
      Real.log (gaussianEvidence μ s (p.1 + σ • p.2)) ∂μ.prod (stdGaussian E) := by
  intro σ I
  let Q := μ.prod (stdGaussian E)
  let g := fun p : E × E => (p.1 + σ • p.2, p.1)
  have hg : Measurable g := by unfold g; fun_prop
  let P := (μ ⊗ₘ gaussianShift σ).map Prod.swap
  have he : P = Q.map g := by
    unfold P
    rw [compProd_gaussianShift, Measure.map_map measurable_swap (by fun_prop)]
    rfl
  have hI : I = klDiv P (P.fst.prod P.snd) := (measureMutualInfo_swap _).symm
  obtain ⟨ha, hr⟩ := gaussian_llr μ hs
  let L := fun p : E × E =>
    -Real.pi * ‖p.1 - p.2‖ ^ 2 / s ^ 2 - Real.log (gaussianEvidence μ s p.1)
  have hL : Measurable L := by unfold L; fun_prop
  have heq (p : E × E) : L (g p) = -‖p.2‖ ^ 2 / 2 -
      Real.log (gaussianEvidence μ s (p.1 + σ • p.2)) := by
    simp only [L, g, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    unfold σ
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hj : Integrable L P := by
    rw [he, integrable_map_measure hL.aestronglyMeasurable hg.aemeasurable]
    simp only [Function.comp_def, heq]
    exact integrable_gaussianShift_information hi s σ
  have hk : Integrable (llr P (P.fst.prod P.snd)) P := hj.congr hr.symm
  rw [hI]
  refine ⟨klDiv_ne_top ha hk, ?_⟩
  rw [toReal_klDiv_of_measure_eq ha (by simp), integral_congr_ae hr]
  change (∫ p, L p ∂P) = _
  rw [he, integral_map hg.aemeasurable hL.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall heq)

end Cslib.Probability
