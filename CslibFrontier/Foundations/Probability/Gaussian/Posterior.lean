/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Score
public import CslibFrontier.Foundations.Probability.Gaussian.Observation
public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.Probability.Moments.CovarianceBilin
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import CslibFrontier.Foundations.Probability.Gaussian.WeightMoments

/-!
# The posterior of an additive Gaussian observation

Normalizing the Gaussian likelihood against the prior gives a conditional
law at every observation. Its mean is the one appearing in the score of
the Gaussian convolution. Width `s` corresponds to standard deviation
`s / √(2π)` in every direction.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Lemma 3.15, p. 60.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Module
open Cslib.ForMathlib.ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {s : ℝ}

private lemma measurable_weight (s : ℝ) :
    Measurable fun p : E × E => gaussianWeight s (p.1 - p.2) := by
  unfold gaussianWeight
  fun_prop

omit [IsProbabilityMeasure μ] in
/-- Measurability of the normalizing factor for the Gaussian posterior. -/
@[fun_prop] theorem measurable_gaussianEvidence [SFinite μ] (s : ℝ) :
    Measurable (gaussianEvidence μ s) :=
  ((measurable_weight (E := E) s).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- An everywhere-defined version of the conditional law of the input
given the observation, obtained by weighting the prior by the likelihood. -/
noncomputable def gaussianPosterior (s : ℝ) : Kernel E E :=
  (Kernel.const E μ).withDensity fun y x =>
    ENNReal.ofReal (gaussianWeight s (y - x) / gaussianEvidence μ s y)

omit [IsProbabilityMeasure μ] in
/-- The normalized likelihood is jointly measurable in the observation and input. -/
theorem measurable_gaussianPosterior_weight [SFinite μ] (s : ℝ) :
    Measurable (Function.uncurry fun y x : E =>
      ENNReal.ofReal (gaussianWeight s (y - x) / gaussianEvidence μ s y)) :=
  ((measurable_weight s).div ((measurable_gaussianEvidence μ s).comp measurable_fst)).ennreal_ofReal

/-- The posterior at any observation is the prior weighted by normalized likelihood. -/
theorem gaussianPosterior_apply (s : ℝ) (y : E) :
    gaussianPosterior μ s y = μ.withDensity fun x =>
      ENNReal.ofReal (gaussianWeight s (y - x) / gaussianEvidence μ s y) := by
  rw [gaussianPosterior, Kernel.withDensity_apply _ (measurable_gaussianPosterior_weight μ s),
    Kernel.const_apply]

instance (s : ℝ) : IsMarkovKernel (gaussianPosterior μ s) where
  isProbabilityMeasure y := by
    have hp := gaussianEvidence_pos μ s y
    have hi := integrable_gaussianWeight_sub μ s y
    rw [isProbabilityMeasure_iff, gaussianPosterior_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
        (Filter.Eventually.of_forall fun x => div_nonneg (gaussianWeight_pos _ _).le hp.le),
      integral_div,
      ← show gaussianEvidence μ s y = (∫ x, gaussianWeight s (y - x) ∂μ) from rfl,
      div_self hp.ne', ENNReal.ofReal_one]

/-- Integration under the posterior reduces to one weighted prior integral. -/
theorem integral_gaussianPosterior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℝ) (y : E) (f : E → F) :
    ∫ x, f x ∂gaussianPosterior μ s y =
      (gaussianEvidence μ s y)⁻¹ • ∫ x, gaussianWeight s (y - x) • f x ∂μ := by
  rw [gaussianPosterior_apply, integral_withDensity_eq_integral_toReal_smul
    (by unfold gaussianWeight; fun_prop) (by simp), ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (gaussianWeight_pos _ _).le
    (gaussianEvidence_pos μ s y).le), div_eq_inv_mul, mul_smul]

private lemma gaussianShift_density (hs : 0 < s) (x : E) :
    gaussianShift (s / Real.sqrt (2 * Real.pi)) x =
      volume.withDensity fun y => ENNReal.ofReal (gaussianWeight s (y - x) / s ^ finrank ℝ E) := by
  rw [← map_add_gaussianWeight_withDensity s x, gaussianWeight_withDensity_eq_map_stdGaussian s hs,
    Measure.map_map (by fun_prop) (by fun_prop), gaussianShift_apply]
  simp [Function.comp_def, add_comm]

/-- The posterior kernel disintegrates the actual joint law of the Gaussian
experiment. The observation density is the normalized evidence. -/
theorem compProd_gaussianPosterior (hs : 0 < s) :
    (volume.withDensity fun y => ENNReal.ofReal (gaussianEvidence μ s y / s ^ finrank ℝ E)) ⊗ₘ
        gaussianPosterior μ s =
      (μ ⊗ₘ gaussianShift (s / Real.sqrt (2 * Real.pi))).map Prod.swap := by
  have hm : Measurable fun y => ENNReal.ofReal (gaussianEvidence μ s y / s ^ finrank ℝ E) :=
    by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf, lintegral_withDensity_eq_lintegral_mul _ hm
    hf.lintegral_kernel_prod_right', lintegral_map hf measurable_swap,
    Measure.lintegral_compProd (show Measurable (fun p => f p.swap) from hf.comp measurable_swap)]
  simp only [Pi.mul_apply]
  let F := fun x y : E => ENNReal.ofReal (gaussianWeight s (y - x) / s ^ finrank ℝ E) * f (y, x)
  have hF : Measurable (Function.uncurry F) := by
    unfold F Function.uncurry gaussianWeight
    fun_prop
  trans ∫⁻ y, ∫⁻ x, F x y ∂μ ∂volume
  · apply lintegral_congr
    intro y
    erw [gaussianPosterior_apply, lintegral_withDensity_eq_lintegral_mul _
      (by unfold gaussianWeight; fun_prop)
      (hf.comp measurable_prodMk_left),
      ← lintegral_const_mul _ (by unfold gaussianWeight; fun_prop)]
    apply lintegral_congr
    intro x
    simp only [Pi.mul_apply, F]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (gaussianEvidence_pos μ s y).le
      (by positivity))]
    congr 2
    have := gaussianEvidence_pos μ s y
    field_simp
  rw [← lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr
  intro x
  erw [gaussianShift_density hs, lintegral_withDensity_eq_lintegral_mul _
    (by unfold gaussianWeight; fun_prop) ((hf.comp measurable_swap).comp measurable_prodMk_left)]
  rfl

/-- The convolution density of the channel output is the averaged likelihood
divided by the integral of the Gaussian weight. -/
theorem gaussianShift_comp (hs : 0 < s) :
    gaussianShift (s / Real.sqrt (2 * Real.pi)) ∘ₘ μ =
      volume.withDensity fun y => ENNReal.ofReal (gaussianEvidence μ s y / s ^ finrank ℝ E) := by
  have h := congrArg Measure.fst (compProd_gaussianPosterior μ hs)
  rw [Measure.fst_compProd, Measure.fst_map_swap, Measure.snd_compProd] at h
  exact h.symm

/-- The normalized likelihood is a version of Mathlib's posterior. -/
theorem gaussianPosterior_ae_eq (hs : 0 < s) :
    let K := gaussianShift (E := E) (s / Real.sqrt (2 * Real.pi))
    gaussianPosterior μ s =ᵐ[K ∘ₘ μ] K†μ := by
  apply ae_eq_posterior_of_compProd_eq
  rw [gaussianShift_comp μ hs]
  exact compProd_gaussianPosterior μ hs

/-- Tweedie's identity (3.27) for the everywhere-defined posterior version.
Gaussian weighting removes the need for a first moment of the prior. -/
theorem hasGradientAt_log_gaussianShift_density (hs : 0 < s) (y : E) :
    HasGradientAt (fun z => Real.log (gaussianEvidence μ s z / s ^ finrank ℝ E))
      ((2 * Real.pi / s ^ 2) • ((∫ x, x ∂gaussianPosterior μ s y) - y)) y := by
  rw [integral_gaussianPosterior]
  simp_rw [Real.log_div (gaussianEvidence_pos μ s _).ne' (pow_ne_zero _ hs.ne')]
  exact (hasGradientAt_log_gaussianEvidence μ hs y).hasFDerivAt.sub_const _

/-- Linear growth of the score of the normalized output density. The
triangle inequality gives (3.28) with both numerical constants reduced to one. -/
theorem norm_gaussianShift_score_le (hs : 0 < s) (hi : Integrable (fun x => x) μ) (y : E) :
    ‖gradient (fun z => Real.log (gaussianEvidence μ s z / s ^ finrank ℝ E)) y‖ ≤
      (2 * Real.pi / s ^ 2) * ((∫ x, ‖x‖ ∂μ) + ‖y‖) := by
  rw [(hasGradientAt_log_gaussianShift_density μ hs y).gradient, integral_gaussianPosterior]
  have h := norm_gradient_log_gaussianEvidence_le hs hi y
  rw [(hasGradientAt_log_gaussianEvidence μ hs y).gradient] at h
  exact h

/-- Weighting by the Gaussian likelihood preserves all finite prior moments. -/
theorem memLp_gaussianPosterior {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    {f : E → F} (hf : MemLp f p μ) (s : ℝ) (y : E) :
    MemLp f p (gaussianPosterior μ s y) := by
  refine hf.of_measure_le_smul (c := ENNReal.ofReal (1 / gaussianEvidence μ s y))
    ENNReal.ofReal_ne_top ?_
  rw [gaussianPosterior_apply, ← withDensity_const]
  refine withDensity_mono (Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right
    (Cslib.ForMathlib.ProbabilityTheory.gaussianWeight_le_one s (y - x))
    (gaussianEvidence_pos μ s y).le

/-- The Gaussian likelihood gives a finite fourth moment even if the
prior has none. -/
theorem memLp_four_gaussianPosterior (hs : 0 < s) (y : E) :
    MemLp id 4 (gaussianPosterior μ s y) := by
  let c := Real.pi / s ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hp := gaussianEvidence_pos μ s y
  have h : MemLp (fun x => y - x) 4 (gaussianPosterior μ s y) := by
    rw [← integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num),
      gaussianPosterior_apply, integrable_withDensity_iff_integrable_smul₀'
        (by unfold gaussianWeight; fun_prop) (by simp)]
    refine (integrable_const (2 / c ^ 2 / gaussianEvidence μ s y)).mono'
      (by unfold gaussianWeight; fun_prop) ?_
    filter_upwards with x
    have hw := gaussianWeight_pos s (y - x)
    rw [ENNReal.toReal_ofReal (div_nonneg hw.le hp.le), smul_eq_mul,
      show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hp.le
    rw [show gaussianWeight s (y - x) = (Real.exp (c * ‖y - x‖ ^ 2))⁻¹ by
      rw [← Real.exp_neg]; unfold gaussianWeight c; congr 1; ring,
      inv_mul_le_iff₀ (Real.exp_pos _), ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hb := Real.pow_div_factorial_le_exp (c * ‖y - x‖ ^ 2)
      (by positivity : 0 ≤ c * ‖y - x‖ ^ 2) 2
    norm_num [Nat.factorial] at hb
    linarith
  convert (memLp_const y).sub h using 1
  ext x
  simp

private lemma posterior_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : E} {f : E → F} (h : Integrable (fun x => gaussianWeight s (y - x) • f x) μ) :
    Integrable f (gaussianPosterior μ s y) := by
  rw [gaussianPosterior_apply, integrable_withDensity_iff_integrable_smul'
    (by unfold gaussianWeight; fun_prop) (by simp)]
  refine (h.smul (gaussianEvidence μ s y)⁻¹).congr ?_
  filter_upwards with x
  rw [Pi.smul_apply, ENNReal.toReal_ofReal (div_nonneg (gaussianWeight_pos _ _).le
    (gaussianEvidence_pos μ s y).le), div_eq_inv_mul, mul_smul]

/-- Positive Gaussian noise gives the posterior a finite second moment even
when the prior has none. -/
theorem memLp_id_gaussianPosterior (hs : 0 < s) (y : E) :
    MemLp id 2 (gaussianPosterior μ s y) := by
  suffices h : MemLp (fun x => y - x) 2 (gaussianPosterior μ s y) by
    change MemLp (fun x => x) 2 _
    simpa [Pi.sub_def] using (memLp_const y).sub h
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  apply posterior_integrable
  refine (integrable_const (s ^ 2)).mono' (by unfold gaussianWeight; fun_prop) ?_
  filter_upwards with x
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (gaussianWeight_pos _ _).le (sq_nonneg _)),
    mul_comm]
  exact (norm_sq_mul_gaussianWeight_le s hs (y - x)).trans
    (mul_le_of_le_one_right (sq_nonneg _) (gaussianWeight_le_one _ _))

private lemma integrable_displacement (hs : 0 < s) {f : E → ℝ}
    (hf : Integrable (fun x => f x / (1 + ‖x‖)) μ) (y : E) :
    Integrable (fun x => f x • (x - y)) (gaussianPosterior μ s y) := by
  apply posterior_integrable
  simp only [smul_smul]
  have hm := (integrable_gaussianWeight_mul hs hf y).aestronglyMeasurable
  refine ((integrable_gaussianWeight_mul (by positivity : 0 < 2 * s) hf y).norm.const_mul s).mono'
    (hm.smul (continuous_id.sub continuous_const).aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [norm_smul, norm_mul, Real.norm_of_nonneg (gaussianWeight_pos _ _).le,
    norm_sub_rev x y]
  convert mul_le_mul_of_nonneg_right (norm_mul_gaussianWeight_le s hs (y - x))
    (norm_nonneg (f x)) using 1 <;> ring

private lemma deriv_weight (hs : 0 < s) {f : E → ℝ}
    (hf : Integrable (fun x => f x / (1 + ‖x‖)) μ) (y u : E) :
    HasDerivAt (fun t : ℝ => ∫ x, gaussianWeight s (y + t • u - x) * f x ∂μ)
      ((2 * Real.pi / s ^ 2) * gaussianEvidence μ s y *
        ∫ x, f x * ⟪u, x - y⟫ ∂gaussianPosterior μ s y) 0 := by
  have hu : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add y)
  have h := (hasGradientAt_gaussianWeight_integral hs hf y).hasFDerivAt
  have hi' := integrable_displacement μ hs hf y
  convert h.comp_hasDerivAt_of_eq 0 hu (by simp) using 1 <;> try rfl
  have he := integral_inner (𝕜 := ℝ) hi' u
  simp only [real_inner_smul_right] at he
  rw [he, integral_gaussianPosterior]
  simp only [InnerProductSpace.toDual_apply_apply, ← smul_smul, integral_smul]
  rw [real_inner_comm u]
  simp only [real_inner_smul_right]
  have := (gaussianEvidence_pos μ s y).ne'
  field_simp

private lemma covariance_sub {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f g : Ω → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hfg : Integrable (f * g) ν) :
    covariance f g ν = (∫ x, f x * g x ∂ν) - (∫ x, f x ∂ν) * ∫ x, g x ∂ν := by
  simp_rw [covariance, sub_mul, mul_sub]
  repeat rw [integral_sub]
  · simp [integral_mul_const, integral_const_mul]
  · exact hg.const_mul _
  · exact integrable_const _
  · exact hfg
  · exact hf.mul_const _
  · exact hfg.sub (hf.mul_const _)
  · exact (hg.const_mul _).sub (integrable_const _)

/-- The derivative of a posterior expectation equals its covariance with the
directional coordinate divided by the noise variance. The hypothesis includes
all integrable observables and all linear functionals. -/
theorem hasDerivAt_integral_gaussianPosterior (hs : 0 < s) {f : E → ℝ}
    (hf : Integrable (fun x => f x / (1 + ‖x‖)) μ) (y u : E) :
    HasDerivAt (fun t : ℝ => ∫ x, f x ∂gaussianPosterior μ s (y + t • u))
      ((2 * Real.pi / s ^ 2) * covariance f (fun x => ⟪u, x⟫) (gaussianPosterior μ s y)) 0 := by
  have hp := (gaussianEvidence_pos μ s y).ne'
  have hd : HasDerivAt (fun t : ℝ => gaussianEvidence μ s (y + t • u))
      ((2 * Real.pi / s ^ 2) * gaussianEvidence μ s y *
        ∫ x, ⟪u, x - y⟫ ∂gaussianPosterior μ s y) 0 := by
    simpa only [gaussianEvidence, mul_one, one_mul] using
      deriv_weight μ hs (f := fun _ => 1) (integrable_div_one_add_norm (integrable_const _)) y u
  have h := (deriv_weight μ hs hf y u).div hd (by simpa using hp)
  have hu := ((memLp_id_gaussianPosterior μ hs y).const_inner (𝕜 := ℝ) u).integrable (by norm_num)
  have hfi : Integrable f (gaussianPosterior μ s y) :=
    posterior_integrable μ (integrable_gaussianWeight_mul hs hf y)
  have hfg := (integrable_displacement μ hs hf y).const_inner (𝕜 := ℝ) u
  simp only [real_inner_smul_right, inner_sub_right] at hfg
  erw [← covariance_sub_const_right hu ⟪u, y⟫,
    covariance_sub hfi (hu.sub (integrable_const ⟪u, y⟫)) hfg]
  convert h using 1
  · ext t
    simp only [Pi.div_apply, integral_gaussianPosterior, smul_eq_mul, div_eq_inv_mul]
  simp only [id_eq, Pi.sub_apply, inner_sub_right, zero_smul, add_zero]
  rw [integral_gaussianPosterior μ s y f]
  simp only [smul_eq_mul]
  field_simp

/-- The Hessian of the log output density, tested in arbitrary directions
`u` and `v`, is the posterior covariance divided by squared noise variance
minus the identity divided by noise variance (3.29). The posterior has a
finite second moment without a moment assumption on the prior. -/
theorem hasDerivAt_gaussianShift_score (hs : 0 < s) (y u v : E) :
    let c := 2 * Real.pi / s ^ 2
    HasDerivAt (fun t : ℝ => ⟪v, gradient
      (fun z => Real.log (gaussianEvidence μ s z / s ^ finrank ℝ E)) (y + t • u)⟫)
      (c ^ 2 * covarianceBilin (gaussianPosterior μ s y) v u - c * ⟪v, u⟫) 0 := by
  intro c
  have hv : Integrable (fun x => ⟪v, x⟫ / (1 + ‖x‖)) μ := by
    have hm : Continuous (fun x : E => ⟪v, x⟫ / (1 + ‖x‖)) :=
      (continuous_const.inner continuous_id).div (by fun_prop) (fun x => by positivity)
    refine (integrable_const ‖v‖).mono' hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖),
      div_le_iff₀ (by positivity)]
    exact (norm_inner_le_norm v x).trans (by nlinarith [norm_nonneg v])
  have hd := hasDerivAt_integral_gaussianPosterior μ hs (f := fun x => ⟪v, x⟫) hv y u
  have hl : HasDerivAt (fun t : ℝ => ⟪v, y + t • u⟫) ⟪v, u⟫ 0 := by
    simp only [inner_add_right, real_inner_smul_right]
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const ⟪v, u⟫).const_add ⟪v, y⟫)
  rw [covarianceBilin_apply_eq_cov (memLp_id_gaussianPosterior μ hs y)]
  convert (hd.sub hl).const_mul c using 1
  · ext t
    erw [(hasGradientAt_log_gaussianShift_density μ hs _).gradient,
      real_inner_smul_right, inner_sub_right, ← integral_inner (𝕜 := ℝ)
        ((memLp_id_gaussianPosterior μ hs (y + t • u)).integrable (by norm_num))]
    rfl
  unfold c
  ring

end Cslib.Probability
