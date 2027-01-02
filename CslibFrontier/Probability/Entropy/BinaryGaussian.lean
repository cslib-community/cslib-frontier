/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Observation
public import CslibFrontier.Probability.Entropy.Kernel
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.Coding.GaussianNoise
import CslibFrontier.Probability.Entropy.Fano

/-!
# Conditional entropy of a bit observed in Gaussian noise

For a binary input, adding independent Gaussian noise of larger variance factors through
the smaller-variance observation. Thus conditional entropy increases with the variance.

## Main results

* `Cslib.Probability.kernelConditionalEntropy_binaryGaussian`
* `Cslib.Probability.monotone_kernelConditionalEntropy_binaryGaussian`

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 10, Example 1.4(2).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open Cslib.ForMathlib.ProbabilityTheory (gaussianPDF_div_add_eq_logistic gaussianReal_eq_map_affine)
open Filter Topology
open scoped ENNReal NNReal

/-- Binary signalling by zero and one in independent centered Gaussian noise of variance
`v`. The zero-variance channel reveals the input exactly. -/
noncomputable abbrev binaryGaussian (v : ℝ≥0) : Kernel Bool ℝ :=
  gaussianObservation (fun b : Bool => if b then (1 : ℝ) else 0) (Real.sqrt v)

/-- The two real Gaussian output laws of the zero-one observation channel. -/
theorem binaryGaussian_eq_boolKernel (v : ℝ≥0) :
    binaryGaussian v = Kernel.boolKernel (gaussianReal 0 v) (gaussianReal 1 v) := by
  have h : stdGaussian ℝ = gaussianReal 0 1 := by
    simpa [Real.inner_apply] using stdGaussian_map_inner_unit (u := (1 : ℝ)) (by simp)
  ext b : 1
  rw [binaryGaussian, gaussianObservation_apply, h]
  simp only [smul_eq_mul, add_comm (if b then (1 : ℝ) else 0), gaussianReal_eq_map_affine]
  cases b <;> rfl

/-- For any finite prior on the bit, more Gaussian noise cannot decrease equivocation. -/
theorem monotone_kernelConditionalEntropy_binaryGaussian
    (π : Measure Bool) [IsFiniteMeasure π] :
    Monotone fun v => kernelConditionalEntropy (binaryGaussian v ∘ₘ π) ((binaryGaussian v)†π) := by
  intro v w h
  let L := gaussianNoise (w - v)
  have step (m : ℝ) : L ∘ₘ gaussianReal m v = gaussianReal m w := by
    rw [gaussianNoise_comp_gaussianReal, add_tsub_cancel_of_le h]
  have he : L ∘ₖ binaryGaussian v = binaryGaussian w := by
    rw [binaryGaussian_eq_boolKernel, Kernel.comp_boolKernel, step, step,
      binaryGaussian_eq_boolKernel]
  have hd := kernelConditionalEntropy_le_posterior_comp π (binaryGaussian v) L
  simp only [he] at hd
  exact hd

local notation "π₂" => PMF.toMeasure (PMF.uniformOfFintype Bool)

/-- The output law for a fair bit is the balanced mixture of the two Gaussian translates. -/
theorem binaryGaussian_comp_uniform (m₀ m₁ : ℝ) (v : ℝ≥0) :
    Kernel.boolKernel (gaussianReal m₀ v) (gaussianReal m₁ v) ∘ₘ π₂ =
      (2 : ℝ≥0∞)⁻¹ • (gaussianReal m₁ v + gaussianReal m₀ v) := by
  simp only [boolKernel_comp_measure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_two, smul_add]

/-- With a fair prior the posterior probability of one is the normalized likelihood
of the second Gaussian. The two densities have the same scale factor. -/
theorem posterior_binaryGaussian_true (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ y ∂(Kernel.boolKernel (gaussianReal m₀ v) (gaussianReal m₁ v) ∘ₘ π₂),
      ((Kernel.boolKernel (gaussianReal m₀ v) (gaussianReal m₁ v))†π₂) y {true} =
      gaussianPDF m₁ v y / (gaussianPDF m₁ v y + gaussianPDF m₀ v y) := by
  let f := (2 : ℝ≥0∞)⁻¹ • (gaussianPDF m₁ v + gaussianPDF m₀ v)
  have hf : Measurable f :=
    ((measurable_gaussianPDF m₁ v).add (measurable_gaussianPDF m₀ v)).const_smul _
  have hμ : Kernel.boolKernel (gaussianReal m₀ v) (gaussianReal m₁ v) ∘ₘ π₂ =
      volume.withDensity f := by
    rw [binaryGaussian_comp_uniform, gaussianReal_of_var_ne_zero _ hv,
      gaussianReal_of_var_ne_zero _ hv, ← withDensity_add_left (measurable_gaussianPDF _ _),
      ← withDensity_smul _ ((measurable_gaussianPDF _ _).add (measurable_gaussianPDF _ _))]
  have hac : Kernel.boolKernel (gaussianReal m₀ v) (gaussianReal m₁ v) ∘ₘ π₂ ≪
      volume := hμ ▸ withDensity_absolutelyContinuous _ _
  have hder := Measure.rnDeriv_withDensity_right (gaussianReal m₁ v) volume hf.aemeasurable
    (Filter.Eventually.of_forall fun y => show f y ≠ 0 from
      mul_ne_zero (by simp) (ne_of_gt (add_pos_of_pos_of_nonneg
        (gaussianPDF_pos m₁ hv y) bot_le)))
    (Filter.Eventually.of_forall fun y => show f y ≠ ⊤ from
      ENNReal.mul_ne_top (by simp)
        (ENNReal.add_ne_top.mpr ⟨gaussianPDF_ne_top, gaussianPDF_ne_top⟩))
  rw [← hμ] at hder
  filter_upwards [posterior_boolKernel_apply_true (gaussianReal m₀ v) (gaussianReal m₁ v) π₂,
    hac.ae_le hder, hac.ae_le (rnDeriv_gaussianReal m₁ v)] with y hy hd hg
  refine hy.trans ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_two, hd, hg]
  simp only [f, Pi.smul_apply, smul_eq_mul, Pi.add_apply, div_eq_mul_inv]
  rw [ENNReal.mul_inv (by simp) (by simp), inv_inv, ← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul, mul_comm]

private noncomputable def bitLoss (v : ℝ≥0) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.binEntropy (1 + Real.exp ((1 / 2 - y) / v))⁻¹ / Real.log 2)

private lemma measurable_bitLoss (v : ℝ≥0) : Measurable (bitLoss v) := by
  unfold bitLoss
  apply Measurable.ennreal_ofReal
  exact (show Continuous _ from by fun_prop (disch := intro x; positivity)).measurable

/-- Expected binary entropy of the posterior, written in logistic form and measured in bits. -/
theorem kernelConditionalEntropy_binaryGaussian {v : ℝ≥0} (hv : v ≠ 0) :
    kernelConditionalEntropy (binaryGaussian v ∘ₘ π₂) ((binaryGaussian v)†π₂) =
      ∫⁻ y, ENNReal.ofReal (Real.binEntropy (1 + Real.exp ((1 / 2 - y) / v))⁻¹ /
        Real.log 2) ∂(binaryGaussian v ∘ₘ π₂) := by
  refine lintegral_congr_ae ?_
  simp only [binaryGaussian_eq_boolKernel]
  filter_upwards [posterior_binaryGaussian_true 0 1 hv] with y hy
  rw [PMF.extendedEntropy_eq_ofReal, PMF.entropy_bool, Measure.toPMF_apply, hy,
    gaussianPDF_div_add_eq_logistic 0 1 hv, sub_zero, add_zero, one_mul]

private lemma standard_loss (m : ℝ) (v : ℝ≥0) :
    ∫⁻ y, bitLoss v y ∂gaussianReal m v =
      ∫⁻ z, bitLoss v (Real.sqrt v * z + m) ∂gaussianReal 0 1 := by
  rw [← gaussianReal_eq_map_affine m (v := v),
    lintegral_map (measurable_bitLoss _) (by fun_prop)]

private lemma entropy_limit {l : Filter ℝ≥0} [l.IsCountablyGenerated]
    (hl : ∀ᶠ v in l, v ≠ 0) {c : ℝ≥0∞}
    (h : ∀ m : ℝ, m = 1 ∨ m = 0 → ∀ z : ℝ,
      Tendsto (fun v : ℝ≥0 => bitLoss v (Real.sqrt v * z + m)) l (𝓝 c)) :
    Tendsto (fun v => kernelConditionalEntropy (binaryGaussian v ∘ₘ π₂) ((binaryGaussian v)†π₂))
      l (𝓝 c) := by
  have hlim (m : ℝ) (hm : m = 1 ∨ m = 0) :
      Tendsto (fun v => ∫⁻ y, bitLoss v y ∂gaussianReal m v) l (𝓝 c) := by
    simp_rw [standard_loss]
    have hc : c = ∫⁻ _ : ℝ, c ∂gaussianReal 0 1 := by simp
    rw [hc]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun v => (measurable_bitLoss v).comp (by fun_prop)) ?_ (by simp)
      (.of_forall (h m hm))
    refine .of_forall fun v => .of_forall fun z => ?_
    apply ENNReal.ofReal_le_one.mpr
    exact (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two
  have ht := ENNReal.Tendsto.const_mul (a := 2⁻¹)
    ((hlim 1 (.inl rfl)).add (hlim 0 (.inr rfl))) (.inr (by simp))
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hl] with v hv
  rw [kernelConditionalEntropy_binaryGaussian hv, binaryGaussian_eq_boolKernel,
    binaryGaussian_comp_uniform,
    lintegral_smul_measure,
    lintegral_add_measure, smul_eq_mul]
  rfl

/-- At high noise the equivocation of a fair input approaches one bit. -/
theorem tendsto_kernelConditionalEntropy_binaryGaussian_atTop :
    Tendsto (fun v => kernelConditionalEntropy (binaryGaussian v ∘ₘ π₂) ((binaryGaussian v)†π₂))
      atTop (𝓝 1) := by
  refine entropy_limit ((eventually_gt_atTop 0).mono fun _ hv => hv.ne') ?_
  intro m _ z
  have hv : Tendsto (fun v : ℝ≥0 => (v : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have ha : Tendsto (fun v : ℝ≥0 => (1 / 2 - (Real.sqrt v * z + m)) / (v : ℝ))
      atTop (𝓝 0) := by
    have hs := (tendsto_const_nhds (x := z)).div_atTop (Real.tendsto_sqrt_atTop.comp hv)
    have hd := ((tendsto_const_nhds (x := 1 / 2 - m)).div_atTop hv).sub hs
    rw [sub_zero] at hd
    refine hd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with v h
    have hp : 0 < (v : ℝ) := by exact_mod_cast h
    change (1 / 2 - m) / (v : ℝ) - z / Real.sqrt v = _
    field_simp
    linear_combination 2 * z * Real.sq_sqrt hp.le
  have hb := ((ha.rexp.const_add 1).inv₀ (by positivity))
  have hc := ENNReal.tendsto_ofReal
    ((Real.binEntropy_continuous.continuousAt.tendsto.comp hb).div_const (Real.log 2))
  rw [Real.exp_zero, one_add_one_eq_two, Real.binEntropy_eq_log_two.mpr rfl,
    div_self (Real.log_pos one_lt_two).ne', ENNReal.ofReal_one] at hc
  exact hc

/-- Vanishing Gaussian noise leaves no equivocation in the limit. -/
theorem tendsto_kernelConditionalEntropy_binaryGaussian_zero :
    Tendsto (fun v => kernelConditionalEntropy (binaryGaussian v ∘ₘ π₂) ((binaryGaussian v)†π₂))
      (𝓝[>] 0) (𝓝 0) := by
  refine entropy_limit (eventually_mem_nhdsWithin.mono fun _ hv => ne_of_gt hv) ?_
  intro m hm z
  have hv : Tendsto (fun v : ℝ≥0 => (v : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact NNReal.continuous_coe.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with v hv using NNReal.coe_pos.mpr hv
  have hi := tendsto_inv_nhdsGT_zero.comp hv
  have hs := (tendsto_nhdsWithin_iff.mp hv).1.sqrt
  rw [Real.sqrt_zero] at hs
  have ha := ((hs.mul_const z).add_const m).const_sub (1 / 2)
  rw [zero_mul, zero_add] at ha
  have hb : Tendsto (fun v : ℝ≥0 =>
      (1 + Real.exp ((1 / 2 - (Real.sqrt v * z + m)) / v))⁻¹) (𝓝[>] 0) (𝓝 m) := by
    simp only [div_eq_mul_inv] at ha ⊢
    rcases hm with rfl | rfl
    · have he := Real.tendsto_exp_atBot.comp (ha.neg_mul_atTop (by norm_num) hi)
      simpa only [Function.comp_apply, add_zero, inv_one] using
        ((he.const_add 1).inv₀ (by norm_num))
    · have he := Real.tendsto_exp_atTop.comp (ha.pos_mul_atTop (by norm_num) hi)
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ he)
  have hc := ENNReal.tendsto_ofReal
    ((Real.binEntropy_continuous.continuousAt.tendsto.comp hb).div_const (Real.log 2))
  have hm' : Real.binEntropy m = 0 := hm.elim (by rintro rfl; simp) (by rintro rfl; simp)
  rw [hm', zero_div, ENNReal.ofReal_zero] at hc
  exact hc

/-- A noiseless observation determines the fair input bit. -/
@[simp] theorem kernelConditionalEntropy_binaryGaussian_zero :
    kernelConditionalEntropy (binaryGaussian 0 ∘ₘ π₂) ((binaryGaussian 0)†π₂) = 0 := by
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto tendsto_kernelConditionalEntropy_binaryGaussian_zero
    (.of_forall fun _ => monotone_kernelConditionalEntropy_binaryGaussian π₂ bot_le))

end Cslib.Probability
