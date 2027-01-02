/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy.BinaryGaussian
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.Divergence.Product
import CslibFrontier.Probability.MutualInformation.Entropy
import CslibFrontier.Probability.MutualInformation.GaussianChannel
import CslibFrontier.Probability.MutualInformation.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Mutual information for binary antipodal Gaussian signalling

Use the posterior probability of the transmitted symbol to evaluate conditional
entropy. Reflecting the noise in one branch gives the same standard normal
integral for both signs.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, pp. 48–49, Example 3.4.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Real
open Cslib.ForMathlib.ProbabilityTheory (gaussianPDF_div_add_eq_logistic gaussianReal_eq_map_affine)
open scoped ENNReal NNReal

local notation "π₂" => PMF.toMeasure (PMF.uniformOfFintype Bool)
local notation "K" v:max => Kernel.boolKernel (gaussianReal (-1) v) (gaussianReal 1 v)

private noncomputable def loss (v : ℝ≥0) (z : Bool × ℝ) :=
  ENNReal.ofReal (log (1 + exp ((if z.1 then -2 else 2) * z.2 / v)))

private lemma loss_measurable (v : ℝ≥0) : Measurable (loss v) := by
  unfold loss
  apply measurable_from_prod_countable_right
  intro b
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private lemma entropy_loss {v : ℝ≥0} (hv : v ≠ 0) :
    kernelConditionalEntropy (K v ∘ₘ π₂) ((K v)†π₂) * ENNReal.ofReal (log 2) =
      ∫⁻ z, loss v z ∂(π₂ ⊗ₘ K v) := by
  have ht := posterior_binaryGaussian_true (-1) 1 hv
  rw [← Measure.snd_compProd] at ht
  have hp := ae_of_ae_map (μ := π₂ ⊗ₘ K v) measurable_snd.aemeasurable ht
  rw [kernelConditionalEntropy_eq_lintegral, compProd_posterior_eq_map_swap,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    show (@Prod.swap Bool ℝ) = ⇑(MeasurableEquiv.prodComm : Bool × ℝ ≃ᵐ ℝ × Bool) from rfl,
    lintegral_map_equiv]
  refine lintegral_congr_ae ?_
  filter_upwards [hp] with z h
  let q := (((K v)†π₂) z.2).toPMF
  have ht' : (q true).toReal = (1 + exp (-2 * z.2 / v))⁻¹ := by
    unfold q
    rw [Measure.toPMF_apply, h, gaussianPDF_div_add_eq_logistic _ _ hv]
    congr 4
    ring
  have hf : (q false).toReal = (1 + exp (2 * z.2 / v))⁻¹ := by
    rw [eq_sub_of_add_eq' ((Fintype.sum_bool fun b => (q b).toReal).symm.trans
      (PMF.sum_toReal q)), ht', neg_mul, neg_div, exp_neg]
    field_simp
    ring
  change ENNReal.ofReal (PMF.surprisal q z.1) * _ = _
  rw [← ENNReal.ofReal_mul (PMF.surprisal_nonneg _ _), PMF.surprisal, logb, neg_mul,
    div_mul_cancel₀ _ (log_pos one_lt_two).ne']
  unfold loss
  cases z.1 <;> simp [ht', hf]

/-- Mutual information in nats for a fair input taking values ±1 and independent
Gaussian noise of variance `v`. The expectation is over a standard normal. -/
theorem measureMutualInfo_binaryAntipodal {v : ℝ≥0} (hv : v ≠ 0) :
    measureMutualInfo (π₂ ⊗ₘ K v) = ENNReal.ofReal (log 2) -
      ∫⁻ z, ENNReal.ofReal (log (1 + exp (-2 / (v : ℝ) + 2 / √(v : ℝ) * z)))
        ∂gaussianReal 0 1 := by
  let L := fun z => ENNReal.ofReal (log (1 + exp (-2 / (v : ℝ) + 2 / √(v : ℝ) * z)))
  let I := ∫⁻ z, L z ∂gaussianReal 0 1
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hr := Real.sq_sqrt v.coe_nonneg
  have hb (b : Bool) : ∫⁻ y, loss v (b, y) ∂((K v) b) = I := by
    have hm : Measurable fun y => loss v (b, y) :=
      (loss_measurable v).comp (measurable_const.prodMk measurable_id)
    cases b
    · rw [Kernel.boolKernel_false, ← gaussianReal_eq_map_affine, lintegral_map hm (by fun_prop)]
      refine lintegral_congr fun z => ?_
      simp only [loss, L, Bool.false_eq_true, ↓reduceIte]
      congr 4
      field_simp
      nlinarith [congrArg (fun x => x * z) hr]
    · rw [Kernel.boolKernel_true, ← gaussianReal_eq_map_affine, lintegral_map hm (by fun_prop)]
      have hn := gaussianReal_map_neg (μ := 0) (v := 1)
      rw [neg_zero] at hn
      unfold I
      conv_rhs => rw [← hn, lintegral_map (show Measurable L by unfold L; fun_prop) (by fun_prop)]
      refine lintegral_congr fun z => ?_
      simp only [loss, L, ↓reduceIte]
      congr 4
      field_simp
      nlinarith [congrArg (fun x => x * z) hr]
  have he := measureMutualInfo_add_kernelConditionalEntropy (K v ∘ₘ π₂) ((K v)†π₂)
  rw [entropy_loss hv, Measure.lintegral_compProd (loss_measurable v)] at he
  simp_rw [hb] at he
  rw [compProd_posterior_eq_map_swap, measureMutualInfo_swap] at he
  simp only [posterior_comp_self,
    PMF.toMeasure_toPMF, PMF.extendedEntropy_eq_ofReal, PMF.entropy_uniform,
    Fintype.card_bool, Nat.cast_two, logb, div_self (log_pos one_lt_two).ne',
    ENNReal.ofReal_one, one_mul, lintegral_const, measure_univ, mul_one] at he
  exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_add_self).trans he.le)) he)

/-- Rescaling zero-one signalling to antipodal signalling doubles the noise
standard deviation. The corrected reading of [PolyanskiyWu2025, Example 3.4] is
`H_antipodal(2σ) = H_zero-one(σ)` in standard deviations. The affine map
`y ↦ 2y - 1` multiplies the variance by four, including at zero noise. -/
theorem kernelConditionalEntropy_binaryAntipodal (prior : Measure Bool) [IsFiniteMeasure prior]
    (v : ℝ≥0) :
    kernelConditionalEntropy (K (4 * v) ∘ₘ prior) ((K (4 * v))†prior) =
      kernelConditionalEntropy (binaryGaussian v ∘ₘ prior) ((binaryGaussian v)†prior) := by
  let F := fun y : ℝ => 2 * y - 1
  let G := fun y : ℝ => (y + 1) / 2
  have hf : Measurable F := by unfold F; fun_prop
  have hg : Measurable G := by unfold G; fun_prop
  have he : Kernel.deterministic F hf ∘ₖ binaryGaussian v = K (4 * v) := by
    rw [binaryGaussian_eq_boolKernel, Kernel.comp_boolKernel, Measure.deterministic_comp_eq_map hf,
      Measure.deterministic_comp_eq_map hf]
    have h (m : ℝ) : (gaussianReal m v).map F = gaussianReal (2 * m - 1) (4 * v) := by
      change (gaussianReal m v).map ((· - 1) ∘ (2 * ·)) = _
      rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_sub_const, show NNReal.mk ((2 : ℝ) ^ 2) (sq_nonneg _) = 4 from
          NNReal.eq (by norm_num)]
    rw [h, h]
    norm_num
  have h₁ := kernelConditionalEntropy_le_posterior_comp prior (binaryGaussian v)
    (Kernel.deterministic F hf)
  have h₂ := kernelConditionalEntropy_le_posterior_comp prior (K (4 * v))
    (Kernel.deterministic G hg)
  simp only [he] at h₁
  have hgf : G ∘ F = id := by ext y; simp [F, G]
  have he₁ : Kernel.deterministic G hg ∘ₖ K (4 * v) = binaryGaussian v := by
    rw [← he, ← Kernel.comp_assoc, Kernel.deterministic_comp_deterministic]
    simp only [hgf]
    exact Kernel.id_comp _
  simp only [he₁] at h₂
  exact le_antisymm h₂ h₁

/-- Quantitative version of the low-SNR observation in [PolyanskiyWu2025, Example 3.4].
The shortfall from Gaussian-input information is at most half the squared signal-to-noise
ratio in nats. This explicit bound is an original estimate. -/
theorem log_le_measureMutualInfo_binaryAntipodal_add {v : ℝ≥0} (hv : v ≠ 0) :
    ENNReal.ofReal (log (1 + 1 / (v : ℝ)) / 2) ≤
      measureMutualInfo (π₂ ⊗ₘ K v) + ENNReal.ofReal ((1 / (v : ℝ)) ^ 2 / 2) := by
  let s := 1 / (v : ℝ)
  let t := 1 / √(v : ℝ)
  have ht : t ^ 2 = s := by simp [s, t, inv_pow, Real.sq_sqrt v.coe_nonneg]
  let U := fun z : ℝ => log 2 - s + s ^ 2 / 2 + (t - s * t) * z + s / 2 * z ^ 2
  have hu (z : ℝ) :
      log (1 + exp (-2 / (v : ℝ) + 2 / √(v : ℝ) * z)) ≤ U z := by
    let x := -s + t * z
    have h : log (cosh x) ≤ x ^ 2 / 2 :=
      (log_le_iff_le_exp (cosh_pos _)).mpr (cosh_le_exp_half_sq _)
    rw [show -2 / (v : ℝ) + 2 / √(v : ℝ) * z = x + x by unfold x s t; ring,
      show 1 + exp (x + x) = 2 * exp x * cosh x by
        rw [cosh_eq, exp_add, exp_neg]; field_simp; ring,
      log_mul (by positivity) (cosh_pos _).ne', log_mul (by norm_num) (exp_pos _).ne', log_exp]
    unfold U
    unfold x at h
    linear_combination h + z ^ 2 / 2 * ht
  have hn : 0 ≤ᵐ[gaussianReal 0 1] U :=
    ae_of_all _ fun z => (log_nonneg (le_add_of_nonneg_right (exp_pos _).le)).trans (hu z)
  have hz : MemLp id 2 (gaussianReal 0 1) := by simpa using
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  have hi : Integrable (fun z => z) (gaussianReal 0 1) := hz.integrable (by norm_num)
  have hq : Integrable (fun z => z ^ 2) (gaussianReal 0 1) := hz.integrable_sq
  have ha : Integrable (fun z => log 2 - s + s ^ 2 / 2 + (t - s * t) * z) (gaussianReal 0 1) :=
    (integrable_const _).add (hi.const_mul (t - s * t))
  have hb := hq.const_mul (s / 2)
  have hiU : Integrable U (gaussianReal 0 1) := ha.add hb
  have he : (∫ z, U z ∂gaussianReal 0 1) = log 2 - s / 2 + s ^ 2 / 2 := by
    unfold U
    rw [integral_add ha hb, integral_add (integrable_const _) (hi.const_mul _),
      integral_const_mul, integral_const_mul, integral_id_gaussianReal, integral_sq_gaussianReal]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [measureMutualInfo_binaryAntipodal hv, ← tsub_le_iff_right,
    ← ENNReal.ofReal_sub _ (by positivity)]
  refine le_trans ?_ (tsub_le_tsub_left (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hu z)) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hiU hn,
    ← ENNReal.ofReal_sub _ (integral_nonneg_of_ae hn), he]
  apply ENNReal.ofReal_le_ofReal
  change log (1 + s) / 2 - s ^ 2 / 2 ≤ _
  linarith [log_le_sub_one_of_pos (show 0 < 1 + s by unfold s; positivity)]

/-- At positive noise variance every antipodal prior falls strictly below the unit-power
Gaussian benchmark in Figure 3.2 of [PolyanskiyWu2025, Example 3.4]. -/
theorem measureMutualInfo_binaryAntipodal_lt (prior : Measure Bool) [IsProbabilityMeasure prior]
    {v : ℝ≥0} (hv : v ≠ 0) :
    measureMutualInfo (prior ⊗ₘ K v) < ENNReal.ofReal (log (1 + 1 / (v : ℝ)) / 2) := by
  let f (b : Bool) : ℝ := if b then 1 else -1
  have hf : MeasurableEmbedding f :=
    ⟨by intro a b; cases a <;> cases b <;> norm_num [f],
      measurable_of_countable _, fun s _ => (Set.to_countable _).image f |>.measurableSet⟩
  have hj : (prior ⊗ₘ K v).map (Prod.map f id) = prior.map f ⊗ₘ gaussianNoise v := by
    ext s hs
    have hm := hf.measurable.prodMap (measurable_id (α := ℝ))
    rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf.measurable]
    refine lintegral_congr fun b => ?_
    rw [gaussianNoise_apply]
    cases b <;> rfl
  have hi : MemLp id 2 (prior.map f) := by
    rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable hf.measurable.aemeasurable]
    exact MemLp.of_bound hf.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun b => by cases b <;> simp [f])
  have hs : Var[id; prior.map f] ≤ ((1 : ℝ≥0) : ℝ) := by
    refine (variance_le_expectation_sq measurable_id.aestronglyMeasurable).trans ?_
    rw [integral_map hf.measurable.aemeasurable (by fun_prop)]
    simp [show ∀ b, f b ^ 2 = (1 : ℝ) by
      intro b; cases b <;> norm_num [f]]
  rw [← measureMutualInfo_map _ hf MeasurableEmbedding.id, hj]
  obtain ⟨hle, he⟩ := gaussianNoise_optimal hv hi hs
  rw [NNReal.coe_one] at hle he
  refine lt_of_le_of_ne hle fun h => ?_
  have hu := congrArg (fun μ : Measure ℝ => μ (Set.range f)) (he.mp h)
  have : NullSingletonClass (gaussianReal (∫ x, x ∂prior.map f) 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  change prior.map f (Set.range f) = gaussianReal _ _ (Set.range f) at hu
  rw [Measure.map_apply hf.measurable (Set.countable_range f).measurableSet,
    Set.preimage_range, measure_univ, (Set.countable_range f).measure_zero] at hu
  exact one_ne_zero hu

-- At variance two the Gaussian benchmark is at least 1/6 nat and the loss
-- is at most 1/8 nat, leaving at least 1/24 nat of binary information.
private example :
    ENNReal.ofReal (1 / 24) ≤ measureMutualInfo (π₂ ⊗ₘ K 2) ∧
      measureMutualInfo (π₂ ⊗ₘ K 2) < ENNReal.ofReal (log (1 + 1 / 2) / 2) := by
  have h := log_le_measureMutualInfo_binaryAntipodal_add (v := 2) (by norm_num)
  have hu := measureMutualInfo_binaryAntipodal_lt π₂ (v := 2) (by norm_num)
  rw [← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (by positivity)] at h
  simp only [NNReal.coe_ofNat] at h hu
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) h, hu⟩
  linarith [one_sub_inv_le_log_of_pos (show 0 < (1 : ℝ) + 1 / 2 by norm_num)]

/-- Fair input attains binary antipodal channel capacity as asserted in Figure 3.2
of [PolyanskiyWu2025]. The information loss is exactly the output divergence,
including at zero noise. -/
theorem measureMutualInfo_binaryAntipodal_add_klDiv
    (prior : Measure Bool) [IsProbabilityMeasure prior] (v : ℝ≥0) :
    measureMutualInfo (prior ⊗ₘ K v) + klDiv (K v ∘ₘ prior) (K v ∘ₘ π₂) =
      measureMutualInfo (π₂ ⊗ₘ K v) := by
  let ν := K v ∘ₘ π₂
  have hn : ν.map (fun x => -x) = ν := by
    unfold ν
    rw [binaryGaussian_comp_uniform, Measure.map_smul, Measure.map_add _ _ (by fun_prop),
      gaussianReal_map_neg, gaussianReal_map_neg, neg_neg, add_comm]
    fun_prop
  have he (b : Bool) : klDiv ((K v) b) ν = klDiv (gaussianReal 1 v) ν := by
    cases b
    · rw [Kernel.boolKernel_false, ← klDiv_map_measurableEmbedding
        (MeasurableEquiv.neg ℝ).measurableEmbedding (gaussianReal 1 v) ν]
      change _ = klDiv ((gaussianReal 1 v).map (fun x => -x)) (ν.map (fun x => -x))
      rw [hn, gaussianReal_map_neg]
    · rw [Kernel.boolKernel_true]
  rw [← lintegral_klDiv_eq_measureMutualInfo_add, measureMutualInfo_compProd_eq_lintegral]
  simp only [← show ν = K v ∘ₘ π₂ from rfl, he, lintegral_const, measure_univ, mul_one]

end Cslib.Probability
