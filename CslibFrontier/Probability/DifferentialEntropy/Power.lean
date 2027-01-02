/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.DifferentialEntropy.Extended
public import CslibFrontier.Foundations.Probability.Gaussian.Observation
public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Analysis.Convex.Function
import CslibFrontier.Probability.MutualInformation.Costa
import CslibFrontier.Probability.MutualInformation.GaussianMMSE
import CslibFrontier.Probability.MutualInformation.GaussianShift
import CslibFrontier.Probability.DifferentialEntropy.CrossEntropy
import CslibFrontier.Foundations.Probability.Gaussian.WishartSpectral
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Entropy power under Gaussian smoothing

We integrate the Gaussian output log density against the actual observation law.
The resulting information identity converts the concavity of the information
perspective into Costa's entropy power inequality.
-/

open MeasureTheory ProbabilityTheory InformationTheory Module Real
open Cslib.ForMathlib.ProbabilityTheory
open scoped ENNReal Topology

namespace Cslib.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

/-- Entropy power in the normalization of [PolyanskiyWu2025, p. 64], using nats.
At negative infinite entropy the value is zero. The real-valued convention also
returns zero for undefined or positive infinite entropy, cases excluded for laws
of finite second moment in positive dimension. -/
@[expose] public noncomputable def entropyPower (μ : Measure E) : ℝ :=
  (EReal.exp (((2 / (finrank ℝ E : ℝ) : ℝ) : EReal) *
    (extendedDiffEntropy μ volume).getD ⊥)).toReal / (2 * π * exp 1)

/-- The entropy of the output of a positive-width Gaussian channel equals mutual
information plus Gaussian noise entropy. The standard deviation is `s / √(2π)`. -/
public theorem extendedDiffEntropy_gaussianShift (hi : MemLp id 2 μ) {s : ℝ} (hs : 0 < s) :
    let σ := s / √(2 * π)
    extendedDiffEntropy (gaussianShift σ ∘ₘ μ) volume =
      some (((measureMutualInfo (μ ⊗ₘ gaussianShift σ)).toReal +
        finrank ℝ E * (log s + 1 / 2) : ℝ) : EReal) := by
  intro σ
  let P := gaussianShift σ ∘ₘ μ
  let d := finrank ℝ E
  let f := fun y => ENNReal.ofReal (gaussianEvidence μ s y / s ^ d)
  have he : P = volume.withDensity f := gaussianShift_comp μ hs
  have ha : P ≪ volume := by rw [he]; exact withDensity_absolutelyContinuous _ _
  have hr : P.rnDeriv volume =ᵐ[volume] f := by
    rw [he]
    exact Measure.rnDeriv_withDensity _ (by unfold f; fun_prop)
  have hl : llr P volume =ᵐ[P] fun y => log (gaussianEvidence μ s y) - d * log s := by
    filter_upwards [ha.ae_eq hr] with y hy
    have hp := gaussianEvidence_pos μ s y
    simp only [llr_def, hy]
    unfold f
    rw [ENNReal.toReal_ofReal (by positivity), log_div hp.ne' (by positivity), log_pow]
  let Q := μ.prod (stdGaussian E)
  let Y := fun p : E × E => p.1 + σ • p.2
  have hy : MeasurePreserving Y Q P := by
    refine ⟨by unfold Y; fun_prop, ?_⟩
    exact (gaussianShift_comp_eq_map μ σ).symm
  let L := fun y => log (gaussianEvidence μ s y)
  have hm : Measurable L := (measurable_gaussianEvidence μ s).log
  have hz : Integrable (fun p : E × E => -‖p.2‖ ^ 2 / 2) Q :=
    ((IsGaussian.memLp_two_id (μ := stdGaussian E)).comp_measurePreserving
      (measurePreserving_snd (μ := μ))).norm.integrable_sq.neg.div_const _
  have hL : Integrable L P := by
    rw [← hy.integrable_comp hm.aestronglyMeasurable]
    have h := hz.sub (integrable_gaussianShift_information hi s σ)
    exact h.congr (Filter.Eventually.of_forall fun p => sub_sub_cancel _ _)
  have hint := (hL.sub (integrable_const (d * log s))).congr hl.symm
  rw [extendedDiffEntropy_eq_sub_klDiv (Measure.AbsolutelyContinuous.rfl (μ := P)) ha hint,
    klDiv_self, EReal.coe_ennreal_zero, sub_zero, integral_congr_ae hl,
    integral_sub hL (integrable_const _), integral_const, probReal_univ, one_smul,
    (measureMutualInfo_gaussianShift hi hs).2]
  have hz' : (∫ p, ‖p.2‖ ^ 2 ∂Q) = d := by
    unfold Q
    rw [integral_fun_snd (f := fun z : E => ‖z‖ ^ 2),
      Cslib.ForMathlib.ProbabilityTheory.integral_norm_sq_stdGaussian]
    simp [d]
  erw [integral_sub hz ((hy.integrable_comp hm.aestronglyMeasurable).mpr hL), integral_div,
    integral_neg, hz']
  have he' : (∫ p, L (Y p) ∂Q) = ∫ y, L y ∂P := by
    rw [← integral_map hy.measurable.aemeasurable
      (show AEStronglyMeasurable L (Q.map Y) by rw [hy.map_eq]; exact hL.1), hy.map_eq]
  erw [he']
  unfold d
  congr 2
  ring

variable [Nontrivial E]

/-- Entropy power after Gaussian smoothing as the perspective of exponential information. -/
public theorem entropyPower_gaussianShift (hi : MemLp id 2 μ) {a : ℝ} (ha : 0 < a) :
    entropyPower (gaussianShift (√a) ∘ₘ μ) =
      a * exp (2 / (finrank ℝ E : ℝ) * (measureMutualInfo ((μ.prod (stdGaussian E)).map
        (fun p => (p.1, √(a⁻¹) • p.1 + p.2)))).toReal) := by
  let W := √(2 * π)
  have hw : 0 < W := by unfold W; positivity
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have he := extendedDiffEntropy_gaussianShift hi (mul_pos hw (sqrt_pos.mpr ha))
  have hσ : W * √a / √(2 * π) = √a := by change W * √a / W = _; field_simp
  rw [hσ] at he
  rw [measureMutualInfo_smul_add_eq_gaussianShift μ (sqrt_pos.mpr (inv_pos.mpr ha)).ne',
    sqrt_inv, div_inv_eq_mul, hσ, entropyPower, he, Option.getD_some, ← EReal.coe_mul,
    EReal.exp_coe, ENNReal.toReal_ofReal (exp_pos _).le]
  let I := (measureMutualInfo (μ ⊗ₘ gaussianShift (√a))).toReal
  let d : ℝ := finrank ℝ E
  have hlog : log (W * √a) = log (2 * π) / 2 + log a / 2 := by
    rw [log_mul hw.ne' (by positivity), log_sqrt ha.le]
    exact congrArg (· + log a / 2) (log_sqrt (by positivity))
  rw [hlog, show 2 / d * (I + d * (log (2 * π) / 2 + log a / 2 + 1 / 2)) =
    2 / d * I + log (2 * π) + log a + 1 by
      have : 0 < d := hd
      field_simp
      ring, exp_add, exp_add, exp_add, exp_log ha, exp_log (by positivity)]
  field_simp
  rfl

/-- **Costa's entropy power inequality** [PolyanskiyWu2025, Remark 3.8, p. 64]
on positive noise variances. We use the finite second moment hypothesis of Theorem 3.16.
The derivative bound is the Gaussian-increment form of the entropy power inequality. -/
public theorem concaveOn_entropyPower_gaussianShift (hi : MemLp id 2 μ) :
    let N := fun a : ℝ => entropyPower (gaussianShift (√a) ∘ₘ μ)
    ConcaveOn ℝ (Set.Ioi 0) N ∧ ∀ a : ℝ, 0 < a → 1 ≤ deriv N a := by
  obtain ⟨hc, hd⟩ := concaveOn_gaussian_information_perspective hi
  refine ⟨hc.congr (fun a ha => (entropyPower_gaussianShift hi ha).symm), ?_⟩
  intro a ha
  have he := Filter.EventuallyEq.deriv_eq
    ((lt_mem_nhds ha : ∀ᶠ t in 𝓝 a, 0 < t).mono fun t ht => entropyPower_gaussianShift hi ht)
  rw [he]
  exact hd a ha

end Cslib.Probability
