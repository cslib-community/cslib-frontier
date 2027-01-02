/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Analysis.Convex.Perspective
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.Probability.Covariance
import CslibFrontier.Probability.MutualInformation.GaussianError
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv

/-!
# Concavity of exponentiated Gaussian mutual information

The I-MMSE derivatives reduce concavity to a bound on the trace of the posterior
covariance by its Frobenius norm. Taking the perspective exchanges signal strength
and noise variance.
-/

open MeasureTheory ProbabilityTheory Real Filter Module
open scoped RealInnerProductSpace Topology

namespace Cslib.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

private theorem curvature (hi : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) :
    2 * deriv (gaussianChannelInfo μ) t ^ 2 +
      finrank ℝ E * deriv (deriv (gaussianChannelInfo μ)) t ≤ 0 := by
  let b := stdOrthonormalBasis ℝ E
  let W := √(2 * π)
  have hw : 0 < W := by unfold W; positivity
  have hs : 0 < W / √t := by positivity
  have hint := integrable_gaussianPosterior_covariance_sq (hi.integrable (by norm_num)) hs b
  rw [show W / √t / √(2 * π) = (√t)⁻¹ by change W / √t / W = _; field_simp] at hint
  have h := ForMathlib.MeasureTheory.sq_integral_le_integral_bound
    (hint.const_mul (finrank ℝ E : ℝ))
    (fun y => by
      simpa using ForMathlib.sq_integral_norm_sub_mean_sq_le_covarianceBilin
        (memLp_gaussianPosterior μ hi (W / √t) y) b)
  rw [integral_const_mul] at h
  rw [(hasDerivAt_measureMutualInfo_sqrt_smul_add hi ht).deriv,
    (hasDerivAt_deriv_measureMutualInfo_sqrt_smul_add hi ht b).deriv]
  unfold W at h
  linarith

private theorem exp_concave (hi : MemLp id 2 μ) [Nontrivial E] :
    ConcaveOn ℝ (Set.Ioi 0) (fun t => exp (2 / (finrank ℝ E : ℝ) * gaussianChannelInfo μ t)) := by
  let d : ℝ := finrank ℝ E
  have hd : 0 < d := Nat.cast_pos.mpr finrank_pos
  let F (t : ℝ) := exp (2 / d * gaussianChannelInfo μ t)
  have h₁ (t : ℝ) (ht : 0 < t) : HasDerivAt F (F t * (2 / d * deriv (gaussianChannelInfo μ) t)) t :=
    ((show DifferentiableAt ℝ (gaussianChannelInfo μ) t from
      (hasDerivAt_measureMutualInfo_sqrt_smul_add hi ht).differentiableAt).hasDerivAt.const_mul
        (2 / d)).exp
  have h₂ (t : ℝ) (ht : 0 < t) : HasDerivAt (deriv F)
      (F t * (2 / d * deriv (gaussianChannelInfo μ) t) * (2 / d * deriv (gaussianChannelInfo μ) t) +
        F t * (2 / d * deriv (deriv (gaussianChannelInfo μ)) t)) t := by
    have hh : DifferentiableAt ℝ (deriv (gaussianChannelInfo μ)) t :=
      (hasDerivAt_deriv_measureMutualInfo_sqrt_smul_add hi ht
        (stdOrthonormalBasis ℝ E)).differentiableAt
    apply ((h₁ t ht).mul (hh.hasDerivAt.const_mul (2 / d))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with u hu
    exact (h₁ u hu).deriv
  change ConcaveOn ℝ (Set.Ioi 0) F
  refine concaveOn_of_deriv2_nonpos (convex_Ioi _)
    (fun t ht => (h₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (h₂ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have ht' : 0 < t := interior_subset ht
  change deriv (deriv F) t ≤ 0
  rw [(h₂ t ht').deriv]
  have hk := curvature hi ht'
  have hp : 0 < F t := exp_pos _
  change 2 * deriv (gaussianChannelInfo μ) t ^ 2 +
    d * deriv (deriv (gaussianChannelInfo μ)) t ≤ 0 at hk
  field_simp
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le hk]

/-- The mutual-information form of Costa's inequality on positive noise variances.
For a signal of finite second moment, the perspective of the exponential of normalized
Gaussian channel information is concave and its derivative is at least one. -/
public theorem concaveOn_gaussian_information_perspective (hi : MemLp id 2 μ) [Nontrivial E] :
    let F := fun a : ℝ => a * exp (2 / (finrank ℝ E : ℝ) *
      (measureMutualInfo ((μ.prod (stdGaussian E)).map
        (fun p => (p.1, √(a⁻¹) • p.1 + p.2)))).toReal)
    ConcaveOn ℝ (Set.Ioi 0) F ∧ ∀ a : ℝ, 0 < a → 1 ≤ deriv F a := by
  let F (a : ℝ) := a * exp (2 / (finrank ℝ E : ℝ) * gaussianChannelInfo μ a⁻¹)
  have hc : ConcaveOn ℝ (Set.Ioi 0) F :=
    ForMathlib.ConcaveOn.perspective (exp_concave hi)
  refine ⟨hc, ?_⟩
  intro x hx
  have hd : DifferentiableAt ℝ (gaussianChannelInfo μ) x⁻¹ :=
    (hasDerivAt_measureMutualInfo_sqrt_smul_add hi (inv_pos.mpr hx)).differentiableAt
  have hF : DifferentiableAt ℝ F x :=
    differentiableAt_id.mul ((hd.comp x (differentiableAt_id.inv hx.ne')).const_mul _).exp
  have hge (y : ℝ) (hy : 0 < y) : y ≤ F y := by
    apply le_mul_of_one_le_right hy.le
    apply one_le_exp_iff.mpr
    unfold gaussianChannelInfo
    positivity
  change 1 ≤ deriv F x
  by_contra! hlt
  let r := (F x - x + 1) / (1 - deriv F x)
  have hr : 0 < r := div_pos (by linarith [hge x hx]) (by linarith)
  have hu := hc.slope_le_deriv hx (show 0 < x + r by positivity) (by linarith) hF
  rw [slope_def_field, add_sub_cancel_left, div_le_iff₀ hr] at hu
  have he : r * (1 - deriv F x) = F x - x + 1 := div_mul_cancel₀ _ (by linarith)
  nlinarith [hge (x + r) (by positivity)]

end Cslib.Probability
