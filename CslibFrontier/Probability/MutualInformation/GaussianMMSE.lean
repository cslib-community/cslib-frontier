/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Posterior
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Probability.MutualInformation.GaussianPath
import CslibFrontier.Probability.MutualInformation.GaussianShift
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Mutual information and mean square error in Gaussian noise

The posterior mean eliminates both cross terms in the information
derivative. Rescaling the output converts the width derivative into a
signal-to-noise ratio derivative.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {s : ℝ}

omit [BorelSpace E] in
/-- A centered linear observation is integrable and has zero expectation. -/
private lemma integral_inner_sub_mean (hi : MemLp id 2 μ) (v : E) :
    let m := ∫ x, x ∂μ
    Integrable (fun x => ⟪v, x - m⟫) μ ∧ (∫ x, ⟪v, x - m⟫ ∂μ) = 0 := by
  intro m
  have h : MemLp (fun x => x - m) 2 μ := hi.sub (memLp_const m)
  refine ⟨(h.const_inner v).integrable (by norm_num), ?_⟩
  have hz := integral_sub_average μ (fun x => x)
  rw [average_eq_integral] at hz
  rw [integral_inner (h.integrable (by norm_num)), hz, inner_zero_right]

omit [BorelSpace E] in
private lemma posterior_average (hi : MemLp id 2 μ) (y : E) :
    (∫ x, ∫ u, ⟪y - u, x - u⟫ ∂μ ∂μ) = ∫ u, ‖u - ∫ x, x ∂μ‖ ^ 2 ∂μ := by
  let m := ∫ x, x ∂μ
  have hsq : Integrable (fun u => ‖u - m‖ ^ 2) μ := (hi.sub (memLp_const m)).norm.integrable_sq
  have h (x : E) : (∫ u, ⟪y - u, x - u⟫ ∂μ) =
      ⟪y - m, x - m⟫ + ∫ u, ‖u - m‖ ^ 2 ∂μ := by
    let v := (m - y) + (m - x)
    have he (u : E) : ⟪y - u, x - u⟫ =
        ⟪y - m, x - m⟫ + ⟪v, u - m⟫ + ‖u - m‖ ^ 2 := by
      unfold v
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_sub_left, inner_sub_right]
      rw [real_inner_comm x u, real_inner_comm m u, real_inner_comm x m]
      ring
    rw [funext he]
    obtain ⟨hv, hz⟩ := integral_inner_sub_mean hi v
    erw [integral_add ((integrable_const ⟪y - m, x - m⟫).add hv) hsq,
      integral_add (integrable_const _) hv, hz, add_zero, integral_const, probReal_univ, one_smul]
  simp_rw [h]
  obtain ⟨hv, hz⟩ := integral_inner_sub_mean hi (y - m)
  rw [integral_add hv (integrable_const _), hz, zero_add, integral_const, probReal_univ, one_smul]

private lemma width_deriv (hi : MemLp id 2 μ) (hs : 0 < s) :
    let W := Real.sqrt (2 * Real.pi)
    let R := gaussianPosterior μ s
    HasDerivAt (fun t => (measureMutualInfo (μ ⊗ₘ gaussianShift (t / W))).toReal)
      (-(2 * Real.pi / s ^ 3) *
        ∫ y, ∫ x, ‖x - ∫ u, u ∂R y‖ ^ 2 ∂R y ∂(gaussianShift (s / W) ∘ₘ μ)) s := by
  intro W R
  let F := fun p : E × E => ∫ u, ⟪p.1 - u, p.2 - u⟫ ∂R p.1
  have hf : StronglyMeasurable F := by
    have h : StronglyMeasurable (fun q : (E × E) × E =>
        ⟪q.1.1 - q.2, q.1.2 - q.2⟫) := by fun_prop
    exact h.integral_kernel_prod_right' (κ := R.comap Prod.fst measurable_fst)
  obtain ⟨hi', hd⟩ := hasDerivAt_measureMutualInfo_gaussianShift_path hi hs
  have h := (integral_gaussianShift_posterior hs hf hi').2
  convert hd using 1
  congr 1
  refine Eq.trans ?_ h.symm
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    (posterior_average (memLp_gaussianPosterior μ hi s y) y).symm)

/-- Rescaling a nonzero-gain Gaussian observation to unit gain preserves information. -/
theorem measureMutualInfo_smul_add_eq_gaussianShift (μ : Measure E) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : a ≠ 0) :
    let W := Real.sqrt (2 * Real.pi)
    measureMutualInfo ((μ.prod (stdGaussian E)).map (fun p => (p.1, a • p.1 + p.2))) =
      measureMutualInfo (μ ⊗ₘ gaussianShift ((W / a) / W)) := by
  intro W
  have hw : 0 < W := by unfold W; positivity
  have h : MeasurableEmbedding (fun x : E => a • x) :=
    (MeasurableEquiv.smul (α := E) (Units.mk0 a ha)).measurableEmbedding
  rw [← measureMutualInfo_map (μ ⊗ₘ gaussianShift ((W / a) / W)) (MeasurableEmbedding.id) h,
    compProd_gaussianShift, Measure.map_map (measurable_id.prodMap h.measurable) (by fun_prop)]
  congr 2
  ext p <;> simp [smul_add, smul_smul, show a * (W / a / W) = 1 by field_simp]

/-- Convert a Gaussian width derivative with its precision factor into
a derivative with respect to the signal-to-noise ratio. -/
private lemma hasDerivAt_gaussianWidth_comp {f : ℝ → ℝ} {d γ : ℝ} (hγ : 0 < γ)
    (hf : let s := Real.sqrt (2 * Real.pi) / Real.sqrt γ
          HasDerivAt f (2 * Real.pi / s ^ 3 * d) s) :
    HasDerivAt (fun t => f (Real.sqrt (2 * Real.pi) / Real.sqrt t)) (-(1 / 2) * d) γ := by
  let W := Real.sqrt (2 * Real.pi)
  have hw : 0 < W := by unfold W; positivity
  have ha : 0 < Real.sqrt γ := by positivity
  have hd := (hasDerivAt_const γ W).div (Real.hasDerivAt_sqrt hγ.ne') ha.ne'
  convert hf.comp γ hd using 1 <;> try rfl
  change -(1 / 2) * d = 2 * Real.pi / (W / Real.sqrt γ) ^ 3 * d *
    ((0 * Real.sqrt γ - W * (1 / (2 * Real.sqrt γ))) / Real.sqrt γ ^ 2)
  rw [show 2 * Real.pi = W ^ 2 from (Real.sq_sqrt (by positivity)).symm]
  field_simp
  ring

/-- Mutual information in nats between an input of law `μ` and its observation at
signal-to-noise parameter `t` in independent standard Gaussian noise. As with
`ENNReal.toReal`, infinite information maps to zero. Finite second moments ensure
finiteness at positive parameters by `measureMutualInfo_gaussianShift` and
`measureMutualInfo_smul_add_eq_gaussianShift`. -/
@[expose] noncomputable def gaussianChannelInfo (μ : Measure E) (t : ℝ) :=
  (measureMutualInfo ((μ.prod (stdGaussian E)).map
    (fun p => (p.1, Real.sqrt t • p.1 + p.2)))).toReal

/-- The I-MMSE first derivative, [PolyanskiyWu2025], CUP prepublication
2024-08-16, Theorem 3.14, equation (3.22), p. 59. The product realizes
independent input and standard Gaussian noise. Information is in nats.
For the mean square error we divide the observation by the positive square
root of the signal-to-noise ratio, an invertible rescaling. The inner
integral is the squared error of the conditional mean under the posterior
identified by `compProd_gaussianPosterior`. This does not assert (3.23). -/
theorem hasDerivAt_measureMutualInfo_sqrt_smul_add (hi : MemLp id 2 μ) {γ : ℝ} (hγ : 0 < γ) :
    let s := Real.sqrt (2 * Real.pi) / Real.sqrt γ
    let R := gaussianPosterior μ s
    HasDerivAt (gaussianChannelInfo μ)
      ((1 / 2) * ∫ y, ∫ x, ‖x - ∫ u, u ∂R y‖ ^ 2 ∂R y
        ∂(gaussianShift (Real.sqrt γ)⁻¹ ∘ₘ μ)) γ := by
  intro s R
  let W := Real.sqrt (2 * Real.pi)
  have hw : 0 < W := by unfold W; positivity
  have ha : 0 < Real.sqrt γ := by positivity
  have hs : 0 < s := div_pos hw ha
  have h := width_deriv hi hs
  have he : s / W = (Real.sqrt γ)⁻¹ := by
    change W / Real.sqrt γ / W = _
    field_simp
  dsimp only at h
  rw [he, neg_mul, ← mul_neg] at h
  have hd := hasDerivAt_gaussianWidth_comp hγ h
  rw [neg_mul_neg] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hγ] with t ht
  exact congrArg ENNReal.toReal
    (measureMutualInfo_smul_add_eq_gaussianShift μ (Real.sqrt_pos.mpr ht).ne')

end Cslib.Probability
