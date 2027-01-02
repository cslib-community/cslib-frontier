/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import Mathlib.Analysis.Calculus.Gradient.Basic
import CslibFrontier.Foundations.Probability.Gaussian.WeightMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Differentiating a Gaussian convolution

The width convention for `gaussianWeight` gives variance `s ^ 2 / (2 * π)`.
By absorbing the radial factor into a wider Gaussian, the derivative can
be integrated against a scalar observable even if it is integrable only
after division by one plus the norm.

This is a step toward [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Lemma 3.15, p. 60.
-/

public section

namespace Cslib.ForMathlib.ProbabilityTheory

open _root_.ProbabilityTheory

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {s : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma weight_deriv (x y : E) (r : ℝ) :
    HasFDerivAt (fun z => gaussianWeight s (z - x) * r)
      (toDual ℝ E (((2 * Real.pi / s ^ 2) * (gaussianWeight s (y - x) * r)) • (x - y))) y := by
  have h := (((((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq.const_mul
    (-Real.pi)).mul_const (s ^ 2)⁻¹).exp).mul_const r
  unfold gaussianWeight
  simp only [div_eq_mul_inv]
  convert h using 1 <;> try rfl
  ext v
  simp
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_weight_sub (s : ℝ) (z : E) :
    Continuous (fun x => gaussianWeight s (z - x)) := by
  unfold gaussianWeight
  fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_weight_le (s : ℝ) (x : E) : ‖gaussianWeight s x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (gaussianWeight_pos _ _).le]
  exact gaussianWeight_le_one _ _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A Gaussian translate absorbs linear growth uniformly in its argument. -/
private theorem gaussianWeight_mul_one_add_norm_le (hs : 0 < s) (z x : E) :
    gaussianWeight s (z - x) * (1 + ‖x‖) ≤ 1 + ‖z‖ + s := by
  have h : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by
    simpa using norm_sub_le z (z - x)
  have hw := (gaussianWeight_pos s (z - x)).le
  have ht := (norm_mul_gaussianWeight_le s hs (z - x)).trans
    (mul_le_of_le_one_right hs.le (gaussianWeight_le_one _ _))
  nlinarith [mul_le_mul_of_nonneg_left h hw,
    mul_le_mul_of_nonneg_right (gaussianWeight_le_one s (z - x)) (norm_nonneg z),
    gaussianWeight_le_one s (z - x)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A Gaussian factor restores integrability after linear growth. -/
theorem integrable_gaussianWeight_mul (hs : 0 < s) {f : E → ℝ}
    (hf : Integrable (fun x => f x / (1 + ‖x‖)) μ) (z : E) :
    Integrable (fun x => gaussianWeight s (z - x) * f x) μ := by
  have h := hf.bdd_mul (f := fun x => gaussianWeight s (z - x) * (1 + ‖x‖))
    (by unfold gaussianWeight; fun_prop) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianWeight_pos _ _).le (by positivity))]
      exact gaussianWeight_mul_one_add_norm_le hs z x)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp
  field_simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Division by one plus the norm preserves integrability. -/
theorem integrable_div_one_add_norm {f : E → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => f x / (1 + ‖x‖)) μ := by
  simp only [div_eq_inv_mul]
  refine hf.bdd_mul (c := 1) (by fun_prop (disch := intro x; positivity)) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖x‖)⁻¹)]
  exact inv_le_one_of_one_le₀ (by simp)

/-- Differentiate a Gaussian convolution even for observables of linear growth
under a finite law. More generally, dividing by one plus the norm need only
give an integrable function. -/
theorem hasGradientAt_gaussianWeight_integral (hs : 0 < s) {f : E → ℝ}
    (hf : Integrable (fun x => f x / (1 + ‖x‖)) μ) (y : E) :
    HasGradientAt (fun z => ∫ x, gaussianWeight s (z - x) * f x ∂μ)
      (∫ x, ((2 * Real.pi / s ^ 2) * (gaussianWeight s (y - x) * f x)) • (x - y) ∂μ) y := by
  let c := 2 * Real.pi / s ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hi := integrable_gaussianWeight_mul hs hf
  erw [hasGradientAt_iff_hasFDerivAt, ← (toDual ℝ E).toLinearIsometry.integral_comp_comm]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z x => gaussianWeight s (z - x) * f x)
    (F' := fun z x => toDual ℝ E ((c * (gaussianWeight s (z - x) * f x)) • (x - z)))
    (s := Metric.ball y 1)
    (bound := fun x => (c * s * (1 + (‖y‖ + 1) + 2 * s)) * ‖f x / (1 + ‖x‖)‖)
    (Metric.ball_mem_nhds _ zero_lt_one)
    (Filter.Eventually.of_forall fun z => (hi z).aestronglyMeasurable) (hi y) ?_ ?_
    (hf.norm.const_mul _) (Filter.Eventually.of_forall fun x z _ => weight_deriv x z (f x))
  · exact (toDual ℝ E).continuous.comp_aestronglyMeasurable
      (((hi y).aestronglyMeasurable.const_mul c).smul
        (continuous_id.sub continuous_const).aestronglyMeasurable)
  filter_upwards with x z hz
  have hz' : ‖z‖ ≤ ‖y‖ + 1 := by
    have := (Metric.mem_ball.mp hz).le
    rw [dist_eq_norm] at this
    simpa using (norm_add_le y (z - y)).trans (add_le_add_right this _)
  have h := mul_le_mul_of_nonneg_right (norm_mul_gaussianWeight_le s hs (z - x))
    (show 0 ≤ 1 + ‖x‖ by positivity)
  rw [mul_assoc s] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left
    ((gaussianWeight_mul_one_add_norm_le (by positivity : 0 < 2 * s) z x).trans
      (show 1 + ‖z‖ + 2 * s ≤ 1 + (‖y‖ + 1) + 2 * s by gcongr)) hs.le)
  rw [LinearIsometryEquiv.norm_map, norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg hc.le,
    Real.norm_of_nonneg (gaussianWeight_pos _ _).le, norm_sub_rev, norm_div,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖), ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hc.le) (norm_nonneg (f x))
    using 1 <;> ring

variable [IsProbabilityMeasure μ]

/-- The Gaussian likelihood averaged under the prior, omitting the common
normalization constant. The variance is the squared width divided by 2π. -/
@[expose] noncomputable def gaussianEvidence (μ : Measure E) (s : ℝ) (y : E) : ℝ :=
  ∫ x, gaussianWeight s (y - x) ∂μ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The likelihood is integrable under every prior. -/
theorem integrable_gaussianWeight_sub (μ : Measure E) [IsFiniteMeasure μ] (s : ℝ) (y : E) :
    Integrable (fun x => gaussianWeight s (y - x)) μ :=
  (integrable_const (1 : ℝ)).mono' (continuous_weight_sub s y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => norm_weight_le _ _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Every observation has strictly positive averaged likelihood. -/
theorem gaussianEvidence_pos (μ : Measure E) [IsFiniteMeasure μ] [NeZero μ] (s : ℝ) (y : E) :
    0 < gaussianEvidence μ s y := by
  rw [gaussianEvidence, integral_pos_iff_support_of_nonneg
    (fun x => (gaussianWeight_pos _ _).le) (integrable_gaussianWeight_sub μ s y)]
  simp [Function.support, (gaussianWeight_pos s _).ne', NeZero.ne μ]

/-- Mean of the input under Gaussian likelihood weighting, with the same
width convention as `gaussianEvidence`. -/
@[expose] noncomputable def gaussianWeightedMean (μ : Measure E) (s : ℝ) (y : E) : E :=
  (gaussianEvidence μ s y)⁻¹ • ∫ x, gaussianWeight s (y - x) • x ∂μ

omit [IsProbabilityMeasure μ] in
private lemma gaussianWeightedMean_sub [IsFiniteMeasure μ] [NeZero μ] (s : ℝ) (y : E)
    (hx : Integrable (fun x => gaussianWeight s (y - x) • x) μ) :
    gaussianWeightedMean μ s y - y =
      (gaussianEvidence μ s y)⁻¹ • ∫ x, gaussianWeight s (y - x) • (x - y) ∂μ := by
  have hy := (integrable_gaussianWeight_sub μ s y).smul_const y
  simp only [smul_sub, integral_sub hx hy, integral_smul_const, gaussianWeightedMean]
  rw [← show gaussianEvidence μ s y = (∫ x, gaussianWeight s (y - x) ∂μ) from rfl,
    inv_smul_smul₀ (gaussianEvidence_pos μ s y).ne']

/-- The score of the Gaussian convolution equals the displacement toward
the likelihood-weighted input mean divided by the noise variance. -/
theorem hasGradientAt_log_gaussianEvidence (μ : Measure E) [IsFiniteMeasure μ] [NeZero μ]
    (hs : 0 < s) (y : E) :
    HasGradientAt (fun z => Real.log (gaussianEvidence μ s z))
      ((2 * Real.pi / s ^ 2) • (gaussianWeightedMean μ s y - y)) y := by
  have hx : Integrable (fun x => gaussianWeight s (y - x) • x) μ := by
    refine (integrable_const (1 + ‖y‖ + s)).mono' (by unfold gaussianWeight; fun_prop) ?_
    filter_upwards with x
    rw [norm_smul, Real.norm_of_nonneg (gaussianWeight_pos _ _).le]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (gaussianWeight_pos _ _).le)
      (gaussianWeight_mul_one_add_norm_le hs y x)
  have h := hasGradientAt_gaussianWeight_integral (μ := μ) hs (f := fun _ => 1)
    (integrable_div_one_add_norm (integrable_const _)) y
  simp only [mul_one] at h
  have hp := (gaussianEvidence_pos μ s y).ne'
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h.hasFDerivAt.log hp using 1 <;> try rfl
  simp only [← smul_smul, integral_smul]
  rw [← map_smul, gaussianWeightedMean_sub s y hx,
    ← show gaussianEvidence μ s y = (∫ x, gaussianWeight s (y - x) ∂μ) from rfl,
    smul_comm (gaussianEvidence μ s y)⁻¹]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma radial_moment_le (s : ℝ) (y : E) (r : E → ℝ) (hr : Integrable r μ)
    (hn : ∀ x, 0 ≤ r x) (k : ℝ → ℝ) (hk : AntitoneOn k (Set.Ici 0))
    (he : ∀ x, gaussianWeight s (y - x) = k (r x)) :
    (∫ x, gaussianWeight s (y - x) * r x ∂μ) ≤ gaussianEvidence μ s y * ∫ x, r x ∂μ := by
  let a := ∫ x, r x ∂μ
  let w := fun x => gaussianWeight s (y - x)
  have hw : Integrable w μ := integrable_gaussianWeight_sub μ s y
  have hm := (continuous_weight_sub s y).aestronglyMeasurable (μ := μ)
  have hb : ∀ᵐ x ∂μ, ‖w x‖ ≤ 1 := Filter.Eventually.of_forall fun x => norm_weight_le _ _
  have ha : 0 ≤ a := integral_nonneg hn
  have h := integral_mono (hr.bdd_mul hm hb)
    ((hw.mul_const a).add ((hr.sub (integrable_const a)).const_mul (k a))) (fun x => by
      change w x * r x ≤ w x * a + k a * (r x - a)
      have heq : w x = k (r x) := he x
      rw [heq]
      rcases le_total (r x) a with h | h
      · nlinarith [hk (hn x) ha h]
      · nlinarith [hk ha (hn x) h])
  simp only [Pi.add_apply] at h
  erw [integral_add (hw.mul_const a) ((hr.sub (integrable_const a)).const_mul (k a)),
    integral_mul_const, integral_const_mul, integral_sub hr (integrable_const a),
    integral_const, probReal_univ, one_smul, show (∫ x, r x ∂μ) = a from rfl,
    sub_self, mul_zero, add_zero] at h
  exact h

/-- Likelihood weighting reduces the mean distance from the observation.
Compare every distance with the unweighted mean, using that the likelihood
is decreasing in the distance. -/
theorem norm_gaussianWeightedMean_sub_le (s : ℝ) (hi : Integrable (fun x => x) μ) (y : E) :
    ‖gaussianWeightedMean μ s y - y‖ ≤ ∫ x, ‖x - y‖ ∂μ := by
  let r := fun x : E => ‖x - y‖
  let w := fun x => gaussianWeight s (y - x)
  have hr : Integrable r μ := (hi.sub (integrable_const y)).norm
  have hp := gaussianEvidence_pos μ s y
  have hm := (continuous_weight_sub s y).aestronglyMeasurable (μ := μ)
  have hb : ∀ᵐ x ∂μ, ‖w x‖ ≤ 1 := Filter.Eventually.of_forall fun x => norm_weight_le _ _
  rw [gaussianWeightedMean_sub s y (hi.bdd_smul 1 hm hb), norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hp).le,
    inv_mul_le_iff₀ hp]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm (x) : ‖w x • (x - y)‖ = w x * r x := by
    rw [norm_smul, Real.norm_of_nonneg (gaussianWeight_pos _ _).le]
  change (∫ x, ‖w x • (x - y)‖ ∂μ) ≤ _
  simp only [hnorm]
  let k := fun t : ℝ => Real.exp (-Real.pi * t ^ 2 / s ^ 2)
  have hk : AntitoneOn k (Set.Ici 0) := by
    intro u hu v _ huv
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hu huv 2) (neg_nonpos.mpr Real.pi_pos.le))
      (sq_nonneg _))
  exact radial_moment_le s y r hr (fun _ => norm_nonneg _) k hk
    (fun x => by simp only [r, k, gaussianWeight, norm_sub_rev y x])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Gaussian weighting decreases the second moment of distance from the
observation, even when the input distribution has unbounded support. -/
theorem integral_gaussianWeight_mul_norm_sub_sq_le (s : ℝ) (hi : MemLp id 2 μ) (y : E) :
    (∫ x, gaussianWeight s (y - x) * ‖y - x‖ ^ 2 ∂μ) ≤
      gaussianEvidence μ s y * ∫ x, ‖y - x‖ ^ 2 ∂μ := by
  refine radial_moment_le s y _ ((memLp_const y).sub hi).norm.integrable_sq
    (fun _ => sq_nonneg _) (fun t => Real.exp (-Real.pi * t / s ^ 2)) ?_ (fun _ => rfl)
  intro u _ v _ huv
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left huv (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Tilting by a Gaussian decreases the fourth moment about its center. -/
theorem integral_gaussianWeight_mul_norm_sub_pow_four_le (s : ℝ) (hi : MemLp id 4 μ) (y : E) :
    (∫ x, gaussianWeight s (y - x) * ‖y - x‖ ^ 4 ∂μ) ≤
      gaussianEvidence μ s y * ∫ x, ‖y - x‖ ^ 4 ∂μ := by
  have h : MemLp (fun x => y - x) (↑(4 : ℕ)) μ := by
    norm_num
    exact (memLp_const y).sub hi
  refine radial_moment_le s y _ h.integrable_norm_pow' (fun _ => by positivity)
    (fun t => Real.exp (-Real.pi * Real.sqrt t / s ^ 2)) ?_ ?_
  · intro u _ v _ huv
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt huv) (neg_nonpos.mpr Real.pi_pos.le))
      (sq_nonneg _))
  intro x
  rw [show ‖y - x‖ ^ 4 = (‖y - x‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rfl

/-- A linear growth bound for the score, strengthening the coefficients
in (3.28) of [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 60. -/
theorem norm_gradient_log_gaussianEvidence_le (hs : 0 < s)
    (hi : Integrable (fun x => x) μ) (y : E) :
    ‖gradient (fun z => Real.log (gaussianEvidence μ s z)) y‖ ≤
      (2 * Real.pi / s ^ 2) * ((∫ x, ‖x‖ ∂μ) + ‖y‖) := by
  rw [(hasGradientAt_log_gaussianEvidence μ hs y).gradient, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / s ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_gaussianWeightedMean_sub_le s hi y).trans ?_
  have h := integral_mono (hi.sub (integrable_const y)).norm (hi.norm.add (integrable_const ‖y‖))
    (fun x => norm_sub_le x y)
  simpa only [Pi.add_apply, Pi.sub_apply, integral_add hi.norm (integrable_const ‖y‖),
    integral_const, probReal_univ, one_smul] using h

end Cslib.ForMathlib.ProbabilityTheory
