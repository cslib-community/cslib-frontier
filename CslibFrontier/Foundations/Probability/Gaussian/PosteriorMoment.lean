/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Posterior

/-!
# Comparing Gaussian posteriors along the same noise path

For observations `x + s • v` and `x + t • v` with `0 < s < t`, the narrower
posterior is a Gaussian tilt of the wider one. Comparing fourth moments at
the center of that tilt gives a common bound along the path.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open Cslib.ForMathlib.ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t : ℝ}

private lemma weight_factor (hs : 0 < s) (ht : s < t) (x v u : E) :
    let c := s * t / (s + t)
    let w := s * t / Real.sqrt (t ^ 2 - s ^ 2)
    gaussianWeight t (x + t • v - u) * gaussianWeight w (x + c • v - u) =
      gaussianWeight w (c • v) * gaussianWeight s (x + s • v - u) := by
  intro c w
  have ht0 := hs.trans ht
  have hd : 0 < t ^ 2 - s ^ 2 := by nlinarith
  have hc : 0 < c := by unfold c; positivity
  unfold gaussianWeight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [add_sub_right_comm x _ u, norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg hc.le]
  unfold w c
  rw [div_pow, Real.sq_sqrt hd.le]
  field_simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]

private lemma tilted_integral (hs : 0 < s) (ht : s < t) (x v : E) (f : E → ℝ) :
    let c := s * t / (s + t)
    let w := s * t / Real.sqrt (t ^ 2 - s ^ 2)
    let P := gaussianPosterior μ t (x + t • v)
    (∫ u, gaussianWeight w (x + c • v - u) * f u ∂P) =
      gaussianEvidence P w (x + c • v) * ∫ u, f u ∂gaussianPosterior μ s (x + s • v) := by
  intro c w P
  let a := (gaussianEvidence μ t (x + t • v))⁻¹ * gaussianWeight w (c • v)
  have h (g : E → ℝ) : (∫ u, gaussianWeight w (x + c • v - u) * g u ∂P) =
      a * ∫ u, gaussianWeight s (x + s • v - u) * g u ∂μ := by
    unfold P a
    rw [integral_gaussianPosterior, smul_eq_mul, mul_assoc,
      ← integral_const_mul (gaussianWeight w (c • v))]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [smul_eq_mul, ← mul_assoc, ← mul_assoc, weight_factor hs ht]
  have he : gaussianEvidence P w (x + c • v) = a * gaussianEvidence μ s (x + s • v) := by
    simpa only [mul_one, gaussianEvidence] using h (fun _ => 1)
  rw [h, he, integral_gaussianPosterior, smul_eq_mul, mul_assoc a,
    mul_inv_cancel_left₀ (gaussianEvidence_pos μ s _).ne']
  simp only [smul_eq_mul]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma move_center {P : Measure E} [IsProbabilityMeasure P] (hi : MemLp id 4 P)
    (x v : E) {a b : ℝ} (hab : |a - b| ≤ t) :
    (∫ u, ‖x + a • v - u‖ ^ 4 ∂P) ≤
      8 * ((∫ u, ‖x + b • v - u‖ ^ 4 ∂P) + t ^ 4 * ‖v‖ ^ 4) := by
  have h (r : ℝ) : Integrable (fun u => ‖x + r • v - u‖ ^ 4) P := by
    apply MemLp.integrable_norm_pow'
    norm_num
    exact (memLp_const _).sub hi
  have ht := (abs_nonneg _).trans hab
  have he := integral_mono (h a)
    (((h b).add (integrable_const (t ^ 4 * ‖v‖ ^ 4))).const_mul 8) (fun u => by
      change ‖x + a • v - u‖ ^ 4 ≤ 8 * (‖x + b • v - u‖ ^ 4 + t ^ 4 * ‖v‖ ^ 4)
      rw [show x + a • v - u = (x + b • v - u) + (a - b) • v by rw [sub_smul]; abel]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans ?_
      refine (add_pow_le (norm_nonneg _) (norm_nonneg _) 4).trans ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      norm_num
      gcongr)
  erw [integral_const_mul, integral_add (h b) (integrable_const _), integral_const,
    probReal_univ, one_smul] at he
  exact he

/-- The posterior fourth moment of the residual at every smaller positive
width is bounded by the residual moment at a fixed larger width and the
fourth power of the noise displacement there. No prior moment is needed. -/
theorem integral_gaussianPosterior_residual_four_le (hs : 0 < s) (ht : s < t) (x v : E) :
    (∫ u, ‖x + s • v - u‖ ^ 4 ∂gaussianPosterior μ s (x + s • v)) ≤
      64 * (∫ u, ‖x + t • v - u‖ ^ 4 ∂gaussianPosterior μ t (x + t • v)) +
        72 * (t ^ 4 * ‖v‖ ^ 4) := by
  let c := s * t / (s + t)
  let w := s * t / Real.sqrt (t ^ 2 - s ^ 2)
  have ht0 := hs.trans ht
  have hc : 0 < c := by unfold c; positivity
  have hcs : c ≤ s := (div_le_iff₀ (by positivity : 0 < s + t)).mpr (by nlinarith)
  have hi := memLp_four_gaussianPosterior μ ht0 (x + t • v)
  have h := integral_gaussianWeight_mul_norm_sub_pow_four_le w hi (x + c • v)
  rw [tilted_integral μ hs ht x v (fun u => ‖x + c • v - u‖ ^ 4)] at h
  have he := le_of_mul_le_mul_left h (gaussianEvidence_pos _ _ _)
  have h₁ := move_center (memLp_four_gaussianPosterior μ hs (x + s • v)) x v
    (show |s - c| ≤ t by rw [abs_le]; constructor <;> linarith)
  have h₂ := move_center hi x v (show |c - t| ≤ t by rw [abs_le]; constructor <;> linarith)
  linarith

end Cslib.Probability
