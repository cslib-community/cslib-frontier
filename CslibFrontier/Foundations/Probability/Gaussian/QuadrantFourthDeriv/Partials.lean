/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Higher derivatives of `Λ_ρ`, quantile bounds, and 2-point defect Taylor calculus

This module develops the foundational Gaussian quantile estimates, the bivariate standard Gaussian
density `ψ_ρ`, the closed-form 2nd, 3rd, and 4th directional derivatives of the bivariate Gaussian
quadrant probability `Λ_ρ(a, b)` (`ProbabilityTheory.gaussianQuadrant`), and the 4th-order ray
Taylor machinery for the 2-point discrete Borell defect `Δ_ρ(a, b; u, v)`.

## Main definitions

* `ProbabilityTheory.bivariateGaussianPDF`: the bivariate standard Gaussian density
  `ψ_ρ(t, t') = (2π √(1 - ρ²))⁻¹ exp(-(t² - 2ρtt' + t'²) / (2(1 - ρ²)))`.
* `ProbabilityTheory.twoPointBorellDefect`: the 2-point discrete Borell defect
  `Δ_ρ(a, b; u, v) = 𝔼_{(x, y) ~_ρ} [Λ_ρ(a + u x, b + v y)] - Λ_ρ(a, b)`.
* `ProbabilityTheory.QuadrantFourthDeriv.BorellStepMem`: `Prop`-valued record witnessing that the
  four corners `(a ± u, b ± v)` of a 2-point Borell step lie in `s × s`.

## Main results

* **Quantile and Mill's ratio bounds** (`cdf_gaussianReal_one_lt_seven_eighths`,
  `one_lt_gaussianQuantile_one_sub`, `mul_one_sub_cdf_lt_gaussianPDFReal`,
  `mul_lt_gaussianPDFReal_gaussianQuantile_one_sub`, `lt_gaussianPDFReal_gaussianQuantile_one_sub`,
  `sqrt_two_pi_mul_gaussianPDFReal_lt_one`): for `η ∈ (0, 1 / 8]` and `T = Φ⁻¹(1 - η)`,
  `T > 1`, `φ(T) > T η > η`, and `√(2π) φ(T) < 1`.
* **Bivariate density factorization and bounds** (`bivariateGaussianPDF_comm`,
  `bivariateGaussianPDF_pos`, `bivariateGaussianPDF_eq_mul`, `bivariateGaussianPDF_le_left`,
  `bivariateGaussianPDF_le_right`).
* **Closed-form ray derivatives and 4th-order Taylor expansion**
  (`QuadrantFourthDeriv.twoPointBorellDefect_ray_taylor_le`): closed-form 1st–4th ray derivatives
  of `Λ_ρ` and `Δ_ρ` along segments in `(0, 1)²`.

## Implementation notes

Cross-submodule calculus helpers (`bivarW`, `qAA`–`qBB`, `qAAAA`–`qBBBB`, `quadrantRayD2`,
`quadrantRayD4`, `borellCorrelatedAvg`, `defectD2`, `defectD4`, and `BorellStepMem`) are grouped
under `ProbabilityTheory.QuadrantFourthDeriv` so that the sibling modules `Elliptical` and
`PointwiseBounds` share the exact derivative formulas and the 2nd/4th-order ray inequalities
(`twoPointBorellDefect_le_zero_of_defectD2_nonpos`, `twoPointBorellDefect_ray_taylor_le`) without
cluttering the top level of `ProbabilityTheory`. Coordinate-swap symmetries (`qBB`, `qABB`, `qBBB`,
`qABBB`, `qBBBB`) are derived from `bivariateGaussianPDF_comm` to avoid duplicating
differentiation proofs.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

namespace QuadrantFourthDeriv

/-! ### Elementary real and Gaussian density helpers -/

/-- For `ρ ∈ (0, 1)`, the factor `√(1 - ρ²)` is strictly positive. -/
theorem sqrt_one_sub_sq_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < √(1 - ρ ^ 2) :=
  sqrt_pos.2 (by nlinarith)

/-- For `ρ ∈ (0, 1)`, `|ρ| < 1`. -/
theorem abs_lt_one_of_pos_lt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : |ρ| < 1 :=
  abs_lt.2 ⟨by linarith, hρ1⟩

/-- Standard normal density formula `φ(x) = (√(2π))⁻¹ exp(-x² / 2)`. -/
theorem gaussianPDFReal_std_eq (x : ℝ) :
    φ x = (√(2 * π))⁻¹ * rexp (-(x ^ 2) / 2) := by
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]

/-- The standard normal density `φ` is antitone on `[0, ∞)`. -/
private theorem gaussianPDFReal_std_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    φ y ≤ φ x := by
  rw [gaussianPDFReal_std_eq, gaussianPDFReal_std_eq]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
  linarith

/-- The standard normal density `φ` is even. -/
private theorem gaussianPDFReal_std_neg (x : ℝ) : φ (-x) = φ x := by
  simp only [gaussianPDFReal_std_eq, neg_sq]

/-- Lower bound `φ(T) ≤ φ(x)` whenever `|x| ≤ T`. -/
theorem gaussianPDFReal_std_ge_of_abs_le {x T : ℝ} (h : |x| ≤ T) :
    φ T ≤ φ x := by
  have hle : φ T ≤ φ |x| := gaussianPDFReal_std_antitone (abs_nonneg x) h
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩
  · rwa [hx] at hle
  · rwa [hx, gaussianPDFReal_std_neg] at hle

/-- Elementary numerical lower bound `5 / 2 < √(2π)`. -/
theorem sqrt_two_pi_gt_five_halves : (5 : ℝ) / 2 < √(2 * π) := by
  have hpi : (3.14 : ℝ) < π := pi_gt_d2
  rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
  exact sqrt_lt_sqrt (by norm_num) (by linarith)

/-- Elementary upper bound `exp (-u) ≤ 1 - u + u² / 2` for `0 ≤ u`. -/
private theorem exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    rexp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let h : ℝ → ℝ := fun t => (1 - t + t ^ 2 / 2) * rexp t
  have hderiv : ∀ t : ℝ, HasDerivAt h ((t ^ 2 / 2) * rexp t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      exact ha.add hb
    exact (h1.mul (Real.hasDerivAt_exp t)).congr_deriv (by ring)
  have hmono : MonotoneOn h (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t _ => by
        rw [(hderiv t).deriv]
        positivity)
  have h0 : h 0 ≤ h u := hmono (mem_Ici.2 le_rfl) hu hu
  have h0_eq : h 0 = 1 := by simp [h]
  rw [h0_eq] at h0
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos u)]
  exact h0

end QuadrantFourthDeriv

open QuadrantFourthDeriv

/-! ### Elementary real and Gaussian quantile bounds (Lemma 4.1) -/

section QuantileBounds

variable {η T : ℝ}

/-- The standard Gaussian CDF at `1` is strictly below `7 / 8`. -/
theorem cdf_gaussianReal_one_lt_seven_eighths : Φ 1 < 7 / 8 := by
  -- Express `Φ(1) - Φ(0)` as the integral of `φ` over `[0, 1]`.
  have hftc : ∫ x in (0 : ℝ)..1, φ x = Φ 1 - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
      ((continuous_gaussianPDFReal 0 1).intervalIntegrable 0 1)
  -- Evaluate the dominating degree-4 Taylor polynomial integral over `[0, 1]`.
  have hpoly : ∫ x in (0 : ℝ)..1, (1 - x ^ 2 / 2 + x ^ 4 / 8) = 103 / 120 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 40) (1 - x ^ 2 / 2 + x ^ 4 / 8) x :=
      fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6) (1 - x ^ 2 / 2) x :=
          ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun t : ℝ => t ^ 5 / 40) (x ^ 4 / 8) x :=
          ((hasDerivAt_pow 5 x).div_const 40).congr_deriv (by ring)
        exact h1.add h2
    have hc : Continuous (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 8) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
    norm_num
  -- Compare `φ` pointwise with `(√(2π))⁻¹ (1 - x² / 2 + x⁴ / 8)` and use `5 / 2 < √(2π)`.
  have hint_le : ∫ x in (0 : ℝ)..1, φ x ≤ (√(2 * π))⁻¹ * (103 / 120) := by
    rw [← hpoly, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_gaussianPDFReal 0 1).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun x : ℝ =>
        (√(2 * π))⁻¹ * (1 - x ^ 2 / 2 + x ^ 4 / 8)).intervalIntegrable 0 1)
      fun x _ => ?_
    rw [gaussianPDFReal_std_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hq := QuadrantFourthDeriv.exp_neg_le_quad (u := x ^ 2 / 2) (by positivity)
    have hq' : rexp (-(x ^ 2) / 2) = rexp (-(x ^ 2 / 2)) := by ring_nf
    rw [hq']
    exact hq.trans_eq (by ring)
  have hinv : (√(2 * π))⁻¹ < 2 / 5 := by
    have hpos : (0 : ℝ) < √(2 * π) := by positivity
    rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 2 / 5)]
    linarith [sqrt_two_pi_gt_five_halves]
  have h0 : Φ 0 = 1 / 2 := by
    rw [cdf_gaussianReal_zero_zero one_ne_zero]
    norm_num
  have hmul : (√(2 * π))⁻¹ * (103 / 120) < (2 / 5) * (103 / 120) :=
    mul_lt_mul_of_pos_right hinv (by norm_num)
  linarith

/-- For `η ∈ (0, 1 / 8]`, the upper Gaussian quantile `T = Φ⁻¹(1 - η)` satisfies `1 < T`. -/
theorem one_lt_gaussianQuantile_one_sub (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    1 < gaussianQuantile (1 - η) := by
  have hmem : 1 - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlt : Φ 1 < Φ (gaussianQuantile (1 - η)) := by
    rw [cdf_gaussianQuantile hmem]
    linarith [cdf_gaussianReal_one_lt_seven_eighths]
  exact (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.1 hlt

/-- Finite-horizon Mill's ratio inequality on `[T, R]` for `T > 0` and `R ≥ T + 1`. -/
private theorem mills_ratio_finite_step (hT : 0 < T) {R : ℝ} (hR : T + 1 ≤ R) :
    T * (Φ R - Φ T) + (1 / 4) * φ (T + 1) ≤ φ T - φ R := by
  have hc_sub : Continuous fun x : ℝ => (x - T) * φ x :=
    (continuous_id.sub continuous_const).mul (continuous_gaussianPDFReal 0 1)
  -- Apply FTC to `φ` and `x ↦ x * φ(x)` on `[T, R]`.
  have hftc1 : ∫ x in T..R, φ x = Φ R - Φ T :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
      ((continuous_gaussianPDFReal 0 1).intervalIntegrable T R)
  have hftc2 : ∫ x in T..R, x * φ x = φ T - φ R := by
    have hd : ∀ x ∈ uIcc T R, HasDerivAt (fun y => -φ y) (x * φ x) x := fun x _ => by
      have h := (hasDerivAt_gaussianPDFReal 0 1 x).neg
      simp only [sub_zero, NNReal.coe_one, div_one, neg_mul, neg_neg] at h
      exact h
    have hc : Continuous fun x : ℝ => x * φ x :=
      continuous_id.mul (continuous_gaussianPDFReal 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable T R)]
    ring
  have hdiff : φ T - φ R - T * (Φ R - Φ T) = ∫ x in T..R, (x - T) * φ x := by
    have hi1 : IntervalIntegrable (fun x : ℝ => x * φ x) volume T R :=
      (continuous_id.mul (continuous_gaussianPDFReal 0 1)).intervalIntegrable T R
    have hi2 : IntervalIntegrable (fun x : ℝ => T * φ x) volume T R :=
      ((continuous_gaussianPDFReal 0 1).const_mul T).intervalIntegrable T R
    rw [← hftc1, ← hftc2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  -- Split `[T, R]` into `[T, T + 1/2]`, `[T + 1/2, T + 1]`, and `[T + 1, R]`.
  have hsplit1 : ∫ x in T..R, (x - T) * φ x =
      (∫ x in T..(T + 1), (x - T) * φ x) + ∫ x in (T + 1)..R, (x - T) * φ x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc_sub.intervalIntegrable T (T + 1)) (hc_sub.intervalIntegrable (T + 1) R)).symm
  have htail_nonneg : 0 ≤ ∫ x in (T + 1)..R, (x - T) * φ x :=
    intervalIntegral.integral_nonneg hR fun x hx =>
      mul_nonneg (by linarith [hx.1]) (gaussianPDFReal_nonneg 0 1 x)
  have hsplit2 : ∫ x in T..(T + 1), (x - T) * φ x =
      (∫ x in T..(T + 1 / 2), (x - T) * φ x) + ∫ x in (T + 1 / 2)..(T + 1), (x - T) * φ x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc_sub.intervalIntegrable T (T + 1 / 2))
      (hc_sub.intervalIntegrable (T + 1 / 2) (T + 1))).symm
  have hleft_nonneg : 0 ≤ ∫ x in T..(T + 1 / 2), (x - T) * φ x :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx =>
      mul_nonneg (by linarith [hx.1]) (gaussianPDFReal_nonneg 0 1 x)
  have hmid_ge : (1 / 4) * φ (T + 1) ≤ ∫ x in (T + 1 / 2)..(T + 1), (x - T) * φ x := by
    have hconst : ∫ _ in (T + 1 / 2)..(T + 1), ((1 / 2 : ℝ) * φ (T + 1)) =
        (1 / 4) * φ (T + 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (hc_sub.intervalIntegrable _ _) fun x hx => ?_
    refine mul_le_mul (by linarith [hx.1]) ?_ (gaussianPDFReal_nonneg 0 1 _) (by linarith [hx.1])
    exact gaussianPDFReal_std_antitone (by linarith [hx.1]) hx.2
  linarith

/-- **Mill's ratio strict inequality**: for every `T > 0`, `T (1 - Φ(T)) < φ(T)`. -/
theorem mul_one_sub_cdf_lt_gaussianPDFReal (hT : 0 < T) :
    T * (1 - Φ T) < φ T := by
  have hle : ∀ᶠ R in atTop, T * (Φ R - Φ T) + (1 / 4) * φ (T + 1) ≤ φ T := by
    filter_upwards [eventually_ge_atTop (T + 1)] with R hR
    have h1 := mills_ratio_finite_step hT hR
    have h2 : 0 ≤ φ R := gaussianPDFReal_nonneg 0 1 R
    linarith
  have htend : Tendsto (fun R => T * (Φ R - Φ T) + (1 / 4) * φ (T + 1)) atTop
      (𝓝 (T * (1 - Φ T) + (1 / 4) * φ (T + 1))) :=
    (((tendsto_cdf_atTop (gaussianReal 0 1)).sub_const (Φ T)).const_mul T).add_const _
  have hlim : T * (1 - Φ T) + (1 / 4) * φ (T + 1) ≤ φ T :=
    le_of_tendsto htend hle
  have hpos : 0 < (1 / 4) * φ (T + 1) :=
    mul_pos (by norm_num) (gaussianPDFReal_pos 0 1 (T + 1) one_ne_zero)
  linarith

/-- For `η ∈ (0, 1 / 8]`, `T η < φ(T)` where `T = Φ⁻¹(1 - η)`. -/
theorem mul_lt_gaussianPDFReal_gaussianQuantile_one_sub (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    gaussianQuantile (1 - η) * η < φ (gaussianQuantile (1 - η)) := by
  have hT : 1 < gaussianQuantile (1 - η) := one_lt_gaussianQuantile_one_sub hη0 hη8
  have hmem : 1 - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h := mul_one_sub_cdf_lt_gaussianPDFReal (zero_lt_one.trans hT)
  rwa [cdf_gaussianQuantile hmem, sub_sub_cancel] at h

/-- For `η ∈ (0, 1 / 8]`, `η < φ(Φ⁻¹(1 - η))`. -/
theorem lt_gaussianPDFReal_gaussianQuantile_one_sub (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    η < φ (gaussianQuantile (1 - η)) := by
  have hT := one_lt_gaussianQuantile_one_sub hη0 hη8
  have h1 : η < gaussianQuantile (1 - η) * η := by nlinarith
  exact h1.trans (mul_lt_gaussianPDFReal_gaussianQuantile_one_sub hη0 hη8)

/-- For every nonzero `T : ℝ`, `√(2π) φ(T) < 1`. -/
theorem sqrt_two_pi_mul_gaussianPDFReal_lt_one (hT : T ≠ 0) :
    √(2 * π) * φ T < 1 := by
  rw [gaussianPDFReal_std_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_lt_zero.2 (sq_pos_of_ne_zero hT)) two_pos)

end QuantileBounds

/-! ### Bivariate standard Gaussian density -/

/-- The **bivariate standard Gaussian density** with correlation `ρ`:
`ψ_ρ(t, t') = (2π √(1 - ρ²))⁻¹ exp(-(t² - 2ρtt' + t'²) / (2(1 - ρ²)))`. -/
@[expose] noncomputable def bivariateGaussianPDF (ρ t t' : ℝ) : ℝ :=
  (2 * π * √(1 - ρ ^ 2))⁻¹ * rexp (-(t ^ 2 - 2 * ρ * t * t' + t' ^ 2) / (2 * (1 - ρ ^ 2)))

/-- Symmetry of the bivariate standard Gaussian density in its two arguments. -/
theorem bivariateGaussianPDF_comm (ρ t t' : ℝ) :
    bivariateGaussianPDF ρ t t' = bivariateGaussianPDF ρ t' t := by
  unfold bivariateGaussianPDF
  congr 2
  ring

/-- Positivity of `ψ_ρ(t, t')` for `|ρ| < 1`. -/
theorem bivariateGaussianPDF_pos {ρ : ℝ} (hρ : |ρ| < 1) (t t' : ℝ) :
    0 < bivariateGaussianPDF ρ t t' := by
  unfold bivariateGaussianPDF
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ))
  positivity

/-- Factorization `ψ_ρ(t, t') = (1 / √(1 - ρ²)) φ(t) φ((t' - ρt) / √(1 - ρ²))`. -/
theorem bivariateGaussianPDF_eq_mul {ρ : ℝ} (hρ : |ρ| < 1) (t t' : ℝ) :
    bivariateGaussianPDF ρ t t' =
      (√(1 - ρ ^ 2))⁻¹ * φ t * φ ((t' - ρ * t) / √(1 - ρ ^ 2)) := by
  have h1 : 0 < 1 - ρ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 h1
  unfold bivariateGaussianPDF
  rw [gaussianPDFReal_std_eq, gaussianPDFReal_std_eq]
  have hcoeff : (2 * π * √(1 - ρ ^ 2))⁻¹ =
      (√(1 - ρ ^ 2))⁻¹ * (√(2 * π))⁻¹ * (√(2 * π))⁻¹ := by
    have hsq : √(2 * π) ^ 2 = 2 * π := sq_sqrt (by positivity)
    have h2pi : √(2 * π) ≠ 0 := by positivity
    field_simp [hs.ne', h2pi]
    rw [hsq]
  rw [hcoeff]
  calc (√(1 - ρ ^ 2))⁻¹ * (√(2 * π))⁻¹ * (√(2 * π))⁻¹ *
        rexp (-(t ^ 2 - 2 * ρ * t * t' + t' ^ 2) / (2 * (1 - ρ ^ 2)))
      = (√(1 - ρ ^ 2))⁻¹ * (√(2 * π))⁻¹ * (√(2 * π))⁻¹ *
        (rexp (-(t ^ 2) / 2) * rexp (-(((t' - ρ * t) / √(1 - ρ ^ 2)) ^ 2) / 2)) := by
        rw [← Real.exp_add]
        congr 2
        have hss : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := sq_sqrt h1.le
        field_simp [hs.ne', h1.ne']
        rw [hss]
        ring
    _ = (√(1 - ρ ^ 2))⁻¹ * ((√(2 * π))⁻¹ * rexp (-(t ^ 2) / 2)) *
        ((√(2 * π))⁻¹ * rexp (-(((t' - ρ * t) / √(1 - ρ ^ 2)) ^ 2) / 2)) := by ring

/-- Upper bound `ψ_ρ(t, t') ≤ (√(2π) √(1 - ρ²))⁻¹ φ(t)` in terms of the first marginal. -/
theorem bivariateGaussianPDF_le_left {ρ : ℝ} (hρ : |ρ| < 1) (t t' : ℝ) :
    bivariateGaussianPDF ρ t t' ≤ (√(2 * π) * √(1 - ρ ^ 2))⁻¹ * φ t := by
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ))
  rw [bivariateGaussianPDF_eq_mul hρ]
  have hle : φ ((t' - ρ * t) / √(1 - ρ ^ 2)) ≤ (√(2 * π))⁻¹ := by
    simpa [NNReal.coe_one, mul_one] using gaussianPDFReal_le 0 1 ((t' - ρ * t) / √(1 - ρ ^ 2))
  calc (√(1 - ρ ^ 2))⁻¹ * φ t * φ ((t' - ρ * t) / √(1 - ρ ^ 2))
      ≤ (√(1 - ρ ^ 2))⁻¹ * φ t * (√(2 * π))⁻¹ :=
        mul_le_mul_of_nonneg_left hle
          (mul_nonneg (inv_nonneg.2 hs.le) (gaussianPDFReal_nonneg 0 1 t))
    _ = (√(2 * π) * √(1 - ρ ^ 2))⁻¹ * φ t := by
        rw [mul_inv]
        ring

/-- Upper bound `ψ_ρ(t, t') ≤ (√(2π) √(1 - ρ²))⁻¹ φ(t')` in terms of the second marginal. -/
theorem bivariateGaussianPDF_le_right {ρ : ℝ} (hρ : |ρ| < 1) (t t' : ℝ) :
    bivariateGaussianPDF ρ t t' ≤ (√(2 * π) * √(1 - ρ ^ 2))⁻¹ * φ t' := by
  rw [bivariateGaussianPDF_comm]
  exact bivariateGaussianPDF_le_left hρ t' t

/-! ### Closed-form 2nd, 3rd, and 4th partial derivatives of `Λ_ρ` (Lemma 4.2) -/

namespace QuadrantFourthDeriv

/-- Shorthand `w(ρ, t, t') = (t - ρ t') / (1 - ρ²)`. -/
@[expose] noncomputable def bivarW (ρ t t' : ℝ) : ℝ :=
  (t - ρ * t') / (1 - ρ ^ 2)

/-- Closed-form `∂²Λ_ρ / ∂a²` in quantile coordinates `(t, t')`. -/
@[expose] noncomputable def qAA (ρ t t' : ℝ) : ℝ :=
  -ρ * bivariateGaussianPDF ρ t t' / φ t ^ 2

/-- Closed-form `∂²Λ_ρ / ∂a∂b` in quantile coordinates `(t, t')`. -/
@[expose] noncomputable def qAB (ρ t t' : ℝ) : ℝ :=
  bivariateGaussianPDF ρ t t' / (φ t * φ t')

/-- Closed-form `∂²Λ_ρ / ∂b²` in quantile coordinates `(t, t')`. -/
@[expose] noncomputable def qBB (ρ t t' : ℝ) : ℝ :=
  -ρ * bivariateGaussianPDF ρ t t' / φ t' ^ 2

/-- Closed-form `∂³Λ_ρ / ∂a³` in quantile coordinates `(t, t')`. -/
private noncomputable def qAAA (ρ t t' : ℝ) : ℝ :=
  -ρ * (t + ρ * bivarW ρ t' t) * bivariateGaussianPDF ρ t t' / φ t ^ 3

/-- Closed-form `∂³Λ_ρ / ∂a²∂b` in quantile coordinates `(t, t')`. -/
private noncomputable def qAAB (ρ t t' : ℝ) : ℝ :=
  ρ * bivarW ρ t' t * bivariateGaussianPDF ρ t t' / (φ t ^ 2 * φ t')

/-- Closed-form `∂³Λ_ρ / ∂a∂b²` in quantile coordinates `(t, t')`. -/
private noncomputable def qABB (ρ t t' : ℝ) : ℝ :=
  ρ * bivarW ρ t t' * bivariateGaussianPDF ρ t t' / (φ t * φ t' ^ 2)

/-- Closed-form `∂³Λ_ρ / ∂b³` in quantile coordinates `(t, t')`. -/
private noncomputable def qBBB (ρ t t' : ℝ) : ℝ :=
  -ρ * (t' + ρ * bivarW ρ t t') * bivariateGaussianPDF ρ t t' / φ t' ^ 3

/-- Closed-form `∂⁴Λ_ρ / ∂a⁴` in quantile coordinates `(t, t')`. -/
@[expose] noncomputable def qAAAA (ρ t t' : ℝ) : ℝ :=
  -ρ * ((2 * t + ρ * bivarW ρ t' t) * (t + ρ * bivarW ρ t' t) +
      (1 - 2 * ρ ^ 2) / (1 - ρ ^ 2)) *
    bivariateGaussianPDF ρ t t' / φ t ^ 4

/-- Closed-form `∂⁴Λ_ρ / ∂a³∂b` in quantile coordinates `(t, t')`. -/
@[expose] noncomputable def qAAAB (ρ t t' : ℝ) : ℝ :=
  (ρ * bivarW ρ t' t * (t + ρ * bivarW ρ t' t) - ρ ^ 2 / (1 - ρ ^ 2)) *
    bivariateGaussianPDF ρ t t' / (φ t ^ 3 * φ t')

/-- Closed-form `∂⁴Λ_ρ / ∂a²∂b²` in quantile coordinates `(t, t')`. -/
@[expose] noncomputable def qAABB (ρ t t' : ℝ) : ℝ :=
  (ρ ^ 2 * bivarW ρ t t' * bivarW ρ t' t + ρ / (1 - ρ ^ 2)) *
    bivariateGaussianPDF ρ t t' / (φ t ^ 2 * φ t' ^ 2)

/-- Closed-form `∂⁴Λ_ρ / ∂a∂b³` in quantile coordinates `(t, t')`. -/
@[expose] noncomputable def qABBB (ρ t t' : ℝ) : ℝ :=
  (ρ * bivarW ρ t t' * (t' + ρ * bivarW ρ t t') - ρ ^ 2 / (1 - ρ ^ 2)) *
    bivariateGaussianPDF ρ t t' / (φ t * φ t' ^ 3)

/-- Closed-form `∂⁴Λ_ρ / ∂b⁴` in quantile coordinates `(t, t')`. -/
@[expose] noncomputable def qBBBB (ρ t t' : ℝ) : ℝ :=
  -ρ * ((2 * t' + ρ * bivarW ρ t t') * (t' + ρ * bivarW ρ t t') +
      (1 - 2 * ρ ^ 2) / (1 - ρ ^ 2)) *
    bivariateGaussianPDF ρ t t' / φ t' ^ 4

section PartialSwapSymmetries

private theorem qBB_eq_swap (ρ t t' : ℝ) : qBB ρ t t' = qAA ρ t' t := by
  unfold qBB qAA
  rw [bivariateGaussianPDF_comm]

private theorem qABB_eq_swap (ρ t t' : ℝ) : qABB ρ t t' = qAAB ρ t' t := by
  unfold qABB qAAB
  rw [bivariateGaussianPDF_comm, mul_comm (φ t)]

private theorem qBBB_eq_swap (ρ t t' : ℝ) : qBBB ρ t t' = qAAA ρ t' t := by
  unfold qBBB qAAA
  rw [bivariateGaussianPDF_comm]

private theorem qABBB_eq_swap (ρ t t' : ℝ) : qABBB ρ t t' = qAAAB ρ t' t := by
  unfold qABBB qAAAB
  rw [bivariateGaussianPDF_comm, mul_comm (φ t)]

private theorem qAABB_comm (ρ t t' : ℝ) : qAABB ρ t t' = qAABB ρ t' t := by
  unfold qAABB
  rw [bivariateGaussianPDF_comm]
  ring

private theorem qBBBB_eq_swap (ρ t t' : ℝ) : qBBBB ρ t t' = qAAAA ρ t' t := by
  unfold qBBBB qAAAA
  rw [bivariateGaussianPDF_comm]

end PartialSwapSymmetries

/-- First directional derivative of `x ↦ Λ_ρ(a + x u, b + x v)` at `r`. -/
private noncomputable def quadrantRayD1 (ρ a b u v r : ℝ) : ℝ :=
  u * Φ ((gaussianQuantile (b + r * v) - ρ * gaussianQuantile (a + r * u)) / √(1 - ρ ^ 2)) +
    v * Φ ((gaussianQuantile (a + r * u) - ρ * gaussianQuantile (b + r * v)) / √(1 - ρ ^ 2))

/-- Second directional derivative of `x ↦ Λ_ρ(a + x u, b + x v)` at `r`. -/
@[expose] noncomputable def quadrantRayD2 (ρ a b u v r : ℝ) : ℝ :=
  u ^ 2 * qAA ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
    2 * u * v * qAB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
    v ^ 2 * qBB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v))

/-- Third directional derivative of `x ↦ Λ_ρ(a + x u, b + x v)` at `r`. -/
private noncomputable def quadrantRayD3 (ρ a b u v r : ℝ) : ℝ :=
  u ^ 3 * qAAA ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
    3 * u ^ 2 * v * qAAB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
    3 * u * v ^ 2 * qABB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
    v ^ 3 * qBBB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v))

/-- Fourth directional derivative of `x ↦ Λ_ρ(a + x u, b + x v)` at `r`. -/
@[expose] noncomputable def quadrantRayD4 (ρ a b u v r : ℝ) : ℝ :=
  u ^ 4 * qAAAA ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
    4 * u ^ 3 * v * qAAAB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
    6 * u ^ 2 * v ^ 2 * qAABB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
    4 * u * v ^ 3 * qABBB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
    v ^ 4 * qBBBB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v))

section RayDerivatives

variable {ρ a b u v r : ℝ}

private theorem hasDerivAt_bivariateGaussianPDF (hρ : |ρ| < 1) {t t' : ℝ → ℝ}
    {td t'd : ℝ} (ht : HasDerivAt t td r) (ht' : HasDerivAt t' t'd r) :
    HasDerivAt (fun x => bivariateGaussianPDF ρ (t x) (t' x))
      (-(bivarW ρ (t r) (t' r) * td + bivarW ρ (t' r) (t r) * t'd) *
        bivariateGaussianPDF ρ (t r) (t' r)) r := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)).ne'
  unfold bivariateGaussianPDF bivarW
  have hquad : HasDerivAt (fun x => -(t x ^ 2 - 2 * ρ * t x * t' x + t' x ^ 2) /
      (2 * (1 - ρ ^ 2)))
      (-((2 * t r * td - (2 * ρ * td * t' r + 2 * ρ * t r * t'd) + 2 * t' r * t'd)) /
        (2 * (1 - ρ ^ 2))) r := by
    have h1' : HasDerivAt (fun x => t x ^ 2) (2 * t r * td) r := by
      simpa [mul_comm, mul_assoc, pow_one] using (ht.fun_pow 2)
    have h2' : HasDerivAt (fun x => 2 * ρ * t x * t' x)
        (2 * ρ * td * t' r + 2 * ρ * t r * t'd) r :=
      ((ht.const_mul (2 * ρ)).mul ht').congr_deriv (by ring)
    have h3' : HasDerivAt (fun x => t' x ^ 2) (2 * t' r * t'd) r := by
      simpa [mul_comm, mul_assoc, pow_one] using (ht'.fun_pow 2)
    exact (((h1'.sub h2').add h3').neg.div_const (2 * (1 - ρ ^ 2)))
  refine ((hquad.exp).const_mul (2 * π * √(1 - ρ ^ 2))⁻¹).congr_deriv ?_
  field_simp [h1]
  ring

private theorem hasDerivAt_inv_pow_gaussianPDFReal {t : ℝ → ℝ} {td : ℝ}
    (ht : HasDerivAt t td r) (m : ℕ) :
    HasDerivAt (fun x => (φ (t x) ^ m)⁻¹) ((m : ℝ) * t r * td * (φ (t r) ^ m)⁻¹) r := by
  have hφ : HasDerivAt (fun x => φ (t x)) (-(t r) * φ (t r) * td) r := by
    have h := (hasDerivAt_gaussianPDFReal 0 1 (t r)).comp r ht
    simp only [sub_zero, NNReal.coe_one, div_one] at h
    exact h
  have hpow : HasDerivAt (fun x => φ (t x) ^ m)
      ((m : ℝ) * φ (t r) ^ (m - 1) * (-(t r) * φ (t r) * td)) r :=
    hφ.pow m
  have hne : φ (t r) ^ m ≠ 0 := pow_ne_zero m (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  refine (hpow.inv hne).congr_deriv ?_
  cases m with
  | zero => simp
  | succ m =>
    have hφne : φ (t r) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    simp only [Nat.add_sub_cancel]
    field_simp [hφne]
    ring

private theorem hasDerivAt_gaussianQuantile_ray (ha : a + r * u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => gaussianQuantile (a + x * u))
      (u * (φ (gaussianQuantile (a + r * u)))⁻¹) r := by
  have hlin : HasDerivAt (fun x => a + x * u) u r := by
    simpa using ((hasDerivAt_id r).mul_const u).const_add a
  exact ((hasDerivAt_gaussianQuantile ha).comp r hlin).congr_deriv (mul_comm _ _)

/-- **Master differentiation rule** for expressions of the form
`P(t, t') * ψ_ρ(t, t') / (φ(t)^m * φ(t')^n)` along a ray `(a + r u, b + r v)` in `(0, 1)²`. -/
private theorem hasDerivAt_poly_mul_bivar (hρ : |ρ| < 1)
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1)
    (m n : ℕ) {P : ℝ → ℝ → ℝ} {Pt Pt' : ℝ}
    (hP : HasDerivAt (fun x => P (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      (Pt * (u * (φ (gaussianQuantile (a + r * u)))⁻¹) +
        Pt' * (v * (φ (gaussianQuantile (b + r * v)))⁻¹)) r) :
    HasDerivAt
      (fun x =>
        P (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)) *
          bivariateGaussianPDF ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)) /
          (φ (gaussianQuantile (a + x * u)) ^ m * φ (gaussianQuantile (b + x * v)) ^ n))
      ((Pt + ((m : ℝ) * gaussianQuantile (a + r * u) -
          bivarW ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v))) *
          P (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v))) *
          bivariateGaussianPDF ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) /
          (φ (gaussianQuantile (a + r * u)) ^ (m + 1) *
            φ (gaussianQuantile (b + r * v)) ^ n) * u +
        (Pt' + ((n : ℝ) * gaussianQuantile (b + r * v) -
          bivarW ρ (gaussianQuantile (b + r * v)) (gaussianQuantile (a + r * u))) *
          P (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v))) *
          bivariateGaussianPDF ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) /
          (φ (gaussianQuantile (a + r * u)) ^ m *
            φ (gaussianQuantile (b + r * v)) ^ (n + 1)) * v) r := by
  set t : ℝ → ℝ := fun x => gaussianQuantile (a + x * u)
  set t' : ℝ → ℝ := fun x => gaussianQuantile (b + x * v)
  have ht : HasDerivAt t (u * (φ (t r))⁻¹) r := hasDerivAt_gaussianQuantile_ray ha
  have ht' : HasDerivAt t' (v * (φ (t' r))⁻¹) r := hasDerivAt_gaussianQuantile_ray hb
  have hq := hasDerivAt_bivariateGaussianPDF hρ ht ht'
  have hm := hasDerivAt_inv_pow_gaussianPDFReal ht m
  have hn := hasDerivAt_inv_pow_gaussianPDFReal ht' n
  have hprod := (hP.mul hq).mul (hm.mul hn)
  have heq : (fun x => P (t x) (t' x) * bivariateGaussianPDF ρ (t x) (t' x) /
        (φ (t x) ^ m * φ (t' x) ^ n)) =
      fun x => (P (t x) (t' x) * bivariateGaussianPDF ρ (t x) (t' x)) *
        ((φ (t x) ^ m)⁻¹ * (φ (t' x) ^ n)⁻¹) := by
    funext x
    rw [div_eq_mul_inv, mul_inv]
  rw [heq]
  refine hprod.congr_deriv ?_
  have hφ1 : φ (gaussianQuantile (a + r * u)) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have hφ2 : φ (gaussianQuantile (b + r * v)) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  simp only [Pi.mul_apply, t, t']
  generalize gaussianQuantile (a + r * u) = A at hφ1 ⊢
  generalize gaussianQuantile (b + r * v) = B at hφ2 ⊢
  rw [pow_succ, pow_succ]
  field_simp [hφ1, hφ2]
  ring

private theorem hasDerivAt_bivarW_ray
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => bivarW ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      ((1 - ρ ^ 2)⁻¹ * (u * (φ (gaussianQuantile (a + r * u)))⁻¹) +
        (-ρ / (1 - ρ ^ 2)) * (v * (φ (gaussianQuantile (b + r * v)))⁻¹)) r := by
  have ht := hasDerivAt_gaussianQuantile_ray ha
  have ht' := hasDerivAt_gaussianQuantile_ray hb
  unfold bivarW
  refine ((ht.sub (ht'.const_mul ρ)).div_const (1 - ρ ^ 2)).congr_deriv ?_
  ring

private theorem hasDerivAt_bivarW_swap_ray
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => bivarW ρ (gaussianQuantile (b + x * v)) (gaussianQuantile (a + x * u)))
      ((-ρ / (1 - ρ ^ 2)) * (u * (φ (gaussianQuantile (a + r * u)))⁻¹) +
        (1 - ρ ^ 2)⁻¹ * (v * (φ (gaussianQuantile (b + r * v)))⁻¹)) r := by
  simpa only [add_comm] using hasDerivAt_bivarW_ray hb ha

private theorem sub_bivarW (hρ : |ρ| < 1) (t t' : ℝ) :
    t - bivarW ρ t t' = ρ * bivarW ρ t' t := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := (sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)).ne'
  unfold bivarW
  field_simp [h1ρ]
  ring

private theorem hasDerivAt_rho_mul_bivarW_swap_ray
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x => ρ * bivarW ρ (gaussianQuantile (b + x * v)) (gaussianQuantile (a + x * u)))
      ((-(ρ ^ 2) / (1 - ρ ^ 2)) * (u * (φ (gaussianQuantile (a + r * u)))⁻¹) +
        (ρ / (1 - ρ ^ 2)) * (v * (φ (gaussianQuantile (b + r * v)))⁻¹)) r :=
  ((hasDerivAt_bivarW_swap_ray (ρ := ρ) ha hb).const_mul ρ).congr_deriv (by ring)

private theorem hasDerivAt_swap_ray {F F₁ F₂ G G₁ G₂ : ℝ → ℝ → ℝ}
    (h : HasDerivAt (fun x => G (gaussianQuantile (b + x * v)) (gaussianQuantile (a + x * u)))
      (G₁ (gaussianQuantile (b + r * v)) (gaussianQuantile (a + r * u)) * v +
        G₂ (gaussianQuantile (b + r * v)) (gaussianQuantile (a + r * u)) * u) r)
    (hFG : ∀ x y, F x y = G y x) (hF1 : ∀ x y, F₁ x y = G₂ y x) (hF2 : ∀ x y, F₂ x y = G₁ y x) :
    HasDerivAt (fun x => F (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      (F₁ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * u +
        F₂ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * v) r := by
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => hFG _ _)).congr_deriv ?_
  rw [hF1, hF2, add_comm]

/-- Derivative of `qAA` along a ray `(a + x u, b + x v)`. -/
private theorem hasDerivAt_qAA_ray (hρ : |ρ| < 1)
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => qAA ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      (qAAA ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * u +
        qAAB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * v) r := by
  have h := hasDerivAt_poly_mul_bivar (P := fun _ _ => -ρ) (Pt := 0) (Pt' := 0) hρ ha hb 2 0
    (by simpa using hasDerivAt_const r (-ρ))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [qAA])).congr_deriv ?_
  simp only [qAAA, qAAB, Nat.cast_ofNat, Nat.cast_zero, pow_zero, mul_one,
    two_mul, add_sub_assoc, sub_bivarW hρ]
  ring

/-- Derivative of `qAAA` along a ray `(a + x u, b + x v)`. -/
private theorem hasDerivAt_qAAA_ray (hρ : |ρ| < 1)
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => qAAA ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      (qAAAA ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * u +
        qAAAB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * v) r := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := (sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)).ne'
  have h := hasDerivAt_poly_mul_bivar (P := fun x y => -ρ * (x + ρ * bivarW ρ y x))
    (Pt := -ρ * (1 - 2 * ρ ^ 2) / (1 - ρ ^ 2)) (Pt' := -(ρ ^ 2) / (1 - ρ ^ 2)) hρ ha hb 3 0
    ((((hasDerivAt_gaussianQuantile_ray ha).add
        (hasDerivAt_rho_mul_bivarW_swap_ray (ρ := ρ) ha hb)).const_mul (-ρ)).congr_deriv (by
      have hcoeff : -ρ * (1 + -(ρ ^ 2) / (1 - ρ ^ 2)) = -ρ * (1 - 2 * ρ ^ 2) / (1 - ρ ^ 2) := by
        field_simp [h1ρ]
        ring
      linear_combination (u * (φ (gaussianQuantile (a + r * u)))⁻¹) * hcoeff))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [qAAA])).congr_deriv ?_
  have h3 : (3 : ℝ) * gaussianQuantile (a + r * u) -
      bivarW ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) =
      2 * gaussianQuantile (a + r * u) +
        ρ * bivarW ρ (gaussianQuantile (b + r * v)) (gaussianQuantile (a + r * u)) := by
    linarith [sub_bivarW hρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v))]
  simp only [qAAAA, qAAAB, Nat.cast_ofNat, Nat.cast_zero, pow_zero, mul_one, h3]
  ring

/-- Derivative of `qAAB` along a ray `(a + x u, b + x v)`. -/
private theorem hasDerivAt_qAAB_ray (hρ : |ρ| < 1)
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => qAAB ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      (qAAAB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * u +
        qAABB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * v) r := by
  have h := hasDerivAt_poly_mul_bivar (P := fun x y => ρ * bivarW ρ y x) hρ ha hb 2 1
    (hasDerivAt_rho_mul_bivarW_swap_ray (ρ := ρ) ha hb)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [qAAB])).congr_deriv ?_
  simp only [qAAAB, qAABB, Nat.cast_ofNat, Nat.cast_one, one_mul, pow_one,
    two_mul, add_sub_assoc, sub_bivarW hρ]
  ring

/-- First derivative of `r ↦ Λ_ρ(a + r u, b + r v)`. -/
private theorem hasDerivAt_gaussianQuadrant_ray_one (hρ : |ρ| < 1)
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => gaussianQuadrant ρ (a + x * u) (b + x * v))
      (quadrantRayD1 ρ a b u v r) r := by
  have hlin : HasDerivAt (fun x : ℝ => (a + x * u, b + x * v)) (u, v) r := by
    have h1 : HasDerivAt (fun x : ℝ => a + x * u) u r := by
      simpa using ((hasDerivAt_id r).mul_const u).const_add a
    have h2 : HasDerivAt (fun x : ℝ => b + x * v) v r := by
      simpa using ((hasDerivAt_id r).mul_const v).const_add b
    exact h1.prodMk h2
  have hf := (hasFDerivAt_gaussianQuadrant hρ ha hb).comp_hasDerivAt r hlin
  refine hf.congr_deriv ?_
  unfold quadrantRayD1
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Second derivative of `r ↦ Λ_ρ(a + r u, b + r v)`. -/
private theorem hasDerivAt_gaussianQuadrant_ray_two (hρ : |ρ| < 1)
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (quadrantRayD1 ρ a b u v) (quadrantRayD2 ρ a b u v r) r := by
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ))
  set t : ℝ → ℝ := fun x => gaussianQuantile (a + x * u)
  set t' : ℝ → ℝ := fun x => gaussianQuantile (b + x * v)
  have hterm {a₁ b₁ u₁ v₁ : ℝ} (ha₁ : a₁ + r * u₁ ∈ Ioo (0 : ℝ) 1)
      (hb₁ : b₁ + r * v₁ ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt
        (fun x => Φ ((gaussianQuantile (b₁ + x * v₁) - ρ * gaussianQuantile (a₁ + x * u₁)) /
          √(1 - ρ ^ 2)))
        (φ ((gaussianQuantile (b₁ + r * v₁) - ρ * gaussianQuantile (a₁ + r * u₁)) / √(1 - ρ ^ 2)) *
          ((v₁ * (φ (gaussianQuantile (b₁ + r * v₁)))⁻¹ -
            ρ * (u₁ * (φ (gaussianQuantile (a₁ + r * u₁)))⁻¹)) / √(1 - ρ ^ 2))) r :=
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp r
      (((hasDerivAt_gaussianQuantile_ray hb₁).sub
        ((hasDerivAt_gaussianQuantile_ray ha₁).const_mul ρ)).div_const _)
  have h1 := hterm ha hb
  have h2 := hterm hb ha
  refine ((h1.const_mul u).add (h2.const_mul v)).congr_deriv ?_
  have hφ1 : φ (t r) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have hφ2 : φ (t' r) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have hq1 := bivariateGaussianPDF_eq_mul hρ (t r) (t' r)
  unfold quadrantRayD2 qAA qAB qBB
  rw [hq1]
  have hsym : φ (t' r) * φ ((t r - ρ * t' r) / √(1 - ρ ^ 2)) =
      φ (t r) * φ ((t' r - ρ * t r) / √(1 - ρ ^ 2)) :=
    (gaussianPDFReal_mul_gaussianPDFReal_comm hρ (t r) (t' r)).symm
  have hval : φ ((t r - ρ * t' r) / √(1 - ρ ^ 2)) =
      φ (t r) * φ ((t' r - ρ * t r) / √(1 - ρ ^ 2)) / φ (t' r) := by
    rw [eq_div_iff hφ2, mul_comm]
    exact hsym
  rw [hval]
  simp only [t, t'] at hφ1 hφ2 ⊢
  generalize gaussianQuantile (a + r * u) = A at hφ1 ⊢
  generalize gaussianQuantile (b + r * v) = B at hφ2 ⊢
  set pcond := φ ((B - ρ * A) / √(1 - ρ ^ 2))
  field_simp [hs.ne', hφ1, hφ2]
  ring

/-- Third derivative of `r ↦ Λ_ρ(a + r u, b + r v)`. -/
private theorem hasDerivAt_gaussianQuadrant_ray_three (hρ : |ρ| < 1)
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (quadrantRayD2 ρ a b u v) (quadrantRayD3 ρ a b u v r) r := by
  have hAA := hasDerivAt_qAA_ray hρ ha hb
  have hAB : HasDerivAt
      (fun x => qAB ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      (qAAB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * u +
        qABB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * v) r := by
    have h := hasDerivAt_poly_mul_bivar (P := fun _ _ => (1 : ℝ)) (Pt := 0) (Pt' := 0) hρ ha hb 1 1
      (by simpa using hasDerivAt_const r (1 : ℝ))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [qAB])).congr_deriv ?_
    simp only [qAAB, qABB, Nat.cast_one, one_mul, pow_one, zero_add, mul_one, sub_bivarW hρ]
  have hBB := hasDerivAt_swap_ray (hasDerivAt_qAA_ray hρ hb ha)
    (qBB_eq_swap ρ) (qABB_eq_swap ρ) (qBBB_eq_swap ρ)
  refine (((hAA.const_mul (u ^ 2)).add (hAB.const_mul (2 * u * v))).add
    (hBB.const_mul (v ^ 2))).congr_deriv ?_
  unfold quadrantRayD3
  ring

/-- Fourth derivative of `r ↦ Λ_ρ(a + r u, b + r v)`. -/
private theorem hasDerivAt_gaussianQuadrant_ray_four (hρ : |ρ| < 1)
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (quadrantRayD3 ρ a b u v) (quadrantRayD4 ρ a b u v r) r := by
  have hAAA := hasDerivAt_qAAA_ray hρ ha hb
  have hAAB := hasDerivAt_qAAB_ray hρ ha hb
  have hABB := hasDerivAt_swap_ray (hasDerivAt_qAAB_ray hρ hb ha)
    (qABB_eq_swap ρ) (qAABB_comm ρ) (qABBB_eq_swap ρ)
  have hBBB := hasDerivAt_swap_ray (hasDerivAt_qAAA_ray hρ hb ha)
    (qBBB_eq_swap ρ) (qABBB_eq_swap ρ) (qBBBB_eq_swap ρ)
  refine ((((hAAA.const_mul (u ^ 3)).add (hAAB.const_mul (3 * u ^ 2 * v))).add
    (hABB.const_mul (3 * u * v ^ 2))).add (hBBB.const_mul (v ^ 3))).congr_deriv ?_
  unfold quadrantRayD4
  ring

end RayDerivatives

/-! ### Elementary 2nd- and 4th-order monotonicity helpers -/

section MonotonicityHelpers

/-- If `f(0) = 0` and `f' ≤ 0` on `[0, L]`, then `f ≤ 0` on `[0, L]`. -/
private theorem nonpos_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf0 : f 0 = 0)
    (hd : ∀ r ∈ Icc 0 L, HasDerivAt f (f' r) r) (hnonpos : ∀ r ∈ Icc 0 L, f' r ≤ 0) :
    ∀ r ∈ Icc 0 L, f r ≤ 0 := fun r hr => by
  have hanti : AntitoneOn f (Icc 0 L) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 L)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd x (interior_subset hx)).deriv]
        exact hnonpos x (interior_subset hx))
  calc f r ≤ f 0 := hanti (left_mem_Icc.2 hL) hr hr.1
    _ = 0 := hf0

/-- If `g` is twice differentiable on `[0, L]` (`0 ≤ L`) with `g(0) = 0`, `g'(0) = 0`, and
`g'' ≤ 0` on `[0, L]`, then `g(L) ≤ 0`. -/
private theorem le_zero_of_second_deriv_nonpos {g g' g'' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0)
    (h1 : ∀ r ∈ Icc 0 L, HasDerivAt g (g' r) r)
    (h2 : ∀ r ∈ Icc 0 L, HasDerivAt g' (g'' r) r)
    (hnonpos : ∀ r ∈ Icc 0 L, g'' r ≤ 0) : g L ≤ 0 :=
  nonpos_of_hasDerivAt_nonpos hL hg0 h1
    (nonpos_of_hasDerivAt_nonpos hL hg'0 h2 hnonpos) L (right_mem_Icc.2 hL)

/-- If `g` has four derivatives on `[0, L]` (`0 ≤ L`) with `g(0) = g'(0) = g'''(0) = 0` and
`g''''(r) ≤ K` on `[0, L]`, then `g(L) ≤ (g''(0) / 2) L² + (K / 24) L⁴`. -/
private theorem le_of_fourth_deriv_le {g g' g'' g''' g'''' : ℝ → ℝ} {L K : ℝ} (hL : 0 ≤ L)
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0) (hg'''0 : g''' 0 = 0)
    (h1 : ∀ r ∈ Icc 0 L, HasDerivAt g (g' r) r)
    (h2 : ∀ r ∈ Icc 0 L, HasDerivAt g' (g'' r) r)
    (h3 : ∀ r ∈ Icc 0 L, HasDerivAt g'' (g''' r) r)
    (h4 : ∀ r ∈ Icc 0 L, HasDerivAt g''' (g'''' r) r)
    (hK : ∀ r ∈ Icc 0 L, g'''' r ≤ K) :
    g L ≤ g'' 0 / 2 * L ^ 2 + K / 24 * L ^ 4 := by
  let D : ℝ → ℝ := fun r => g r - g'' 0 / 2 * r ^ 2 - K / 24 * r ^ 4
  let D1 : ℝ → ℝ := fun r => g' r - g'' 0 * r - K / 6 * r ^ 3
  let D2 : ℝ → ℝ := fun r => g'' r - g'' 0 - K / 2 * r ^ 2
  let D3 : ℝ → ℝ := fun r => g''' r - K * r
  let D4 : ℝ → ℝ := fun r => g'''' r - K
  have hD1 : ∀ r ∈ Icc 0 L, HasDerivAt D (D1 r) r := fun r hr =>
    (((h1 r hr).sub (((hasDerivAt_pow 2 r).const_mul (g'' 0 / 2)))).sub
      ((hasDerivAt_pow 4 r).const_mul (K / 24))).congr_deriv (by
        simp only [D1]
        ring)
  have hD2 : ∀ r ∈ Icc 0 L, HasDerivAt D1 (D2 r) r := fun r hr =>
    (((h2 r hr).sub ((hasDerivAt_id r).const_mul (g'' 0))).sub
      ((hasDerivAt_pow 3 r).const_mul (K / 6))).congr_deriv (by
        simp only [D2]
        ring)
  have hD3 : ∀ r ∈ Icc 0 L, HasDerivAt D2 (D3 r) r := fun r hr =>
    (((h3 r hr).sub_const (g'' 0)).sub
      ((hasDerivAt_pow 2 r).const_mul (K / 2))).congr_deriv (by
        simp only [D3]
        ring)
  have hD4 : ∀ r ∈ Icc 0 L, HasDerivAt D3 (D4 r) r := fun r hr =>
    ((h4 r hr).sub ((hasDerivAt_id r).const_mul K)).congr_deriv (by
      simp only [D4]
      ring)
  have hD3_le : ∀ r ∈ Icc 0 L, D3 r ≤ 0 :=
    nonpos_of_hasDerivAt_nonpos hL (by simp [D3, hg'''0]) hD4
      fun x hx => sub_nonpos.2 (hK x hx)
  have hD2_le : ∀ r ∈ Icc 0 L, D2 r ≤ 0 :=
    nonpos_of_hasDerivAt_nonpos hL (by simp [D2]) hD3 hD3_le
  have hD_le := le_zero_of_second_deriv_nonpos hL (by simp [D, hg0]) (by simp [D1, hg'0])
    hD1 hD2 hD2_le
  change g L - g'' 0 / 2 * L ^ 2 - K / 24 * L ^ 4 ≤ 0 at hD_le
  linarith

end MonotonicityHelpers

/-! ### Four-corner step domain predicate -/

section StepDomain

/-- The four displaced endpoints `(a ± u, b ± v)` of a 2-point Borell step lie in `s × s`. -/
structure BorellStepMem (s : Set ℝ) (a b u v : ℝ) : Prop where
  /-- The upper-first endpoint `a + u` lies in `s`. -/
  add_left : a + u ∈ s
  /-- The lower-first endpoint `a - u` lies in `s`. -/
  sub_left : a - u ∈ s
  /-- The upper-second endpoint `b + v` lies in `s`. -/
  add_right : b + v ∈ s
  /-- The lower-second endpoint `b - v` lies in `s`. -/
  sub_right : b - v ∈ s

/-- Negating both displacements preserves `BorellStepMem`. -/
theorem BorellStepMem.neg {s : Set ℝ} {a b u v : ℝ} (h : BorellStepMem s a b u v) :
    BorellStepMem s a b (-u) (-v) :=
  ⟨by simpa [← sub_eq_add_neg] using h.sub_left,
   by simpa [sub_neg_eq_add] using h.add_left,
   by simpa [← sub_eq_add_neg] using h.sub_right,
   by simpa [sub_neg_eq_add] using h.add_right⟩

/-- Interior-square membership `[η, 1 - η]` (`0 < η`) implies open-square membership `(0, 1)`. -/
theorem BorellStepMem.toIoo {η a b u v : ℝ} (hη0 : 0 < η)
    (h : BorellStepMem (Icc η (1 - η)) a b u v) :
    BorellStepMem (Ioo (0 : ℝ) 1) a b u v :=
  let lift : ∀ {x : ℝ}, x ∈ Icc η (1 - η) → x ∈ Ioo (0 : ℝ) 1 := fun hx =>
    ⟨hη0.trans_le hx.1, hx.2.trans_lt (by linarith)⟩
  ⟨lift h.add_left, lift h.sub_left, lift h.add_right, lift h.sub_right⟩

private theorem segment_mem_Icc_of_endpoints {η c d r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : c + d ∈ Icc η (1 - η)) (hm : c - d ∈ Icc η (1 - η)) :
    c + r * d ∈ Icc η (1 - η) ∧ c - r * d ∈ Icc η (1 - η) := by
  have h1 : c + r * d = ((1 + r) / 2) * (c + d) + ((1 - r) / 2) * (c - d) := by ring
  have h2 : c - r * d = ((1 - r) / 2) * (c + d) + ((1 + r) / 2) * (c - d) := by ring
  have w1 : 0 ≤ (1 + r) / 2 := by linarith [hr.1]
  have w2 : 0 ≤ (1 - r) / 2 := by linarith [hr.2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h1]
    nlinarith [hp.1, hm.1]
  · rw [h1]
    nlinarith [hp.2, hm.2]
  · rw [h2]
    nlinarith [hp.1, hm.1]
  · rw [h2]
    nlinarith [hp.2, hm.2]

/-- Convex scaling of `BorellStepMem` on `[η, 1 - η]` along `r ∈ [0, 1]`. -/
theorem BorellStepMem.scale_Icc {η a b u v r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (h : BorellStepMem (Icc η (1 - η)) a b u v) :
    BorellStepMem (Icc η (1 - η)) a b (r * u) (r * v) := by
  have ha := segment_mem_Icc_of_endpoints hr h.add_left h.sub_left
  have hb := segment_mem_Icc_of_endpoints hr h.add_right h.sub_right
  exact ⟨ha.1, ha.2, hb.1, hb.2⟩

end StepDomain

end QuadrantFourthDeriv

/-! ### The 2-point discrete Borell defect and ray Taylor calculus -/

/-- The **2-point discrete Borell defect** at `(a, b)` with step `(u, v)`:
`Δ_ρ(a, b; u, v) = 𝔼_{(x, y) ~_ρ} [Λ_ρ(a + u x, b + v y)] - Λ_ρ(a, b)`. -/
@[expose] noncomputable def twoPointBorellDefect (ρ a b u v : ℝ) : ℝ :=
  ((1 + ρ) / 4) * (gaussianQuadrant ρ (a + u) (b + v) + gaussianQuadrant ρ (a - u) (b - v)) +
    ((1 - ρ) / 4) * (gaussianQuadrant ρ (a + u) (b - v) + gaussianQuadrant ρ (a - u) (b + v)) -
    gaussianQuadrant ρ a b

/-- Simultaneous sign-flip symmetry of `twoPointBorellDefect`. -/
theorem twoPointBorellDefect_neg_neg (ρ a b u v : ℝ) :
    twoPointBorellDefect ρ a b (-u) (-v) = twoPointBorellDefect ρ a b u v := by
  unfold twoPointBorellDefect
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Coordinate-swap symmetry of `twoPointBorellDefect` for `|ρ| ≤ 1`. -/
theorem twoPointBorellDefect_comm {ρ : ℝ} (hρ : |ρ| ≤ 1) (a b u v : ℝ) :
    twoPointBorellDefect ρ b a v u = twoPointBorellDefect ρ a b u v := by
  unfold twoPointBorellDefect
  rw [gaussianQuadrant_comm hρ (b + v) (a + u), gaussianQuadrant_comm hρ (b - v) (a - u),
    gaussianQuadrant_comm hρ (b + v) (a - u), gaussianQuadrant_comm hρ (b - v) (a + u),
    gaussianQuadrant_comm hρ b a]
  ring

/-- The 2-point discrete Borell defect vanishes at zero displacement. -/
theorem twoPointBorellDefect_zero (ρ a b : ℝ) :
    twoPointBorellDefect ρ a b 0 0 = 0 := by
  unfold twoPointBorellDefect
  simp only [add_zero, sub_zero]
  ring

namespace QuadrantFourthDeriv

section DefectDerivatives

variable {ρ a b u v r : ℝ}

/-- The `ρ`-correlated 2-point average over the four sign pairs `(±1, ±1)`. -/
@[expose] noncomputable def borellCorrelatedAvg (ρ : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ((1 + ρ) / 4) * (f 1 1 + f (-1) (-1)) + ((1 - ρ) / 4) * (f 1 (-1) + f (-1) 1)

/-- Pointwise upper bound for `borellCorrelatedAvg` when `|ρ| ≤ 1`. -/
theorem borellCorrelatedAvg_le {f : ℝ → ℝ → ℝ} {M : ℝ} (hρ : |ρ| ≤ 1)
    (hpp : f 1 1 ≤ M) (hmm : f (-1) (-1) ≤ M)
    (hpm : f 1 (-1) ≤ M) (hmp : f (-1) 1 ≤ M) :
    borellCorrelatedAvg ρ f ≤ M := by
  have ⟨hρm, hρp⟩ := abs_le.1 hρ
  unfold borellCorrelatedAvg
  have hw1 : 0 ≤ (1 + ρ) / 4 := by linarith
  have hw2 : 0 ≤ (1 - ρ) / 4 := by linarith
  nlinarith

/-- First derivative of `r ↦ Δ_ρ(a, b; r u, r v)`. -/
private noncomputable def defectD1 (ρ a b u v r : ℝ) : ℝ :=
  borellCorrelatedAvg ρ fun su sv => quadrantRayD1 ρ a b (su * u) (sv * v) r

/-- Second derivative of `r ↦ Δ_ρ(a, b; r u, r v)`. -/
@[expose] noncomputable def defectD2 (ρ a b u v r : ℝ) : ℝ :=
  borellCorrelatedAvg ρ fun su sv => quadrantRayD2 ρ a b (su * u) (sv * v) r

/-- Third derivative of `r ↦ Δ_ρ(a, b; r u, r v)`. -/
private noncomputable def defectD3 (ρ a b u v r : ℝ) : ℝ :=
  borellCorrelatedAvg ρ fun su sv => quadrantRayD3 ρ a b (su * u) (sv * v) r

/-- Fourth derivative of `r ↦ Δ_ρ(a, b; r u, r v)`. -/
@[expose] noncomputable def defectD4 (ρ a b u v r : ℝ) : ℝ :=
  borellCorrelatedAvg ρ fun su sv => quadrantRayD4 ρ a b (su * u) (sv * v) r

/-- `defectD1` vanishes at `r = 0`. -/
private theorem defectD1_zero (ρ a b u v : ℝ) : defectD1 ρ a b u v 0 = 0 := by
  unfold defectD1 borellCorrelatedAvg quadrantRayD1
  simp only [zero_mul, add_zero]
  ring

/-- Value of `defectD2` at `r = 0` (the `ρ`-Hessian quadratic form). -/
theorem defectD2_zero (ρ a b u v : ℝ) :
    defectD2 ρ a b u v 0 =
      u ^ 2 * qAA ρ (gaussianQuantile a) (gaussianQuantile b) +
        2 * ρ * u * v * qAB ρ (gaussianQuantile a) (gaussianQuantile b) +
        v ^ 2 * qBB ρ (gaussianQuantile a) (gaussianQuantile b) := by
  unfold defectD2 borellCorrelatedAvg quadrantRayD2
  simp only [zero_mul, add_zero]
  ring

/-- Nonpositivity of `defectD2` at `r = 0` for `ρ ∈ (0, 1)` (`ρ`-concavity of `Λ_ρ`). -/
theorem defectD2_zero_nonpos (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    defectD2 ρ a b u v 0 ≤ 0 := by
  have hρ := abs_lt_one_of_pos_lt hρ0 hρ1
  rw [defectD2_zero]
  unfold qAA qAB qBB
  have hq := (bivariateGaussianPDF_pos hρ (gaussianQuantile a) (gaussianQuantile b)).le
  have hφ1 : φ (gaussianQuantile a) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have hφ2 : φ (gaussianQuantile b) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have heq :
      u ^ 2 * (-ρ * bivariateGaussianPDF ρ (gaussianQuantile a) (gaussianQuantile b) /
          φ (gaussianQuantile a) ^ 2) +
        2 * ρ * u * v * (bivariateGaussianPDF ρ (gaussianQuantile a) (gaussianQuantile b) /
          (φ (gaussianQuantile a) * φ (gaussianQuantile b))) +
        v ^ 2 * (-ρ * bivariateGaussianPDF ρ (gaussianQuantile a) (gaussianQuantile b) /
          φ (gaussianQuantile b) ^ 2) =
      -(ρ * bivariateGaussianPDF ρ (gaussianQuantile a) (gaussianQuantile b) *
        (u / φ (gaussianQuantile a) - v / φ (gaussianQuantile b)) ^ 2) := by
    field_simp [hφ1, hφ2]
    ring
  rw [heq]
  exact neg_nonpos.2 (mul_nonneg (mul_nonneg hρ0.le hq) (sq_nonneg _))

/-- `defectD3` vanishes at `r = 0`. -/
private theorem defectD3_zero (ρ a b u v : ℝ) : defectD3 ρ a b u v 0 = 0 := by
  unfold defectD3 borellCorrelatedAvg quadrantRayD3
  simp only [zero_mul, add_zero]
  ring

/-- Value of `defectD4` at `r = 0`. -/
theorem defectD4_zero (ρ a b u v : ℝ) :
    defectD4 ρ a b u v 0 =
      u ^ 4 * qAAAA ρ (gaussianQuantile a) (gaussianQuantile b) +
        4 * ρ * u ^ 3 * v * qAAAB ρ (gaussianQuantile a) (gaussianQuantile b) +
        6 * u ^ 2 * v ^ 2 * qAABB ρ (gaussianQuantile a) (gaussianQuantile b) +
        4 * ρ * u * v ^ 3 * qABBB ρ (gaussianQuantile a) (gaussianQuantile b) +
        v ^ 4 * qBBBB ρ (gaussianQuantile a) (gaussianQuantile b) := by
  unfold defectD4 borellCorrelatedAvg quadrantRayD4
  simp only [zero_mul, add_zero]
  ring

private theorem hasDerivAt_defect_comb {F : ℝ → ℝ → ℝ → ℝ} {F' : ℝ → ℝ → ℝ}
    (hmem : BorellStepMem (Ioo (0 : ℝ) 1) a b (r * u) (r * v))
    (hray : ∀ u' v', a + r * u' ∈ Ioo (0 : ℝ) 1 → b + r * v' ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (F u' v') (F' u' v') r) :
    HasDerivAt (fun x => borellCorrelatedAvg ρ fun su sv => F (su * u) (sv * v) x)
      (borellCorrelatedAvg ρ fun su sv => F' (su * u) (sv * v)) r := by
  have hap' : a + r * (1 * u) ∈ Ioo (0 : ℝ) 1 := by simpa using hmem.add_left
  have ham' : a + r * (-1 * u) ∈ Ioo (0 : ℝ) 1 := by simpa [← sub_eq_add_neg] using hmem.sub_left
  have hbp' : b + r * (1 * v) ∈ Ioo (0 : ℝ) 1 := by simpa using hmem.add_right
  have hbm' : b + r * (-1 * v) ∈ Ioo (0 : ℝ) 1 := by simpa [← sub_eq_add_neg] using hmem.sub_right
  exact (((hray _ _ hap' hbp').add (hray _ _ ham' hbm')).const_mul ((1 + ρ) / 4)).add
    (((hray _ _ hap' hbm').add (hray _ _ ham' hbp')).const_mul ((1 - ρ) / 4))

/-- First ray derivative of `twoPointBorellDefect`. -/
private theorem hasDerivAt_defect_one (hρ : |ρ| < 1)
    (hmem : BorellStepMem (Ioo (0 : ℝ) 1) a b (r * u) (r * v)) :
    HasDerivAt (fun x => twoPointBorellDefect ρ a b (x * u) (x * v))
      (defectD1 ρ a b u v r) r := by
  have hcomb := (hasDerivAt_defect_comb (ρ := ρ) hmem
    (fun _ _ ha hb => hasDerivAt_gaussianQuadrant_ray_one hρ ha hb)).sub_const
    (gaussianQuadrant ρ a b)
  refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  dsimp only [twoPointBorellDefect, borellCorrelatedAvg]
  have ha1 : a + x * (1 * u) = a + x * u := by ring
  have ha2 : a + x * (-1 * u) = a - x * u := by ring
  have hb1 : b + x * (1 * v) = b + x * v := by ring
  have hb2 : b + x * (-1 * v) = b - x * v := by ring
  rw [ha1, ha2, hb1, hb2]

/-- Second ray derivative of `twoPointBorellDefect`. -/
private theorem hasDerivAt_defect_two (hρ : |ρ| < 1)
    (hmem : BorellStepMem (Ioo (0 : ℝ) 1) a b (r * u) (r * v)) :
    HasDerivAt (defectD1 ρ a b u v) (defectD2 ρ a b u v r) r :=
  hasDerivAt_defect_comb (ρ := ρ) hmem
    (fun _ _ ha hb => hasDerivAt_gaussianQuadrant_ray_two hρ ha hb)

/-- Third ray derivative of `twoPointBorellDefect`. -/
private theorem hasDerivAt_defect_three (hρ : |ρ| < 1)
    (hmem : BorellStepMem (Ioo (0 : ℝ) 1) a b (r * u) (r * v)) :
    HasDerivAt (defectD2 ρ a b u v) (defectD3 ρ a b u v r) r :=
  hasDerivAt_defect_comb (ρ := ρ) hmem
    (fun _ _ ha hb => hasDerivAt_gaussianQuadrant_ray_three hρ ha hb)

/-- Fourth ray derivative of `twoPointBorellDefect`. -/
private theorem hasDerivAt_defect_four (hρ : |ρ| < 1)
    (hmem : BorellStepMem (Ioo (0 : ℝ) 1) a b (r * u) (r * v)) :
    HasDerivAt (defectD3 ρ a b u v) (defectD4 ρ a b u v r) r :=
  hasDerivAt_defect_comb (ρ := ρ) hmem
    (fun _ _ ha hb => hasDerivAt_gaussianQuadrant_ray_four hρ ha hb)

/-- If `defectD2 ρ a b u v r ≤ 0` along `r ∈ [0, 1]` with all four corners in `(0, 1)`, then
`twoPointBorellDefect ρ a b u v ≤ 0`. -/
theorem twoPointBorellDefect_le_zero_of_defectD2_nonpos (hρ : |ρ| < 1)
    (hmem : ∀ x ∈ Icc (0 : ℝ) 1, BorellStepMem (Ioo (0 : ℝ) 1) a b (x * u) (x * v))
    (hd2 : ∀ x ∈ Icc (0 : ℝ) 1, defectD2 ρ a b u v x ≤ 0) :
    twoPointBorellDefect ρ a b u v ≤ 0 := by
  simpa only [one_mul] using le_zero_of_second_deriv_nonpos
    (g := fun x => twoPointBorellDefect ρ a b (x * u) (x * v))
    (g' := defectD1 ρ a b u v) (g'' := defectD2 ρ a b u v) zero_le_one
    (by simp [twoPointBorellDefect_zero]) (defectD1_zero ρ a b u v)
    (fun x hx => hasDerivAt_defect_one hρ (hmem x hx))
    (fun x hx => hasDerivAt_defect_two hρ (hmem x hx))
    hd2

/-- Fourth-order Taylor upper/lower bound for `twoPointBorellDefect` along a ray `[0, L]` whose
four corners stay in `(0, 1)`. -/
theorem twoPointBorellDefect_ray_taylor_le {L K : ℝ} (hρ : |ρ| < 1)
    (hL : 0 ≤ L) (s : ℝ)
    (hmem : ∀ x ∈ Icc 0 L, BorellStepMem (Ioo (0 : ℝ) 1) a b (x * u) (x * v))
    (hd4 : ∀ x ∈ Icc 0 L, s * defectD4 ρ a b u v x ≤ K) :
    s * twoPointBorellDefect ρ a b (L * u) (L * v) ≤
      (s * defectD2 ρ a b u v 0) * L ^ 2 / 2 + K * L ^ 4 / 24 :=
  le_of_fourth_deriv_le
    (g := fun x => s * twoPointBorellDefect ρ a b (x * u) (x * v))
    (g' := fun x => s * defectD1 ρ a b u v x)
    (g'' := fun x => s * defectD2 ρ a b u v x)
    (g''' := fun x => s * defectD3 ρ a b u v x)
    (g'''' := fun x => s * defectD4 ρ a b u v x)
    hL (by simp [twoPointBorellDefect_zero]) (by simp [defectD1_zero]) (by simp [defectD3_zero])
    (fun x hx => (hasDerivAt_defect_one hρ (hmem x hx)).const_mul s)
    (fun x hx => (hasDerivAt_defect_two hρ (hmem x hx)).const_mul s)
    (fun x hx => (hasDerivAt_defect_three hρ (hmem x hx)).const_mul s)
    (fun x hx => (hasDerivAt_defect_four hρ (hmem x hx)).const_mul s)
    hd4 |>.trans_eq (by ring)

end DefectDerivatives

end QuadrantFourthDeriv

end ProbabilityTheory
