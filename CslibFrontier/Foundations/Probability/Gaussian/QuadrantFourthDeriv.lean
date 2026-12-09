/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourth derivatives, elliptical defect geometry, and discrete 2-point bounds for `Λ_ρ`

This file develops the analytic estimates on the bivariate Gaussian quadrant probability
`Λ_ρ(a, b)` (`ProbabilityTheory.gaussianQuadrant`) that power the direct discrete proof of
Majority is Stablest without Gaussian invariance smoothing loss
(`CslibFrontier.Foundations.BooleanAnalysis.DiscreteMajorityIsStablest`).

## Main definitions

* `ProbabilityTheory.bivariateGaussianPDF`: the bivariate standard Gaussian density
  `ψ_ρ(t, t') = (2π√(1 - ρ²))⁻¹ exp(-(t² - 2ρtt' + t'²) / (2(1 - ρ²)))`.
* `ProbabilityTheory.twoPointBorellDefect`: the 2-point discrete Borell defect
  `Δ_ρ(a, b; u, v) = 𝔼_{(x, y) ~_ρ} [Λ_ρ(a + u x, b + v y)] - Λ_ρ(a, b)`.
* `ProbabilityTheory.fourthOrderBorellCoeff`: the exact 4th-order coefficient
  `C₄(t, t'; ρ) = (ρ / 24) ψ_ρ(t, t') [4 - ((1 - ρ)/(1 + ρ))(t + t')² - ((1 + ρ)/(1 - ρ))(t - t')²]`
  along the `ρ`-Hessian null direction `(u, v) = (r φ(t), r φ(t'))`.
* `ProbabilityTheory.discreteBorellConst`: the sharp mixed-exponent prefactor
  `A₂*(ρ) = (ρ / 2)^((3ρ - 1)/(1 + ρ)) / (1 - ρ²)^((5 - 3ρ)/(2(1 + ρ)))`.

## Main results

* **Quantile and Mill's ratio bounds** (`one_lt_gaussianQuantile_one_sub`,
  `mul_one_sub_cdf_lt_gaussianPDFReal`, `mul_lt_gaussianPDFReal_gaussianQuantile_one_sub`):
  for `η ∈ (0, 1 / 8]` and `T = Φ⁻¹(1 - η)`, `T > 1`, `φ(T) > T η > η`, and `√(2π) φ(T) < 1`.
* **Exact 4th directional derivatives and interior-square bounds**
  (`twoPointBorellDefect_le_quartic_add`, `twoPointBorellDefect_le_quartic`):
  closed-form 3rd and 4th directional derivatives of `Λ_ρ` along segments in `(0, 1)²` and
  uniform bounds `M₁₁ ≤ (√(2π) s φ(T))⁻¹` and `M₄ ≤ 6 ρ T² / (√(2π) s⁵ φ(T)³) < 6 ρ / (√(2π) s⁵ η³)`
  on `S_η = [η, 1 - η]²` (with exact cancellation of `T²`).
* **Exact elliptical 4th-order geometry and exponential `K₄(ρ)` lower bound**
  (`tendsto_twoPointBorellDefect_div_pow_four`, `fourthOrderBorellCoeff_pos_iff`,
  `sq_lt_of_fourthOrderBorellCoeff_pos`, `le_of_twoPointBorellDefect_le_mul_sq_mul_sq`):
  along `(r φ(t), r φ(t'))`, `Δ_ρ / r⁴ → C₄(t, t'; ρ)` as `r → 0`; `C₄ > 0` precisely inside a
  compact ellipse contained in `t², t'² < 2(1 + ρ²) / (1 - ρ²)`; and any global constant
  `K₄(ρ)` satisfying `Δ_ρ(a, b; u, v) ≤ K₄(ρ) u² v²` must be at least
  `max (16 (ρ / 4 - arcsin ρ / (2π))) ((π ρ / (3 √(1 - ρ²))) ((1 - ρ)/(1 + 2ρ)) exp(3ρ/(1 - ρ)))`.
* **Pointwise 2-point defect bounds on the interior square `[η, 1 - η]²`**
  (`twoPointBorellDefect_le_zero_of_mul_nonpos`, `twoPointBorellDefect_le_bilinear`,
  `twoPointBorellDefect_le_quartic`, `twoPointBorellDefect_le_zero_of_unbalanced`,
  `twoPointBorellDefect_le_mixed_zeroKappa`, `twoPointBorellDefect_le_mixed_rpow`): opposite-sign
  negativity, exact bilinear bound `Δ_ρ ≤ ρ M₁₁ u v < (ρ / (2 s η)) u v`, quartic Taylor bound,
  unbalanced-ratio negativity for `max(|u|/|v|, |v|/|u|) ≥ κ₁`, and both interpolated
  mixed-exponent bounds used in the discrete Majority is Stablest theorems.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### Elementary real and Gaussian quantile bounds (Lemma 4.1) -/

private theorem sqrt_one_sub_sq_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < √(1 - ρ ^ 2) :=
  sqrt_pos.2 (by nlinarith)

private theorem abs_lt_one_of_pos_lt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : |ρ| < 1 :=
  abs_lt.2 ⟨by linarith, hρ1⟩

private theorem gaussianPDFReal_std_eq (x : ℝ) :
    φ x = (√(2 * π))⁻¹ * rexp (-(x ^ 2) / 2) := by
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]

private theorem gaussianPDFReal_std_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    φ y ≤ φ x := by
  rw [gaussianPDFReal_std_eq, gaussianPDFReal_std_eq]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
  linarith

private theorem gaussianPDFReal_std_neg (x : ℝ) : φ (-x) = φ x := by
  simp only [gaussianPDFReal_std_eq, neg_sq]

private theorem gaussianPDFReal_std_ge_of_abs_le {x T : ℝ} (h : |x| ≤ T) :
    φ T ≤ φ x := by
  have h0 : 0 ≤ |x| := abs_nonneg x
  have hle : φ T ≤ φ |x| := gaussianPDFReal_std_antitone h0 h
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩
  · rwa [hx] at hle
  · rwa [hx, gaussianPDFReal_std_neg] at hle

private theorem sqrt_two_pi_gt_five_halves : (5 : ℝ) / 2 < √(2 * π) := by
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
      (fun t _ => by rw [(hderiv t).deriv]; positivity)
  have h0 : h 0 ≤ h u := hmono (mem_Ici.2 le_rfl) hu hu
  have h0_eq : h 0 = 1 := by simp [h]
  rw [h0_eq] at h0
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos u)]
  exact h0

/-- The standard Gaussian CDF at `1` is strictly below `7 / 8`. -/
theorem cdf_gaussianReal_one_lt_seven_eighths : Φ 1 < 7 / 8 := by
  have hftc : ∫ x in (0 : ℝ)..1, φ x = Φ 1 - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
      ((continuous_gaussianPDFReal 0 1).intervalIntegrable 0 1)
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
  have hint_le : ∫ x in (0 : ℝ)..1, φ x ≤ (√(2 * π))⁻¹ * (103 / 120) := by
    rw [← hpoly, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_gaussianPDFReal 0 1).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun x : ℝ =>
        (√(2 * π))⁻¹ * (1 - x ^ 2 / 2 + x ^ 4 / 8)).intervalIntegrable 0 1)
      fun x _ => ?_
    rw [gaussianPDFReal_std_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hq := exp_neg_le_quad (u := x ^ 2 / 2) (by positivity)
    have hq' : rexp (-(x ^ 2) / 2) = rexp (-(x ^ 2 / 2)) := by ring_nf
    rw [hq']
    exact hq.trans_eq (by ring)
  have hinv : (√(2 * π))⁻¹ < 2 / 5 := by
    have hpos : (0 : ℝ) < √(2 * π) := by positivity
    rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 2 / 5)]
    linarith [sqrt_two_pi_gt_five_halves]
  have h0 : Φ 0 = 1 / 2 := by
    rw [cdf_gaussianReal_zero_zero one_ne_zero]; norm_num
  have hmul : (√(2 * π))⁻¹ * (103 / 120) < (2 / 5) * (103 / 120) :=
    mul_lt_mul_of_pos_right hinv (by norm_num)
  linarith

/-- For `η ∈ (0, 1 / 8]`, the upper Gaussian quantile `T = Φ⁻¹(1 - η)` satisfies `1 < T`. -/
theorem one_lt_gaussianQuantile_one_sub {η : ℝ} (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    1 < gaussianQuantile (1 - η) := by
  have hmem : 1 - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlt : Φ 1 < Φ (gaussianQuantile (1 - η)) := by
    rw [cdf_gaussianQuantile hmem]
    linarith [cdf_gaussianReal_one_lt_seven_eighths]
  exact (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.1 hlt

/-- **Mill's ratio strict inequality**: for every `T > 0`, `T (1 - Φ(T)) < φ(T)`. -/
theorem mul_one_sub_cdf_lt_gaussianPDFReal {T : ℝ} (hT : 0 < T) :
    T * (1 - Φ T) < φ T := by
  have hc_sub : Continuous fun x : ℝ => (x - T) * φ x :=
    (continuous_id.sub continuous_const).mul (continuous_gaussianPDFReal 0 1)
  have hstep : ∀ R : ℝ, T + 1 ≤ R →
      T * (Φ R - Φ T) + (1 / 4) * φ (T + 1) ≤ φ T - φ R := by
    intro R hR
    have hTR : T ≤ R := by linarith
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
  have hle : ∀ᶠ R in atTop, T * (Φ R - Φ T) + (1 / 4) * φ (T + 1) ≤ φ T := by
    filter_upwards [eventually_ge_atTop (T + 1)] with R hR
    have h1 := hstep R hR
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
theorem mul_lt_gaussianPDFReal_gaussianQuantile_one_sub {η : ℝ} (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    gaussianQuantile (1 - η) * η < φ (gaussianQuantile (1 - η)) := by
  have hT : 1 < gaussianQuantile (1 - η) := one_lt_gaussianQuantile_one_sub hη0 hη8
  have hmem : 1 - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h := mul_one_sub_cdf_lt_gaussianPDFReal (zero_lt_one.trans hT)
  rwa [cdf_gaussianQuantile hmem, sub_sub_cancel] at h

/-- For `η ∈ (0, 1 / 8]`, `η < φ(Φ⁻¹(1 - η))`. -/
theorem lt_gaussianPDFReal_gaussianQuantile_one_sub {η : ℝ} (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    η < φ (gaussianQuantile (1 - η)) := by
  have hT := one_lt_gaussianQuantile_one_sub hη0 hη8
  have h1 : η < gaussianQuantile (1 - η) * η := by nlinarith
  exact h1.trans (mul_lt_gaussianPDFReal_gaussianQuantile_one_sub hη0 hη8)

/-- For every nonzero `T : ℝ`, `√(2π) φ(T) < 1`. -/
theorem sqrt_two_pi_mul_gaussianPDFReal_lt_one {T : ℝ} (hT : T ≠ 0) :
    √(2 * π) * φ T < 1 := by
  rw [gaussianPDFReal_std_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_lt_zero.2 (sq_pos_of_ne_zero hT)) two_pos)

/-! ### Bivariate Gaussian density and closed-form 3rd & 4th partials (Lemma 4.2) -/

/-- The **bivariate standard Gaussian density** with correlation `ρ`:
`ψ_ρ(t, t') = (2π √(1 - ρ²))⁻¹ exp(-(t² - 2ρtt' + t'²) / (2(1 - ρ²)))`. -/
@[expose] noncomputable def bivariateGaussianPDF (ρ t t' : ℝ) : ℝ :=
  (2 * π * √(1 - ρ ^ 2))⁻¹ * rexp (-(t ^ 2 - 2 * ρ * t * t' + t' ^ 2) / (2 * (1 - ρ ^ 2)))

theorem bivariateGaussianPDF_comm (ρ t t' : ℝ) :
    bivariateGaussianPDF ρ t t' = bivariateGaussianPDF ρ t' t := by
  unfold bivariateGaussianPDF
  congr 2
  ring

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
        rw [hss]; ring
    _ = (√(1 - ρ ^ 2))⁻¹ * ((√(2 * π))⁻¹ * rexp (-(t ^ 2) / 2)) *
        ((√(2 * π))⁻¹ * rexp (-(((t' - ρ * t) / √(1 - ρ ^ 2)) ^ 2) / 2)) := by ring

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
    _ = (√(2 * π) * √(1 - ρ ^ 2))⁻¹ * φ t := by rw [mul_inv]; ring

theorem bivariateGaussianPDF_le_right {ρ : ℝ} (hρ : |ρ| < 1) (t t' : ℝ) :
    bivariateGaussianPDF ρ t t' ≤ (√(2 * π) * √(1 - ρ ^ 2))⁻¹ * φ t' := by
  rw [bivariateGaussianPDF_comm]
  exact bivariateGaussianPDF_le_left hρ t' t

/-- Shorthand `w(ρ, t, t') = (t - ρ t') / (1 - ρ²)`. -/
private noncomputable def bivarW (ρ t t' : ℝ) : ℝ :=
  (t - ρ * t') / (1 - ρ ^ 2)

/-- Closed-form 2nd, 3rd, and 4th partial derivatives of `Λ_ρ` expressed in quantile coordinates
`(t, t') = (Φ⁻¹(a), Φ⁻¹(b))`. -/
private noncomputable def qAA (ρ t t' : ℝ) : ℝ :=
  -ρ * bivariateGaussianPDF ρ t t' / φ t ^ 2

private noncomputable def qAB (ρ t t' : ℝ) : ℝ :=
  bivariateGaussianPDF ρ t t' / (φ t * φ t')

private noncomputable def qBB (ρ t t' : ℝ) : ℝ :=
  -ρ * bivariateGaussianPDF ρ t t' / φ t' ^ 2

private noncomputable def qAAA (ρ t t' : ℝ) : ℝ :=
  -ρ * (t + ρ * bivarW ρ t' t) * bivariateGaussianPDF ρ t t' / φ t ^ 3

private noncomputable def qAAB (ρ t t' : ℝ) : ℝ :=
  ρ * bivarW ρ t' t * bivariateGaussianPDF ρ t t' / (φ t ^ 2 * φ t')

private noncomputable def qABB (ρ t t' : ℝ) : ℝ :=
  ρ * bivarW ρ t t' * bivariateGaussianPDF ρ t t' / (φ t * φ t' ^ 2)

private noncomputable def qBBB (ρ t t' : ℝ) : ℝ :=
  -ρ * (t' + ρ * bivarW ρ t t') * bivariateGaussianPDF ρ t t' / φ t' ^ 3

private noncomputable def qAAAA (ρ t t' : ℝ) : ℝ :=
  -ρ * ((2 * t + ρ * bivarW ρ t' t) * (t + ρ * bivarW ρ t' t) +
      (1 - 2 * ρ ^ 2) / (1 - ρ ^ 2)) *
    bivariateGaussianPDF ρ t t' / φ t ^ 4

private noncomputable def qAAAB (ρ t t' : ℝ) : ℝ :=
  (ρ * bivarW ρ t' t * (t + ρ * bivarW ρ t' t) - ρ ^ 2 / (1 - ρ ^ 2)) *
    bivariateGaussianPDF ρ t t' / (φ t ^ 3 * φ t')

private noncomputable def qAABB (ρ t t' : ℝ) : ℝ :=
  (ρ ^ 2 * bivarW ρ t t' * bivarW ρ t' t + ρ / (1 - ρ ^ 2)) *
    bivariateGaussianPDF ρ t t' / (φ t ^ 2 * φ t' ^ 2)

private noncomputable def qABBB (ρ t t' : ℝ) : ℝ :=
  (ρ * bivarW ρ t t' * (t' + ρ * bivarW ρ t t') - ρ ^ 2 / (1 - ρ ^ 2)) *
    bivariateGaussianPDF ρ t t' / (φ t * φ t' ^ 3)

private noncomputable def qBBBB (ρ t t' : ℝ) : ℝ :=
  -ρ * ((2 * t' + ρ * bivarW ρ t t') * (t' + ρ * bivarW ρ t t') +
      (1 - 2 * ρ ^ 2) / (1 - ρ ^ 2)) *
    bivariateGaussianPDF ρ t t' / φ t' ^ 4

private theorem hasDerivAt_bivariateGaussianPDF {ρ : ℝ} (hρ : |ρ| < 1) {t t' : ℝ → ℝ}
    {r td t'd : ℝ} (ht : HasDerivAt t td r) (ht' : HasDerivAt t' t'd r) :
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
        (2 * ρ * td * t' r + 2 * ρ * t r * t'd) r := by
      have := ((ht.const_mul (2 * ρ)).mul ht')
      exact this.congr_deriv (by ring)
    have h3' : HasDerivAt (fun x => t' x ^ 2) (2 * t' r * t'd) r := by
      simpa [mul_comm, mul_assoc, pow_one] using (ht'.fun_pow 2)
    exact (((h1'.sub h2').add h3').neg.div_const (2 * (1 - ρ ^ 2)))
  refine ((hquad.exp).const_mul (2 * π * √(1 - ρ ^ 2))⁻¹).congr_deriv ?_
  field_simp [h1]
  ring

private theorem hasDerivAt_inv_pow_gaussianPDFReal {t : ℝ → ℝ} {r td : ℝ}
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

/-- **Master differentiation rule** for expressions of the form
`P(t, t') * ψ_ρ(t, t') / (φ(t)^m * φ(t')^n)` along a ray `(a + r u, b + r v)` in `(0, 1)²`. -/
private theorem hasDerivAt_gaussianQuantile_ray {a u r : ℝ} (ha : a + r * u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => gaussianQuantile (a + x * u))
      (u * (φ (gaussianQuantile (a + r * u)))⁻¹) r := by
  have hlin : HasDerivAt (fun x => a + x * u) u r := by
    simpa using ((hasDerivAt_id r).mul_const u).const_add a
  exact ((hasDerivAt_gaussianQuantile ha).comp r hlin).congr_deriv (mul_comm _ _)

private theorem hasDerivAt_poly_mul_bivar {ρ a b u v r : ℝ} (hρ : |ρ| < 1)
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
  have hprod := ((hP.mul hq).mul (hm.mul hn))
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

private theorem hasDerivAt_bivarW_ray {ρ a b u v r : ℝ}
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => bivarW ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      ((1 - ρ ^ 2)⁻¹ * (u * (φ (gaussianQuantile (a + r * u)))⁻¹) +
        (-ρ / (1 - ρ ^ 2)) * (v * (φ (gaussianQuantile (b + r * v)))⁻¹)) r := by
  have ht := hasDerivAt_gaussianQuantile_ray ha
  have ht' := hasDerivAt_gaussianQuantile_ray hb
  unfold bivarW
  refine ((ht.sub (ht'.const_mul ρ)).div_const (1 - ρ ^ 2)).congr_deriv ?_
  ring

private theorem hasDerivAt_bivarW_swap_ray {ρ a b u v r : ℝ}
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => bivarW ρ (gaussianQuantile (b + x * v)) (gaussianQuantile (a + x * u)))
      ((-ρ / (1 - ρ ^ 2)) * (u * (φ (gaussianQuantile (a + r * u)))⁻¹) +
        (1 - ρ ^ 2)⁻¹ * (v * (φ (gaussianQuantile (b + r * v)))⁻¹)) r := by
  simpa only [add_comm] using hasDerivAt_bivarW_ray hb ha

/-- First derivative of `r ↦ Λ_ρ(a + r u, b + r v)`. -/
private theorem hasDerivAt_gaussianQuadrant_ray_one {ρ a b u v r : ℝ} (hρ : |ρ| < 1)
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => gaussianQuadrant ρ (a + x * u) (b + x * v))
      (u * Φ ((gaussianQuantile (b + r * v) - ρ * gaussianQuantile (a + r * u)) / √(1 - ρ ^ 2)) +
        v * Φ ((gaussianQuantile (a + r * u) - ρ * gaussianQuantile (b + r * v)) / √(1 - ρ ^ 2)))
      r := by
  have hlin : HasDerivAt (fun x : ℝ => (a + x * u, b + x * v)) (u, v) r := by
    have h1 : HasDerivAt (fun x : ℝ => a + x * u) u r := by
      simpa using ((hasDerivAt_id r).mul_const u).const_add a
    have h2 : HasDerivAt (fun x : ℝ => b + x * v) v r := by
      simpa using ((hasDerivAt_id r).mul_const v).const_add b
    exact h1.prodMk h2
  have hf := (hasFDerivAt_gaussianQuadrant hρ ha hb).comp_hasDerivAt r hlin
  exact hf.congr_deriv (by simp [smul_eq_mul]; ring)

/-- Second derivative of `r ↦ Λ_ρ(a + r u, b + r v)`. -/
private theorem hasDerivAt_gaussianQuadrant_ray_two {ρ a b u v r : ℝ} (hρ : |ρ| < 1)
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x =>
        u * Φ ((gaussianQuantile (b + x * v) - ρ * gaussianQuantile (a + x * u)) / √(1 - ρ ^ 2)) +
          v * Φ ((gaussianQuantile (a + x * u) - ρ * gaussianQuantile (b + x * v)) / √(1 - ρ ^ 2)))
      (u ^ 2 * qAA ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
        2 * u * v * qAB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
        v ^ 2 * qBB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v))) r := by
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
  unfold qAA qAB qBB
  rw [hq1]
  have hsym : φ (t' r) * φ ((t r - ρ * t' r) / √(1 - ρ ^ 2)) =
      φ (t r) * φ ((t' r - ρ * t r) / √(1 - ρ ^ 2)) :=
    (gaussianPDFReal_mul_gaussianPDFReal_comm hρ (t r) (t' r)).symm
  have hval : φ ((t r - ρ * t' r) / √(1 - ρ ^ 2)) =
      φ (t r) * φ ((t' r - ρ * t r) / √(1 - ρ ^ 2)) / φ (t' r) := by
    rw [eq_div_iff hφ2, mul_comm]; exact hsym
  rw [hval]
  simp only [t, t'] at hφ1 hφ2 ⊢
  generalize gaussianQuantile (a + r * u) = A at hφ1 ⊢
  generalize gaussianQuantile (b + r * v) = B at hφ2 ⊢
  set pcond := φ ((B - ρ * A) / √(1 - ρ ^ 2))
  field_simp [hs.ne', hφ1, hφ2]
  ring

/-- Third derivative of `r ↦ Λ_ρ(a + r u, b + r v)`. -/
private theorem hasDerivAt_gaussianQuadrant_ray_three {ρ a b u v r : ℝ} (hρ : |ρ| < 1)
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x =>
        u ^ 2 * qAA ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)) +
          2 * u * v * qAB ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)) +
          v ^ 2 * qBB ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      (u ^ 3 * qAAA ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
        3 * u ^ 2 * v * qAAB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
        3 * u * v ^ 2 * qABB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
        v ^ 3 * qBBB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v))) r := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := (sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)).ne'
  have hAA : HasDerivAt
      (fun x => qAA ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      (qAAA ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * u +
        qAAB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * v) r := by
    have h := hasDerivAt_poly_mul_bivar (P := fun _ _ => -ρ) (Pt := 0) (Pt' := 0) hρ ha hb 2 0
      (by simpa using hasDerivAt_const r (-ρ))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp [qAA])).congr_deriv ?_
    unfold qAAA qAAB bivarW
    have hφ1 : φ (gaussianQuantile (a + r * u)) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    have hφ2 : φ (gaussianQuantile (b + r * v)) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    field_simp [h1ρ, hφ1, hφ2]
    ring
  have hAB : HasDerivAt
      (fun x => qAB ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      (qAAB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * u +
        qABB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * v) r := by
    have h := hasDerivAt_poly_mul_bivar (P := fun _ _ => (1 : ℝ)) (Pt := 0) (Pt' := 0) hρ ha hb 1 1
      (by simpa using hasDerivAt_const r (1 : ℝ))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp [qAB])).congr_deriv ?_
    unfold qAAB qABB bivarW
    have hφ1 : φ (gaussianQuantile (a + r * u)) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    have hφ2 : φ (gaussianQuantile (b + r * v)) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    field_simp [h1ρ, hφ1, hφ2]
    ring
  have hBB : HasDerivAt
      (fun x => qBB ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      (qABB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * u +
        qBBB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) * v) r := by
    have h := hasDerivAt_poly_mul_bivar (P := fun _ _ => -ρ) (Pt := 0) (Pt' := 0) hρ ha hb 0 2
      (by simpa using hasDerivAt_const r (-ρ))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp [qBB])).congr_deriv ?_
    unfold qABB qBBB bivarW
    have hφ1 : φ (gaussianQuantile (a + r * u)) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    have hφ2 : φ (gaussianQuantile (b + r * v)) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    field_simp [h1ρ, hφ1, hφ2]
    ring
  refine (((hAA.const_mul (u ^ 2)).add (hAB.const_mul (2 * u * v))).add
    (hBB.const_mul (v ^ 2))).congr_deriv ?_
  ring

/-- Fourth derivative of `r ↦ Λ_ρ(a + r u, b + r v)`. -/
private theorem hasDerivAt_gaussianQuadrant_ray_four {ρ a b u v r : ℝ} (hρ : |ρ| < 1)
    (ha : a + r * u ∈ Ioo (0 : ℝ) 1) (hb : b + r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x =>
        u ^ 3 * qAAA ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)) +
          3 * u ^ 2 * v * qAAB ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)) +
          3 * u * v ^ 2 * qABB ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)) +
          v ^ 3 * qBBB ρ (gaussianQuantile (a + x * u)) (gaussianQuantile (b + x * v)))
      (u ^ 4 * qAAAA ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
        4 * u ^ 3 * v * qAAAB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
        6 * u ^ 2 * v ^ 2 * qAABB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
        4 * u * v ^ 3 * qABBB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v)) +
        v ^ 4 * qBBBB ρ (gaussianQuantile (a + r * u)) (gaussianQuantile (b + r * v))) r := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := (sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)).ne'
  set t : ℝ → ℝ := fun x => gaussianQuantile (a + x * u)
  set t' : ℝ → ℝ := fun x => gaussianQuantile (b + x * v)
  have ht : HasDerivAt t (u * (φ (t r))⁻¹) r := hasDerivAt_gaussianQuantile_ray ha
  have ht' : HasDerivAt t' (v * (φ (t' r))⁻¹) r := hasDerivAt_gaussianQuantile_ray hb
  have hW := hasDerivAt_bivarW_ray (ρ := ρ) ha hb
  have hW' := hasDerivAt_bivarW_swap_ray (ρ := ρ) ha hb
  have hφ1 : φ (gaussianQuantile (a + r * u)) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have hφ2 : φ (gaussianQuantile (b + r * v)) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have hAAA : HasDerivAt (fun x => qAAA ρ (t x) (t' x))
      (qAAAA ρ (t r) (t' r) * u + qAAAB ρ (t r) (t' r) * v) r := by
    have hP : HasDerivAt (fun x => -ρ * (t x + ρ * bivarW ρ (t' x) (t x)))
        ((-ρ * (1 - 2 * ρ ^ 2) / (1 - ρ ^ 2)) * (u * (φ (gaussianQuantile (a + r * u)))⁻¹) +
          (-(ρ ^ 2) / (1 - ρ ^ 2)) * (v * (φ (gaussianQuantile (b + r * v)))⁻¹)) r := by
      refine ((ht.add (hW'.const_mul ρ)).const_mul (-ρ)).congr_deriv ?_
      simp only [t]; field_simp [h1ρ, hφ1, hφ2]; ring
    have h := hasDerivAt_poly_mul_bivar (P := fun x y => -ρ * (x + ρ * bivarW ρ y x))
      hρ ha hb 3 0 hP
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp [qAAA, t, t'])).congr_deriv ?_
    simp only [t, t']
    unfold qAAAA qAAAB bivarW
    field_simp [h1ρ, hφ1, hφ2]
    ring
  have hAAB : HasDerivAt (fun x => qAAB ρ (t x) (t' x))
      (qAAAB ρ (t r) (t' r) * u + qAABB ρ (t r) (t' r) * v) r := by
    have hP : HasDerivAt (fun x => ρ * bivarW ρ (t' x) (t x))
        ((-(ρ ^ 2) / (1 - ρ ^ 2)) * (u * (φ (gaussianQuantile (a + r * u)))⁻¹) +
          (ρ / (1 - ρ ^ 2)) * (v * (φ (gaussianQuantile (b + r * v)))⁻¹)) r := by
      refine (hW'.const_mul ρ).congr_deriv ?_
      field_simp [h1ρ, hφ1, hφ2]
    have h := hasDerivAt_poly_mul_bivar (P := fun x y => ρ * bivarW ρ y x) hρ ha hb 2 1 hP
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp [qAAB, t, t'])).congr_deriv ?_
    simp only [t, t']
    unfold qAAAB qAABB bivarW
    field_simp [h1ρ, hφ1, hφ2]
    ring
  have hABB : HasDerivAt (fun x => qABB ρ (t x) (t' x))
      (qAABB ρ (t r) (t' r) * u + qABBB ρ (t r) (t' r) * v) r := by
    have hP : HasDerivAt (fun x => ρ * bivarW ρ (t x) (t' x))
        ((ρ / (1 - ρ ^ 2)) * (u * (φ (gaussianQuantile (a + r * u)))⁻¹) +
          (-(ρ ^ 2) / (1 - ρ ^ 2)) * (v * (φ (gaussianQuantile (b + r * v)))⁻¹)) r := by
      refine (hW.const_mul ρ).congr_deriv ?_
      field_simp [h1ρ, hφ1, hφ2]
    have h := hasDerivAt_poly_mul_bivar (P := fun x y => ρ * bivarW ρ x y) hρ ha hb 1 2 hP
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp [qABB, t, t'])).congr_deriv ?_
    simp only [t, t']
    unfold qAABB qABBB bivarW
    field_simp [h1ρ, hφ1, hφ2]
    ring
  have hBBB : HasDerivAt (fun x => qBBB ρ (t x) (t' x))
      (qABBB ρ (t r) (t' r) * u + qBBBB ρ (t r) (t' r) * v) r := by
    have hP : HasDerivAt (fun x => -ρ * (t' x + ρ * bivarW ρ (t x) (t' x)))
        ((-(ρ ^ 2) / (1 - ρ ^ 2)) * (u * (φ (gaussianQuantile (a + r * u)))⁻¹) +
          (-ρ * (1 - 2 * ρ ^ 2) / (1 - ρ ^ 2)) * (v * (φ (gaussianQuantile (b + r * v)))⁻¹)) r := by
      refine ((ht'.add (hW.const_mul ρ)).const_mul (-ρ)).congr_deriv ?_
      simp only [t']; field_simp [h1ρ, hφ1, hφ2]; ring
    have h := hasDerivAt_poly_mul_bivar (P := fun x y => -ρ * (y + ρ * bivarW ρ x y))
      hρ ha hb 0 3 hP
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp [qBBB, t, t'])).congr_deriv ?_
    simp only [t, t']
    unfold qABBB qBBBB bivarW
    field_simp [h1ρ, hφ1, hφ2]
    ring
  refine ((((hAAA.const_mul (u ^ 3)).add (hAAB.const_mul (3 * u ^ 2 * v))).add
    (hABB.const_mul (3 * u * v ^ 2))).add (hBBB.const_mul (v ^ 3))).congr_deriv ?_
  ring

/-! ### Uniform bounds on `S_η = [η, 1 - η]²` (Lemma 4.2) -/

private theorem abs_gaussianQuantile_le_of_mem_Icc {η a : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2)
    (ha : a ∈ Icc η (1 - η)) :
    |gaussianQuantile a| ≤ gaussianQuantile (1 - η) := by
  have hηI : η ∈ Ioo (0 : ℝ) 1 := ⟨hη0, by linarith⟩
  have h1ηI : 1 - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have haI : a ∈ Ioo (0 : ℝ) 1 := ⟨hη0.trans_le ha.1, ha.2.trans_lt (by linarith)⟩
  have hneg : gaussianQuantile η = -gaussianQuantile (1 - η) := by
    have h1 : Φ (-gaussianQuantile (1 - η)) = η := by
      rw [cdf_gaussianReal_neg one_ne_zero, cdf_gaussianQuantile h1ηI]; ring
    conv_lhs => rw [← h1]
    exact gaussianQuantile_cdf _
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← hneg]
    exact strictMonoOn_gaussianQuantile.monotoneOn hηI haI ha.1
  · exact strictMonoOn_gaussianQuantile.monotoneOn haI h1ηI ha.2

private theorem qAB_le_on_square {ρ η a b : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hb : b ∈ Icc η (1 - η)) :
    qAB ρ (gaussianQuantile a) (gaussianQuantile b) ≤
      (√(2 * π) * √(1 - ρ ^ 2) * φ (gaussianQuantile (1 - η)))⁻¹ := by
  have hρ := abs_lt_one_of_pos_lt hρ0 hρ1
  have hs := sqrt_one_sub_sq_pos hρ0 hρ1
  set t := gaussianQuantile a
  set t' := gaussianQuantile b
  set T := gaussianQuantile (1 - η)
  have hφt : 0 < φ t := gaussianPDFReal_pos 0 1 t one_ne_zero
  have hφt' : 0 < φ t' := gaussianPDFReal_pos 0 1 t' one_ne_zero
  have hφT : 0 < φ T := gaussianPDFReal_pos 0 1 T one_ne_zero
  have hge : φ T ≤ φ t' :=
    gaussianPDFReal_std_ge_of_abs_le (abs_gaussianQuantile_le_of_mem_Icc hη0 (by linarith) hb)
  unfold qAB
  calc bivariateGaussianPDF ρ t t' / (φ t * φ t')
      ≤ ((√(2 * π) * √(1 - ρ ^ 2))⁻¹ * φ t) / (φ t * φ t') :=
        div_le_div_of_nonneg_right (bivariateGaussianPDF_le_left hρ t t') (by positivity)
    _ = (√(2 * π) * √(1 - ρ ^ 2) * φ t')⁻¹ := by
        field_simp [hφt.ne', hφt'.ne', hs.ne']
    _ ≤ (√(2 * π) * √(1 - ρ ^ 2) * φ T)⁻¹ := by
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hge (by positivity))

/-- Elementary polynomial prefactor bounds for the fourth partials on `|t|, |t'| ≤ T` (`T > 1`). -/
private theorem abs_fourth_poly_bounds {ρ T x y : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hT1 : 1 < T) (hx : |x| ≤ T) (hy : |y| ≤ T) :
    |-ρ * ((2 * x + ρ * bivarW ρ y x) * (x + ρ * bivarW ρ y x) +
        (1 - 2 * ρ ^ 2) / (1 - ρ ^ 2))| ≤ 6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 ∧
      |ρ * bivarW ρ y x * (x + ρ * bivarW ρ y x) - ρ ^ 2 / (1 - ρ ^ 2)| ≤
        6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 ∧
      |ρ ^ 2 * bivarW ρ x y * bivarW ρ y x + ρ / (1 - ρ ^ 2)| ≤
        6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1ρ_le : 1 - ρ ^ 2 ≤ 1 := by nlinarith
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hT2 : 1 < T ^ 2 := by nlinarith
  have hw_bound : ∀ u v : ℝ, |u| ≤ T → |v| ≤ T →
      |bivarW ρ u v| ≤ (1 + ρ) * T / (1 - ρ ^ 2) := by
    intro u v hu hv
    unfold bivarW
    rw [abs_div, abs_of_pos h1ρ]
    refine div_le_div_of_nonneg_right ?_ h1ρ.le
    calc |u - ρ * v| ≤ |u| + |ρ * v| := abs_sub _ _
      _ = |u| + ρ * |v| := by rw [abs_mul, abs_of_pos hρ0]
      _ ≤ T + ρ * T := by nlinarith
      _ = (1 + ρ) * T := by ring
  have hshift : |x + ρ * bivarW ρ y x| ≤ (1 + ρ) * T / (1 - ρ ^ 2) := by
    have heq : x + ρ * bivarW ρ y x = ((1 - 2 * ρ ^ 2) * x + ρ * y) / (1 - ρ ^ 2) := by
      unfold bivarW; field_simp [h1ρ.ne']; ring
    rw [heq, abs_div, abs_of_pos h1ρ]
    refine div_le_div_of_nonneg_right ?_ h1ρ.le
    have h12 : |1 - 2 * ρ ^ 2| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    calc |(1 - 2 * ρ ^ 2) * x + ρ * y|
        ≤ |(1 - 2 * ρ ^ 2) * x| + |ρ * y| := abs_add_le _ _
      _ = |1 - 2 * ρ ^ 2| * |x| + ρ * |y| := by rw [abs_mul, abs_mul, abs_of_pos hρ0]
      _ ≤ 1 * T + ρ * T := by nlinarith [abs_nonneg x]
      _ = (1 + ρ) * T := by ring
  have h2shift : |2 * x + ρ * bivarW ρ y x| ≤ (9 / 4) * T / (1 - ρ ^ 2) := by
    have heq : 2 * x + ρ * bivarW ρ y x = x + (x + ρ * bivarW ρ y x) := by ring
    rw [heq]
    calc |x + (x + ρ * bivarW ρ y x)|
        ≤ |x| + |x + ρ * bivarW ρ y x| := abs_add_le _ _
      _ ≤ T + (1 + ρ) * T / (1 - ρ ^ 2) := add_le_add hx hshift
      _ = (2 + ρ - ρ ^ 2) * T / (1 - ρ ^ 2) := by field_simp [h1ρ.ne']; ring
      _ ≤ (9 / 4) * T / (1 - ρ ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (ρ - 1 / 2)]) h1ρ.le
  have hwyx := hw_bound y x hy hx
  have hwxy := hw_bound x y hx hy
  have hden_le (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
      c / (1 - ρ ^ 2) ≤ T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
    rw [div_le_div_iff₀ h1ρ (sq_pos_of_pos h1ρ)]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_neg, abs_of_pos hρ0]
    have h12 : |1 - 2 * ρ ^ 2| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have ht1 : |(2 * x + ρ * bivarW ρ y x) * (x + ρ * bivarW ρ y x)| ≤
        (9 / 4) * (1 + ρ) * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul h2shift hshift (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [h1ρ.ne'])
    have ht2 : |(1 - 2 * ρ ^ 2) / (1 - ρ ^ 2)| ≤ T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
      rw [abs_div, abs_of_pos h1ρ]; exact hden_le _ (abs_nonneg _) h12
    have hsum : |(2 * x + ρ * bivarW ρ y x) * (x + ρ * bivarW ρ y x) +
        (1 - 2 * ρ ^ 2) / (1 - ρ ^ 2)| ≤ 6 * T ^ 2 / (1 - ρ ^ 2) ^ 2 :=
      ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans
        ((show _ = ((9 / 4) * (1 + ρ) + 1) * T ^ 2 / (1 - ρ ^ 2) ^ 2 by ring).trans_le
          (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg T]) (sq_nonneg _)))
    exact (mul_le_mul_of_nonneg_left hsum hρ0.le).trans_eq (by ring)
  · have ht1 : |ρ * bivarW ρ y x * (x + ρ * bivarW ρ y x)| ≤
        ρ * (1 + ρ) ^ 2 * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hρ0]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hwyx hρ0.le) hshift
        (abs_nonneg _) (by positivity)).trans_eq (by field_simp [h1ρ.ne'])
    have ht2 : |ρ ^ 2 / (1 - ρ ^ 2)| ≤ ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
      rw [abs_of_pos (div_pos (sq_pos_of_pos hρ0) h1ρ),
        show ρ ^ 2 / (1 - ρ ^ 2) = ρ * (ρ / (1 - ρ ^ 2)) by ring]
      exact (mul_le_mul_of_nonneg_left (hden_le ρ hρ0.le hρ1.le) hρ0.le).trans_eq (by ring)
    refine ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans ?_
    rw [show ρ * (1 + ρ) ^ 2 * T ^ 2 / (1 - ρ ^ 2) ^ 2 + ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 =
        ((1 + ρ) ^ 2 + 1) * (ρ * T ^ 2) / (1 - ρ ^ 2) ^ 2 by ring]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith : (1 + ρ) ^ 2 + 1 ≤ 6) (by positivity))
      (sq_nonneg _)).trans_eq (by ring)
  · have ht1 : |ρ ^ 2 * bivarW ρ x y * bivarW ρ y x| ≤
        ρ ^ 2 * (1 + ρ) ^ 2 * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hρ0)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hwxy (sq_nonneg ρ)) hwyx
        (abs_nonneg _) (by positivity)).trans_eq (by field_simp [h1ρ.ne'])
    have ht2 : |ρ / (1 - ρ ^ 2)| ≤ ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
      rw [abs_of_pos (div_pos hρ0 h1ρ),
        show ρ / (1 - ρ ^ 2) = ρ * (1 / (1 - ρ ^ 2)) by ring]
      exact (mul_le_mul_of_nonneg_left (hden_le 1 zero_le_one le_rfl) hρ0.le).trans_eq (by ring)
    refine ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans ?_
    rw [show ρ ^ 2 * (1 + ρ) ^ 2 * T ^ 2 / (1 - ρ ^ 2) ^ 2 + ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 =
        (ρ * (1 + ρ) ^ 2 + 1) * (ρ * T ^ 2) / (1 - ρ ^ 2) ^ 2 by ring]
    have h1 : (1 + ρ) ^ 2 ≤ 4 := by nlinarith
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith : ρ * (1 + ρ) ^ 2 + 1 ≤ 6) (by positivity))
      (sq_nonneg _)).trans_eq (by ring)

/-- Uniform bound on all five fourth partial derivatives on `S_η = [η, 1 - η]²`:
each is bounded by `6 ρ T² / (√(2π) s⁵ φ(T)³) < 6 ρ / (√(2π) s⁵ η³)`. -/
private theorem abs_fourth_partials_le_on_square {ρ η t t' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (ht : |t| ≤ gaussianQuantile (1 - η)) (ht' : |t'| ≤ gaussianQuantile (1 - η)) :
    let M4 := 6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)
    |qAAAA ρ t t'| ≤ M4 ∧ |qAAAB ρ t t'| ≤ M4 ∧ |qAABB ρ t t'| ≤ M4 ∧
      |qABBB ρ t t'| ≤ M4 ∧ |qBBBB ρ t t'| ≤ M4 := by
  intro M4
  have hρ := abs_lt_one_of_pos_lt hρ0 hρ1
  have hs := sqrt_one_sub_sq_pos hρ0 hρ1
  have hs2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := sq_sqrt (by nlinarith)
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  set T := gaussianQuantile (1 - η)
  have hT1 : 1 < T := one_lt_gaussianQuantile_one_sub hη0 hη8
  have hφT : 0 < φ T := gaussianPDFReal_pos 0 1 T one_ne_zero
  have hφt : φ T ≤ φ t := gaussianPDFReal_std_ge_of_abs_le ht
  have hφt' : φ T ≤ φ t' := gaussianPDFReal_std_ge_of_abs_le ht'
  have hTη : T * η < φ T := mul_lt_gaussianPDFReal_gaussianQuantile_one_sub hη0 hη8
  have hcancel : T ^ 2 / φ T ^ 3 < 1 / η ^ 3 := by
    have h1 : (T * η) ^ 3 < φ T ^ 3 := pow_lt_pow_left₀ hTη (by positivity) (by norm_num)
    rw [div_lt_div_iff₀ (pow_pos hφT 3) (pow_pos hη0 3)]
    have h2 : T ^ 2 * η ^ 3 < T ^ 3 * η ^ 3 := by
      have hT2 : 0 < T ^ 2 := sq_pos_of_pos (zero_lt_one.trans hT1)
      have : T ^ 2 < T ^ 3 := by nlinarith
      exact mul_lt_mul_of_pos_right this (pow_pos hη0 3)
    have h3 : (T * η) ^ 3 = T ^ 3 * η ^ 3 := by ring
    linarith
  have hbase_step : (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ *
      (6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2) ≤ M4 := by
    have h5 : √(1 - ρ ^ 2) ^ 5 = √(1 - ρ ^ 2) * (1 - ρ ^ 2) ^ 2 := by
      calc √(1 - ρ ^ 2) ^ 5 = √(1 - ρ ^ 2) * (√(1 - ρ ^ 2) ^ 2) ^ 2 := by ring
        _ = √(1 - ρ ^ 2) * (1 - ρ ^ 2) ^ 2 := by rw [hs2]
    have heq : (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ * (6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2) =
        (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5)) * (T ^ 2 / φ T ^ 3) := by
      rw [h5]; field_simp [hs.ne', h1ρ.ne', hφT.ne']
    have heq2 : M4 = (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5)) * (1 / η ^ 3) := by
      simp only [M4]; field_simp [hs.ne', hη0.ne']
    rw [heq, heq2]
    exact mul_le_mul_of_nonneg_left hcancel.le (by positivity)
  have hq_ratio : ∀ j k : ℕ, j + k = 4 →
      bivariateGaussianPDF ρ t t' / (φ t ^ j * φ t' ^ k) ≤
        (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ := by
    intro j k hjk
    have hφt_pos : 0 < φ t := hφT.trans_le hφt
    have hφt'_pos : 0 < φ t' := hφT.trans_le hφt'
    cases j with
    | zero =>
      have hk : k = 4 := by omega
      subst hk
      calc bivariateGaussianPDF ρ t t' / (φ t ^ 0 * φ t' ^ 4)
          ≤ ((√(2 * π) * √(1 - ρ ^ 2))⁻¹ * φ t') / (1 * φ t' ^ 4) := by
            rw [pow_zero]
            exact div_le_div_of_nonneg_right (bivariateGaussianPDF_le_right hρ t t') (by positivity)
        _ = (√(2 * π) * √(1 - ρ ^ 2) * φ t' ^ 3)⁻¹ := by field_simp [hφt'_pos.ne', hs.ne']
        _ ≤ (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ :=
            inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hφT.le hφt' 3) (by positivity))
    | succ j =>
      have hjk' : j + k = 3 := by omega
      calc bivariateGaussianPDF ρ t t' / (φ t ^ (j + 1) * φ t' ^ k)
          ≤ ((√(2 * π) * √(1 - ρ ^ 2))⁻¹ * φ t) / (φ t ^ (j + 1) * φ t' ^ k) :=
            div_le_div_of_nonneg_right (bivariateGaussianPDF_le_left hρ t t') (by positivity)
        _ = (√(2 * π) * √(1 - ρ ^ 2) * (φ t ^ j * φ t' ^ k))⁻¹ := by
            have h1 : φ t ^ j ≠ 0 := pow_ne_zero j hφt_pos.ne'
            have h2 : φ t' ^ k ≠ 0 := pow_ne_zero k hφt'_pos.ne'
            have h3 : φ t ^ (j + 1) = φ t * φ t ^ j := pow_succ' (φ t) j
            rw [h3]
            field_simp [hφt_pos.ne', h1, h2, hs.ne']
        _ ≤ (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ := by
            refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
            calc φ T ^ 3 = φ T ^ j * φ T ^ k := by rw [← pow_add, hjk']
              _ ≤ φ t ^ j * φ t' ^ k :=
                  mul_le_mul (pow_le_pow_left₀ hφT.le hφt j) (pow_le_pow_left₀ hφT.le hφt' k)
                    (pow_nonneg hφT.le k) (pow_nonneg hφt_pos.le j)
  have hpb1 := abs_fourth_poly_bounds hρ0 hρ1 hT1 ht ht'
  have hpb2 := abs_fourth_poly_bounds hρ0 hρ1 hT1 ht' ht
  have hcomb : ∀ (P : ℝ) (j k : ℕ), j + k = 4 →
      |P| ≤ 6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 →
      |P * bivariateGaussianPDF ρ t t' / (φ t ^ j * φ t' ^ k)| ≤ M4 := by
    intro P j k hjk hP
    have hq_pos : 0 < bivariateGaussianPDF ρ t t' / (φ t ^ j * φ t' ^ k) :=
      div_pos (bivariateGaussianPDF_pos hρ t t')
        (mul_pos (pow_pos (gaussianPDFReal_pos 0 1 t one_ne_zero) j)
          (pow_pos (gaussianPDFReal_pos 0 1 t' one_ne_zero) k))
    rw [mul_div_assoc, abs_mul, abs_of_pos hq_pos]
    calc |P| * (bivariateGaussianPDF ρ t t' / (φ t ^ j * φ t' ^ k))
        ≤ (6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2) * (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ :=
          mul_le_mul hP (hq_ratio j k hjk) hq_pos.le (by positivity)
      _ = (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ * (6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2) :=
          mul_comm _ _
      _ ≤ M4 := hbase_step
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [qAAAA, pow_zero, mul_one] using hcomb _ 4 0 rfl hpb1.1
  · simpa only [qAAAB, pow_one] using hcomb _ 3 1 rfl hpb1.2.1
  · exact hcomb _ 2 2 rfl hpb1.2.2
  · simpa only [qABBB, pow_one] using hcomb _ 1 3 rfl hpb2.2.1
  · simpa only [qBBBB, pow_zero, one_mul] using hcomb _ 0 4 rfl hpb2.1

/-! ### Elementary 2nd- and 4th-order monotonicity helpers -/

/-- If `f(0) = 0` and `f' ≤ 0` on `[0, L]`, then `f ≤ 0` on `[0, L]`. -/
private theorem nonpos_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf0 : f 0 = 0)
    (hd : ∀ r ∈ Icc 0 L, HasDerivAt f (f' r) r) (hnonpos : ∀ r ∈ Icc 0 L, f' r ≤ 0) :
    ∀ r ∈ Icc 0 L, f r ≤ 0 := fun r hr => by
  have hanti : AntitoneOn f (Icc 0 L) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 L)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd x (interior_subset hx)).deriv]; exact hnonpos x (interior_subset hx))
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
      ((hasDerivAt_pow 4 r).const_mul (K / 24))).congr_deriv (by simp only [D1]; ring)
  have hD2 : ∀ r ∈ Icc 0 L, HasDerivAt D1 (D2 r) r := fun r hr =>
    (((h2 r hr).sub ((hasDerivAt_id r).const_mul (g'' 0))).sub
      ((hasDerivAt_pow 3 r).const_mul (K / 6))).congr_deriv (by simp only [D2]; ring)
  have hD3 : ∀ r ∈ Icc 0 L, HasDerivAt D2 (D3 r) r := fun r hr =>
    (((h3 r hr).sub_const (g'' 0)).sub
      ((hasDerivAt_pow 2 r).const_mul (K / 2))).congr_deriv (by simp only [D3]; ring)
  have hD4 : ∀ r ∈ Icc 0 L, HasDerivAt D3 (D4 r) r := fun r hr =>
    ((h4 r hr).sub ((hasDerivAt_id r).const_mul K)).congr_deriv (by simp only [D4]; ring)
  have hD3_le : ∀ r ∈ Icc 0 L, D3 r ≤ 0 :=
    nonpos_of_hasDerivAt_nonpos hL (by simp [D3, hg'''0]) hD4
      fun x hx => sub_nonpos.2 (hK x hx)
  have hD2_le : ∀ r ∈ Icc 0 L, D2 r ≤ 0 :=
    nonpos_of_hasDerivAt_nonpos hL (by simp [D2]) hD3 hD3_le
  have hD_le := le_zero_of_second_deriv_nonpos hL (by simp [D, hg0]) (by simp [D1, hg'0])
    hD1 hD2 hD2_le
  change g L - g'' 0 / 2 * L ^ 2 - K / 24 * L ^ 4 ≤ 0 at hD_le
  linarith

/-! ### The 2-point discrete Borell defect and Theorem 5 -/

/-- The **2-point discrete Borell defect** at `(a, b)` with step `(u, v)`:
`Δ_ρ(a, b; u, v) = 𝔼_{(x, y) ~_ρ} [Λ_ρ(a + u x, b + v y)] - Λ_ρ(a, b)`. -/
@[expose] noncomputable def twoPointBorellDefect (ρ a b u v : ℝ) : ℝ :=
  ((1 + ρ) / 4) * (gaussianQuadrant ρ (a + u) (b + v) + gaussianQuadrant ρ (a - u) (b - v)) +
    ((1 - ρ) / 4) * (gaussianQuadrant ρ (a + u) (b - v) + gaussianQuadrant ρ (a - u) (b + v)) -
    gaussianQuadrant ρ a b

theorem twoPointBorellDefect_neg_neg (ρ a b u v : ℝ) :
    twoPointBorellDefect ρ a b (-u) (-v) = twoPointBorellDefect ρ a b u v := by
  unfold twoPointBorellDefect
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem twoPointBorellDefect_comm {ρ : ℝ} (hρ : |ρ| ≤ 1) (a b u v : ℝ) :
    twoPointBorellDefect ρ b a v u = twoPointBorellDefect ρ a b u v := by
  unfold twoPointBorellDefect
  rw [gaussianQuadrant_comm hρ (b + v) (a + u), gaussianQuadrant_comm hρ (b - v) (a - u),
    gaussianQuadrant_comm hρ (b + v) (a - u), gaussianQuadrant_comm hρ (b - v) (a + u),
    gaussianQuadrant_comm hρ b a]
  ring

theorem twoPointBorellDefect_zero (ρ a b : ℝ) :
    twoPointBorellDefect ρ a b 0 0 = 0 := by
  unfold twoPointBorellDefect
  simp only [add_zero, sub_zero]
  ring

/-- Helper packaging the 1st through 4th derivatives of `r ↦ Δ_ρ(a, b; r u, r v)`. -/
private noncomputable def defectD1 (ρ a b u v r : ℝ) : ℝ :=
  let s := √(1 - ρ ^ 2)
  let d1 (su sv : ℝ) : ℝ :=
    (su * u) * Φ ((gaussianQuantile (b + r * (sv * v)) -
        ρ * gaussianQuantile (a + r * (su * u))) / s) +
      (sv * v) * Φ ((gaussianQuantile (a + r * (su * u)) -
        ρ * gaussianQuantile (b + r * (sv * v))) / s)
  ((1 + ρ) / 4) * (d1 1 1 + d1 (-1) (-1)) + ((1 - ρ) / 4) * (d1 1 (-1) + d1 (-1) 1)

private noncomputable def defectD2 (ρ a b u v r : ℝ) : ℝ :=
  let d2 (su sv : ℝ) : ℝ :=
    let ta := gaussianQuantile (a + r * (su * u))
    let tb := gaussianQuantile (b + r * (sv * v))
    (su * u) ^ 2 * qAA ρ ta tb + 2 * (su * u) * (sv * v) * qAB ρ ta tb +
      (sv * v) ^ 2 * qBB ρ ta tb
  ((1 + ρ) / 4) * (d2 1 1 + d2 (-1) (-1)) + ((1 - ρ) / 4) * (d2 1 (-1) + d2 (-1) 1)

private noncomputable def defectD3 (ρ a b u v r : ℝ) : ℝ :=
  let d3 (su sv : ℝ) : ℝ :=
    let ta := gaussianQuantile (a + r * (su * u))
    let tb := gaussianQuantile (b + r * (sv * v))
    (su * u) ^ 3 * qAAA ρ ta tb + 3 * (su * u) ^ 2 * (sv * v) * qAAB ρ ta tb +
      3 * (su * u) * (sv * v) ^ 2 * qABB ρ ta tb + (sv * v) ^ 3 * qBBB ρ ta tb
  ((1 + ρ) / 4) * (d3 1 1 + d3 (-1) (-1)) + ((1 - ρ) / 4) * (d3 1 (-1) + d3 (-1) 1)

private noncomputable def defectD4 (ρ a b u v r : ℝ) : ℝ :=
  let d4 (su sv : ℝ) : ℝ :=
    let ta := gaussianQuantile (a + r * (su * u))
    let tb := gaussianQuantile (b + r * (sv * v))
    (su * u) ^ 4 * qAAAA ρ ta tb + 4 * (su * u) ^ 3 * (sv * v) * qAAAB ρ ta tb +
      6 * (su * u) ^ 2 * (sv * v) ^ 2 * qAABB ρ ta tb +
      4 * (su * u) * (sv * v) ^ 3 * qABBB ρ ta tb + (sv * v) ^ 4 * qBBBB ρ ta tb
  ((1 + ρ) / 4) * (d4 1 1 + d4 (-1) (-1)) + ((1 - ρ) / 4) * (d4 1 (-1) + d4 (-1) 1)

private theorem defectD1_zero (ρ a b u v : ℝ) : defectD1 ρ a b u v 0 = 0 := by
  unfold defectD1
  simp only [zero_mul, add_zero]
  ring

private theorem defectD2_zero (ρ a b u v : ℝ) :
    defectD2 ρ a b u v 0 =
      u ^ 2 * qAA ρ (gaussianQuantile a) (gaussianQuantile b) +
        2 * ρ * u * v * qAB ρ (gaussianQuantile a) (gaussianQuantile b) +
        v ^ 2 * qBB ρ (gaussianQuantile a) (gaussianQuantile b) := by
  unfold defectD2
  simp only [zero_mul, add_zero]
  ring

private theorem defectD2_zero_nonpos {ρ a b u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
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

private theorem defectD3_zero (ρ a b u v : ℝ) : defectD3 ρ a b u v 0 = 0 := by
  unfold defectD3
  simp only [zero_mul, add_zero]
  ring

private theorem defectD4_zero (ρ a b u v : ℝ) :
    defectD4 ρ a b u v 0 =
      u ^ 4 * qAAAA ρ (gaussianQuantile a) (gaussianQuantile b) +
        4 * ρ * u ^ 3 * v * qAAAB ρ (gaussianQuantile a) (gaussianQuantile b) +
        6 * u ^ 2 * v ^ 2 * qAABB ρ (gaussianQuantile a) (gaussianQuantile b) +
        4 * ρ * u * v ^ 3 * qABBB ρ (gaussianQuantile a) (gaussianQuantile b) +
        v ^ 4 * qBBBB ρ (gaussianQuantile a) (gaussianQuantile b) := by
  unfold defectD4
  simp only [zero_mul, add_zero]
  ring

private theorem hasDerivAt_defect_comb {ρ a b u v r : ℝ}
    {F : ℝ → ℝ → ℝ → ℝ} {F' : ℝ → ℝ → ℝ}
    (hap : a + r * u ∈ Ioo (0 : ℝ) 1) (ham : a - r * u ∈ Ioo (0 : ℝ) 1)
    (hbp : b + r * v ∈ Ioo (0 : ℝ) 1) (hbm : b - r * v ∈ Ioo (0 : ℝ) 1)
    (hray : ∀ u' v', a + r * u' ∈ Ioo (0 : ℝ) 1 → b + r * v' ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (F u' v') (F' u' v') r) :
    HasDerivAt
      (fun x => ((1 + ρ) / 4) * (F (1 * u) (1 * v) x + F (-1 * u) (-1 * v) x) +
        ((1 - ρ) / 4) * (F (1 * u) (-1 * v) x + F (-1 * u) (1 * v) x))
      (((1 + ρ) / 4) * (F' (1 * u) (1 * v) + F' (-1 * u) (-1 * v)) +
        ((1 - ρ) / 4) * (F' (1 * u) (-1 * v) + F' (-1 * u) (1 * v))) r := by
  have hap' : a + r * (1 * u) ∈ Ioo (0 : ℝ) 1 := by simpa using hap
  have ham' : a + r * (-1 * u) ∈ Ioo (0 : ℝ) 1 := by simpa [← sub_eq_add_neg] using ham
  have hbp' : b + r * (1 * v) ∈ Ioo (0 : ℝ) 1 := by simpa using hbp
  have hbm' : b + r * (-1 * v) ∈ Ioo (0 : ℝ) 1 := by simpa [← sub_eq_add_neg] using hbm
  exact (((hray _ _ hap' hbp').add (hray _ _ ham' hbm')).const_mul ((1 + ρ) / 4)).add
    (((hray _ _ hap' hbm').add (hray _ _ ham' hbp')).const_mul ((1 - ρ) / 4))

private theorem hasDerivAt_defect_one {ρ a b u v r : ℝ} (hρ : |ρ| < 1)
    (hap : a + r * u ∈ Ioo (0 : ℝ) 1) (ham : a - r * u ∈ Ioo (0 : ℝ) 1)
    (hbp : b + r * v ∈ Ioo (0 : ℝ) 1) (hbm : b - r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => twoPointBorellDefect ρ a b (x * u) (x * v))
      (defectD1 ρ a b u v r) r := by
  have hcomb := (hasDerivAt_defect_comb (ρ := ρ) hap ham hbp hbm
    (fun _ _ ha hb => hasDerivAt_gaussianQuadrant_ray_one hρ ha hb)).sub_const
    (gaussianQuadrant ρ a b)
  refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  dsimp only [twoPointBorellDefect]
  have ha1 : a + x * (1 * u) = a + x * u := by ring
  have ha2 : a + x * (-1 * u) = a - x * u := by ring
  have hb1 : b + x * (1 * v) = b + x * v := by ring
  have hb2 : b + x * (-1 * v) = b - x * v := by ring
  rw [ha1, ha2, hb1, hb2]

private theorem hasDerivAt_defect_two {ρ a b u v r : ℝ} (hρ : |ρ| < 1)
    (hap : a + r * u ∈ Ioo (0 : ℝ) 1) (ham : a - r * u ∈ Ioo (0 : ℝ) 1)
    (hbp : b + r * v ∈ Ioo (0 : ℝ) 1) (hbm : b - r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (defectD1 ρ a b u v) (defectD2 ρ a b u v r) r := by
  have h := hasDerivAt_defect_comb (ρ := ρ) hap ham hbp hbm
    (fun _ _ ha hb => hasDerivAt_gaussianQuadrant_ray_two hρ ha hb)
  exact h

private theorem hasDerivAt_defect_three {ρ a b u v r : ℝ} (hρ : |ρ| < 1)
    (hap : a + r * u ∈ Ioo (0 : ℝ) 1) (ham : a - r * u ∈ Ioo (0 : ℝ) 1)
    (hbp : b + r * v ∈ Ioo (0 : ℝ) 1) (hbm : b - r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (defectD2 ρ a b u v) (defectD3 ρ a b u v r) r := by
  have h := hasDerivAt_defect_comb (ρ := ρ) hap ham hbp hbm
    (fun _ _ ha hb => hasDerivAt_gaussianQuadrant_ray_three hρ ha hb)
  exact h

private theorem hasDerivAt_defect_four {ρ a b u v r : ℝ} (hρ : |ρ| < 1)
    (hap : a + r * u ∈ Ioo (0 : ℝ) 1) (ham : a - r * u ∈ Ioo (0 : ℝ) 1)
    (hbp : b + r * v ∈ Ioo (0 : ℝ) 1) (hbm : b - r * v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (defectD3 ρ a b u v) (defectD4 ρ a b u v r) r := by
  have h := hasDerivAt_defect_comb (ρ := ρ) hap ham hbp hbm
    (fun _ _ ha hb => hasDerivAt_gaussianQuadrant_ray_four hρ ha hb)
  exact h

/-- **Exact 4th-order Borell defect coefficient** along the `ρ`-Hessian null direction
`(u, v) = (r φ(t), r φ(t'))`:
`C₄(t, t'; ρ) = (ρ / 24) ψ_ρ(t, t') [4 - ((1 - ρ)/(1 + ρ))(t + t')² - ((1 + ρ)/(1 - ρ))(t - t')²]`.
-/
@[expose] noncomputable def fourthOrderBorellCoeff (ρ t t' : ℝ) : ℝ :=
  (ρ / 24) * bivariateGaussianPDF ρ t t' *
    (4 - (1 - ρ) / (1 + ρ) * (t + t') ^ 2 - (1 + ρ) / (1 - ρ) * (t - t') ^ 2)

/-- Exact algebraic cancellation of `defectD4` at `r = 0` along `(φ(t), φ(t'))`. -/
private theorem defectD4_zero_null_dir {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (t t' : ℝ) :
    defectD4 ρ (Φ t) (Φ t') (φ t) (φ t') 0 = 24 * fourthOrderBorellCoeff ρ t t' := by
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  have h1pρ : 1 + ρ ≠ 0 := by linarith
  have h1ρ2 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have hφ1 : φ t ≠ 0 := (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
  have hφ2 : φ t' ≠ 0 := (gaussianPDFReal_pos 0 1 t' one_ne_zero).ne'
  rw [defectD4_zero, gaussianQuantile_cdf, gaussianQuantile_cdf]
  unfold qAAAA qAAAB qAABB qABBB qBBBB bivarW fourthOrderBorellCoeff
  field_simp [h1ρ, h1pρ, h1ρ2, hφ1, hφ2]
  ring

private theorem defectD2_zero_null_dir (ρ t t' : ℝ) :
    defectD2 ρ (Φ t) (Φ t') (φ t) (φ t') 0 = 0 := by
  have hφ1 : φ t ≠ 0 := (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
  have hφ2 : φ t' ≠ 0 := (gaussianPDFReal_pos 0 1 t' one_ne_zero).ne'
  rw [defectD2_zero, gaussianQuantile_cdf, gaussianQuantile_cdf]
  unfold qAA qAB qBB
  field_simp [hφ1, hφ2]
  ring

private theorem continuousAt_defectD4_zero {ρ a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (u v : ℝ) :
    ContinuousAt (defectD4 ρ a b u v) 0 := by
  have hbranch : ∀ su sv : ℝ, ContinuousAt
      (fun x =>
        let ta := gaussianQuantile (a + x * (su * u))
        let tb := gaussianQuantile (b + x * (sv * v))
        (su * u) ^ 4 * qAAAA ρ ta tb + 4 * (su * u) ^ 3 * (sv * v) * qAAAB ρ ta tb +
          6 * (su * u) ^ 2 * (sv * v) ^ 2 * qAABB ρ ta tb +
          4 * (su * u) * (sv * v) ^ 3 * qABBB ρ ta tb + (sv * v) ^ 4 * qBBBB ρ ta tb) 0 := by
    intro su sv
    have hta : ContinuousAt (fun x => gaussianQuantile (a + x * (su * u))) 0 :=
      (continuousAt_gaussianQuantile (by simpa using ha)).comp
        (by fun_prop : ContinuousAt (fun x : ℝ => a + x * (su * u)) 0)
    have htb : ContinuousAt (fun x => gaussianQuantile (b + x * (sv * v))) 0 :=
      (continuousAt_gaussianQuantile (by simpa using hb)).comp
        (by fun_prop : ContinuousAt (fun x : ℝ => b + x * (sv * v)) 0)
    have hφa : ContinuousAt (fun x => φ (gaussianQuantile (a + x * (su * u)))) 0 :=
      (continuous_gaussianPDFReal 0 1).continuousAt.comp hta
    have hφb : ContinuousAt (fun x => φ (gaussianQuantile (b + x * (sv * v)))) 0 :=
      (continuous_gaussianPDFReal 0 1).continuousAt.comp htb
    have hφa_ne : φ (gaussianQuantile (a + 0 * (su * u))) ≠ 0 :=
      (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    have hφb_ne : φ (gaussianQuantile (b + 0 * (sv * v))) ≠ 0 :=
      (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    have hwa : ContinuousAt (fun x => bivarW ρ (gaussianQuantile (a + x * (su * u)))
        (gaussianQuantile (b + x * (sv * v)))) 0 :=
      (hta.sub (continuousAt_const.mul htb)).div_const _
    have hwb : ContinuousAt (fun x => bivarW ρ (gaussianQuantile (b + x * (sv * v)))
        (gaussianQuantile (a + x * (su * u)))) 0 :=
      (htb.sub (continuousAt_const.mul hta)).div_const _
    have hq : ContinuousAt (fun x => bivariateGaussianPDF ρ
        (gaussianQuantile (a + x * (su * u))) (gaussianQuantile (b + x * (sv * v)))) 0 := by
      unfold bivariateGaussianPDF
      have hexp_arg : ContinuousAt
          (fun x => -(gaussianQuantile (a + x * (su * u)) ^ 2 -
            2 * ρ * gaussianQuantile (a + x * (su * u)) * gaussianQuantile (b + x * (sv * v)) +
            gaussianQuantile (b + x * (sv * v)) ^ 2) / (2 * (1 - ρ ^ 2))) 0 :=
        ((((hta.pow 2).sub ((continuousAt_const.mul hta).mul htb)).add (htb.pow 2)).neg.div_const _)
      exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp hexp_arg)
    have h1 : ContinuousAt (fun x => qAAAA ρ (gaussianQuantile (a + x * (su * u)))
        (gaussianQuantile (b + x * (sv * v)))) 0 := by
      unfold qAAAA
      exact (((continuousAt_const.mul ((((continuousAt_const.mul hta).add
        (continuousAt_const.mul hwb)).mul (hta.add (continuousAt_const.mul hwb))).add
        continuousAt_const)).mul hq).div (hφa.pow 4) (pow_ne_zero 4 hφa_ne))
    have h2 : ContinuousAt (fun x => qAAAB ρ (gaussianQuantile (a + x * (su * u)))
        (gaussianQuantile (b + x * (sv * v)))) 0 := by
      unfold qAAAB
      exact (((((continuousAt_const.mul hwb).mul (hta.add (continuousAt_const.mul hwb))).sub
        continuousAt_const).mul hq).div ((hφa.pow 3).mul hφb)
        (mul_ne_zero (pow_ne_zero 3 hφa_ne) hφb_ne))
    have h3 : ContinuousAt (fun x => qAABB ρ (gaussianQuantile (a + x * (su * u)))
        (gaussianQuantile (b + x * (sv * v)))) 0 := by
      unfold qAABB
      exact (((((continuousAt_const.mul hwa).mul hwb).add continuousAt_const).mul hq).div
        ((hφa.pow 2).mul (hφb.pow 2))
        (mul_ne_zero (pow_ne_zero 2 hφa_ne) (pow_ne_zero 2 hφb_ne)))
    have h4 : ContinuousAt (fun x => qABBB ρ (gaussianQuantile (a + x * (su * u)))
        (gaussianQuantile (b + x * (sv * v)))) 0 := by
      unfold qABBB
      exact (((((continuousAt_const.mul hwa).mul (htb.add (continuousAt_const.mul hwa))).sub
        continuousAt_const).mul hq).div (hφa.mul (hφb.pow 3))
        (mul_ne_zero hφa_ne (pow_ne_zero 3 hφb_ne)))
    have h5 : ContinuousAt (fun x => qBBBB ρ (gaussianQuantile (a + x * (su * u)))
        (gaussianQuantile (b + x * (sv * v)))) 0 := by
      unfold qBBBB
      exact (((continuousAt_const.mul ((((continuousAt_const.mul htb).add
        (continuousAt_const.mul hwa)).mul (htb.add (continuousAt_const.mul hwa))).add
        continuousAt_const)).mul hq).div (hφb.pow 4) (pow_ne_zero 4 hφb_ne))
    exact (((((continuousAt_const.mul h1).add (continuousAt_const.mul h2)).add
      (continuousAt_const.mul h3)).add (continuousAt_const.mul h4)).add
      (continuousAt_const.mul h5))
  unfold defectD4
  exact (continuousAt_const.mul ((hbranch 1 1).add (hbranch (-1) (-1)))).add
    (continuousAt_const.mul ((hbranch 1 (-1)).add (hbranch (-1) 1)))

/-- Fourth-order Taylor upper/lower bound for `twoPointBorellDefect` along a ray `[0, L]` whose
four corners stay in `(0, 1)`. -/
private theorem twoPointBorellDefect_ray_taylor_le {ρ a b u v L K : ℝ} (hρ : |ρ| < 1)
    (hL : 0 ≤ L) (s : ℝ)
    (hmem : ∀ x ∈ Icc 0 L,
      a + x * u ∈ Ioo (0 : ℝ) 1 ∧ a - x * u ∈ Ioo (0 : ℝ) 1 ∧
        b + x * v ∈ Ioo (0 : ℝ) 1 ∧ b - x * v ∈ Ioo (0 : ℝ) 1)
    (hd4 : ∀ x ∈ Icc 0 L, s * defectD4 ρ a b u v x ≤ K) :
    s * twoPointBorellDefect ρ a b (L * u) (L * v) ≤
      (s * defectD2 ρ a b u v 0) * L ^ 2 / 2 + K * L ^ 4 / 24 :=
  le_of_fourth_deriv_le (g := fun x => s * twoPointBorellDefect ρ a b (x * u) (x * v))
    (g' := fun x => s * defectD1 ρ a b u v x) (g'' := fun x => s * defectD2 ρ a b u v x)
    (g''' := fun x => s * defectD3 ρ a b u v x) (g'''' := fun x => s * defectD4 ρ a b u v x)
    hL (by simp [twoPointBorellDefect_zero]) (by simp [defectD1_zero]) (by simp [defectD3_zero])
    (fun x hx => (hasDerivAt_defect_one hρ (hmem x hx).1 (hmem x hx).2.1 (hmem x hx).2.2.1
      (hmem x hx).2.2.2).const_mul s)
    (fun x hx => (hasDerivAt_defect_two hρ (hmem x hx).1 (hmem x hx).2.1 (hmem x hx).2.2.1
      (hmem x hx).2.2.2).const_mul s)
    (fun x hx => (hasDerivAt_defect_three hρ (hmem x hx).1 (hmem x hx).2.1 (hmem x hx).2.2.1
      (hmem x hx).2.2.2).const_mul s)
    (fun x hx => (hasDerivAt_defect_four hρ (hmem x hx).1 (hmem x hx).2.1 (hmem x hx).2.2.1
      (hmem x hx).2.2.2).const_mul s)
    hd4 |>.trans_eq (by ring)

/-- **Theorem 5 (Part 1 — Exact 4th-order null-direction expansion)**: along the `ρ`-Hessian null
direction `(r φ(t), r φ(t'))`, the scaled 2-point defect converges to `C₄(t, t'; ρ)` as `r → 0`. -/
theorem tendsto_twoPointBorellDefect_div_pow_four {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (t t' : ℝ) :
    Tendsto (fun r : ℝ =>
        twoPointBorellDefect ρ (Φ t) (Φ t') (r * φ t) (r * φ t') / r ^ 4)
      (𝓝[≠] 0) (𝓝 (fourthOrderBorellCoeff ρ t t')) := by
  have hρ := abs_lt_one_of_pos_lt hρ0 hρ1
  set a := Φ t
  set b := Φ t'
  set u := φ t
  set v := φ t'
  have ha : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t,
      cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t⟩
  have hb : b ∈ Ioo (0 : ℝ) 1 :=
    ⟨cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t',
      cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t'⟩
  have hu : 0 < u := gaussianPDFReal_pos 0 1 t one_ne_zero
  have hv : 0 < v := gaussianPDFReal_pos 0 1 t' one_ne_zero
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont := continuousAt_defectD4_zero (ρ := ρ) ha hb u v
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont (12 * ε) (by linarith)
  set δ₂ := min (min a (1 - a) / u) (min b (1 - b) / v) / 2
  have hδ₂_pos : 0 < δ₂ := by
    have h1 : 0 < min a (1 - a) := lt_min ha.1 (sub_pos.2 ha.2)
    have h2 : 0 < min b (1 - b) := lt_min hb.1 (sub_pos.2 hb.2)
    positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun r hr_ne hr_dist => ?_⟩
  rw [Real.dist_eq, sub_zero] at hr_dist
  set L := |r|
  have hL_pos : 0 < L := abs_pos.2 hr_ne
  have hL_lt1 : L < δ₁ := hr_dist.trans_le (min_le_left _ _)
  have hL_lt2 : L < δ₂ := hr_dist.trans_le (min_le_right _ _)
  have hL_mul {c w : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hw : 0 < w) (hδ : δ₂ ≤ min c (1 - c) / w / 2) :
      L * w < min c (1 - c) := by
    have : L < min c (1 - c) / w := by linarith [div_pos (lt_min hc.1 (sub_pos.2 hc.2)) hw]
    exact (lt_div_iff₀ hw).1 this
  have hL_a := hL_mul ha hu (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hL_b := hL_mul hb hv (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hmem : ∀ x ∈ Icc 0 L,
      a + x * u ∈ Ioo (0 : ℝ) 1 ∧ a - x * u ∈ Ioo (0 : ℝ) 1 ∧
        b + x * v ∈ Ioo (0 : ℝ) 1 ∧ b - x * v ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    have hxu : x * u ≤ L * u := mul_le_mul_of_nonneg_right hx.2 hu.le
    have hxv : x * v ≤ L * v := mul_le_mul_of_nonneg_right hx.2 hv.le
    have hxu0 : 0 ≤ x * u := mul_nonneg hx.1 hu.le
    have hxv0 : 0 ≤ x * v := mul_nonneg hx.1 hv.le
    have ha1 := min_le_left a (1 - a); have ha2 := min_le_right a (1 - a)
    have hb1 := min_le_left b (1 - b); have hb2 := min_le_right b (1 - b)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hD4_band : ∀ x ∈ Icc 0 L,
      24 * fourthOrderBorellCoeff ρ t t' - 12 * ε < defectD4 ρ a b u v x ∧
        defectD4 ρ a b u v x < 24 * fourthOrderBorellCoeff ρ t t' + 12 * ε := fun x hx => by
    have hnear := hδ₁ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2.trans_lt hL_lt1)
    rw [Real.dist_eq, defectD4_zero_null_dir hρ0 hρ1 t t'] at hnear
    exact ⟨by linarith [(abs_lt.1 hnear).1], by linarith [(abs_lt.1 hnear).2]⟩
  have hupper := twoPointBorellDefect_ray_taylor_le hρ hL_pos.le 1 hmem
    (K := 24 * fourthOrderBorellCoeff ρ t t' + 12 * ε)
    (fun x hx => by simpa using (hD4_band x hx).2.le)
  have hlower := twoPointBorellDefect_ray_taylor_le hρ hL_pos.le (-1) hmem
    (K := -(24 * fourthOrderBorellCoeff ρ t t' - 12 * ε))
    (fun x hx => by linarith [(hD4_band x hx).1])
  rw [defectD2_zero_null_dir ρ t t'] at hupper hlower
  have heven : twoPointBorellDefect ρ a b (r * u) (r * v) =
      twoPointBorellDefect ρ a b (L * u) (L * v) := by
    rcases abs_cases r with ⟨hr, _⟩ | ⟨hr, _⟩
    · simp only [L, hr]
    · simp only [L, hr, neg_mul, twoPointBorellDefect_neg_neg]
  have hpow : r ^ 4 = L ^ 4 := (Even.pow_abs (by decide : Even 4) r).symm
  rw [Real.dist_eq, heven, hpow]
  have hL4 : 0 < L ^ 4 := pow_pos hL_pos 4
  have h1 : twoPointBorellDefect ρ a b (L * u) (L * v) / L ^ 4 ≤
      fourthOrderBorellCoeff ρ t t' + ε / 2 := (div_le_iff₀ hL4).2 (by linarith)
  have h2 : fourthOrderBorellCoeff ρ t t' - ε / 2 ≤
      twoPointBorellDefect ρ a b (L * u) (L * v) / L ^ 4 := (le_div_iff₀ hL4).2 (by linarith)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- **Theorem 5 (Part 2a — Exact elliptical positive region)**: `C₄(t, t'; ρ) > 0` if and only if
`(t, t')` lies in the open ellipse
`((1 - ρ) / (1 + ρ)) (t + t')² + ((1 + ρ) / (1 - ρ)) (t - t')² < 4`. -/
theorem fourthOrderBorellCoeff_pos_iff {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (t t' : ℝ) :
    0 < fourthOrderBorellCoeff ρ t t' ↔
      (1 - ρ) / (1 + ρ) * (t + t') ^ 2 + (1 + ρ) / (1 - ρ) * (t - t') ^ 2 < 4 := by
  have hρ := abs_lt_one_of_pos_lt hρ0 hρ1
  unfold fourthOrderBorellCoeff
  have hfac : 0 < (ρ / 24) * bivariateGaussianPDF ρ t t' :=
    mul_pos (by linarith) (bivariateGaussianPDF_pos hρ t t')
  rw [mul_pos_iff_of_pos_left hfac]
  constructor <;> intro h <;> linarith

/-- **Theorem 5 (Part 2b — Compactness of the positive ellipse)**: every point in the positive
ellipse satisfies `t² < 2 (1 + ρ²) / (1 - ρ²)` and `t'² < 2 (1 + ρ²) / (1 - ρ²)`. -/
theorem sq_lt_of_fourthOrderBorellCoeff_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {t t' : ℝ}
    (h : 0 < fourthOrderBorellCoeff ρ t t') :
    t ^ 2 < 2 * (1 + ρ ^ 2) / (1 - ρ ^ 2) ∧ t' ^ 2 < 2 * (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
  have hell := (fourthOrderBorellCoeff_pos_iff hρ0 hρ1 t t').1 h
  have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
  have h1p : 0 < 1 + ρ := by linarith
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hcs (x y : ℝ) :
      (x + y) ^ 2 ≤ ((1 + ρ) / (1 - ρ) + (1 - ρ) / (1 + ρ)) *
        ((1 - ρ) / (1 + ρ) * x ^ 2 + (1 + ρ) / (1 - ρ) * y ^ 2) := by
    have hsq : 0 ≤ ((1 - ρ) / (1 + ρ) * x - (1 + ρ) / (1 - ρ) * y) ^ 2 := sq_nonneg _
    have hid : ((1 + ρ) / (1 - ρ) + (1 - ρ) / (1 + ρ)) *
        ((1 - ρ) / (1 + ρ) * x ^ 2 + (1 + ρ) / (1 - ρ) * y ^ 2) - (x + y) ^ 2 =
        ((1 - ρ) / (1 + ρ) * x - (1 + ρ) / (1 - ρ) * y) ^ 2 := by
      field_simp [h1m.ne', h1p.ne']; ring
    linarith
  have hsum : (1 + ρ) / (1 - ρ) + (1 - ρ) / (1 + ρ) = 2 * (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
    field_simp [h1m.ne', h1p.ne', h1ρ2.ne']; ring
  have hbound : ∀ x y : ℝ,
      (1 - ρ) / (1 + ρ) * x ^ 2 + (1 + ρ) / (1 - ρ) * y ^ 2 < 4 →
      ((x + y) / 2) ^ 2 < 2 * (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
    intro x y hxy
    have h1 := hcs x y
    rw [hsum] at h1
    have hpos : 0 < 2 * (1 + ρ ^ 2) / (1 - ρ ^ 2) := by positivity
    have h2 : (x + y) ^ 2 < (2 * (1 + ρ ^ 2) / (1 - ρ ^ 2)) * 4 :=
      h1.trans_lt (mul_lt_mul_of_pos_left hxy hpos)
    linarith [show ((x + y) / 2) ^ 2 = (x + y) ^ 2 / 4 by ring]
  refine ⟨?_, ?_⟩
  · simpa only [show ((t + t') + (t - t')) / 2 = t by ring] using hbound (t + t') (t - t') hell
  · have hell' : (1 - ρ) / (1 + ρ) * (t + t') ^ 2 + (1 + ρ) / (1 - ρ) * (t' - t) ^ 2 < 4 := by
      simpa only [show (t' - t) ^ 2 = (t - t') ^ 2 by ring] using hell
    simpa only [show ((t + t') + (t' - t)) / 2 = t' by ring] using hbound (t + t') (t' - t) hell'

/-- **Theorem 5 (Part 3 — Sharp exponential lower bound on any untruncated quartic constant
`K₄(ρ)`)**: if `Δ_ρ(a, b; u, v) ≤ K u² v²` for all feasible `a, b, u, v` with
`a ± u, b ± v ∈ [0, 1]`, then
`K ≥ max (16 (ρ / 4 - arcsin ρ / (2π)))`
`  ((π ρ / (3 √(1 - ρ²))) ((1 - ρ)/(1 + 2ρ)) exp(3ρ/(1 - ρ)))`. -/
theorem le_of_twoPointBorellDefect_le_mul_sq_mul_sq {ρ K : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hK : ∀ a b u v : ℝ,
      a + u ∈ Icc (0 : ℝ) 1 → a - u ∈ Icc (0 : ℝ) 1 →
      b + v ∈ Icc (0 : ℝ) 1 → b - v ∈ Icc (0 : ℝ) 1 →
      twoPointBorellDefect ρ a b u v ≤ K * u ^ 2 * v ^ 2) :
    max (16 * (ρ / 4 - arcsin ρ / (2 * π)))
      ((π * ρ / (3 * √(1 - ρ ^ 2))) * ((1 - ρ) / (1 + 2 * ρ)) * rexp (3 * ρ / (1 - ρ))) ≤ K := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩
  refine max_le ?_ ?_
  · -- Dictator evaluation at `a = b = u = v = 1/2`.
    have hd := hK (1 / 2) (1 / 2) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    unfold twoPointBorellDefect at hd
    norm_num at hd
    rw [gaussianQuadrant_one_right ρ zero_le_one le_rfl,
      gaussianQuadrant_zero_left, gaussianQuadrant_zero_right, gaussianQuadrant_zero_left,
      gaussianQuadrant_half_half hρ, arccos_eq_pi_div_two_sub_arcsin] at hd
    have hpi : π ≠ 0 := pi_ne_zero
    have heq : (1 + ρ) / 4 * (1 + 0) + (1 - ρ) / 4 * (0 + 0) -
        (1 / 2 - (π / 2 - arcsin ρ) / (2 * π)) = ρ / 4 - arcsin ρ / (2 * π) := by
      field_simp [hpi]; ring
    linarith [hd, heq]
  · -- Diagonal null-direction maximizer `t = √(3ρ(1 + ρ) / ((1 - ρ)(1 + 2ρ)))`.
    set z := 3 * ρ * (1 + ρ) / ((1 - ρ) * (1 + 2 * ρ))
    have hz : 0 ≤ z := by
      have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
      positivity
    set t := √z
    have ht2 : t ^ 2 = z := sq_sqrt hz
    have ha : Φ t ∈ Ioo (0 : ℝ) 1 :=
      ⟨cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t,
        cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t⟩
    have hφ : 0 < φ t := gaussianPDFReal_pos 0 1 t one_ne_zero
    have hlim := tendsto_twoPointBorellDefect_div_pow_four hρ0 hρ1 t t
    have hle_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
        twoPointBorellDefect ρ (Φ t) (Φ t) (r * φ t) (r * φ t) / r ^ 4 ≤ K * φ t ^ 4 := by
      set δ := min (Φ t) (1 - Φ t) / φ t
      have hδ : 0 < δ := div_pos (lt_min ha.1 (sub_pos.2 ha.2)) hφ
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin]
        with r hr hne
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
      have hru : |r * φ t| < min (Φ t) (1 - Φ t) := by
        rw [abs_mul, abs_of_pos hφ]
        exact (lt_div_iff₀ hφ).1 hr
      have h1 := abs_lt.1 hru
      have hm1 := min_le_left (Φ t) (1 - Φ t)
      have hm2 := min_le_right (Φ t) (1 - Φ t)
      have hfeas1 : Φ t + r * φ t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hfeas2 : Φ t - r * φ t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hbound := hK (Φ t) (Φ t) (r * φ t) (r * φ t) hfeas1 hfeas2 hfeas1 hfeas2
      have hr4 : 0 < r ^ 4 := by
        have : r ^ 4 = (r ^ 2) ^ 2 := by ring
        rw [this]; exact sq_pos_of_pos (sq_pos_of_ne_zero hne)
      rw [div_le_iff₀ hr4]
      exact hbound.trans_eq (by ring)
    have hC4_le : fourthOrderBorellCoeff ρ t t ≤ K * φ t ^ 4 :=
      le_of_tendsto hlim hle_ev
    have hdiv : fourthOrderBorellCoeff ρ t t / φ t ^ 4 ≤ K := by
      rw [div_le_iff₀ (pow_pos hφ 4)]
      exact hC4_le
    refine le_trans ?_ hdiv
    -- Compute `C₄(t, t; ρ) / φ(t)⁴` explicitly at `t² = z`.
    have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
    have h1p : 0 < 1 + ρ := by linarith
    have h12 : 0 < 1 + 2 * ρ := by linarith
    have hs : 0 < √(1 - ρ ^ 2) := sqrt_one_sub_sq_pos hρ0 hρ1
    have hφ4 : φ t ^ 4 = (4 * π ^ 2)⁻¹ * rexp (-2 * t ^ 2) := by
      rw [gaussianPDFReal_std_eq, mul_pow, inv_pow, ← Real.exp_natCast_mul]
      have hsq : √(2 * π) ^ 4 = 4 * π ^ 2 := by
        calc √(2 * π) ^ 4 = (√(2 * π) ^ 2) ^ 2 := by ring
          _ = (2 * π) ^ 2 := by rw [sq_sqrt (by positivity)]
          _ = 4 * π ^ 2 := by ring
      rw [hsq]
      congr 2; ring
    have hq_diag : bivariateGaussianPDF ρ t t =
        (2 * π * √(1 - ρ ^ 2))⁻¹ * rexp (-(t ^ 2 / (1 + ρ))) := by
      unfold bivariateGaussianPDF
      congr 2
      have h1ρ2 : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
      rw [h1ρ2]
      field_simp [h1m.ne', h1p.ne']
      ring
    unfold fourthOrderBorellCoeff
    rw [hq_diag, hφ4]
    have hexp_ratio : rexp (-(t ^ 2 / (1 + ρ))) / rexp (-2 * t ^ 2) = rexp (3 * ρ / (1 - ρ)) := by
      rw [← Real.exp_sub, ht2]
      congr 1
      simp only [z]
      field_simp [h1m.ne', h1p.ne', h12.ne']
      ring
    have hfac_eq : 4 - (1 - ρ) / (1 + ρ) * (t + t) ^ 2 - (1 + ρ) / (1 - ρ) * (t - t) ^ 2 =
        4 * ((1 - ρ) / (1 + 2 * ρ)) := by
      have ht_sum : (t + t) ^ 2 = 4 * t ^ 2 := by ring
      rw [ht_sum, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero, ht2]
      simp only [z]
      field_simp [h1m.ne', h1p.ne', h12.ne']
      ring
    rw [hfac_eq]
    have hpi : π ≠ 0 := pi_ne_zero
    calc (π * ρ / (3 * √(1 - ρ ^ 2))) * ((1 - ρ) / (1 + 2 * ρ)) * rexp (3 * ρ / (1 - ρ))
        = (π * ρ / (3 * √(1 - ρ ^ 2))) * ((1 - ρ) / (1 + 2 * ρ)) *
            (rexp (-(t ^ 2 / (1 + ρ))) / rexp (-2 * t ^ 2)) := by rw [hexp_ratio]
      _ = ρ / 24 * ((2 * π * √(1 - ρ ^ 2))⁻¹ * rexp (-(t ^ 2 / (1 + ρ)))) *
            (4 * ((1 - ρ) / (1 + 2 * ρ))) / ((4 * π ^ 2)⁻¹ * rexp (-2 * t ^ 2)) := by
          have hexp_ne : rexp (-2 * t ^ 2) ≠ 0 := (exp_pos _).ne'
          field_simp [hpi, hs.ne', h12.ne', hexp_ne]
          ring
      _ ≤ _ := le_rfl

/-! ### Core pointwise 2-point defect bounds on `S_η = [η, 1 - η]²` (Lemma 4.3) -/

/-- Separate midpoint concavity of `Λ_ρ` in its first argument on `(0, 1)`. -/
private theorem gaussianQuadrant_midpoint_concavity_left {ρ a b u : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (h0 : 0 ≤ u) (hap : a + u ∈ Ioo (0 : ℝ) 1) (ham : a - u ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    gaussianQuadrant ρ (a + u) b + gaussianQuadrant ρ (a - u) b -
      2 * gaussianQuadrant ρ a b ≤ 0 := by
  have hρ := abs_lt_one_of_pos_lt hρ0 hρ1
  let h : ℝ → ℝ := fun r =>
    gaussianQuadrant ρ (a + r) b + gaussianQuadrant ρ (a - r) b - 2 * gaussianQuadrant ρ a b
  have hmem : ∀ r ∈ Icc 0 u, a + r ∈ Ioo (0 : ℝ) 1 ∧ a - r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨⟨by linarith [ham.1, hr.1], by linarith [hap.2, hr.2]⟩,
      ⟨by linarith [ham.1, hr.2], by linarith [hap.2, hr.1]⟩⟩
  have hderiv : ∀ r ∈ Icc 0 u, HasDerivAt h
      (deriv (fun α => gaussianQuadrant ρ α b) (a + r) -
        deriv (fun α => gaussianQuadrant ρ α b) (a - r)) r := fun r hr => by
    have h1 := (hasDerivAt_gaussianQuadrant_left hρ (hmem r hr).1 hb).comp r
      ((hasDerivAt_id r).const_add a)
    have h2 := (hasDerivAt_gaussianQuadrant_left hρ (hmem r hr).2 hb).comp r
      ((hasDerivAt_id r).const_sub a)
    rw [deriv_gaussianQuadrant_left hρ (hmem r hr).1 hb,
      deriv_gaussianQuadrant_left hρ (hmem r hr).2 hb]
    exact ((h1.add h2).sub_const _).congr_deriv (by ring)
  have hanti_d : AntitoneOn (fun α => deriv (fun x => gaussianQuadrant ρ x b) α)
      (Icc (a - u) (a + u)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨ham.1.trans_le hx.1, hx.2.trans_lt hap.2⟩
      exact (hasDerivAt_gaussianQuadrant_left_left hρ hxI hb).continuousAt.continuousWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨ham.1.trans_le hx'.1, hx'.2.trans_lt hap.2⟩
      exact (hasDerivAt_gaussianQuadrant_left_left hρ hxI hb)
        |>.differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨ham.1.trans_le hx'.1, hx'.2.trans_lt hap.2⟩
      exact (deriv_gaussianQuadrant_left_left_neg hρ0 hρ1 hxI hb).le
  have hanti : AntitoneOn h (Icc 0 u) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
      (fun r hr => (hderiv r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        have hr' := interior_subset hr
        rw [(hderiv r hr').deriv, sub_nonpos]
        exact hanti_d ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
          ⟨by linarith [hr'.1], by linarith [hr'.2]⟩ (by linarith [hr'.1]))
  calc h u ≤ h 0 := hanti (left_mem_Icc.2 h0) (right_mem_Icc.2 h0) h0
    _ = 0 := by simp only [h, add_zero, sub_zero]; ring

private theorem gaussianQuadrant_midpoint_concavity_right {ρ a b v : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (h0 : 0 ≤ v) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hbp : b + v ∈ Ioo (0 : ℝ) 1) (hbm : b - v ∈ Ioo (0 : ℝ) 1) :
    gaussianQuadrant ρ a (b + v) + gaussianQuadrant ρ a (b - v) -
      2 * gaussianQuadrant ρ a b ≤ 0 := by
  have hρ := (abs_lt_one_of_pos_lt hρ0 hρ1).le
  rw [gaussianQuadrant_comm hρ a (b + v), gaussianQuadrant_comm hρ a (b - v),
    gaussianQuadrant_comm hρ a b]
  exact gaussianQuadrant_midpoint_concavity_left hρ0 hρ1 h0 hbp hbm ha

/-- Derivative of the horizontal slice `α ↦ Λ_ρ(α, b + v) - Λ_ρ(α, b - v)` on `[a - u, a + u]`. -/
private theorem hasDerivAt_rectSlice {ρ a b u v α : ℝ} (hρ : |ρ| < 1)
    (hap : a + u ∈ Ioo (0 : ℝ) 1) (ham : a - u ∈ Ioo (0 : ℝ) 1)
    (hbp : b + v ∈ Ioo (0 : ℝ) 1) (hbm : b - v ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Icc (a - u) (a + u)) :
    HasDerivAt (fun x => gaussianQuadrant ρ x (b + v) - gaussianQuadrant ρ x (b - v))
      (deriv (fun α' => gaussianQuadrant ρ α' (b + v)) α -
        deriv (fun α' => gaussianQuadrant ρ α' (b - v)) α) α := by
  have hαI : α ∈ Ioo (0 : ℝ) 1 := ⟨ham.1.trans_le hα.1, hα.2.trans_lt hap.2⟩
  rw [deriv_gaussianQuadrant_left hρ hαI hbp, deriv_gaussianQuadrant_left hρ hαI hbm]
  exact (hasDerivAt_gaussianQuadrant_left hρ hαI hbp).sub
    (hasDerivAt_gaussianQuadrant_left hρ hαI hbm)

/-- The rectangle difference
`R(a, b; u, v) = Λ(a+u, b+v) - Λ(a+u, b-v) - Λ(a-u, b+v) + Λ(a-u, b-v)` is nonnegative and
bounded by `4 M₁₁ u v` when `0 ≤ u, v` and `Λ_{ab} ≤ M₁₁` on the rectangle. -/
private theorem rect_diff_bounds {ρ a b u v M11 : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hap : a + u ∈ Ioo (0 : ℝ) 1) (ham : a - u ∈ Ioo (0 : ℝ) 1)
    (hbp : b + v ∈ Ioo (0 : ℝ) 1) (hbm : b - v ∈ Ioo (0 : ℝ) 1)
    (hM : ∀ α ∈ Icc (a - u) (a + u), ∀ β ∈ Icc (b - v) (b + v),
      qAB ρ (gaussianQuantile α) (gaussianQuantile β) ≤ M11) :
    let R := gaussianQuadrant ρ (a + u) (b + v) - gaussianQuadrant ρ (a + u) (b - v) -
      gaussianQuadrant ρ (a - u) (b + v) + gaussianQuadrant ρ (a - u) (b - v)
    0 ≤ R ∧ R ≤ 4 * M11 * u * v := by
  intro R
  have hρ := abs_lt_one_of_pos_lt hρ0 hρ1
  have hs := sqrt_one_sub_sq_pos hρ0 hρ1
  have hqAB_eq : ∀ α ∈ Ioo (0 : ℝ) 1, ∀ β ∈ Ioo (0 : ℝ) 1,
      deriv (fun β' => deriv (fun α' => gaussianQuadrant ρ α' β') α) β =
        qAB ρ (gaussianQuantile α) (gaussianQuantile β) := by
    intro α hα β hβ
    rw [(hasDerivAt_gaussianQuadrant_left_right hρ hα hβ).deriv]
    unfold qAB
    rw [bivariateGaussianPDF_eq_mul hρ]
    have hφ1 : φ (gaussianQuantile α) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    have hφ2 : φ (gaussianQuantile β) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    field_simp [hs.ne', hφ1, hφ2]
  -- Bound the inner difference `ψ'(α) = Λ_a(α, b+v) - Λ_a(α, b-v)` by MVT on `[b-v, b+v]`.
  let ψ : ℝ → ℝ := fun α => gaussianQuadrant ρ α (b + v) - gaussianQuadrant ρ α (b - v)
  have hψ_deriv (α : ℝ) (hα : α ∈ Icc (a - u) (a + u)) := hasDerivAt_rectSlice hρ hap ham hbp hbm hα
  have hinner : ∀ α ∈ Icc (a - u) (a + u),
      0 ≤ deriv (fun α' => gaussianQuadrant ρ α' (b + v)) α -
          deriv (fun α' => gaussianQuadrant ρ α' (b - v)) α ∧
        deriv (fun α' => gaussianQuadrant ρ α' (b + v)) α -
          deriv (fun α' => gaussianQuadrant ρ α' (b - v)) α ≤ 2 * M11 * v := by
    intro α hα
    have hαI : α ∈ Ioo (0 : ℝ) 1 := ⟨ham.1.trans_le hα.1, hα.2.trans_lt hap.2⟩
    rcases hv.eq_or_lt with rfl | hv_pos
    · simp
    · have hMVT := exists_hasDerivAt_eq_slope
        (fun β => deriv (fun α' => gaussianQuadrant ρ α' β) α)
        (fun β => qAB ρ (gaussianQuantile α) (gaussianQuantile β))
        (by linarith : b - v < b + v)
        (fun β hβ => by
          have hβI : β ∈ Ioo (0 : ℝ) 1 := ⟨hbm.1.trans_le hβ.1, hβ.2.trans_lt hbp.2⟩
          exact (hasDerivAt_gaussianQuadrant_left_right hρ hαI hβI).continuousAt.continuousWithinAt)
        (fun β hβ => by
          have hβI : β ∈ Ioo (0 : ℝ) 1 := ⟨hbm.1.trans hβ.1, hβ.2.trans hbp.2⟩
          have hd := hasDerivAt_gaussianQuadrant_left_right hρ hαI hβI
          exact hd.congr_deriv (by rw [← hd.deriv, hqAB_eq α hαI β hβI]))
      obtain ⟨ξ, hξ, hslope⟩ := hMVT
      have hξI : ξ ∈ Icc (b - v) (b + v) := ⟨hξ.1.le, hξ.2.le⟩
      have h2v : (b + v) - (b - v) = 2 * v := by ring
      rw [h2v, eq_div_iff (by linarith : 2 * v ≠ 0)] at hslope
      have hpos : 0 ≤ qAB ρ (gaussianQuantile α) (gaussianQuantile ξ) := by
        unfold qAB
        exact div_nonneg (bivariateGaussianPDF_pos hρ _ _).le
          (mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (gaussianPDFReal_nonneg 0 1 _))
      have hle := hM α hα ξ hξI
      exact ⟨by nlinarith, by nlinarith⟩
  have hR_eq : R = ψ (a + u) - ψ (a - u) := by simp only [R, ψ]; ring
  rw [hR_eq]
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · have hMVT := exists_hasDerivAt_eq_slope ψ
      (fun α => deriv (fun α' => gaussianQuadrant ρ α' (b + v)) α -
        deriv (fun α' => gaussianQuadrant ρ α' (b - v)) α)
      (by linarith : a - u < a + u)
      (fun α hα => (hψ_deriv α hα).continuousAt.continuousWithinAt)
      (fun α hα => hψ_deriv α ⟨hα.1.le, hα.2.le⟩)
    obtain ⟨ξ, hξ, hslope⟩ := hMVT
    have h2u : (a + u) - (a - u) = 2 * u := by ring
    rw [h2u, eq_div_iff (by linarith : 2 * u ≠ 0)] at hslope
    have hbounds := hinner ξ ⟨hξ.1.le, hξ.2.le⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- Exact algebraic decomposition `Δ_ρ(a, b; u, v) = Δ_0(a, b; u, v) + (ρ / 4) R(a, b; u, v)`
(fixing the factor-of-2 writeup typo in the discovery draft). -/
private theorem twoPointBorellDefect_eq_add_quarter_rect (ρ a b u v : ℝ) :
    twoPointBorellDefect ρ a b u v =
      ((1 / 4) * (gaussianQuadrant ρ (a + u) (b + v) + gaussianQuadrant ρ (a + u) (b - v) +
          gaussianQuadrant ρ (a - u) (b + v) + gaussianQuadrant ρ (a - u) (b - v)) -
        gaussianQuadrant ρ a b) +
      (ρ / 4) * (gaussianQuadrant ρ (a + u) (b + v) - gaussianQuadrant ρ (a + u) (b - v) -
        gaussianQuadrant ρ (a - u) (b + v) + gaussianQuadrant ρ (a - u) (b - v)) := by
  unfold twoPointBorellDefect
  ring

private theorem deltaZero_nonpos {ρ a b u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hap : a + u ∈ Ioo (0 : ℝ) 1) (ham : a - u ∈ Ioo (0 : ℝ) 1)
    (hbp : b + v ∈ Ioo (0 : ℝ) 1) (hbm : b - v ∈ Ioo (0 : ℝ) 1) :
    (1 / 4) * (gaussianQuadrant ρ (a + u) (b + v) + gaussianQuadrant ρ (a + u) (b - v) +
        gaussianQuadrant ρ (a - u) (b + v) + gaussianQuadrant ρ (a - u) (b - v)) -
      gaussianQuadrant ρ a b ≤ 0 := by
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hbm.1], by linarith [hbp.2]⟩
  have h1 := gaussianQuadrant_midpoint_concavity_right hρ0 hρ1 hv hap hbp hbm
  have h2 := gaussianQuadrant_midpoint_concavity_right hρ0 hρ1 hv ham hbp hbm
  have h3 := gaussianQuadrant_midpoint_concavity_left hρ0 hρ1 hu hap ham hb
  linarith

/-- The rectangle difference `R(a, b; u, v)` is nonnegative whenever `0 ≤ u, v` and the four
corners lie in `(0, 1)²` (supermodularity of `Λ_ρ`). -/
private theorem rect_diff_nonneg {ρ a b u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hap : a + u ∈ Ioo (0 : ℝ) 1) (ham : a - u ∈ Ioo (0 : ℝ) 1)
    (hbp : b + v ∈ Ioo (0 : ℝ) 1) (hbm : b - v ∈ Ioo (0 : ℝ) 1) :
    0 ≤ gaussianQuadrant ρ (a + u) (b + v) - gaussianQuadrant ρ (a + u) (b - v) -
      gaussianQuadrant ρ (a - u) (b + v) + gaussianQuadrant ρ (a - u) (b - v) := by
  have hρ := abs_lt_one_of_pos_lt hρ0 hρ1
  let ψ : ℝ → ℝ := fun α => gaussianQuadrant ρ α (b + v) - gaussianQuadrant ρ α (b - v)
  have hψ_deriv (α : ℝ) (hα : α ∈ Icc (a - u) (a + u)) := hasDerivAt_rectSlice hρ hap ham hbp hbm hα
  have hinner : ∀ α ∈ Icc (a - u) (a + u),
      0 ≤ deriv (fun α' => gaussianQuadrant ρ α' (b + v)) α -
        deriv (fun α' => gaussianQuadrant ρ α' (b - v)) α := fun α hα => by
    have hαI : α ∈ Ioo (0 : ℝ) 1 := ⟨ham.1.trans_le hα.1, hα.2.trans_lt hap.2⟩
    rw [deriv_gaussianQuadrant_left hρ hαI hbp, deriv_gaussianQuadrant_left hρ hαI hbm, sub_nonneg]
    have hmono := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
    refine hmono (div_le_div_of_nonneg_right ?_ (sqrt_one_sub_sq_pos hρ0 hρ1).le)
    have hqle : gaussianQuantile (b - v) ≤ gaussianQuantile (b + v) :=
      strictMonoOn_gaussianQuantile.monotoneOn hbm hbp (by linarith)
    linarith
  have hR_eq : gaussianQuadrant ρ (a + u) (b + v) - gaussianQuadrant ρ (a + u) (b - v) -
      gaussianQuadrant ρ (a - u) (b + v) + gaussianQuadrant ρ (a - u) (b - v) =
      ψ (a + u) - ψ (a - u) := by simp only [ψ]; ring
  rw [hR_eq, sub_nonneg]
  have hmono_ψ : MonotoneOn ψ (Icc (a - u) (a + u)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun α hα => (hψ_deriv α hα).continuousAt.continuousWithinAt)
      (fun α hα => (hψ_deriv α (interior_subset hα)).differentiableAt.differentiableWithinAt)
      (fun α hα => by
        rw [(hψ_deriv α (interior_subset hα)).deriv]
        exact hinner α (interior_subset hα))
  exact hmono_ψ (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)

/-- **Lemma 4.3 (Part 1 — Opposite-sign negativity)**: if `u v ≤ 0` and the four corners lie in
`(0, 1)²`, then `Δ_ρ(a, b; u, v) ≤ 0`. -/
theorem twoPointBorellDefect_le_zero_of_mul_nonpos {ρ a b u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hap : a + u ∈ Ioo (0 : ℝ) 1) (ham : a - u ∈ Ioo (0 : ℝ) 1)
    (hbp : b + v ∈ Ioo (0 : ℝ) 1) (hbm : b - v ∈ Ioo (0 : ℝ) 1)
    (huv : u * v ≤ 0) :
    twoPointBorellDefect ρ a b u v ≤ 0 := by
  wlog hu : 0 ≤ u generalizing u v
  · rw [← twoPointBorellDefect_neg_neg]
    exact this (by simpa [← sub_eq_add_neg] using ham) (by simpa [sub_neg_eq_add] using hap)
      (by simpa [← sub_eq_add_neg] using hbm) (by simpa [sub_neg_eq_add] using hbp)
      (by nlinarith) (by linarith)
  rcases hu.eq_or_lt with rfl | hu_pos
  · -- `u = 0`: reduces directly to midpoint concavity in `b`.
    have ha : a ∈ Ioo (0 : ℝ) 1 := by simpa using hap
    have hv_abs : |v| ≥ 0 := abs_nonneg v
    have hbp' : b + |v| ∈ Ioo (0 : ℝ) 1 := by
      rcases abs_cases v with ⟨hv, _⟩ | ⟨hv, _⟩
      · rwa [hv]
      · rwa [hv, ← sub_eq_add_neg]
    have hbm' : b - |v| ∈ Ioo (0 : ℝ) 1 := by
      rcases abs_cases v with ⟨hv, _⟩ | ⟨hv, _⟩
      · rwa [hv]
      · rwa [hv, sub_neg_eq_add]
    have hconc := gaussianQuadrant_midpoint_concavity_right hρ0 hρ1 hv_abs ha hbp' hbm'
    have heq : twoPointBorellDefect ρ a b 0 v =
        (1 / 2) * (gaussianQuadrant ρ a (b + |v|) + gaussianQuadrant ρ a (b - |v|) -
          2 * gaussianQuadrant ρ a b) := by
      unfold twoPointBorellDefect
      simp only [add_zero, sub_zero]
      rcases abs_cases v with ⟨hv, _⟩ | ⟨hv, _⟩ <;> rw [hv]
      · ring
      · simp only [← sub_eq_add_neg, sub_neg_eq_add]; ring
    rw [heq]
    linarith
  · have hv : v ≤ 0 := nonpos_of_mul_nonpos_right huv hu_pos
    set w := -v
    have hw : 0 ≤ w := by linarith
    have hbp' : b + w ∈ Ioo (0 : ℝ) 1 := by simpa [w, ← sub_eq_add_neg] using hbm
    have hbm' : b - w ∈ Ioo (0 : ℝ) 1 := by simpa [w, sub_neg_eq_add] using hbp
    have hdecomp : twoPointBorellDefect ρ a b u v =
        ((1 / 4) * (gaussianQuadrant ρ (a + u) (b + w) + gaussianQuadrant ρ (a + u) (b - w) +
            gaussianQuadrant ρ (a - u) (b + w) + gaussianQuadrant ρ (a - u) (b - w)) -
          gaussianQuadrant ρ a b) -
        (ρ / 4) * (gaussianQuadrant ρ (a + u) (b + w) - gaussianQuadrant ρ (a + u) (b - w) -
          gaussianQuadrant ρ (a - u) (b + w) + gaussianQuadrant ρ (a - u) (b - w)) := by
      have hv' : v = -w := by simp [w]
      rw [hv']
      unfold twoPointBorellDefect
      simp only [← sub_eq_add_neg, sub_neg_eq_add]
      ring
    rw [hdecomp]
    have h0 := deltaZero_nonpos hρ0 hρ1 hu_pos.le hw hap ham hbp' hbm'
    have hR := rect_diff_nonneg hρ0 hρ1 hu_pos.le hw hap ham hbp' hbm'
    nlinarith

/-- **Lemma 4.3 (Part 2 — Sharpened bilinear mixed bound)**: on `S_η = [η, 1 - η]²`
(`η ∈ (0, 1/8]`), when `0 ≤ u v`, `Δ_ρ(a, b; u, v) ≤ (ρ / (2 √(1 - ρ²) η)) u v`. -/
theorem twoPointBorellDefect_le_bilinear {ρ η a b u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η))
    (huv : 0 ≤ u * v) :
    twoPointBorellDefect ρ a b u v ≤ ρ / (2 * √(1 - ρ ^ 2) * η) * (u * v) := by
  wlog hu : 0 ≤ u generalizing u v
  · rw [← twoPointBorellDefect_neg_neg, show u * v = (-u) * (-v) by ring]
    exact this (by simpa [← sub_eq_add_neg] using ham) (by simpa [sub_neg_eq_add] using hap)
      (by simpa [← sub_eq_add_neg] using hbm) (by simpa [sub_neg_eq_add] using hbp)
      (by nlinarith) (by linarith)
  have hIoo : ∀ x ∈ Icc η (1 - η), x ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨hη0.trans_le hx.1, hx.2.trans_lt (by linarith)⟩
  rcases hu.eq_or_lt with rfl | hu_pos
  · have hle := twoPointBorellDefect_le_zero_of_mul_nonpos hρ0 hρ1
      (hIoo _ hap) (hIoo _ ham) (hIoo _ hbp) (hIoo _ hbm) (by simp)
    simpa only [zero_mul, mul_zero] using hle
  · have hv : 0 ≤ v := nonneg_of_mul_nonneg_right huv hu_pos
    have hs := sqrt_one_sub_sq_pos hρ0 hρ1
    set M11 := (√(2 * π) * √(1 - ρ ^ 2) * φ (gaussianQuantile (1 - η)))⁻¹
    have hR := rect_diff_bounds hρ0 hρ1 hu_pos.le hv
      (hIoo _ hap) (hIoo _ ham) (hIoo _ hbp) (hIoo _ hbm) (M11 := M11) (fun _ _ β hβ =>
        qAB_le_on_square hρ0 hρ1 hη0 hη8 ⟨hbm.1.trans hβ.1, hβ.2.trans hbp.2⟩)
    have h0 := deltaZero_nonpos hρ0 hρ1 hu_pos.le hv
      (hIoo _ hap) (hIoo _ ham) (hIoo _ hbp) (hIoo _ hbm)
    have hM11_le : M11 ≤ (2 * √(1 - ρ ^ 2) * η)⁻¹ := by
      have hφ_gt : η < φ (gaussianQuantile (1 - η)) :=
        lt_gaussianPDFReal_gaussianQuantile_one_sub hη0 hη8
      have h2pi : (2 : ℝ) < √(2 * π) := by linarith [sqrt_two_pi_gt_five_halves]
      refine inv_anti₀ (by positivity) ?_
      have h1 : 2 * √(1 - ρ ^ 2) * η ≤ √(2 * π) * √(1 - ρ ^ 2) * η := by
        have hpos : 0 ≤ √(1 - ρ ^ 2) * η := mul_nonneg hs.le hη0.le
        nlinarith
      have h2 : √(2 * π) * √(1 - ρ ^ 2) * η ≤
          √(2 * π) * √(1 - ρ ^ 2) * φ (gaussianQuantile (1 - η)) :=
        mul_le_mul_of_nonneg_left hφ_gt.le (by positivity)
      exact h1.trans h2
    rw [twoPointBorellDefect_eq_add_quarter_rect]
    calc _ ≤ 0 + (ρ / 4) * (4 * M11 * u * v) := by
            refine add_le_add h0 (mul_le_mul_of_nonneg_left hR.2 (by positivity))
      _ = ρ * M11 * (u * v) := by ring
      _ ≤ ρ * (2 * √(1 - ρ ^ 2) * η)⁻¹ * (u * v) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM11_le hρ0.le)
              (mul_nonneg hu_pos.le hv)
      _ = ρ / (2 * √(1 - ρ ^ 2) * η) * (u * v) := by rw [div_eq_mul_inv]

private theorem segment_mem_Icc_of_endpoints {η c d r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : c + d ∈ Icc η (1 - η)) (hm : c - d ∈ Icc η (1 - η)) :
    c + r * d ∈ Icc η (1 - η) ∧ c - r * d ∈ Icc η (1 - η) := by
  have h1 : c + r * d = ((1 + r) / 2) * (c + d) + ((1 - r) / 2) * (c - d) := by ring
  have h2 : c - r * d = ((1 - r) / 2) * (c + d) + ((1 + r) / 2) * (c - d) := by ring
  have w1 : 0 ≤ (1 + r) / 2 := by linarith [hr.1]
  have w2 : 0 ≤ (1 - r) / 2 := by linarith [hr.2]
  exact ⟨⟨by rw [h1]; nlinarith [hp.1, hm.1], by rw [h1]; nlinarith [hp.2, hm.2]⟩,
    ⟨by rw [h2]; nlinarith [hp.1, hm.1], by rw [h2]; nlinarith [hp.2, hm.2]⟩⟩

private theorem segment_corners_mem_Icc {η a b u v r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η)) :
    a + r * u ∈ Icc η (1 - η) ∧ a - r * u ∈ Icc η (1 - η) ∧
      b + r * v ∈ Icc η (1 - η) ∧ b - r * v ∈ Icc η (1 - η) :=
  ⟨(segment_mem_Icc_of_endpoints hr hap ham).1, (segment_mem_Icc_of_endpoints hr hap ham).2,
    (segment_mem_Icc_of_endpoints hr hbp hbm).1, (segment_mem_Icc_of_endpoints hr hbp hbm).2⟩

private theorem mem_Ioo_of_mem_Icc_eta {η x : ℝ} (hη0 : 0 < η) (hx : x ∈ Icc η (1 - η)) :
    x ∈ Ioo (0 : ℝ) 1 :=
  ⟨hη0.trans_le hx.1, hx.2.trans_lt (by linarith)⟩

/-- **Lemma 4.3 (Part 3a — Quartic Taylor bound in `(|u| + |v|)⁴`)**: on `S_η = [η, 1 - η]²`,
`Δ_ρ(a, b; u, v) ≤ (1 / 24) * (6 ρ / (√(2π) s⁵ η³)) * (|u| + |v|)⁴`. -/
theorem twoPointBorellDefect_le_quartic_add {ρ η a b u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η)) :
    twoPointBorellDefect ρ a b u v ≤
      (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) * (|u| + |v|) ^ 4 := by
  have hρ := abs_lt_one_of_pos_lt hρ0 hρ1
  set M4 := 6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)
  have hM4_nonneg : 0 ≤ M4 := by positivity
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1,
      a + r * u ∈ Ioo (0 : ℝ) 1 ∧ a - r * u ∈ Ioo (0 : ℝ) 1 ∧
        b + r * v ∈ Ioo (0 : ℝ) 1 ∧ b - r * v ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    have h := segment_corners_mem_Icc hr hap ham hbp hbm
    ⟨mem_Ioo_of_mem_Icc_eta hη0 h.1, mem_Ioo_of_mem_Icc_eta hη0 h.2.1,
      mem_Ioo_of_mem_Icc_eta hη0 h.2.2.1, mem_Ioo_of_mem_Icc_eta hη0 h.2.2.2⟩
  have hd4_le : ∀ r ∈ Icc (0 : ℝ) 1, defectD4 ρ a b u v r ≤ M4 * (|u| + |v|) ^ 4 := by
    intro r hr
    have hpt : ∀ su sv : ℝ, |su| = 1 → |sv| = 1 →
        a + r * (su * u) ∈ Icc η (1 - η) → b + r * (sv * v) ∈ Icc η (1 - η) →
        let ta := gaussianQuantile (a + r * (su * u))
        let tb := gaussianQuantile (b + r * (sv * v))
        (su * u) ^ 4 * qAAAA ρ ta tb + 4 * (su * u) ^ 3 * (sv * v) * qAAAB ρ ta tb +
          6 * (su * u) ^ 2 * (sv * v) ^ 2 * qAABB ρ ta tb +
          4 * (su * u) * (sv * v) ^ 3 * qABBB ρ ta tb + (sv * v) ^ 4 * qBBBB ρ ta tb ≤
        M4 * (|u| + |v|) ^ 4 := by
      intro su sv hsu hsv ha' hb' ta tb
      have hqt := abs_fourth_partials_le_on_square hρ0 hρ1 hη0 hη8
        (abs_gaussianQuantile_le_of_mem_Icc hη0 (by linarith) ha')
        (abs_gaussianQuantile_le_of_mem_Icc hη0 (by linarith) hb')
      have h1 : |su * u| = |u| := by rw [abs_mul, hsu, one_mul]
      have h2 : |sv * v| = |v| := by rw [abs_mul, hsv, one_mul]
      have hb_term : ∀ c q : ℝ, |q| ≤ M4 → c * q ≤ |c| * M4 := fun c q hq =>
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg _))
      have t0 := hb_term ((su * u) ^ 4) _ hqt.1
      have t1 := hb_term (4 * (su * u) ^ 3 * (sv * v)) _ hqt.2.1
      have t2 := hb_term (6 * (su * u) ^ 2 * (sv * v) ^ 2) _ hqt.2.2.1
      have t3 := hb_term (4 * (su * u) * (sv * v) ^ 3) _ hqt.2.2.2.1
      have t4 := hb_term ((sv * v) ^ 4) _ hqt.2.2.2.2
      simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), h1, h2] at t0 t1 t2 t3 t4
      have hexp : M4 * (|u| + |v|) ^ 4 =
          |u| ^ 4 * M4 + 4 * |u| ^ 3 * |v| * M4 + 6 * |u| ^ 2 * |v| ^ 2 * M4 +
            4 * |u| * |v| ^ 3 * M4 + |v| ^ 4 * M4 := by ring
      linarith
    have hmc := segment_corners_mem_Icc hr hap ham hbp hbm
    have hpp := hpt 1 1 (by norm_num) (by norm_num)
      (by simpa using hmc.1) (by simpa using hmc.2.2.1)
    have hmm := hpt (-1) (-1) (by norm_num) (by norm_num)
      (by simpa [← sub_eq_add_neg] using hmc.2.1) (by simpa [← sub_eq_add_neg] using hmc.2.2.2)
    have hpm := hpt 1 (-1) (by norm_num) (by norm_num) (by simpa using hmc.1)
      (by simpa [← sub_eq_add_neg] using hmc.2.2.2)
    have hmp := hpt (-1) 1 (by norm_num) (by norm_num)
      (by simpa [← sub_eq_add_neg] using hmc.2.1) (by simpa using hmc.2.2.1)
    unfold defectD4
    have hw1 : 0 ≤ (1 + ρ) / 4 := by linarith
    have hw2 : 0 ≤ (1 - ρ) / 4 := by linarith
    nlinarith
  have hmain := twoPointBorellDefect_ray_taylor_le hρ zero_le_one 1 hmem
    (K := M4 * (|u| + |v|) ^ 4) (fun r hr => by simpa using hd4_le r hr)
  have hd2 := defectD2_zero_nonpos (a := a) (b := b) (u := u) (v := v) hρ0 hρ1
  simp only [one_mul, one_pow, mul_one] at hmain
  linarith

/-- **Lemma 4.3 (Part 3b — Quartic bound in `u⁴ + v⁴`)**: on `S_η = [η, 1 - η]²`,
`Δ_ρ(a, b; u, v) ≤ (ρ / (s⁵ η³)) (u⁴ + v⁴)`. -/
theorem twoPointBorellDefect_le_quartic {ρ η a b u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η)) :
    twoPointBorellDefect ρ a b u v ≤
      ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3) * (u ^ 4 + v ^ 4) := by
  have hq := twoPointBorellDefect_le_quartic_add hρ0 hρ1 hη0 hη8 hap ham hbp hbm
  have h8 : (|u| + |v|) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
    have h1 : (|u| + |v|) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
      nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
    have h2 : (u ^ 2 + v ^ 2) ^ 2 ≤ 2 * (u ^ 4 + v ^ 4) := by
      nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
    calc (|u| + |v|) ^ 4 = ((|u| + |v|) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = 4 * (u ^ 2 + v ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * (u ^ 4 + v ^ 4)) := by linarith
      _ = 8 * (u ^ 4 + v ^ 4) := by ring
  have h2pi : (2 : ℝ) < √(2 * π) := by linarith [sqrt_two_pi_gt_five_halves]
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_one_sub_sq_pos hρ0 hρ1
  have hcoeff : (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) * 8 ≤
      ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3) := by
    have heq : (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) * 8 =
        (2 / √(2 * π)) * (ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3)) := by
      field_simp [hs.ne', hη0.ne']; ring
    rw [heq]
    have hlt1 : 2 / √(2 * π) ≤ 1 := (div_le_one (by positivity)).2 h2pi.le
    exact mul_le_of_le_one_left (by positivity) hlt1
  calc twoPointBorellDefect ρ a b u v
      ≤ (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) * (8 * (u ^ 4 + v ^ 4)) :=
        hq.trans (mul_le_mul_of_nonneg_left h8 (by positivity))
    _ = ((1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) * 8) * (u ^ 4 + v ^ 4) := by
        ring
    _ ≤ ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3) * (u ^ 4 + v ^ 4) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)

/-- The aspect-ratio threshold `κ₁(ρ, η) = (1 + √(1 - ρ²)) / (√(2π) ρ φ(Φ⁻¹(1 - η)))` beyond
which the 2-point discrete Borell defect is strictly nonpositive on `S_η`. -/
@[expose] noncomputable def borellAspectThreshold (ρ η : ℝ) : ℝ :=
  (1 + √(1 - ρ ^ 2)) / (√(2 * π) * ρ * φ (gaussianQuantile (1 - η)))

/-- The positive-cross Hessian quadratic form `u² Λ_{aa} + 2 u v Λ_{ab} + v² Λ_{bb}` is nonpositive
on `S_η = [η, 1 - η]²` whenever `u ≥ κ₁(ρ, η) v > 0`. -/
private theorem hessian_quad_nonpos_of_aspect_ge {ρ η u v a' b' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hratio : borellAspectThreshold ρ η * v ≤ u)
    (hb' : b' ∈ Icc η (1 - η)) :
    u ^ 2 * qAA ρ (gaussianQuantile a') (gaussianQuantile b') +
      2 * u * v * qAB ρ (gaussianQuantile a') (gaussianQuantile b') +
      v ^ 2 * qBB ρ (gaussianQuantile a') (gaussianQuantile b') ≤ 0 := by
  have hρ := abs_lt_one_of_pos_lt hρ0 hρ1
  have hs := sqrt_one_sub_sq_pos hρ0 hρ1
  have hs2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := sq_sqrt (by nlinarith)
  set T := gaussianQuantile (1 - η)
  have hφT_pos : 0 < φ T := gaussianPDFReal_pos 0 1 T one_ne_zero
  set X := u / φ (gaussianQuantile a')
  set Y := v / φ (gaussianQuantile b')
  have hφ1 : 0 < φ (gaussianQuantile a') := gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hφ2 : 0 < φ (gaussianQuantile b') := gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hφ1_le : φ (gaussianQuantile a') ≤ (√(2 * π))⁻¹ := by
    simpa [NNReal.coe_one, mul_one] using gaussianPDFReal_le 0 1 (gaussianQuantile a')
  have hφ2_ge : φ T ≤ φ (gaussianQuantile b') :=
    gaussianPDFReal_std_ge_of_abs_le (abs_gaussianQuantile_le_of_mem_Icc hη0 (by linarith) hb')
  have hXY : (1 + √(1 - ρ ^ 2)) / ρ ≤ X / Y := by
    rw [show X / Y = (u / v) * (φ (gaussianQuantile b') / φ (gaussianQuantile a')) by
      simp only [X, Y]; field_simp [hφ1.ne', hφ2.ne', hv_pos.ne']]
    have h1 : borellAspectThreshold ρ η ≤ u / v := (le_div_iff₀ hv_pos).2 hratio
    have h2 : √(2 * π) * φ T ≤ φ (gaussianQuantile b') / φ (gaussianQuantile a') := by
      rw [le_div_iff₀ hφ1]
      exact ((mul_le_mul_of_nonneg_left hφ1_le (by positivity)).trans_eq
        (by field_simp)).trans hφ2_ge
    calc (1 + √(1 - ρ ^ 2)) / ρ = borellAspectThreshold ρ η * (√(2 * π) * φ T) := by
          unfold borellAspectThreshold; simp only [T] at hφT_pos ⊢
          field_simp [hρ0.ne', hφT_pos.ne']
      _ ≤ (u / v) * (φ (gaussianQuantile b') / φ (gaussianQuantile a')) :=
          mul_le_mul h1 h2 (by positivity) (div_nonneg hu_pos.le hv_pos.le)
  have hquad : -ρ * (X / Y) ^ 2 + 2 * (X / Y) - ρ ≤ 0 := by
    set L := X / Y
    have hroot : -ρ * L ^ 2 + 2 * L - ρ =
        -ρ * ((L - (1 + √(1 - ρ ^ 2)) / ρ) * (L - (1 - √(1 - ρ ^ 2)) / ρ)) := by
      field_simp [hρ0.ne']; nlinarith [hs2]
    rw [hroot]
    have hf1 : 0 ≤ L - (1 + √(1 - ρ ^ 2)) / ρ := sub_nonneg.2 hXY
    have hf2 : 0 ≤ L - (1 - √(1 - ρ ^ 2)) / ρ := by
      have hsub : 1 - √(1 - ρ ^ 2) ≤ 1 + √(1 - ρ ^ 2) := by linarith
      linarith [div_le_div_of_nonneg_right hsub hρ0.le]
    nlinarith [mul_nonneg hf1 hf2]
  have hrew : u ^ 2 * qAA ρ (gaussianQuantile a') (gaussianQuantile b') +
      2 * u * v * qAB ρ (gaussianQuantile a') (gaussianQuantile b') +
      v ^ 2 * qBB ρ (gaussianQuantile a') (gaussianQuantile b') =
      bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') * Y ^ 2 *
        (-ρ * (X / Y) ^ 2 + 2 * (X / Y) - ρ) := by
    unfold qAA qAB qBB; simp only [X, Y]; field_simp [hφ1.ne', hφ2.ne', hv_pos.ne']; ring
  rw [hrew]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (bivariateGaussianPDF_pos hρ _ _).le (sq_nonneg Y)) hquad

/-- **Lemma 4.3 (Part 4 — Unbalanced-ratio negativity)**: on `S_η = [η, 1 - η]²`, if `0 < u v`
and `|u| ≥ κ₁ |v|` or `|v| ≥ κ₁ |u|`, then `Δ_ρ(a, b; u, v) ≤ 0`. -/
theorem twoPointBorellDefect_le_zero_of_unbalanced {ρ η a b u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η))
    (huv : 0 < u * v)
    (hunbal : borellAspectThreshold ρ η * |v| ≤ |u| ∨ borellAspectThreshold ρ η * |u| ≤ |v|) :
    twoPointBorellDefect ρ a b u v ≤ 0 := by
  have hρ := abs_lt_one_of_pos_lt hρ0 hρ1
  wlog hu_pos : 0 < u generalizing u v
  · have hu_neg : u < 0 := lt_of_le_of_ne (not_lt.1 hu_pos) (fun h => by simp [h] at huv)
    rw [← twoPointBorellDefect_neg_neg]
    exact this (by simpa [← sub_eq_add_neg] using ham) (by simpa [sub_neg_eq_add] using hap)
      (by simpa [← sub_eq_add_neg] using hbm) (by simpa [sub_neg_eq_add] using hbp)
      (by nlinarith) (by simpa only [abs_neg] using hunbal) (by linarith)
  have hv_pos : 0 < v := pos_of_mul_pos_right huv hu_pos.le
  wlog hratio : borellAspectThreshold ρ η * v ≤ u generalizing a b u v
  · rw [← twoPointBorellDefect_comm hρ.le]
    have hother : borellAspectThreshold ρ η * u ≤ v := by
      rw [abs_of_pos hu_pos, abs_of_pos hv_pos] at hunbal
      exact hunbal.resolve_left hratio
    exact this hbp hbm hap ham (by linarith)
      (Or.inl (by rwa [abs_of_pos hu_pos, abs_of_pos hv_pos])) hv_pos hu_pos hother
  have hQ_neg : ∀ a' b' : ℝ,
      u ^ 2 * qAA ρ (gaussianQuantile a') (gaussianQuantile b') -
        2 * u * v * qAB ρ (gaussianQuantile a') (gaussianQuantile b') +
        v ^ 2 * qBB ρ (gaussianQuantile a') (gaussianQuantile b') ≤ 0 := fun a' b' => by
    unfold qAA qAB qBB
    have hq : 0 ≤ bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') :=
      (bivariateGaussianPDF_pos hρ _ _).le
    have h1 : 0 ≤ φ (gaussianQuantile a') := gaussianPDFReal_nonneg 0 1 _
    have h2 : 0 ≤ φ (gaussianQuantile b') := gaussianPDFReal_nonneg 0 1 _
    rw [show u ^ 2 * (-ρ * bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') /
          φ (gaussianQuantile a') ^ 2) -
        2 * u * v * (bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') /
          (φ (gaussianQuantile a') * φ (gaussianQuantile b'))) +
        v ^ 2 * (-ρ * bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') /
          φ (gaussianQuantile b') ^ 2) =
      -(u ^ 2 * (ρ * bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') /
          φ (gaussianQuantile a') ^ 2) +
        2 * u * v * (bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') /
          (φ (gaussianQuantile a') * φ (gaussianQuantile b'))) +
        v ^ 2 * (ρ * bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') /
          φ (gaussianQuantile b') ^ 2)) by ring]
    exact neg_nonpos.2 (by positivity)
  have hd2_nonpos : ∀ r ∈ Icc (0 : ℝ) 1, defectD2 ρ a b u v r ≤ 0 := fun r hr => by
    have hmem := segment_corners_mem_Icc hr hap ham hbp hbm
    unfold defectD2
    have h1 := hessian_quad_nonpos_of_aspect_ge (a' := a + r * u)
      hρ0 hρ1 hη0 hη8 hu_pos hv_pos hratio hmem.2.2.1
    have h2 := hessian_quad_nonpos_of_aspect_ge (a' := a - r * u)
      hρ0 hρ1 hη0 hη8 hu_pos hv_pos hratio hmem.2.2.2
    have h3 := hQ_neg (a + r * u) (b - r * v)
    have h4 := hQ_neg (a - r * u) (b + r * v)
    have hw1 : 0 ≤ (1 + ρ) / 4 := by linarith
    have hw2 : 0 ≤ (1 - ρ) / 4 := by linarith
    simp only [one_mul, neg_mul, mul_neg, neg_sq, ← sub_eq_add_neg] at h1 h2 h3 h4 ⊢
    nlinarith
  have hmain := le_zero_of_second_deriv_nonpos
    (g := fun r => twoPointBorellDefect ρ a b (r * u) (r * v))
    (g' := defectD1 ρ a b u v) (g'' := defectD2 ρ a b u v) zero_le_one
    (by simp [twoPointBorellDefect_zero]) (defectD1_zero ρ a b u v)
    (fun r hr =>
      have h := segment_corners_mem_Icc hr hap ham hbp hbm
      hasDerivAt_defect_one hρ (mem_Ioo_of_mem_Icc_eta hη0 h.1) (mem_Ioo_of_mem_Icc_eta hη0 h.2.1)
        (mem_Ioo_of_mem_Icc_eta hη0 h.2.2.1) (mem_Ioo_of_mem_Icc_eta hη0 h.2.2.2))
    (fun r hr =>
      have h := segment_corners_mem_Icc hr hap ham hbp hbm
      hasDerivAt_defect_two hρ (mem_Ioo_of_mem_Icc_eta hη0 h.1) (mem_Ioo_of_mem_Icc_eta hη0 h.2.1)
        (mem_Ioo_of_mem_Icc_eta hη0 h.2.2.1) (mem_Ioo_of_mem_Icc_eta hη0 h.2.2.2))
    hd2_nonpos
  simpa only [one_mul] using hmain

/-! ### Interpolated mixed-exponent pointwise bounds (Lemma 4.3, Part 5) -/

/-- Elementary subadditivity `(x + y)^θ ≤ x^θ + y^θ` for `0 ≤ x, y` and `0 < θ ≤ 1`. -/
private theorem add_rpow_le_rpow_add_of_le_one {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (x + y) ^ θ ≤ x ^ θ + y ^ θ := by
  have hunit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ t ^ θ := fun t ht0 ht1 => by
    rcases ht0.eq_or_lt with rfl | ht_pos
    · simp [Real.zero_rpow hθ0.ne']
    · conv_lhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hθ1
  rcases (add_nonneg hx hy).eq_or_lt with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, Real.zero_rpow hθ0.ne']
  · have h1 : x / (x + y) ≤ (x / (x + y)) ^ θ :=
      hunit _ (div_nonneg hx hpos.le) ((div_le_one hpos).2 (by linarith))
    have h2 : y / (x + y) ≤ (y / (x + y)) ^ θ :=
      hunit _ (div_nonneg hy hpos.le) ((div_le_one hpos).2 (by linarith))
    have hsum : 1 ≤ (x / (x + y)) ^ θ + (y / (x + y)) ^ θ := by
      have : x / (x + y) + y / (x + y) = 1 := by field_simp [hpos.ne']
      linarith
    rw [Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le, ← add_div,
      one_le_div (Real.rpow_pos_of_pos hpos θ)] at hsum
    exact hsum

/-- A strictly positive 2-point Borell defect forces `0 < u * v`. -/
private theorem mul_pos_of_twoPointBorellDefect_pos {ρ η a b u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η))
    (hpos : 0 < twoPointBorellDefect ρ a b u v) : 0 < u * v := by
  by_contra hle
  push Not at hle
  linarith [twoPointBorellDefect_le_zero_of_mul_nonpos hρ0 hρ1
    (mem_Ioo_of_mem_Icc_eta hη0 hap) (mem_Ioo_of_mem_Icc_eta hη0 ham)
    (mem_Ioo_of_mem_Icc_eta hη0 hbp) (mem_Ioo_of_mem_Icc_eta hη0 hbm) hle]

/-- **Lemma 4.3 (Part 5a — Zero-`κ` interpolated mixed bound)**: with
`θ₁ = (1 - ρ²) / (3 (1 + ρ²)) ∈ (0, 1 / 3)`, on `S_η = [η, 1 - η]²`:
`Δ_ρ(a, b; u, v) ≤ 2^{-(1 - θ₁)} (ρ / (s^{1 + 4θ₁} η^{1 + 2θ₁}))`
`  (|u|^{1 + 3θ₁}|v|^{1 - θ₁} + |u|^{1 - θ₁}|v|^{1 + 3θ₁})`. -/
theorem twoPointBorellDefect_le_mixed_zeroKappa {ρ η a b u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η)) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    twoPointBorellDefect ρ a b u v ≤
      (2 : ℝ) ^ (-(1 - θ₁)) *
        (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁))) *
        (|u| ^ (1 + 3 * θ₁) * |v| ^ (1 - θ₁) + |u| ^ (1 - θ₁) * |v| ^ (1 + 3 * θ₁)) := by
  intro θ₁
  have hs := sqrt_one_sub_sq_pos hρ0 hρ1
  have hθ0 : 0 < θ₁ := div_pos (by nlinarith) (by positivity)
  have hθ1 : θ₁ < 1 / 3 := by
    simp only [θ₁]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h1mθ : 0 < 1 - θ₁ := by linarith
  by_cases hpos : twoPointBorellDefect ρ a b u v ≤ 0
  · exact hpos.trans (by positivity)
  push Not at hpos
  have huv_pos := mul_pos_of_twoPointBorellDefect_pos hρ0 hρ1 hη0 hap ham hbp hbm hpos
  have hb := twoPointBorellDefect_le_bilinear hρ0 hρ1 hη0 hη8 hap ham hbp hbm huv_pos.le
  have hq := twoPointBorellDefect_le_quartic hρ0 hρ1 hη0 hη8 hap ham hbp hbm
  rw [show u * v = |u| * |v| by rw [← abs_mul, abs_of_pos huv_pos]] at hb
  have hu_pos : 0 < |u| := abs_pos.2 (left_ne_zero_of_mul huv_pos.ne')
  have hv_pos : 0 < |v| := abs_pos.2 (right_ne_zero_of_mul huv_pos.ne')
  have hsub : (u ^ 4 + v ^ 4) ^ θ₁ ≤ |u| ^ (4 * θ₁) + |v| ^ (4 * θ₁) := by
    rw [show u ^ 4 = |u| ^ (4 : ℝ) by rw [Real.rpow_ofNat, Even.pow_abs (by decide : Even 4)],
      show v ^ 4 = |v| ^ (4 : ℝ) by rw [Real.rpow_ofNat, Even.pow_abs (by decide : Even 4)]]
    refine (add_rpow_le_rpow_add_of_le_one (by positivity) (by positivity) hθ0
      (by linarith)).trans_eq ?_
    rw [← Real.rpow_mul (abs_nonneg u), ← Real.rpow_mul (abs_nonneg v)]
  have hq_split : (ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3) * (u ^ 4 + v ^ 4)) ^ θ₁ ≤
      (ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3)) ^ θ₁ * (|u| ^ (4 * θ₁) + |v| ^ (4 * θ₁)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left hsub (by positivity)
  calc twoPointBorellDefect ρ a b u v
      = twoPointBorellDefect ρ a b u v ^ (1 - θ₁) * twoPointBorellDefect ρ a b u v ^ θ₁ := by
          rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    _ ≤ (ρ / (2 * √(1 - ρ ^ 2) * η) * (|u| * |v|)) ^ (1 - θ₁) *
          (ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3) * (u ^ 4 + v ^ 4)) ^ θ₁ :=
        mul_le_mul (Real.rpow_le_rpow hpos.le hb h1mθ.le)
          (Real.rpow_le_rpow hpos.le hq hθ0.le) (by positivity) (by positivity)
    _ ≤ (ρ / (2 * √(1 - ρ ^ 2) * η) * (|u| * |v|)) ^ (1 - θ₁) *
          ((ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3)) ^ θ₁ * (|u| ^ (4 * θ₁) + |v| ^ (4 * θ₁))) :=
        mul_le_mul_of_nonneg_left hq_split (by positivity)
    _ = (2 : ℝ) ^ (-(1 - θ₁)) *
          (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁))) *
          (|u| ^ (1 + 3 * θ₁) * |v| ^ (1 - θ₁) + |u| ^ (1 - θ₁) * |v| ^ (1 + 3 * θ₁)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (abs_nonneg u) (abs_nonneg v),
          Real.div_rpow hρ0.le (by positivity), Real.mul_rpow (by positivity) hη0.le,
          Real.mul_rpow (by norm_num) hs.le, Real.div_rpow hρ0.le (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast √(1 - ρ ^ 2) 5, ← Real.rpow_mul hs.le,
          ← Real.rpow_natCast η 3, ← Real.rpow_mul hη0.le, Real.rpow_neg (by norm_num)]
        have hρ_comb : ρ ^ (1 - θ₁) * ρ ^ θ₁ = ρ := by
          rw [← Real.rpow_add hρ0, sub_add_cancel, Real.rpow_one]
        have hs_comb : √(1 - ρ ^ 2) ^ (1 - θ₁) * √(1 - ρ ^ 2) ^ ((5 : ℕ) * θ₁) =
            √(1 - ρ ^ 2) ^ (1 + 4 * θ₁) := by rw [← Real.rpow_add hs]; congr 1; push_cast; ring
        have hη_comb : η ^ (1 - θ₁) * η ^ ((3 : ℕ) * θ₁) = η ^ (1 + 2 * θ₁) := by
          rw [← Real.rpow_add hη0]; congr 1; push_cast; ring
        have hu_comb : |u| ^ (1 - θ₁) * |u| ^ (4 * θ₁) = |u| ^ (1 + 3 * θ₁) := by
          rw [← Real.rpow_add hu_pos]; congr 1; ring
        have hv_comb : |v| ^ (1 - θ₁) * |v| ^ (4 * θ₁) = |v| ^ (1 + 3 * θ₁) := by
          rw [← Real.rpow_add hv_pos]; congr 1; ring
        have hconst :
            ρ ^ (1 - θ₁) / ((2 : ℝ) ^ (1 - θ₁) * √(1 - ρ ^ 2) ^ (1 - θ₁) * η ^ (1 - θ₁)) *
              (ρ ^ θ₁ / (√(1 - ρ ^ 2) ^ ((5 : ℕ) * θ₁) * η ^ ((3 : ℕ) * θ₁))) =
            ((2 : ℝ) ^ (1 - θ₁))⁻¹ * (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁))) := by
          rw [div_mul_div_comm, hρ_comb, show (2 : ℝ) ^ (1 - θ₁) * √(1 - ρ ^ 2) ^ (1 - θ₁) *
              η ^ (1 - θ₁) * (√(1 - ρ ^ 2) ^ ((5 : ℕ) * θ₁) * η ^ ((3 : ℕ) * θ₁)) =
              (2 : ℝ) ^ (1 - θ₁) * (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁)) by
            rw [← hs_comb, ← hη_comb]; ring]
          have h2ne : (2 : ℝ) ^ (1 - θ₁) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
          have hdn : √(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁) ≠ 0 := by positivity
          field_simp [h2ne, hdn]
        have huv_exp : |u| ^ (1 - θ₁) * |v| ^ (1 - θ₁) * (|u| ^ (4 * θ₁) + |v| ^ (4 * θ₁)) =
            |u| ^ (1 + 3 * θ₁) * |v| ^ (1 - θ₁) + |u| ^ (1 - θ₁) * |v| ^ (1 + 3 * θ₁) := by
          rw [mul_add, show |u| ^ (1 - θ₁) * |v| ^ (1 - θ₁) * |u| ^ (4 * θ₁) =
              (|u| ^ (1 - θ₁) * |u| ^ (4 * θ₁)) * |v| ^ (1 - θ₁) by ring,
            show |u| ^ (1 - θ₁) * |v| ^ (1 - θ₁) * |v| ^ (4 * θ₁) =
              |u| ^ (1 - θ₁) * (|v| ^ (1 - θ₁) * |v| ^ (4 * θ₁)) by ring, hu_comb, hv_comb]
        rw [← hconst, ← huv_exp]; ring

/-- The **sharp mixed-exponent prefactor** `A₂*(ρ)` for the direct discrete Borell and
Majority is Stablest theorem (sharpening `A₂(ρ)` by `2^{-2ρ/(1+ρ)}` via the exact `ρ / 4`
rectangle decomposition):
`A₂*(ρ) = (ρ / 2)^((3ρ - 1) / (1 + ρ)) / (1 - ρ²)^((5 - 3ρ) / (2 (1 + ρ)))`. -/
@[expose] noncomputable def discreteBorellConst (ρ : ℝ) : ℝ :=
  (ρ / 2) ^ ((3 * ρ - 1) / (1 + ρ)) / (1 - ρ ^ 2) ^ ((5 - 3 * ρ) / (2 * (1 + ρ)))

theorem discreteBorellConst_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < discreteBorellConst ρ := by
  unfold discreteBorellConst
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  positivity

/-- Balanced quartic bound on `S_η = [η, 1 - η]²`: whenever `0 < Δ_ρ(a, b; u, v)`, the aspect
ratio is bounded by `κ₁(ρ, η) < 2 / (√(2π) ρ η)`, yielding `Δ_ρ ≤ (2 / (ρ s⁵ η⁵)) u² v²`. -/
private theorem twoPointBorellDefect_le_balanced_quartic {ρ η a b u v : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η))
    (hpos : 0 < twoPointBorellDefect ρ a b u v) :
    twoPointBorellDefect ρ a b u v ≤
      2 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5) * (u ^ 2 * v ^ 2) := by
  have hs := sqrt_one_sub_sq_pos hρ0 hρ1
  have huv_pos := mul_pos_of_twoPointBorellDefect_pos hρ0 hρ1 hη0 hap ham hbp hbm hpos
  set κ := borellAspectThreshold ρ η
  have hbal1 : |u| < κ * |v| := by
    by_contra hge; push Not at hge
    linarith [twoPointBorellDefect_le_zero_of_unbalanced hρ0 hρ1 hη0 hη8
      hap ham hbp hbm huv_pos (Or.inl hge)]
  have hbal2 : |v| < κ * |u| := by
    by_contra hge; push Not at hge
    linarith [twoPointBorellDefect_le_zero_of_unbalanced hρ0 hρ1 hη0 hη8
      hap ham hbp hbm huv_pos (Or.inr hge)]
  set T := gaussianQuantile (1 - η)
  have hT1 : 1 < T := one_lt_gaussianQuantile_one_sub hη0 hη8
  have hφT_pos : 0 < φ T := gaussianPDFReal_pos 0 1 T one_ne_zero
  have hκ_gt_one : 1 < κ := by
    unfold κ borellAspectThreshold; rw [one_lt_div (by positivity)]
    have h1 := sqrt_two_pi_mul_gaussianPDFReal_lt_one (by linarith : T ≠ 0)
    have h2 : √(2 * π) * ρ * φ T < 1 :=
      (show √(2 * π) * ρ * φ T = ρ * (√(2 * π) * φ T) by ring).trans_lt
        ((mul_lt_mul' hρ1.le h1 (by positivity) zero_lt_one).trans_eq (one_mul 1))
    linarith
  have hκ_lt : κ < 2 / (√(2 * π) * ρ * η) := by
    unfold κ borellAspectThreshold
    have hφ_gt : η < φ T := lt_gaussianPDFReal_gaussianQuantile_one_sub hη0 hη8
    have hs_lt : √(1 - ρ ^ 2) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; nlinarith
    exact (div_lt_div_of_pos_right (by linarith) (by positivity)).trans
      (div_lt_div_of_pos_left two_pos (by positivity)
        (mul_lt_mul_of_pos_left hφ_gt (by positivity)))
  have hsum4_le : (|u| + |v|) ^ 4 ≤ 16 * κ ^ 2 * (u ^ 2 * v ^ 2) := by
    have hκ_pos : 0 < κ := zero_lt_one.trans hκ_gt_one
    have hprod_le : (|u| + |v|) ^ 2 ≤ 4 * κ * (|u| * |v|) := by
      have h1 : 0 ≤ (κ * |v| - |u|) * (κ * |u| - |v|) := mul_nonneg (by linarith) (by linarith)
      have h2 : |u| ^ 2 + |v| ^ 2 ≤ (κ + κ⁻¹) * (|u| * |v|) := by
        rw [show (κ + κ⁻¹) * (|u| * |v|) = (κ ^ 2 + 1) * (|u| * |v|) / κ by
          field_simp [hκ_pos.ne'], le_div_iff₀ hκ_pos]
        nlinarith
      have h3 : κ + 2 + κ⁻¹ ≤ 4 * κ := by linarith [inv_le_one_of_one_le₀ hκ_gt_one.le]
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (abs_nonneg u) (abs_nonneg v))
      nlinarith
    exact ((show (|u| + |v|) ^ 4 = ((|u| + |v|) ^ 2) ^ 2 by ring).trans_le
      (pow_le_pow_left₀ (sq_nonneg _) hprod_le 2)).trans_eq
      (by rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring)
  have hq := twoPointBorellDefect_le_quartic_add hρ0 hρ1 hη0 hη8 hap ham hbp hbm
  have hκ2 : κ ^ 2 ≤ 4 / (2 * π * ρ ^ 2 * η ^ 2) := by
    have hsq := pow_le_pow_left₀ (zero_lt_one.trans hκ_gt_one).le hκ_lt.le 2
    rw [div_pow, show (√(2 * π) * ρ * η) ^ 2 = 2 * π * ρ ^ 2 * η ^ 2 by
      rw [mul_pow, mul_pow, sq_sqrt (by positivity)]] at hsq
    norm_num at hsq; exact hsq
  have h2pi3 : (8 : ℝ) < (2 * π) * √(2 * π) := by nlinarith [pi_gt_d2, sqrt_two_pi_gt_five_halves]
  have hcoeff :
      (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) *
        (16 * (4 / (2 * π * ρ ^ 2 * η ^ 2))) ≤ 2 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5) := by
    rw [show (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) *
        (16 * (4 / (2 * π * ρ ^ 2 * η ^ 2))) =
        (16 / ((2 * π) * √(2 * π))) * (1 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5)) by
      field_simp [pi_ne_zero, hρ0.ne', hs.ne', hη0.ne']; ring]
    have h16 : 16 / ((2 * π) * √(2 * π)) ≤ 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
    exact (mul_le_mul_of_nonneg_right h16 (by positivity)).trans_eq (by ring)
  calc twoPointBorellDefect ρ a b u v
      ≤ (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) *
          (16 * κ ^ 2 * (u ^ 2 * v ^ 2)) :=
        hq.trans (mul_le_mul_of_nonneg_left hsum4_le (by positivity))
    _ ≤ (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) *
          (16 * (4 / (2 * π * ρ ^ 2 * η ^ 2)) * (u ^ 2 * v ^ 2)) := by gcongr
    _ = ((1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) *
          (16 * (4 / (2 * π * ρ ^ 2 * η ^ 2)))) * (u ^ 2 * v ^ 2) := by ring
    _ ≤ 2 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5) * (u ^ 2 * v ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)

/-- **Lemma 4.3 (Part 5b — Exact hypercontractive-exponent mixed bound)**: on `S_η = [η, 1 - η]²`,
with `p_* = 2 / (1 + ρ)`,
`Δ_ρ(a, b; u, v) ≤ A₂*(ρ) η^{-(5 - 3ρ)/(1 + ρ)} |u|^{p_*} |v|^{p_*}`. -/
theorem twoPointBorellDefect_le_mixed_rpow {ρ η a b u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η)) :
    twoPointBorellDefect ρ a b u v ≤
      discreteBorellConst ρ * η ^ (-((5 - 3 * ρ) / (1 + ρ))) *
        |u| ^ (2 / (1 + ρ)) * |v| ^ (2 / (1 + ρ)) := by
  have hs := sqrt_one_sub_sq_pos hρ0 hρ1
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1p : 0 < 1 + ρ := by linarith
  have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
  by_cases hpos : twoPointBorellDefect ρ a b u v ≤ 0
  · have := discreteBorellConst_pos hρ0 hρ1
    exact hpos.trans (by positivity)
  push Not at hpos
  have huv_pos := mul_pos_of_twoPointBorellDefect_pos hρ0 hρ1 hη0 hap ham hbp hbm hpos
  have hu_pos : 0 < |u| := abs_pos.2 (left_ne_zero_of_mul huv_pos.ne')
  have hv_pos : 0 < |v| := abs_pos.2 (right_ne_zero_of_mul huv_pos.ne')
  have hq_bal := twoPointBorellDefect_le_balanced_quartic hρ0 hρ1 hη0 hη8 hap ham hbp hbm hpos
  -- Interpolate `(bilinear)^{2ρ/(1+ρ)} * (balanced quartic)^{(1-ρ)/(1+ρ)}`.
  set θ₂ := (1 - ρ) / (1 + ρ)
  have hθ2_pos : 0 < θ₂ := div_pos h1m h1p
  have h1mθ2 : 1 - θ₂ = 2 * ρ / (1 + ρ) := by simp only [θ₂]; field_simp [h1p.ne']; ring
  have h1mθ2_pos : 0 < 1 - θ₂ := by rw [h1mθ2]; positivity
  have hb := twoPointBorellDefect_le_bilinear hρ0 hρ1 hη0 hη8 hap ham hbp hbm huv_pos.le
  rw [show u * v = |u| * |v| by rw [← abs_mul, abs_of_pos huv_pos]] at hb
  rw [show u ^ 2 * v ^ 2 = (|u| * |v|) ^ (2 : ℝ) by rw [Real.rpow_two, mul_pow, sq_abs, sq_abs]]
    at hq_bal
  calc twoPointBorellDefect ρ a b u v
      = twoPointBorellDefect ρ a b u v ^ (1 - θ₂) * twoPointBorellDefect ρ a b u v ^ θ₂ := by
          rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    _ ≤ (ρ / (2 * √(1 - ρ ^ 2) * η) * (|u| * |v|)) ^ (1 - θ₂) *
          (2 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5) * (|u| * |v|) ^ (2 : ℝ)) ^ θ₂ :=
        mul_le_mul (Real.rpow_le_rpow hpos.le hb h1mθ2_pos.le)
          (Real.rpow_le_rpow hpos.le hq_bal hθ2_pos.le) (by positivity) (by positivity)
    _ = discreteBorellConst ρ * η ^ (-((5 - 3 * ρ) / (1 + ρ))) *
          |u| ^ (2 / (1 + ρ)) * |v| ^ (2 / (1 + ρ)) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ ρ / (2 * √(1 - ρ ^ 2) * η)) (by positivity),
          Real.mul_rpow (by positivity : 0 ≤ 2 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5)) (by positivity),
          ← Real.rpow_mul (by positivity : 0 ≤ |u| * |v|)]
        have huv_pow : (|u| * |v|) ^ (1 - θ₂) * (|u| * |v|) ^ (2 * θ₂) =
            |u| ^ (2 / (1 + ρ)) * |v| ^ (2 / (1 + ρ)) := by
          rw [← Real.rpow_add (mul_pos hu_pos hv_pos), Real.mul_rpow (abs_nonneg u) (abs_nonneg v),
            show (1 - θ₂) + 2 * θ₂ = 2 / (1 + ρ) by simp only [θ₂]; field_simp [h1p.ne']; ring]
        have h1 : (ρ / (2 * √(1 - ρ ^ 2) * η)) ^ (1 - θ₂) =
            (ρ / 2) ^ (1 - θ₂) * √(1 - ρ ^ 2) ^ (-(1 - θ₂)) * η ^ (-(1 - θ₂)) := by
          rw [show ρ / (2 * √(1 - ρ ^ 2) * η) = (ρ / 2) * (√(1 - ρ ^ 2))⁻¹ * η⁻¹ by
              field_simp [hs.ne', hη0.ne'],
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hs.le, Real.inv_rpow hη0.le, Real.rpow_neg hs.le, Real.rpow_neg hη0.le]
        have h2 : (2 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5)) ^ θ₂ =
            (ρ / 2) ^ (-θ₂) * √(1 - ρ ^ 2) ^ (-(5 * θ₂)) * η ^ (-(5 * θ₂)) := by
          rw [show 2 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5) =
              (ρ / 2)⁻¹ * (√(1 - ρ ^ 2) ^ 5)⁻¹ * (η ^ 5)⁻¹ by
              field_simp [hρ0.ne', hs.ne', hη0.ne'],
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
            Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
            ← Real.rpow_natCast √(1 - ρ ^ 2) 5, ← Real.rpow_mul hs.le,
            ← Real.rpow_natCast η 5, ← Real.rpow_mul hη0.le,
            Real.rpow_neg hs.le, Real.rpow_neg hη0.le]
          push_cast; rfl
        have hρ2_comb : (ρ / 2) ^ (1 - θ₂) * (ρ / 2) ^ (-θ₂) =
            (ρ / 2) ^ ((3 * ρ - 1) / (1 + ρ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; simp only [θ₂]; field_simp [h1p.ne']; ring
        have hs_comb : √(1 - ρ ^ 2) ^ (-(1 - θ₂)) * √(1 - ρ ^ 2) ^ (-(5 * θ₂)) =
            ((1 - ρ ^ 2) ^ ((5 - 3 * ρ) / (2 * (1 + ρ))))⁻¹ := by
          rw [← Real.rpow_add hs, Real.sqrt_eq_rpow, ← Real.rpow_mul h1ρ.le, ← Real.rpow_neg h1ρ.le]
          congr 1; simp only [θ₂]; field_simp [h1p.ne']; ring
        have hη_comb : η ^ (-(1 - θ₂)) * η ^ (-(5 * θ₂)) = η ^ (-((5 - 3 * ρ) / (1 + ρ))) := by
          rw [← Real.rpow_add hη0]; congr 1; simp only [θ₂]; field_simp [h1p.ne']; ring
        rw [h1, h2]
        calc _ = ((ρ / 2) ^ (1 - θ₂) * (ρ / 2) ^ (-θ₂)) *
                (√(1 - ρ ^ 2) ^ (-(1 - θ₂)) * √(1 - ρ ^ 2) ^ (-(5 * θ₂))) *
                (η ^ (-(1 - θ₂)) * η ^ (-(5 * θ₂))) *
                ((|u| * |v|) ^ (1 - θ₂) * (|u| * |v|) ^ (2 * θ₂)) := by ring
          _ = _ := by
              rw [hρ2_comb, hs_comb, hη_comb, huv_pow]; unfold discreteBorellConst; ring

end ProbabilityTheory


