/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Init
public import Mathlib.Analysis.Complex.Hadamard

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard Three Circles Theorem and Extremal Power Series Bound

This module formalizes:
1. `Cslib.Analysis.hadamard_three_circles` and
   `Cslib.Analysis.hadamard_three_circles_rpow`: Hadamard's Three Circles
   Theorem on complex annuli, derived from Mathlib's
   `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'` via the exponential
   strip map `z ↦ r₁ * exp ((log (r₂ / r₁)) * z)`.
2. `Cslib.Analysis.power_series_sup_lower_bound` and
   `Cslib.Analysis.power_series_sup_lower_bound_exists`: an extremal
   `Ω(1 / (log M)^2)` lower bound on the `[0, 1]` supremum norm of complex power series with
   `c 0 = 0`, `c 1 = 1`, and `ℓ₁` coefficient length `∑' i, ‖c i‖ ≤ M` (`M ≥ 3 / 2`).
3. `Cslib.Analysis.best_possible_power_series`: the matching `O(1 / (log M)^2)`
   sharpness upper bound constructed from products of rescaled Chebyshev polynomials.
-/

public section

open Complex Set Filter Real Metric
open scoped Topology

namespace Cslib.Analysis

section ThreeCircles

/-- Exponential lifting `z ↦ r₁ * exp ((log (r₂ / r₁)) * z)` mapping the closed vertical strip
`0 ≤ Re z ≤ 1` onto the closed annulus `r₁ ≤ ‖w‖ ≤ r₂`. -/
private noncomputable def annulusStripMap (r₁ r₂ : ℝ) (z : ℂ) : ℂ :=
  (r₁ : ℂ) * Complex.exp ((Real.log (r₂ / r₁) : ℂ) * z)

private lemma norm_annulusStripMap {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (z : ℂ) :
    ‖annulusStripMap r₁ r₂ z‖ = r₁ * (r₂ / r₁) ^ z.re := by
  rw [annulusStripMap, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr₁, Complex.norm_exp]
  have hre : ((Real.log (r₂ / r₁) : ℂ) * z).re = Real.log (r₂ / r₁) * z.re := by
    simp [Complex.mul_re]
  rw [hre, Real.rpow_def_of_pos (div_pos hr₂ hr₁)]

private lemma annulusStripMap_mem {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ < r₂) {z : ℂ}
    (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖annulusStripMap r₁ r₂ z‖ ∈ Set.Icc r₁ r₂ := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ h
  rw [norm_annulusStripMap hr₁ hr₂ z]
  have h1 : 1 ≤ r₂ / r₁ := (one_le_div hr₁).mpr h.le
  constructor
  · calc
      r₁ = r₁ * (r₂ / r₁) ^ (0 : ℝ) := by simp
      _ ≤ r₁ * (r₂ / r₁) ^ z.re := by
        gcongr
        exact hz.1
  · calc
      r₁ * (r₂ / r₁) ^ z.re ≤ r₁ * (r₂ / r₁) ^ (1 : ℝ) := by
        gcongr
        exact hz.2
      _ = r₂ := by
        rw [Real.rpow_one]
        exact mul_div_cancel₀ r₂ hr₁.ne'

private lemma annulusStripMap_mem_open {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ < r₂) {z : ℂ}
    (hz : z ∈ Complex.HadamardThreeLines.verticalStrip 0 1) :
    ‖annulusStripMap r₁ r₂ z‖ ∈ Set.Ioo r₁ r₂ := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ h
  rw [norm_annulusStripMap hr₁ hr₂ z]
  have h1 : 1 < r₂ / r₁ := (one_lt_div hr₁).mpr h
  constructor
  · calc
      r₁ = r₁ * (r₂ / r₁) ^ (0 : ℝ) := by simp
      _ < r₁ * (r₂ / r₁) ^ z.re :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt h1 hz.1) hr₁
  · calc
      r₁ * (r₂ / r₁) ^ z.re < r₁ * (r₂ / r₁) ^ (1 : ℝ) :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt h1 hz.2) hr₁
      _ = r₂ := by
        rw [Real.rpow_one]
        exact mul_div_cancel₀ r₂ hr₁.ne'

/-- **Hadamard Three Circles Theorem**:
If `f : ℂ → ℂ` is continuous on the closed annulus `{z | r₁ ≤ ‖z‖ ≤ r₂}` and complex-differentiable
on the open annulus `{z | r₁ < ‖z‖ < r₂}` with `0 < r₁ < r₂`, and `M(t)` is the sup-norm of `f` on
`{z | ‖z‖ = t}` satisfying `‖f z‖ ≤ M₁` on `‖z‖ = r₁` and `‖f z‖ ≤ M₂` on `‖z‖ = r₂`, then for every
`r ∈ [r₁, r₂]` and every `z` with `‖z‖ = r`,
`log (r₂ / r₁) * log ‖f z‖ ≤ log (r₂ / r) * log M₁ + log (r / r₁) * log M₂`
(equivalently, `‖f z‖ ^ log (r₂ / r₁) ≤ M₁ ^ log (r₂ / r) * M₂ ^ log (r / r₁)`).
Here we state both the multiplicative form (which handles `f z = 0` or `Mᵢ = 0` cleanly without
`Real.log 0 = 0` junk values) and the logarithmic form when `0 < M₁`, `0 < M₂`, and `f z ≠ 0`. -/
theorem hadamard_three_circles_rpow {f : ℂ → ℂ} {r₁ r₂ r M₁ M₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr : r ∈ Set.Icc r₁ r₂)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    (hf_cont : ContinuousOn f {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂})
    (_hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ z : ℂ, ‖z‖ = r₁ → ‖f z‖ ≤ M₁)
    (hb₂ : ∀ z : ℂ, ‖z‖ = r₂ → ‖f z‖ ≤ M₂)
    {z : ℂ} (hz : ‖z‖ = r) :
    ‖f z‖ ≤ M₁ ^ (Real.log (r₂ / r) / Real.log (r₂ / r₁)) *
      M₂ ^ (Real.log (r / r₁) / Real.log (r₂ / r₁)) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hr_pos : 0 < r := lt_of_lt_of_le hr₁ hr.1
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  set F : ℂ → ℂ := fun w ↦ f (annulusStripMap r₁ r₂ w)
  have hMap_cont : Continuous (annulusStripMap r₁ r₂) := by
    unfold annulusStripMap
    fun_prop
  have hMap_diff : Differentiable ℂ (annulusStripMap r₁ r₂) := by
    unfold annulusStripMap
    fun_prop
  have hF_diff : DifferentiableOn ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    refine hf_diff.comp hMap_diff.differentiableOn ?_
    intro w hw
    exact annulusStripMap_mem_open hr₁ hr₁₂ hw
  have hF_cont : ContinuousOn F (closure (Complex.HadamardThreeLines.verticalStrip 0 1)) := by
    dsimp only [Complex.HadamardThreeLines.verticalStrip]
    rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
    refine hf_cont.comp hMap_cont.continuousOn ?_
    intro w hw
    exact annulusStripMap_mem hr₁ hr₁₂ hw
  have hF_bdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    have hcomp : IsCompact {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} := by
      have heq : {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} = closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁ := by
        ext w
        simp [and_comm]
      rw [heq]
      exact isCompact_closedBall (0 : ℂ) r₂ |>.diff isOpen_ball
    obtain ⟨C, hC⟩ := (hcomp.image_of_continuousOn hf_cont.norm).bddAbove
    refine ⟨C, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    exact hC ⟨annulusStripMap r₁ r₂ w, annulusStripMap_mem hr₁ hr₁₂ hw, rfl⟩
  have hF_left : ∀ w ∈ re ⁻¹' {0}, ‖F w‖ ≤ M₁ := by
    intro w hw
    apply hb₁
    rw [norm_annulusStripMap hr₁ hr₂ w]
    rw [mem_preimage, mem_singleton_iff] at hw
    simp [hw]
  have hF_right : ∀ w ∈ re ⁻¹' {1}, ‖F w‖ ≤ M₂ := by
    intro w hw
    apply hb₂
    rw [norm_annulusStripMap hr₁ hr₂ w]
    rw [mem_preimage, mem_singleton_iff] at hw
    rw [hw, Real.rpow_one]
    exact mul_div_cancel₀ r₂ hr₁.ne'
  -- Pick `w₀` in the closed strip such that `annulusStripMap r₁ r₂ w₀ = z`.
  set t : ℝ := Real.log (r / r₁) / Real.log (r₂ / r₁)
  have ht0 : 0 ≤ t := div_nonneg (Real.log_nonneg ((one_le_div hr₁).mpr hr.1)) hlog_pos.le
  have ht1 : t ≤ 1 := (div_le_one hlog_pos).mpr
    (Real.log_le_log (div_pos hr_pos hr₁) (div_le_div_of_nonneg_right hr.2 hr₁.le))
  set θ : ℝ := Complex.arg z
  set w₀ : ℂ := (t : ℂ) + (θ / Real.log (r₂ / r₁) : ℝ) * Complex.I
  have hw₀_re : w₀.re = t := by simp [w₀]
  have hw₀_mem : w₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp [Complex.HadamardThreeLines.verticalClosedStrip, hw₀_re, ht0, ht1]
  have hw₀_map : annulusStripMap r₁ r₂ w₀ = z := by
    unfold annulusStripMap
    have hmul : (Real.log (r₂ / r₁) : ℂ) * w₀ = (Real.log (r / r₁) : ℂ) + (θ : ℂ) * Complex.I := by
      simp only [w₀, mul_add, ← mul_assoc, ← ofReal_mul]
      have h1 : Real.log (r₂ / r₁) * t = Real.log (r / r₁) := by
        dsimp [t]
        field_simp [hlog_pos.ne']
      have h2 : Real.log (r₂ / r₁) * (θ / Real.log (r₂ / r₁)) = θ := by
        field_simp [hlog_pos.ne']
      rw [h1, h2]
    rw [hmul, Complex.exp_add]
    have hexp_log : Complex.exp (Real.log (r / r₁) : ℂ) = ((r / r₁ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log (div_pos hr_pos hr₁)]
    rw [hexp_log]
    have hnorm : ((r₁ : ℂ) * ((r / r₁ : ℝ) : ℂ)) = (r : ℂ) := by
      norm_cast
      exact mul_div_cancel₀ r hr₁.ne'
    rw [← mul_assoc, hnorm, ← hz]
    exact Complex.norm_mul_exp_arg_mul_I z
  have h_bound := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F
    hw₀_mem ⟨hF_diff, hF_cont⟩ hF_bdd hF_left hF_right
  have hFw₀ : F w₀ = f z := by simp [F, hw₀_map]
  rw [hFw₀, hw₀_re] at h_bound
  have h1sub : 1 - t = Real.log (r₂ / r) / Real.log (r₂ / r₁) := by
    dsimp [t]
    rw [one_sub_div hlog_pos.ne', ← Real.log_div (div_pos hr₂ hr₁).ne' (div_pos hr_pos hr₁).ne']
    congr 1
    field_simp [hr₁.ne', hr_pos.ne']
  rwa [h1sub] at h_bound

/-- Logarithmic form of **Hadamard's Three Circles Theorem**:
`log (r₂ / r₁) * log ‖f z‖ ≤ log (r₂ / r) * log M₁ + log (r / r₁) * log M₂`
whenever `0 < M₁`, `0 < M₂`, and `f z ≠ 0`. -/
theorem hadamard_three_circles {f : ℂ → ℂ} {r₁ r₂ r M₁ M₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr : r ∈ Set.Icc r₁ r₂)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    (hf_cont : ContinuousOn f {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂})
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hb₁ : ∀ z : ℂ, ‖z‖ = r₁ → ‖f z‖ ≤ M₁)
    (hb₂ : ∀ z : ℂ, ‖z‖ = r₂ → ‖f z‖ ≤ M₂)
    {z : ℂ} (hz : ‖z‖ = r) (hfz : f z ≠ 0) :
    Real.log (r₂ / r₁) * Real.log ‖f z‖ ≤
      Real.log (r₂ / r) * Real.log M₁ + Real.log (r / r₁) * Real.log M₂ := by
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  have hrpow := hadamard_three_circles_rpow hr₁ hr₁₂ hr hf_diff hf_cont hM₁.le hM₂.le hb₁ hb₂ hz
  have hpos_fz : 0 < ‖f z‖ := norm_pos_iff.mpr hfz
  have hlog_le := Real.log_le_log hpos_fz hrpow
  rw [Real.log_mul (Real.rpow_pos_of_pos hM₁ _).ne' (Real.rpow_pos_of_pos hM₂ _).ne',
    Real.log_rpow hM₁, Real.log_rpow hM₂] at hlog_le
  have hmul := mul_le_mul_of_nonneg_left hlog_le hlog_pos.le
  calc
    Real.log (r₂ / r₁) * Real.log ‖f z‖
      ≤ Real.log (r₂ / r₁) *
          (Real.log (r₂ / r) / Real.log (r₂ / r₁) * Real.log M₁ +
            Real.log (r / r₁) / Real.log (r₂ / r₁) * Real.log M₂) := hmul
    _ = Real.log (r₂ / r) * Real.log M₁ + Real.log (r / r₁) * Real.log M₂ := by
      field_simp [hlog_pos.ne']

end ThreeCircles

section MainLemma

/-- Divided power series `q(t) = ∑' n, c (n + 1) * t ^ n`.
When `c 0 = 0`, `p(t) = t * q(t)` on `‖t‖ ≤ 1` and `q(0) = c 1`. -/
noncomputable def dividedSeries (c : ℕ → ℂ) (t : ℂ) : ℂ :=
  ∑' n : ℕ, c (n + 1) * t ^ n

private lemma norm_series_le {c : ℕ → ℂ} {M : ℝ}
    (hc_sum : Summable (fun i ↦ ‖c i‖)) (hc_le : ∑' i, ‖c i‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖∑' i : ℕ, c i * z ^ i‖ ≤ M := by
  have hsumm_norm : Summable (fun i ↦ ‖c i * z ^ i‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hc_sum
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  calc
    ‖∑' i : ℕ, c i * z ^ i‖ ≤ ∑' i : ℕ, ‖c i * z ^ i‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' i : ℕ, ‖c i‖ := by
      refine Summable.tsum_le_tsum (fun i ↦ ?_) hsumm_norm hc_sum
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    _ ≤ M := hc_le

private lemma norm_dividedSeries_le {c : ℕ → ℂ} {M : ℝ}
    (hc_sum : Summable (fun i ↦ ‖c i‖)) (hc_le : ∑' i, ‖c i‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖dividedSeries c z‖ ≤ M := by
  have hshift : Summable (fun n ↦ ‖c (n + 1)‖) := (summable_nat_add_iff 1).2 hc_sum
  have hsumm_norm : Summable (fun n ↦ ‖c (n + 1) * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hshift
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  calc
    ‖dividedSeries c z‖ = ‖∑' n, c (n + 1) * z ^ n‖ := rfl
    _ ≤ ∑' n, ‖c (n + 1) * z ^ n‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n, ‖c (n + 1)‖ := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hsumm_norm hshift
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    _ ≤ ∑' i, ‖c i‖ := by
      rw [hc_sum.tsum_eq_zero_add]
      exact le_add_of_nonneg_left (norm_nonneg _)
    _ ≤ M := hc_le

private lemma mul_dividedSeries_eq {c : ℕ → ℂ} (hc0 : c 0 = 0)
    (hc_sum : Summable (fun i ↦ ‖c i‖)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z * dividedSeries c z = ∑' i : ℕ, c i * z ^ i := by
  have hsumm : Summable (fun i : ℕ ↦ c i * z ^ i) := by
    refine Summable.of_norm_bounded hc_sum ?_
    intro i
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hshift : Summable (fun n : ℕ ↦ c (n + 1) * z ^ n) := by
    refine Summable.of_norm_bounded ((summable_nat_add_iff 1).2 hc_sum) ?_
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  rw [dividedSeries, ← hshift.tsum_mul_left, hsumm.tsum_eq_zero_add, hc0, zero_mul, zero_add]
  congr 1
  ext n
  rw [pow_succ']
  ring

private lemma dividedSeries_zero (c : ℕ → ℂ) : dividedSeries c 0 = c 1 := by
  unfold dividedSeries
  have : (fun n : ℕ ↦ c (n + 1) * (0 : ℂ) ^ n) = fun n ↦ if n = 0 then c 1 else 0 := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp
  rw [this, tsum_ite_eq]

private lemma continuousOn_dividedSeries {c : ℕ → ℂ} (hc_sum : Summable (fun i ↦ ‖c i‖)) :
    ContinuousOn (dividedSeries c) (closedBall (0 : ℂ) 1) := by
  unfold dividedSeries
  refine continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
    ((summable_nat_add_iff 1).2 hc_sum) ?_
  intro n z hz
  rw [mem_closedBall_zero_iff] at hz
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private lemma differentiableOn_dividedSeries {c : ℕ → ℂ} (hc_sum : Summable (fun i ↦ ‖c i‖)) :
    DifferentiableOn ℂ (dividedSeries c) (ball (0 : ℂ) 1) := by
  unfold dividedSeries
  refine differentiableOn_tsum_of_summable_norm ((summable_nat_add_iff 1).2 hc_sum)
    (fun n ↦ (differentiable_const _ |>.mul (differentiable_pow n)).differentiableOn)
    isOpen_ball ?_
  intro n z hz
  rw [mem_ball_zero_iff] at hz
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)

/-- Joukowsky map `h(z) = A * (z + z⁻¹) + B` sending the unit circle to a real interval. -/
private noncomputable def joukowskyMap (δ : ℝ) (z : ℂ) : ℂ :=
  ((4 * (1 - δ) / 25 : ℝ) : ℂ) * (z + z⁻¹) + (((8 + 17 * δ) / 25 : ℝ) : ℂ)

private lemma joukowskyMap_differentiableOn (δ : ℝ) :
    DifferentiableOn ℂ (joukowskyMap δ) {z : ℂ | z ≠ 0} := by
  unfold joukowskyMap
  refine ((differentiableOn_id.add differentiableOn_inv).const_mul _).add_const _

private lemma joukowskyMap_continuousOn (δ : ℝ) :
    ContinuousOn (joukowskyMap δ) {z : ℂ | z ≠ 0} :=
  (joukowskyMap_differentiableOn δ).continuousOn

private lemma norm_add_inv_le_of_norm_in_Icc {z : ℂ} (hz1 : 1 ≤ ‖z‖) (hz4 : ‖z‖ ≤ 4) :
    ‖z + z⁻¹‖ ≤ 17 / 4 := by
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hr : ‖z‖ + ‖z‖⁻¹ ≤ 17 / 4 := by
    have hmul : 4 * ‖z‖ * (‖z‖ + ‖z‖⁻¹) ≤ 4 * ‖z‖ * (17 / 4) := by
      have : ‖z‖ * (‖z‖ + ‖z‖⁻¹) = ‖z‖ ^ 2 + 1 := by
        rw [mul_add, mul_inv_cancel₀ hzpos.ne', sq]
      nlinarith
    have h4pos : (0 : ℝ) < 4 * ‖z‖ := mul_pos (by norm_num) hzpos
    exact le_of_mul_le_mul_left hmul h4pos
  calc
    ‖z + z⁻¹‖ ≤ ‖z‖ + ‖z⁻¹‖ := norm_add_le _ _
    _ = ‖z‖ + ‖z‖⁻¹ := by rw [norm_inv]
    _ ≤ 17 / 4 := hr

private lemma norm_joukowskyMap_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {z : ℂ} (hz1 : 1 ≤ ‖z‖) (hz4 : ‖z‖ ≤ 4) :
    ‖joukowskyMap δ z‖ ≤ 1 := by
  have hsum := norm_add_inv_le_of_norm_in_Icc hz1 hz4
  have hA : 0 ≤ (4 * (1 - δ) / 25 : ℝ) := by positivity
  have hB : 0 ≤ (8 + 17 * δ) / 25 := by positivity
  calc
    ‖joukowskyMap δ z‖
      ≤ ‖((4 * (1 - δ) / 25 : ℝ) : ℂ) * (z + z⁻¹)‖ + ‖(((8 + 17 * δ) / 25 : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ (4 * (1 - δ) / 25) * (17 / 4) + (8 + 17 * δ) / 25 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum hA) le_rfl
    _ = 1 := by ring

private lemma norm_joukowskyMap_lt_one_of_lt {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {z : ℂ} (hz1 : 1 ≤ ‖z‖) (hz4 : ‖z‖ < 4) :
    ‖joukowskyMap δ z‖ < 1 := by
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hsum : ‖z + z⁻¹‖ < 17 / 4 := by
    have hr : ‖z‖ + ‖z‖⁻¹ < 17 / 4 := by
      have hmul : 4 * ‖z‖ * (‖z‖ + ‖z‖⁻¹) < 4 * ‖z‖ * (17 / 4) := by
        have : ‖z‖ * (‖z‖ + ‖z‖⁻¹) = ‖z‖ ^ 2 + 1 := by
          rw [mul_add, mul_inv_cancel₀ hzpos.ne', sq]
        nlinarith
      have h4pos : (0 : ℝ) < 4 * ‖z‖ := mul_pos (by norm_num) hzpos
      exact lt_of_mul_lt_mul_left hmul h4pos.le
    calc
      ‖z + z⁻¹‖ ≤ ‖z‖ + ‖z⁻¹‖ := norm_add_le _ _
      _ = ‖z‖ + ‖z‖⁻¹ := by rw [norm_inv]
      _ < 17 / 4 := hr
  have hA : 0 < (4 * (1 - δ) / 25 : ℝ) := by
    apply div_pos _ (by norm_num)
    linarith
  have hB : 0 ≤ (8 + 17 * δ) / 25 := by positivity
  calc
    ‖joukowskyMap δ z‖
      ≤ ‖((4 * (1 - δ) / 25 : ℝ) : ℂ) * (z + z⁻¹)‖ + ‖(((8 + 17 * δ) / 25 : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ < (4 * (1 - δ) / 25) * (17 / 4) + (8 + 17 * δ) / 25 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hsum hA) le_rfl
    _ = 1 := by ring

private lemma joukowskyMap_unit_circle {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : ℝ, t ∈ Set.Icc δ ((16 + 9 * δ) / 25) ∧ joukowskyMap δ z = (t : ℂ) := by
  have hz_inv : z⁻¹ = star z := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
    simp
  have hre : z + z⁻¹ = ((2 * z.re : ℝ) : ℂ) := by
    rw [hz_inv]
    apply Complex.ext
    · simp [two_mul]
    · simp
  refine ⟨4 * (1 - δ) / 25 * (2 * z.re) + (8 + 17 * δ) / 25, ?_, ?_⟩
  · have hre_ge : -1 ≤ z.re := by linarith [neg_le_abs z.re, Complex.abs_re_le_norm z]
    have hre_le : z.re ≤ 1 := by linarith [le_abs_self z.re, Complex.abs_re_le_norm z]
    have hA : 0 ≤ (4 * (1 - δ) / 25 : ℝ) := by positivity
    constructor <;> nlinarith
  · unfold joukowskyMap
    rw [hre]
    push_cast
    ring

private lemma exists_neg_root_joukowskyMap {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 25) :
    ∃ r : ℝ, r ∈ Set.Ioo (1 + Real.sqrt δ) (1 + 4 * Real.sqrt δ) ∧
      joukowskyMap δ (-(r : ℂ)) = 0 := by
  set α : ℝ := (8 + 17 * δ) / (4 * (1 - δ))
  have h1δ : 0 < 1 - δ := by linarith
  have hα_def : α = 2 + 25 * δ / (4 * (1 - δ)) := by
    dsimp [α]
    field_simp [h1δ.ne']
    ring
  have hα_gt : 2 < α := by
    rw [hα_def]
    linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 25) hδ0)
      (mul_pos (by norm_num : (0 : ℝ) < 4) h1δ)]
  set Δ : ℝ := α ^ 2 - 4
  have hΔ_eq : Δ = (25 * δ / (4 * (1 - δ))) * (4 + 25 * δ / (4 * (1 - δ))) := by
    dsimp [Δ]
    rw [hα_def]
    ring
  have hΔ_pos : 0 < Δ := by
    rw [hΔ_eq]
    have hx : 0 < 25 * δ / (4 * (1 - δ)) :=
      div_pos (mul_pos (by norm_num) hδ0) (mul_pos (by norm_num) h1δ)
    exact mul_pos hx (by linarith)
  set s : ℝ := Real.sqrt Δ
  have hs_pos : 0 < s := Real.sqrt_pos.2 hΔ_pos
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  set r : ℝ := (α + s) / 2
  have hr_sum : r + r⁻¹ = α := by
    have hmul : (α + s) * (α - s) = 4 := by
      have : (α + s) * (α - s) = α ^ 2 - s ^ 2 := by ring
      rw [this, hs2]
      dsimp [Δ]
      ring
    have hr_inv : r⁻¹ = (α - s) / 2 := by
      apply inv_eq_of_mul_eq_one_right
      dsimp [r]
      calc
        ((α + s) / 2) * ((α - s) / 2) = (α + s) * (α - s) / 4 := by ring
        _ = 4 / 4 := by rw [hmul]
        _ = 1 := by norm_num
    dsimp [r]
    rw [hr_inv]
    ring
  have hroot : joukowskyMap δ (-(r : ℂ)) = 0 := by
    unfold joukowskyMap
    have hinv : (-(r : ℂ))⁻¹ = -((r⁻¹ : ℝ) : ℂ) := by
      rw [inv_neg, Complex.ofReal_inv]
    rw [hinv]
    have hneg : -(r : ℂ) + -((r⁻¹ : ℝ) : ℂ) = -(((r + r⁻¹ : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [hneg, hr_sum]
    dsimp [α]
    norm_cast
    field_simp [h1δ.ne']
    ring
  have hΔ_lb : 4 * δ < Δ := by
    rw [hΔ_eq]
    have hx_gt : 6 * δ < 25 * δ / (4 * (1 - δ)) := by
      rw [lt_div_iff₀ (mul_pos (by norm_num) h1δ)]
      nlinarith
    have hx_pos : 0 < 25 * δ / (4 * (1 - δ)) := by positivity
    nlinarith
  have hr_lb : 1 + Real.sqrt δ < r := by
    have hsqrt_lt : 2 * Real.sqrt δ < s := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hα_ge : 2 < α := hα_gt
    dsimp [r]
    linarith
  have hr_ub : r < 1 + 4 * Real.sqrt δ := by
    set u : ℝ := Real.sqrt δ
    have hu_pos : 0 < u := Real.sqrt_pos.2 hδ0
    have hu2 : u ^ 2 = δ := Real.sq_sqrt hδ0.le
    have hu_le : u ≤ 1 / 5 := by
      nlinarith [show u ^ 2 ≤ (1 / 5 : ℝ) ^ 2 by nlinarith]
    have hy_ub : 25 * δ / (4 * (1 - δ)) ≤ (25 / 3) * u ^ 2 := by
      rw [hu2]
      have hsub : 3 / 4 ≤ 1 - δ := by linarith
      have : 25 * δ / (4 * (1 - δ)) ≤ 25 * δ / (4 * (3 / 4)) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      linarith
    have hα_le : α ≤ 2 + (25 / 3) * u ^ 2 := by
      rw [hα_def]
      linarith
    have hs_lt : s < 8 * u - (25 / 3) * u ^ 2 := by
      have hpos : 0 < 8 * u - (25 / 3) * u ^ 2 := by
        nlinarith
      rw [show s = Real.sqrt Δ from rfl, Real.sqrt_lt' hpos]
      have hy_nonneg : 0 ≤ 25 * δ / (4 * (1 - δ)) := by positivity
      calc
        Δ = (25 * δ / (4 * (1 - δ))) * (4 + 25 * δ / (4 * (1 - δ))) := hΔ_eq
        _ ≤ (25 / 3 * u ^ 2) * (4 + 25 / 3 * u ^ 2) := by gcongr
        _ < (8 * u - (25 / 3) * u ^ 2) ^ 2 := by
          have hdiff : (8 * u - (25 / 3) * u ^ 2) ^ 2 -
              (25 / 3 * u ^ 2) * (4 + 25 / 3 * u ^ 2) =
              u ^ 2 * (92 / 3 - 400 / 3 * u) := by ring
          have hu_pos2 : 0 < u ^ 2 := sq_pos_of_pos hu_pos
          have hlin : 0 < 92 / 3 - 400 / 3 * u := by linarith
          nlinarith
    dsimp [r]
    linarith
  exact ⟨r, ⟨hr_lb, hr_ub⟩, hroot⟩

private lemma bddAbove_series_norm_Icc {c : ℕ → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hc_sum : Summable (fun i ↦ ‖c i‖)) (hc_le : ∑' i, ‖c i‖ ≤ M) :
    BddAbove ((fun t : ℝ ↦ ‖∑' i : ℕ, c i * (t : ℂ) ^ i‖) '' Set.Icc 0 1) := by
  refine ⟨M, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  have hnorm : ‖(t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  exact norm_series_le hc_sum hc_le hnorm

/-- **Extremal Power-Series Sup-Norm Lower Bound**:
For any sequence of complex coefficients `c : ℕ → ℂ` with `c 0 = 0`, `c 1 = 1`, and total length
`∑' i, ‖c i‖ ≤ M` where `M ≥ 3 / 2`, there is an explicit universal constant `c₀ > 0` such that
`c₀ / (Real.log M) ^ 2 ≤ ⨆ t ∈ Set.Icc (0 : ℝ) 1, ‖∑' i : ℕ, c i * (t : ℂ) ^ i‖`. We also provide
the witness-form `power_series_sup_lower_bound_exists`. -/
theorem power_series_sup_lower_bound_exists :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (c : ℕ → ℂ) (M : ℝ),
      c 0 = 0 → c 1 = 1 → Summable (fun i ↦ ‖c i‖) → ∑' i, ‖c i‖ ≤ M → (3 / 2 : ℝ) ≤ M →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, c₀ / (Real.log M) ^ 2 ≤ ‖∑' i : ℕ, c i * (t : ℂ) ^ i‖ := by
  set A_c : ℝ := Real.log (3 / 2) / 25
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hAc_pos : 0 < A_c := div_pos hlog32_pos (by norm_num)
  refine ⟨A_c ^ 2 * Real.exp (-(4 * A_c / Real.log 2)), by positivity, ?_⟩
  intro c M hc0 hc1 hc_sum hc_le hM
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  set u : ℝ := A_c / Real.log M
  have hu_pos : 0 < u := div_pos hAc_pos hlogM_pos
  have hu_le : u ≤ 1 / 25 := by
    dsimp [u, A_c]
    rw [div_div, div_le_iff₀ (by positivity)]
    have : Real.log (3 / 2) ≤ Real.log M := Real.log_le_log (by norm_num) hM
    linarith
  set δ : ℝ := u ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos hu_pos
  have hδ_le : δ ≤ 1 / 25 := by
    dsimp [δ]
    nlinarith
  have hδ_lt_one : δ < 1 := by linarith
  have hsqrt_δ : Real.sqrt δ = u := Real.sqrt_sq hu_pos.le
  obtain ⟨r, hr_Ioo, hroot⟩ := exists_neg_root_joukowskyMap hδ_pos hδ_le
  have hr1 : 1 < r := by
    have : 1 + Real.sqrt δ < r := hr_Ioo.1
    linarith [Real.sqrt_nonneg δ]
  have hr_lt_two : r < 2 := by
    have : r < 1 + 4 * Real.sqrt δ := hr_Ioo.2
    rw [hsqrt_δ] at this
    linarith
  have hr_mem : r ∈ Set.Icc (1 : ℝ) 4 := ⟨hr1.le, by linarith⟩
  set ψ : ℂ → ℂ := fun w ↦ dividedSeries c (joukowskyMap δ w)
  have hψ_diff : DifferentiableOn ℂ ψ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 4} := by
    refine (differentiableOn_dividedSeries hc_sum).comp
      ((joukowskyMap_differentiableOn δ).mono ?_) ?_
    · intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      intro h0
      rw [h0, norm_zero] at hw
      linarith [hw.1]
    · intro w hw
      rw [mem_ball_zero_iff]
      exact norm_joukowskyMap_lt_one_of_lt hδ_pos.le hδ_lt_one hw.1.le hw.2
  have hψ_cont : ContinuousOn ψ {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 4} := by
    refine (continuousOn_dividedSeries hc_sum).comp
      ((joukowskyMap_continuousOn δ).mono ?_) ?_
    · intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      intro h0
      rw [h0, norm_zero] at hw
      linarith [hw.1]
    · intro w hw
      rw [mem_closedBall_zero_iff]
      exact norm_joukowskyMap_le_one hδ_pos.le hδ_lt_one.le hw.1 hw.2
  have hq_cont : ContinuousOn (fun t : ℝ ↦ ‖dividedSeries c (t : ℂ)‖) (Set.Icc δ 1) := by
    refine ContinuousOn.norm ((continuousOn_dividedSeries hc_sum).comp
      Complex.continuous_ofReal.continuousOn ?_)
    intro t ht
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hδ_pos.le.trans ht.1)]
    exact ht.2
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨δ, ⟨le_rfl, hδ_lt_one.le⟩⟩ hq_cont
  set M₁ : ℝ := ‖dividedSeries c (t₀ : ℂ)‖
  have hM₁_nonneg : 0 ≤ M₁ := norm_nonneg _
  have hb₁ : ∀ w : ℂ, ‖w‖ = 1 → ‖ψ w‖ ≤ M₁ := by
    intro w hw
    obtain ⟨t, ht, hjw⟩ := joukowskyMap_unit_circle hδ_pos.le hδ_lt_one.le hw
    have ht_sub : t ∈ Set.Icc δ 1 := ⟨ht.1, ht.2.trans (by linarith)⟩
    change ‖dividedSeries c (joukowskyMap δ w)‖ ≤ ‖dividedSeries c (t₀ : ℂ)‖
    rw [hjw]
    exact ht₀_max ht_sub
  have hb₂ : ∀ w : ℂ, ‖w‖ = 4 → ‖ψ w‖ ≤ M := by
    intro w hw
    apply norm_dividedSeries_le hc_sum hc_le
    exact norm_joukowskyMap_le_one hδ_pos.le hδ_lt_one.le (by linarith) hw.le
  have hz_norm : ‖-(r : ℂ)‖ = r := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr1)]
  have hψ_root : ‖ψ (-(r : ℂ))‖ = 1 := by
    dsimp [ψ]
    rw [hroot, dividedSeries_zero, hc1, norm_one]
  have hHTC := hadamard_three_circles_rpow (one_pos) (by norm_num : (1 : ℝ) < 4) hr_mem
    hψ_diff hψ_cont hM₁_nonneg (by linarith) hb₁ hb₂ hz_norm
  rw [hψ_root] at hHTC
  set α : ℝ := Real.log (4 / r) / Real.log 4
  set β : ℝ := Real.log r / Real.log 4
  have hα_pos : 0 < α :=
    div_pos (Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)) (Real.log_pos (by norm_num))
  have hβ_pos : 0 < β := div_pos (Real.log_pos hr1) (Real.log_pos (by norm_num))
  have hHTC' : (1 : ℝ) ≤ M₁ ^ α * M ^ β := by
    simpa [α, β, div_one] using hHTC
  have hM₁_pos : 0 < M₁ := by
    by_contra hle
    have hM₁_eq : M₁ = 0 := le_antisymm (not_lt.mp hle) hM₁_nonneg
    rw [hM₁_eq, Real.zero_rpow hα_pos.ne', zero_mul] at hHTC'
    linarith
  have hM₁_lb : M ^ (-(β / α)) ≤ M₁ := by
    rw [Real.rpow_neg (by linarith)]
    have hpow_le : (M ^ β)⁻¹ ≤ M₁ ^ α := by
      have hMβ_pos : 0 < M ^ β := Real.rpow_pos_of_pos (by linarith) _
      exact (inv_le_iff_one_le_mul₀ hMβ_pos).mpr hHTC'
    have hpow2 := Real.rpow_le_rpow (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _))
      hpow_le (inv_pos.mpr hα_pos).le
    rw [← Real.rpow_mul hM₁_pos.le, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one,
      Real.inv_rpow (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith), ← div_eq_mul_inv] at hpow2
    exact hpow2
  have hlogr_le : Real.log r ≤ 4 * u := by
    have hr_le : r ≤ 1 + 4 * u := by
      have := hr_Ioo.2
      rw [hsqrt_δ] at this
      exact this.le
    calc
      Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ 4 * u := by linarith
  have hlog4r_ge : Real.log 2 ≤ Real.log (4 / r) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hratio_le : β / α ≤ (4 * A_c / Real.log 2) / Real.log M := by
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hba : β / α = Real.log r / Real.log (4 / r) := by
      dsimp [α, β]
      field_simp [hlog4_pos.ne']
    rw [hba]
    calc
      Real.log r / Real.log (4 / r) ≤ (4 * u) / Real.log 2 :=
        div_le_div₀ (by positivity) hlogr_le hlog2_pos hlog4r_ge
      _ = (4 * A_c / Real.log 2) / Real.log M := by
        dsimp [u]
        ring
  have hM_ge_exp : Real.exp (-(4 * A_c / Real.log 2)) ≤ M ^ (-(β / α)) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log M * -(β / α) = -(Real.log M * (β / α)) := by ring
    rw [h1, neg_le_neg_iff]
    calc
      Real.log M * (β / α) ≤ Real.log M * ((4 * A_c / Real.log 2) / Real.log M) :=
        mul_le_mul_of_nonneg_left hratio_le hlogM_pos.le
      _ = 4 * A_c / Real.log 2 := mul_div_cancel₀ _ hlogM_pos.ne'
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_pos.le.trans ht₀_mem.1, ht₀_mem.2⟩
  refine ⟨t₀, ht₀_Icc, ?_⟩
  have heq_norm : ‖∑' i : ℕ, c i * ((t₀ : ℝ) : ℂ) ^ i‖ = t₀ * M₁ := by
    have hnorm_t₀ : ‖(t₀ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀_Icc.1]
      exact ht₀_Icc.2
    rw [← mul_dividedSeries_eq hc0 hc_sum hnorm_t₀, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht₀_Icc.1]
  rw [heq_norm]
  calc
    A_c ^ 2 * Real.exp (-(4 * A_c / Real.log 2)) / (Real.log M) ^ 2
      = δ * Real.exp (-(4 * A_c / Real.log 2)) := by
        dsimp [δ, u]
        ring
    _ ≤ t₀ * M₁ := mul_le_mul ht₀_mem.1 (hM_ge_exp.trans hM₁_lb) (by positivity) ht₀_Icc.1

theorem power_series_sup_lower_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (c : ℕ → ℂ) (M : ℝ),
      c 0 = 0 → c 1 = 1 → Summable (fun i ↦ ‖c i‖) → ∑' i, ‖c i‖ ≤ M → (3 / 2 : ℝ) ≤ M →
        c₀ / (Real.log M) ^ 2 ≤ ⨆ t ∈ Set.Icc (0 : ℝ) 1, ‖∑' i : ℕ, c i * (t : ℂ) ^ i‖ := by
  obtain ⟨c₀, hc₀, h⟩ := power_series_sup_lower_bound_exists
  refine ⟨c₀, hc₀, ?_⟩
  intro c M hc0 hc1 hc_sum hc_le hM
  obtain ⟨t₀, ht₀, hval⟩ := h c M hc0 hc1 hc_sum hc_le hM
  have hbdd_outer : BddAbove (Set.range fun t : ℝ ↦ ⨆ (_ : t ∈ Set.Icc (0 : ℝ) 1),
      ‖∑' i : ℕ, c i * (t : ℂ) ^ i‖) := by
    refine ⟨max M 0, ?_⟩
    rintro y ⟨t, rfl⟩
    dsimp only
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [ciSup_pos ht]
      have hnorm : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ht.2
      exact (norm_series_le hc_sum hc_le hnorm).trans (le_max_left _ _)
    · have : IsEmpty (t ∈ Set.Icc (0 : ℝ) 1) := ⟨ht⟩
      rw [Real.iSup_of_isEmpty]
      exact le_max_right _ _
  calc
    c₀ / (Real.log M) ^ 2 ≤ ‖∑' i : ℕ, c i * (t₀ : ℂ) ^ i‖ := hval
    _ = ⨆ (_ : t₀ ∈ Set.Icc (0 : ℝ) 1), ‖∑' i : ℕ, c i * (t₀ : ℂ) ^ i‖ := by
      simp [ht₀]
    _ ≤ ⨆ t : ℝ, ⨆ (_ : t ∈ Set.Icc (0 : ℝ) 1), ‖∑' i : ℕ, c i * (t : ℂ) ^ i‖ :=
      le_ciSup hbdd_outer t₀

end MainLemma

section BestPossible

open Polynomial

private lemma norm_chebyshevT_coeff_sum_le (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), |(Chebyshev.T ℝ (n : ℤ)).coeff i| ≤ (3 : ℝ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Chebyshev.T_one]
  | more k ih0 ih1 =>
    set T₂ := Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ)
    set T₁ := Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)
    set T₀ := Chebyshev.T ℝ (k : ℤ)
    have hrec : T₂ = 2 * X * T₁ - T₀ := by
      simp [T₂, T₁, T₀, Nat.cast_add, Chebyshev.T_add_two]
    have hcoeff (i : ℕ) : |T₂.coeff i| ≤
        (if i = 0 then 0 else 2 * |T₁.coeff (i - 1)|) + |T₀.coeff i| := by
      rw [hrec, coeff_sub]
      cases i with
      | zero =>
        rw [show (2 : Polynomial ℝ) * X * T₁ = C 2 * (X * T₁) by simp [mul_assoc, C_ofNat],
          coeff_C_mul, coeff_X_mul_zero]
        simp
      | succ j =>
        rw [show (2 : Polynomial ℝ) * X * T₁ = C 2 * (X * T₁) by simp [mul_assoc, C_ofNat],
          coeff_C_mul, coeff_X_mul]
        calc
          |2 * T₁.coeff j - T₀.coeff (j + 1)|
            ≤ |2 * T₁.coeff j| + |T₀.coeff (j + 1)| := abs_sub _ _
          _ = 2 * |T₁.coeff j| + |T₀.coeff (j + 1)| := by rw [abs_mul, abs_of_pos (by norm_num)]
          _ = (if j + 1 = 0 then 0 else 2 * |T₁.coeff (j + 1 - 1)|) + |T₀.coeff (j + 1)| := by
            simp
    have hT₀_deg : T₀.natDegree = k := by
      dsimp [T₀]
      rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hT₀_zero : T₀.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hT₀_zero2 : T₀.coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    calc
      ∑ i ∈ Finset.range (k + 3), |T₂.coeff i|
        ≤ ∑ i ∈ Finset.range (k + 3),
            ((if i = 0 then 0 else 2 * |T₁.coeff (i - 1)|) + |T₀.coeff i|) :=
          Finset.sum_le_sum fun i _ ↦ hcoeff i
      _ = (∑ i ∈ Finset.range (k + 3), (if i = 0 then 0 else 2 * |T₁.coeff (i - 1)|)) +
            ∑ i ∈ Finset.range (k + 3), |T₀.coeff i| := Finset.sum_add_distrib
      _ = 2 * (∑ i ∈ Finset.range (k + 2), |T₁.coeff i|) +
            ∑ i ∈ Finset.range (k + 1), |T₀.coeff i| := by
          have h1 : ∑ i ∈ Finset.range (k + 3), (if i = 0 then 0 else 2 * |T₁.coeff (i - 1)|) =
              2 * ∑ i ∈ Finset.range (k + 2), |T₁.coeff i| := by
            rw [Finset.sum_range_succ']
            simp [Finset.mul_sum]
          have h0 : ∑ i ∈ Finset.range (k + 3), |T₀.coeff i| =
              ∑ i ∈ Finset.range (k + 1), |T₀.coeff i| := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, hT₀_zero, hT₀_zero2]
            simp
          rw [h1, h0]
      _ ≤ 2 * (3 : ℝ) ^ (k + 1) + (3 : ℝ) ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left ih1 (by norm_num)) ih0
      _ = 7 * (3 : ℝ) ^ k := by ring
      _ ≤ 9 * (3 : ℝ) ^ k := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
      _ = (3 : ℝ) ^ (k + 2) := by ring

/-- The `ℓ₁` coefficient length of a real polynomial `∑ i, |coeff p i|`. -/
private noncomputable def polyLength (p : Polynomial ℝ) : ℝ :=
  ∑ i ∈ p.support, |p.coeff i|

private lemma polyLength_eq_sum_range {p : Polynomial ℝ} {N : ℕ} (hN : p.natDegree ≤ N) :
    polyLength p = ∑ i ∈ Finset.range (N + 1), |p.coeff i| := by
  unfold polyLength
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hni ↦ ?_)
  · simp only [Finset.mem_range, Nat.lt_succ_iff]
    exact (le_natDegree_of_mem_supp i hi).trans hN
  · rw [notMem_support_iff.mp hni, abs_zero]

private lemma polyLength_eq_sum_natDegree (p : Polynomial ℝ) :
    polyLength p = ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| :=
  polyLength_eq_sum_range le_rfl

private lemma polyLength_one : polyLength (1 : Polynomial ℝ) = 1 := by
  rw [polyLength_eq_sum_range natDegree_one.le, Finset.sum_range_one]
  simp

private lemma polyLength_nonneg (p : Polynomial ℝ) : 0 ≤ polyLength p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma polyLength_add_le (p q : Polynomial ℝ) :
    polyLength (p + q) ≤ polyLength p + polyLength q := by
  rw [polyLength_eq_sum_range (natDegree_add_le p q),
    polyLength_eq_sum_range (le_max_left p.natDegree q.natDegree),
    polyLength_eq_sum_range (le_max_right p.natDegree q.natDegree), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [coeff_add]
  exact abs_add_le _ _

private lemma polyLength_sub_le (p q : Polynomial ℝ) :
    polyLength (p - q) ≤ polyLength p + polyLength q := by
  rw [sub_eq_add_neg]
  refine (polyLength_add_le p (-q)).trans_eq ?_
  congr 1
  unfold polyLength
  simp [support_neg]

private lemma polyLength_C_mul_le (c : ℝ) (p : Polynomial ℝ) :
    polyLength (C c * p) ≤ |c| * polyLength p := by
  rw [polyLength_eq_sum_range (natDegree_C_mul_le c p), polyLength_eq_sum_natDegree, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [coeff_C_mul, abs_mul]

private lemma polyLength_X_mul (p : Polynomial ℝ) : polyLength (X * p) = polyLength p := by
  rw [polyLength_eq_sum_range (show (X * p).natDegree ≤ p.natDegree + 1 by
    calc (X * p).natDegree ≤ X.natDegree + p.natDegree := natDegree_mul_le
      _ ≤ 1 + p.natDegree := by gcongr; exact natDegree_X_le
      _ = p.natDegree + 1 := add_comm _ _),
    Finset.sum_range_succ', polyLength_eq_sum_natDegree]
  simp

private lemma polyLength_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    polyLength (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyLength (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyLength]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyLength_add_le _ _).trans (add_le_add_right ih _)

private lemma polyLength_X_pow_mul (n : ℕ) (q : Polynomial ℝ) :
    polyLength (X ^ n * q) = polyLength q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, polyLength_X_mul, ih]

private lemma polyLength_mul_le (p q : Polynomial ℝ) :
    polyLength (p * q) ≤ polyLength p * polyLength q := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow, Finset.sum_mul]
  refine (polyLength_sum_le _ _).trans ?_
  calc
    ∑ i ∈ Finset.range (p.natDegree + 1), polyLength (C (p.coeff i) * X ^ i * q)
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * polyLength q := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [mul_assoc]
        refine (polyLength_C_mul_le _ _).trans_eq ?_
        rw [polyLength_X_pow_mul]
    _ = polyLength p * polyLength q := by
      rw [← Finset.sum_mul, ← polyLength_eq_sum_natDegree p]

private lemma polyLength_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    polyLength (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyLength (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyLength_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polyLength_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (polyLength_nonneg _))

private lemma polyLength_pow_le (p : Polynomial ℝ) (n : ℕ) :
    polyLength (p ^ n) ≤ polyLength p ^ n := by
  induction n with
  | zero => simp [polyLength_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polyLength_mul_le _ _).trans
      (mul_le_mul ih le_rfl (polyLength_nonneg _) (pow_nonneg (polyLength_nonneg _) _))

private lemma polyLength_comp_le (p q : Polynomial ℝ) :
    polyLength (p.comp q) ≤
      ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * polyLength q ^ i := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  refine (polyLength_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (polyLength_C_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (polyLength_pow_le q i) (abs_nonneg _))

private lemma polyLength_chebyshevT_le (n : ℕ) :
    polyLength (Chebyshev.T ℝ (n : ℤ)) ≤ (3 : ℝ) ^ n := by
  rw [polyLength_eq_sum_range (N := n) (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast])]
  exact norm_chebyshevT_coeff_sum_le n

private lemma chebyshev_deriv_lb (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 1 ≤ t) :
    (k ^ 2 : ℝ) ≤ (derivative (Chebyshev.T ℝ (k : ℤ))).eval t := by
  have hU (m : ℕ) : ((m + 1 : ℕ) : ℝ) ≤ (Chebyshev.U ℝ (m : ℤ)).eval t := by
    induction m with
    | zero => simp [Chebyshev.U_zero]
    | succ m ih =>
      have hrel := Chebyshev.U_eq_X_mul_U_add_T ℝ (m : ℤ)
      have hev := congr_arg (fun p : Polynomial ℝ ↦ p.eval t) hrel
      simp only [eval_add, eval_mul, eval_X] at hev
      have hT : 1 ≤ (Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval t :=
        Chebyshev.one_le_eval_T_real ((m + 1 : ℕ) : ℤ) ht
      have hUm_nonneg : 0 ≤ (Chebyshev.U ℝ (m : ℤ)).eval t := by
        have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
        exact hpos.trans ih
      have h1 : (m : ℝ) + 1 ≤ t * (Chebyshev.U ℝ (m : ℤ)).eval t := by
        calc
          (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by norm_cast
          _ ≤ (Chebyshev.U ℝ (m : ℤ)).eval t := ih
          _ = 1 * (Chebyshev.U ℝ (m : ℤ)).eval t := (one_mul _).symm
          _ ≤ t * (Chebyshev.U ℝ (m : ℤ)).eval t := mul_le_mul_of_nonneg_right ht hUm_nonneg
      have hm1 : (↑m + 1 : ℤ) = ↑(m + 1) := by omega
      rw [hm1] at hev
      push_cast at ih hev hT ⊢
      linarith
  have hderiv := congr_arg (fun p : Polynomial ℝ ↦ p.eval t)
    (Chebyshev.T_derivative_eq_U (R := ℝ) (k : ℤ))
  simp only [eval_mul, eval_intCast] at hderiv
  rw [hderiv]
  have hU' := hU (k - 1)
  have hsub : ((k : ℤ) - 1 : ℤ) = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hsub]
  have hk_real : (0 : ℝ) ≤ k := by positivity
  calc
    (k ^ 2 : ℝ) = (k : ℝ) * (((k - 1 + 1 : ℕ) : ℝ)) := by
      have : k - 1 + 1 = k := Nat.sub_add_cancel hk
      rw [this, sq]
    _ ≤ (k : ℝ) * (Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)).eval t :=
      mul_le_mul_of_nonneg_left hU' hk_real
    _ = ((k : ℤ) : ℝ) * (Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)).eval t := by norm_cast

/-- The building-block polynomial `a_j(t) = T_{2^j}(t * (1 + 3 / 4^j)) / T_{2^j}(1 + 3 / 4^j)`. -/
private noncomputable def chebyshevBump (j : ℕ) : Polynomial ℝ :=
  let d : ℕ := 4 ^ j
  let s : ℝ := 1 + 3 / (d : ℝ)
  let c : ℝ := 1 / (Chebyshev.T ℝ ((2 ^ j : ℕ) : ℤ)).eval s
  C c * (Chebyshev.T ℝ ((2 ^ j : ℕ) : ℤ)).comp (C s * X)

private lemma chebyshevBump_natDegree_le (j : ℕ) : (chebyshevBump j).natDegree ≤ 2 ^ j := by
  dsimp [chebyshevBump]
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_comp_le.trans ?_
  have h1 : (C (1 + 3 / ((4 ^ j : ℕ) : ℝ)) * X).natDegree ≤ 1 := by
    calc
      (C (1 + 3 / ((4 ^ j : ℕ) : ℝ)) * X).natDegree
        ≤ (C (1 + 3 / ((4 ^ j : ℕ) : ℝ))).natDegree + X.natDegree := natDegree_mul_le
      _ ≤ 0 + 1 := by
        rw [natDegree_C]
        exact add_le_add le_rfl natDegree_X_le
      _ = 1 := rfl
  calc
    (Chebyshev.T ℝ ((2 ^ j : ℕ) : ℤ)).natDegree *
        (C (1 + 3 / ((4 ^ j : ℕ) : ℝ)) * X).natDegree
      ≤ 2 ^ j * 1 := by
        gcongr
        simp [Chebyshev.natDegree_T]
    _ = 2 ^ j := mul_one _

private lemma chebyshevBump_eval_one (j : ℕ) : (chebyshevBump j).eval 1 = 1 := by
  dsimp [chebyshevBump]
  set s : ℝ := 1 + 3 / ((4 ^ j : ℕ) : ℝ)
  have hs : 1 ≤ s := by
    have : 0 ≤ 3 / ((4 ^ j : ℕ) : ℝ) := by positivity
    linarith
  have hT_pos : 0 < (Chebyshev.T ℝ ((2 ^ j : ℕ) : ℤ)).eval s :=
    lt_of_lt_of_le zero_lt_one (Chebyshev.one_le_eval_T_real _ hs)
  simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one, one_div]
  exact inv_mul_cancel₀ hT_pos.ne'

private lemma chebyshevBump_eval_abs_le_one (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(chebyshevBump j).eval t| ≤ 1 := by
  set d : ℕ := 4 ^ j
  set s : ℝ := 1 + 3 / (d : ℝ)
  set m : ℤ := ((2 ^ j : ℕ) : ℤ)
  change |(C (1 / (Chebyshev.T ℝ m).eval s) * (Chebyshev.T ℝ m).comp (C s * X)).eval t| ≤ 1
  have hs1 : 1 ≤ s := by
    have : 0 ≤ 3 / (d : ℝ) := by positivity
    linarith
  have hT_pos : 1 ≤ (Chebyshev.T ℝ m).eval s := Chebyshev.one_le_eval_T_real m hs1
  simp only [eval_mul, eval_C, eval_comp, eval_X, one_div, abs_mul, abs_inv]
  rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hT_pos)]
  by_cases hst : |s * t| ≤ 1
  · have hT1 : |(Chebyshev.T ℝ m).eval (s * t)| ≤ 1 := Chebyshev.abs_eval_T_real_le_one m hst
    exact inv_mul_le_one_of_le₀ (hT1.trans hT_pos) (by positivity)
  · have ht_abs : |t| ≤ 1 := abs_le.mpr ht
    have hst_abs : |s * t| ≤ s := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_of_le_one_right (by linarith) ht_abs
    have habs_eq : |(Chebyshev.T ℝ m).eval (s * t)| = (Chebyshev.T ℝ m).eval |s * t| := by
      rcases le_or_gt 0 (s * t) with h | h
      · rw [abs_of_nonneg h, abs_of_pos (lt_of_lt_of_le zero_lt_one
          (Chebyshev.one_le_eval_T_real m (by linarith [abs_of_nonneg h, not_le.mp hst])))]
      · have hneg : 1 < -(s * t) := by
          have := not_le.mp hst
          rwa [abs_of_neg h] at this
        have hpos_val : 1 ≤ (Chebyshev.T ℝ m).eval (-(s * t)) :=
          Chebyshev.one_le_eval_T_real m hneg.le
        rw [abs_of_neg h]
        have hT_eq : (Chebyshev.T ℝ m).eval (s * t) =
            m.negOnePow * (Chebyshev.T ℝ m).eval (-(s * t)) := by
          have := Chebyshev.T_eval_neg ℝ m (-(s * t))
          simpa using this
        rw [hT_eq, abs_mul, abs_unit_intCast, one_mul,
          abs_of_pos (lt_of_lt_of_le zero_lt_one hpos_val)]
    have hmono : (Chebyshev.T ℝ m).eval |s * t| ≤ (Chebyshev.T ℝ m).eval s := by
      have h1_le : 1 ≤ |s * t| := (not_le.mp hst).le
      rcases eq_or_lt_of_le hst_abs with heq | hlt
      · rw [heq]
      · have hdiff : DifferentiableOn ℝ (fun x ↦ (Chebyshev.T ℝ m).eval x)
            (interior (Set.Icc |s * t| s)) :=
          (Polynomial.differentiable (Chebyshev.T ℝ m)).differentiableOn
        have hderiv_nn : ∀ x ∈ interior (Set.Icc |s * t| s),
            0 ≤ deriv (fun y ↦ (Chebyshev.T ℝ m).eval y) x := by
          intro x hx
          rw [interior_Icc] at hx
          rw [Polynomial.deriv]
          have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          exact le_trans (by positivity) (chebyshev_deriv_lb (2 ^ j) h2j (h1_le.trans hx.1.le))
        exact monotoneOn_of_deriv_nonneg (convex_Icc |s * t| s)
          (Polynomial.differentiable (Chebyshev.T ℝ m)).continuous.continuousOn hdiff
          hderiv_nn (left_mem_Icc.mpr hst_abs) (right_mem_Icc.mpr hst_abs) hst_abs
    rw [habs_eq]
    exact inv_mul_le_one_of_le₀ hmono (by positivity)

private lemma chebyshevBump_eval_small (j : ℕ) (hj : 1 ≤ j)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 - 3 / ((4 ^ j : ℕ) : ℝ))) :
    |(chebyshevBump j).eval t| ≤ 1 / 4 := by
  set d : ℕ := 4 ^ j
  set s : ℝ := 1 + 3 / (d : ℝ)
  set m : ℤ := ((2 ^ j : ℕ) : ℤ)
  change |(C (1 / (Chebyshev.T ℝ m).eval s) * (Chebyshev.T ℝ m).comp (C s * X)).eval t| ≤ 1 / 4
  have hd_ge : (4 : ℝ) ≤ d := by
    have : 4 ≤ 4 ^ j := Nat.le_self_pow (by omega) 4
    exact_mod_cast this
  have hst_bound : |s * t| ≤ 1 := by
    have h1 : 0 ≤ s * t := mul_nonneg (by positivity) ht.1
    rw [abs_of_nonneg h1]
    calc
      s * t ≤ (1 + 3 / (d : ℝ)) * (1 - 3 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = 1 - (3 / (d : ℝ)) ^ 2 := by ring
      _ ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hnum : |(Chebyshev.T ℝ m).eval (s * t)| ≤ 1 :=
    Chebyshev.abs_eval_T_real_le_one m hst_bound
  have hden : 4 ≤ (Chebyshev.T ℝ m).eval s := by
    have hs_gt : 1 < s := by
      dsimp [s]
      linarith [div_pos (by norm_num : (0 : ℝ) < 3) (by linarith : (0 : ℝ) < d)]
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun x ↦ (Chebyshev.T ℝ m).eval x)
      (fun x ↦ (derivative (Chebyshev.T ℝ m)).eval x) hs_gt
      (Polynomial.differentiable (Chebyshev.T ℝ m)).continuous.continuousOn
      (fun x _ ↦ (Chebyshev.T ℝ m).hasDerivAt x)
    have hd_lb : (d : ℝ) ≤ (derivative (Chebyshev.T ℝ m)).eval ξ := by
      have hm_eq : (2 ^ j : ℕ) ^ 2 = d := by
        dsimp [d]
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hderiv := chebyshev_deriv_lb (2 ^ j) (Nat.one_le_pow j 2 (by norm_num)) hξ.1.le
      rw [show ((2 ^ j : ℕ) : ℝ) ^ 2 = (d : ℝ) from by exact_mod_cast hm_eq] at hderiv
      exact hderiv
    have hT1 : (Chebyshev.T ℝ m).eval 1 = 1 := Chebyshev.T_eval_one (R := ℝ) m
    have hslope : (Chebyshev.T ℝ m).eval s - 1 =
        (derivative (Chebyshev.T ℝ m)).eval ξ * (s - 1) := by
      have hsub := congrArg (fun x ↦ x * (s - 1)) hmv
      have hmul : (derivative (Chebyshev.T ℝ m)).eval ξ * (s - 1) =
          (Chebyshev.T ℝ m).eval s - (Chebyshev.T ℝ m).eval 1 :=
        hsub.trans (div_mul_cancel₀ _ (sub_ne_zero.mpr hs_gt.ne'))
      linarith
    have hs1 : s - 1 = 3 / (d : ℝ) := by
      dsimp [s]
      ring
    have hd_pos : (0 : ℝ) < d := by linarith
    have hprod : 3 ≤ (derivative (Chebyshev.T ℝ m)).eval ξ * (s - 1) := by
      calc
        3 = (d : ℝ) * (3 / (d : ℝ)) := by field_simp [hd_pos.ne']
        _ ≤ (derivative (Chebyshev.T ℝ m)).eval ξ * (3 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hd_lb (by positivity)
        _ = (derivative (Chebyshev.T ℝ m)).eval ξ * (s - 1) := by rw [hs1]
    linarith
  simp only [eval_mul, eval_C, eval_comp, eval_X, one_div, abs_mul, abs_inv]
  rw [abs_of_pos (by linarith : 0 < (Chebyshev.T ℝ m).eval s)]
  calc
    ((Chebyshev.T ℝ m).eval s)⁻¹ * |(Chebyshev.T ℝ m).eval (s * t)|
      ≤ (4 : ℝ)⁻¹ * 1 := mul_le_mul (inv_anti₀ (by norm_num) hden) hnum (abs_nonneg _)
        (by positivity)
    _ = 4⁻¹ := mul_one _

private lemma chebyshevBump_polyLength_le (j : ℕ) :
    polyLength (chebyshevBump j) ≤ (12 : ℝ) ^ (2 ^ j) := by
  dsimp [chebyshevBump]
  set d : ℕ := 4 ^ j
  set s : ℝ := 1 + 3 / (d : ℝ)
  set m : ℤ := ((2 ^ j : ℕ) : ℤ)
  have hd_ge1 : (1 : ℝ) ≤ d := by
    have : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by norm_num)
    exact_mod_cast this
  have hs_le : s ≤ 4 := by
    dsimp [s]
    have : 3 / (d : ℝ) ≤ 3 := div_le_self (by norm_num) hd_ge1
    linarith
  have hs1 : 1 ≤ s := by
    dsimp [s]
    have : 0 ≤ 3 / (d : ℝ) := by positivity
    linarith
  have hc_le : |(Chebyshev.T ℝ m).eval s|⁻¹ ≤ 1 := by
    have := Chebyshev.one_le_eval_T_real m hs1
    rw [abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ this
  have hdeg : (Chebyshev.T ℝ m).natDegree = 2 ^ j := by simp [m, Chebyshev.natDegree_T]
  have hcomp : polyLength ((Chebyshev.T ℝ m).comp (C s * X)) ≤
      (4 : ℝ) ^ (2 ^ j) * polyLength (Chebyshev.T ℝ m) := by
    refine (polyLength_comp_le _ _).trans ?_
    have hsX : polyLength (C s * X) ≤ 4 := by
      calc
        polyLength (C s * X) = polyLength (C s) := by rw [mul_comm, polyLength_X_mul]
        _ = |s| := by
          rw [polyLength_eq_sum_range (natDegree_C s).le, Finset.sum_range_one]
          simp
        _ = s := abs_of_pos (by linarith)
        _ ≤ 4 := hs_le
    calc
      ∑ i ∈ Finset.range ((Chebyshev.T ℝ m).natDegree + 1),
          |(Chebyshev.T ℝ m).coeff i| * polyLength (C s * X) ^ i
        ≤ ∑ i ∈ Finset.range (2 ^ j + 1), |(Chebyshev.T ℝ m).coeff i| * (4 : ℝ) ^ (2 ^ j) := by
          rw [hdeg]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_le : i ≤ 2 ^ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : polyLength (C s * X) ^ i ≤ (4 : ℝ) ^ (2 ^ j) :=
            calc
              polyLength (C s * X) ^ i ≤ (4 : ℝ) ^ i :=
                pow_le_pow_left₀ (polyLength_nonneg _) hsX i
              _ ≤ (4 : ℝ) ^ (2 ^ j) :=
                pow_le_pow_right₀ (by norm_num) hi_le
          exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = (4 : ℝ) ^ (2 ^ j) * ∑ i ∈ Finset.range (2 ^ j + 1), |(Chebyshev.T ℝ m).coeff i| := by
          rw [← Finset.sum_mul, mul_comm]
      _ = (4 : ℝ) ^ (2 ^ j) * polyLength (Chebyshev.T ℝ m) := by
          congr 1
          rw [polyLength_eq_sum_range hdeg.le]
  calc
    polyLength (C (1 / (Chebyshev.T ℝ m).eval s) * (Chebyshev.T ℝ m).comp (C s * X))
      ≤ |(1 / (Chebyshev.T ℝ m).eval s)| * polyLength ((Chebyshev.T ℝ m).comp (C s * X)) :=
        polyLength_C_mul_le _ _
    _ ≤ 1 * ((4 : ℝ) ^ (2 ^ j) * (3 : ℝ) ^ (2 ^ j)) := by
        refine mul_le_mul (by simpa [one_div, abs_inv] using hc_le) ?_ (polyLength_nonneg _)
          (by positivity)
        exact hcomp.trans
          (mul_le_mul_of_nonneg_left (polyLength_chebyshevT_le (2 ^ j)) (by positivity))
    _ = (12 : ℝ) ^ (2 ^ j) := by
        rw [one_mul, ← mul_pow]
        norm_num

private lemma chebyshevBump_comp_one_sub_polyLength_le (j : ℕ) :
    polyLength ((chebyshevBump j).comp (1 - X)) ≤ (24 : ℝ) ^ (2 ^ j) := by
  have h1X : polyLength ((1 : Polynomial ℝ) - X) ≤ 2 := by
    have : polyLength ((1 : Polynomial ℝ) - X) ≤ polyLength (1 : Polynomial ℝ) + polyLength X :=
      polyLength_sub_le _ _
    have h1 : polyLength (1 : Polynomial ℝ) ≤ 1 := by
      rw [polyLength_eq_sum_range natDegree_one.le, Finset.sum_range_one]
      simp
    have hX : polyLength X ≤ 1 := by
      rw [polyLength_eq_sum_range natDegree_X_le, Finset.sum_range_succ, Finset.sum_range_one]
      simp
    linarith
  refine (polyLength_comp_le _ _).trans ?_
  calc
    ∑ i ∈ Finset.range ((chebyshevBump j).natDegree + 1),
        |(chebyshevBump j).coeff i| * polyLength (1 - X) ^ i
      ≤ ∑ i ∈ Finset.range ((chebyshevBump j).natDegree + 1),
          |(chebyshevBump j).coeff i| * (2 : ℝ) ^ (2 ^ j) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ 2 ^ j :=
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (chebyshevBump_natDegree_le j)
        have hpow : polyLength (1 - X) ^ i ≤ (2 : ℝ) ^ (2 ^ j) :=
          calc
            polyLength (1 - X) ^ i ≤ (2 : ℝ) ^ i := pow_le_pow_left₀ (polyLength_nonneg _) h1X i
            _ ≤ (2 : ℝ) ^ (2 ^ j) := pow_le_pow_right₀ (by norm_num) hi_le
        exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = polyLength (chebyshevBump j) * (2 : ℝ) ^ (2 ^ j) := by
        rw [← Finset.sum_mul, polyLength_eq_sum_natDegree]
    _ ≤ (12 : ℝ) ^ (2 ^ j) * (2 : ℝ) ^ (2 ^ j) :=
        mul_le_mul_of_nonneg_right (chebyshevBump_polyLength_le j) (by positivity)
    _ = (24 : ℝ) ^ (2 ^ j) := by
        rw [← mul_pow]
        norm_num

/-- **Matching Upper Bound for Power Series with Bounded Length**
For sufficiently large `M`, there exists a real polynomial `p` with `p(0) = 0`, `p'(0) = 1`,
`∑ |coeff p i| ≤ M`, and `|p(t)| ≤ C / (log M)^2` for all `t ∈ [0, 1]`. -/
theorem best_possible_power_series :
    ∃ (C M₀ : ℝ), 0 < C ∧ (3 / 2 : ℝ) ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∃ p : Polynomial ℝ,
        p.coeff 0 = 0 ∧ p.coeff 1 = 1 ∧
        (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) ≤ M ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval t| ≤ C / (Real.log M) ^ 2 := by
  refine ⟨64 * (Real.log 24) ^ 2, 24 ^ 4, by positivity, by norm_num, ?_⟩
  intro M hM
  have hlog24_pos : 0 < Real.log 24 := Real.log_pos (by norm_num)
  have h24_ge : (24 : ℝ) ^ 4 ≤ M := hM
  have hlogM_ge : 4 * Real.log 24 ≤ Real.log M := by
    have := Real.log_le_log (by positivity) h24_ge
    rwa [Real.log_pow] at this
  set K : ℝ := Real.log M / Real.log 24
  have hK_ge : 4 ≤ K := (le_div_iff₀ hlog24_pos).mpr (by linarith)
  set N : ℕ := Nat.floor K
  have hN_ge : 4 ≤ N := Nat.le_floor hK_ge
  have hN_pos : 0 < N := by omega
  set m : ℕ := Nat.log 2 N
  have hm_ge : 2 ≤ m := by
    have : Nat.log 2 4 ≤ Nat.log 2 N := Nat.log_mono_right hN_ge
    have h4 : Nat.log 2 4 = 2 := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this, Nat.log_pow (by norm_num)]
    omega
  set k : ℕ := m - 1
  have hk_ge : 1 ≤ k := by omega
  have hk_succ : k + 1 = m := by omega
  have hpow_le : (2 ^ (k + 1) : ℝ) ≤ K := by
    rw [hk_succ]
    have hnat : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
    have h1 : (2 ^ Nat.log 2 N : ℝ) ≤ N := by exact_mod_cast hnat
    exact h1.trans (Nat.floor_le (by linarith))
  have hK_lt : K < (2 ^ (k + 2) : ℝ) := by
    have hnat : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hlt1 : K < (N : ℝ) + 1 := Nat.lt_floor_add_one K
    have hle2 : ((N + 1 : ℕ) : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast hnat
    have : K < ((2 ^ (Nat.log 2 N + 1) : ℕ) : ℝ) := by
      push_cast at hle2 ⊢
      linarith
    rwa [show Nat.log 2 N + 1 = k + 2 from by omega, Nat.cast_pow, Nat.cast_ofNat] at this
  set b : Polynomial ℝ := ∏ j ∈ Finset.range (k + 1), (chebyshevBump j).comp (1 - X)
  set p : Polynomial ℝ := X * b
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp [p]
  · simp only [p, coeff_X_mul]
    rw [coeff_zero_eq_eval_zero, eval_prod]
    exact Finset.prod_eq_one fun j _ ↦ by
      simp [eval_sub, eval_one, chebyshevBump_eval_one]
  · rw [← polyLength_eq_sum_natDegree]
    change polyLength (X * b) ≤ M
    rw [polyLength_X_mul]
    have hb_len : polyLength b ≤ (24 : ℝ) ^ (Finset.sum (Finset.range (k + 1)) fun j ↦ 2 ^ j) := by
      refine (polyLength_prod_le _ _).trans ?_
      calc
        ∏ j ∈ Finset.range (k + 1), polyLength ((chebyshevBump j).comp (1 - X))
          ≤ ∏ j ∈ Finset.range (k + 1), (24 : ℝ) ^ (2 ^ j) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ polyLength_nonneg _)
              (fun j _ ↦ chebyshevBump_comp_one_sub_polyLength_le j)
        _ = (24 : ℝ) ^ (∑ j ∈ Finset.range (k + 1), 2 ^ j) := by
            rw [Finset.prod_pow_eq_pow_sum]
    have hgeom : ∑ j ∈ Finset.range (k + 1), 2 ^ j = 2 ^ (k + 1) - 1 := by
      have := Nat.geomSum_eq (by norm_num : 2 ≤ 2) (k + 1)
      simpa using this
    have hsum_le : ∑ j ∈ Finset.range (k + 1), 2 ^ j ≤ 2 ^ (k + 1) := by
      rw [hgeom]
      exact Nat.sub_le _ _
    have hpow_le_real : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ K := by
      simpa using hpow_le
    calc
      polyLength b ≤ (24 : ℝ) ^ (∑ j ∈ Finset.range (k + 1), 2 ^ j) := hb_len
      _ ≤ (24 : ℝ) ^ (2 ^ (k + 1)) := pow_le_pow_right₀ (by norm_num) hsum_le
      _ = (24 : ℝ) ^ ((2 ^ (k + 1) : ℕ) : ℝ) := (Real.rpow_natCast 24 (2 ^ (k + 1))).symm
      _ ≤ (24 : ℝ) ^ K := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow_le_real
      _ = M := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          dsimp [K]
          rw [mul_div_cancel₀ _ hlog24_pos.ne']
          exact Real.exp_log (by linarith)
  · intro t ht
    have h4k_lb : (Real.log M) ^ 2 / (16 * (Real.log 24) ^ 2) ≤ (4 : ℝ) ^ k := by
      have h2k : K / 4 ≤ (2 : ℝ) ^ k := by
        have : K < 4 * (2 : ℝ) ^ k := by
          calc
            K < (2 ^ (k + 2) : ℝ) := hK_lt
            _ = 4 * (2 : ℝ) ^ k := by ring
        linarith
      have h2k_sq : (K / 4) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by
        gcongr
      calc
        (Real.log M) ^ 2 / (16 * (Real.log 24) ^ 2) = (K / 4) ^ 2 := by
          dsimp [K]
          ring
        _ ≤ ((2 : ℝ) ^ k) ^ 2 := h2k_sq
        _ = (4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul]
          norm_num
    have hfour_bound : (4 : ℝ) / (4 : ℝ) ^ k ≤ 64 * (Real.log 24) ^ 2 / (Real.log M) ^ 2 := by
      have hlogM_pos : 0 < Real.log M := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (Real.log M) ^ 2 / (16 * (Real.log 24) ^ 2) * (16 * (Real.log 24) ^ 2) ≤
          (4 : ℝ) ^ k * (16 * (Real.log 24) ^ 2) :=
        mul_le_mul_of_nonneg_right h4k_lb (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    have hb_all_le : ∀ j ∈ Finset.range (k + 1),
        |((chebyshevBump j).comp (1 - X)).eval t| ≤ 1 := by
      intro j _
      rw [eval_comp, eval_sub, eval_one, eval_X]
      exact chebyshevBump_eval_abs_le_one j ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hpeval : |p.eval t| = t * ∏ j ∈ Finset.range (k + 1),
        |((chebyshevBump j).comp (1 - X)).eval t| := by
      simp only [p, b, eval_mul, eval_X, eval_prod, abs_mul, abs_of_nonneg ht.1]
      congr 1
      exact Finset.abs_prod (Finset.range (k + 1)) fun j ↦ ((chebyshevBump j).comp (1 - X)).eval t
    by_cases ht0 : t ≤ 1 / (4 : ℝ) ^ k
    · have hprod1 : ∏ j ∈ Finset.range (k + 1),
          |((chebyshevBump j).comp (1 - X)).eval t| ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) hb_all_le
      have hp_le : |p.eval t| ≤ 1 / (4 : ℝ) ^ k := by
        rw [hpeval]
        calc
          t * ∏ j ∈ Finset.range (k + 1), |((chebyshevBump j).comp (1 - X)).eval t|
            ≤ t * 1 := mul_le_mul_of_nonneg_left hprod1 ht.1
          _ = t := mul_one t
          _ ≤ 1 / (4 : ℝ) ^ k := ht0
      exact hp_le.trans
        ((div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans hfour_bound)
    · push Not at ht0
      set S : Finset ℕ := (Finset.Icc 1 k).filter (fun i ↦ 1 / (4 : ℝ) ^ i < t)
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_ge, le_rfl⟩, ht0⟩
      set i : ℕ := S.min' ⟨k, hkS⟩
      have hiS : i ∈ S := Finset.min'_mem S ⟨k, hkS⟩
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiS).1).1
      have hik : i ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiS).1).2
      have _hi_lt : 1 / (4 : ℝ) ^ i < t := (Finset.mem_filter.mp hiS).2
      have ht_ub : t ≤ 4 / (4 : ℝ) ^ i := by
        rcases eq_or_lt_of_le hi1 with hi_eq1 | hi_gt
        · rw [← hi_eq1, pow_one]
          linarith [ht.2]
        · have himem : i - 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hnot : i - 1 ∉ S := fun h ↦ by
            have := Finset.min'_le S (i - 1) h
            omega
          rw [Finset.mem_filter, not_and] at hnot
          have hle : t ≤ 1 / (4 : ℝ) ^ (i - 1) := not_lt.mp (hnot himem)
          have h4pow : 1 / (4 : ℝ) ^ (i - 1) = 4 / (4 : ℝ) ^ i := by
            have : (4 : ℝ) ^ i = 4 * (4 : ℝ) ^ (i - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hi1]
            rw [this]
            ring
          linarith
      have hsmall_tail : ∀ j ∈ Finset.Icc (i + 1) k,
          |((chebyshevBump j).comp (1 - X)).eval t| ≤ 1 / 4 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [eval_comp, eval_sub, eval_one, eval_X]
        refine chebyshevBump_eval_small j (by omega) ⟨by linarith [ht.2], ?_⟩
        have h34 : 3 / ((4 ^ j : ℕ) : ℝ) ≤ 1 / (4 : ℝ) ^ i := by
          have hj4 : (4 : ℝ) * (4 : ℝ) ^ i ≤ ((4 ^ j : ℕ) : ℝ) := by
            norm_cast
            calc
              4 * 4 ^ i = 4 ^ (i + 1) := (pow_succ' 4 i).symm
              _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
      have hsub_disj : Disjoint (Finset.Icc (i + 1) k)
          (Finset.range (k + 1) \ Finset.Icc (i + 1) k) := disjoint_sdiff_self_right
      have hsub_union : Finset.Icc (i + 1) k ∪ (Finset.range (k + 1) \ Finset.Icc (i + 1) k) =
          Finset.range (k + 1) := by
        refine Finset.union_sdiff_of_subset fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (by omega)
      have hprod_le : ∏ j ∈ Finset.range (k + 1), |((chebyshevBump j).comp (1 - X)).eval t| ≤
          (1 / 4 : ℝ) ^ (k - i) := by
        rw [← hsub_union, Finset.prod_union hsub_disj]
        have hleft : ∏ j ∈ Finset.Icc (i + 1) k, |((chebyshevBump j).comp (1 - X)).eval t| ≤
            (1 / 4 : ℝ) ^ (k - i) := by
          calc
            ∏ j ∈ Finset.Icc (i + 1) k, |((chebyshevBump j).comp (1 - X)).eval t|
              ≤ ∏ _j ∈ Finset.Icc (i + 1) k, (1 / 4 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hsmall_tail
            _ = (1 / 4 : ℝ) ^ (Finset.Icc (i + 1) k).card := Finset.prod_const _
            _ = (1 / 4 : ℝ) ^ (k - i) := by
              congr 1
              rw [Nat.card_Icc]
              omega
        have hright : ∏ j ∈ Finset.range (k + 1) \ Finset.Icc (i + 1) k,
            |((chebyshevBump j).comp (1 - X)).eval t| ≤ 1 := by
          refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
          exact hb_all_le j (Finset.sdiff_subset hj)
        calc
          (∏ j ∈ Finset.Icc (i + 1) k, |((chebyshevBump j).comp (1 - X)).eval t|) *
              (∏ j ∈ Finset.range (k + 1) \ Finset.Icc (i + 1) k,
                |((chebyshevBump j).comp (1 - X)).eval t|)
            ≤ (1 / 4 : ℝ) ^ (k - i) * 1 :=
              mul_le_mul hleft hright (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
          _ = (1 / 4 : ℝ) ^ (k - i) := mul_one _
      have hp_le : |p.eval t| ≤ 4 / (4 : ℝ) ^ k := by
        rw [hpeval]
        calc
          t * ∏ j ∈ Finset.range (k + 1), |((chebyshevBump j).comp (1 - X)).eval t|
            ≤ (4 / (4 : ℝ) ^ i) * (1 / 4 : ℝ) ^ (k - i) :=
              mul_le_mul ht_ub hprod_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
          _ = 4 / ((4 : ℝ) ^ i * (4 : ℝ) ^ (k - i)) := by
              rw [one_div, inv_pow, ← div_eq_mul_inv]
              ring
          _ = 4 / (4 : ℝ) ^ k := by
              congr 1
              rw [← pow_add, Nat.add_sub_of_le hik]
      exact hp_le.trans hfour_bound

end BestPossible

end Cslib.Analysis
