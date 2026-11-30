/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The expected excess of a standard Gaussian over a threshold

For a standard Gaussian `G` with density `φ`, the first moment above a threshold is the density
there, `∫_t^∞ x φ(x) dx = φ(t)` (`ProbabilityTheory.integral_Ioi_mul_gaussianPDFReal`), because
`-φ` is an antiderivative of `x φ(x)`. So the expected excess over `t ≥ 0` is at most the density,
`𝔼 (G - t)₊ ≤ φ(t)` (`ProbabilityTheory.integral_posPart_sub_le_gaussianPDFReal`). At
`t = √(2 log n)` the density is `1 / (n √(2π))`, which gives
`t + n 𝔼 (G - t)₊ ≤ √(2 log n) + 1 / √(2π)`
(`ProbabilityTheory.sqrt_two_log_add_mul_integral_posPart_le`): the quantity that bounds the
diagonal rate of `n` points in a unit ball in [OpenAI, Lemma 2.2][OpenAI2026HamiltonianPermanent].

## Main results

* `ProbabilityTheory.integral_Ioi_mul_gaussianPDFReal`: `∫_t^∞ x φ(x) dx = φ(t)`.
* `ProbabilityTheory.integral_posPart_sub_le_gaussianPDFReal`: `𝔼 (G - t)₊ ≤ φ(t)` for `t ≥ 0`.
* `ProbabilityTheory.sqrt_two_log_add_mul_integral_posPart_le`: the bound at `t = √(2 log n)`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Lemma 2.2][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Real Set Filter Topology

namespace ProbabilityTheory

/-- The standard Gaussian density. -/
theorem gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * exp (-(x ^ 2 / 2)) := by
  simp [gaussianPDFReal, neg_div]

/-- **The first moment above a threshold**: `∫_t^∞ x φ(x) dx = φ(t)`. -/
theorem integral_Ioi_mul_gaussianPDFReal (t : ℝ) :
    ∫ x in Ioi t, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 t := by
  have hderiv (x : ℝ) : HasDerivAt (fun x => -gaussianPDFReal 0 1 x)
      (x * gaussianPDFReal 0 1 x) x := by
    simp only [gaussianPDFReal_zero_one]
    have h := ((hasDerivAt_pow 2 x).div_const 2).neg.exp.const_mul (√(2 * π))⁻¹ |>.neg
    convert h using 1
    simp only [Pi.neg_apply]
    push_cast
    ring
  have hint : IntegrableOn (fun x => x * gaussianPDFReal 0 1 x) (Ioi t) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * π))⁻¹
    refine (this.congr (ae_of_all _ fun x => ?_)).integrableOn
    simp only [gaussianPDFReal_zero_one]
    ring_nf
  have hlim : Tendsto (fun x => -gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    simp only [gaussianPDFReal_zero_one]
    have h : Tendsto (fun x : ℝ => exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
      refine tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
      exact (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    simpa using (h.const_mul (√(2 * π))⁻¹).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hint hlim]
  ring

/-- **The expected excess over a threshold is at most the density**: for a standard Gaussian `G`
and `t ≥ 0`, `𝔼 (G - t)₊ ≤ φ(t)`. -/
theorem integral_posPart_sub_le_gaussianPDFReal {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, max (x - t) 0 ∂gaussianReal 0 1 ≤ gaussianPDFReal 0 1 t := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_Ioi_mul_gaussianPDFReal t,
    ← integral_indicator measurableSet_Ioi]
  have hint : Integrable (indicator (Ioi t) fun x => x * gaussianPDFReal 0 1 x) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * π))⁻¹
    refine (this.congr (ae_of_all _ fun x => ?_)).indicator measurableSet_Ioi
    simp only [gaussianPDFReal_zero_one]
    ring_nf
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hint (ae_of_all _ fun x => ?_)
  · exact smul_nonneg (gaussianPDFReal_nonneg 0 1 x) (le_max_right _ _)
  · simp only [smul_eq_mul]
    by_cases hx : t < x
    · rw [indicator_of_mem (show x ∈ Ioi t from hx), max_eq_left (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (gaussianPDFReal_nonneg 0 1 x)
    · rw [indicator_of_notMem (show x ∉ Ioi t from hx), max_eq_right (by linarith), mul_zero]

/-- **The excess bound at `t = √(2 log n)`**: for `n ≥ 1`,
`√(2 log n) + n 𝔼 (G - √(2 log n))₊ ≤ √(2 log n) + 1 / √(2π)`. -/
theorem sqrt_two_log_add_mul_integral_posPart_le {n : ℕ} (hn : 1 ≤ n) :
    √(2 * log n) + n * ∫ x, max (x - √(2 * log n)) 0 ∂gaussianReal 0 1 ≤
      √(2 * log n) + (√(2 * π))⁻¹ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ log n := log_nonneg hn'
  have h := integral_posPart_sub_le_gaussianPDFReal (sqrt_nonneg (2 * log (n : ℝ)))
  rw [gaussianPDFReal_zero_one, sq_sqrt (by positivity),
    show -(2 * log (n : ℝ) / 2) = -log n by ring, exp_neg, exp_log (by linarith)] at h
  have : (n : ℝ) * ((√(2 * π))⁻¹ * (n : ℝ)⁻¹) = (√(2 * π))⁻¹ := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ n)]

end ProbabilityTheory
