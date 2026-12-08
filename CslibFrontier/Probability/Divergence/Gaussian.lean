/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Distributions/Gaussian/KullbackLeibler.lean`)

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Probability.Divergence.Product

/-!
# Kullback–Leibler divergence between Gaussians of equal variance

Exponential tilting by `x ↦ t x` shifts the mean of a real Gaussian of variance `v` by `v t`
(`Cslib.Probability.gaussianReal_tilted_mul`). Since the log-likelihood ratio of a tilted measure
is the tilt minus the log-normalizer (`MeasureTheory.llr_tilted_left`), the divergence between
two real Gaussians of the same variance `v ≠ 0` is `(m₀ - m₁)² / (2 v)`
(`Cslib.Probability.klDiv_gaussianReal`). With the tensorization `Cslib.Probability.klDiv_pi`,
the divergence between products of such Gaussians, that is between Gaussian vectors with
independent coordinates of common variance `v`, is `∑ i, (m₀ i - m₁ i)² / (2 v)`
(`Cslib.Probability.klDiv_pi_gaussianReal`).

## Main results

* `Cslib.Probability.gaussianReal_tilted_mul`: exponential tilting of a real Gaussian.
* `Cslib.Probability.klDiv_gaussianReal`: the divergence between real Gaussians of equal
  variance.
* `Cslib.Probability.klDiv_pi_gaussianReal`: the divergence between Gaussian vectors with
  independent coordinates of a common variance.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

/-- **Exponential tilting** of a real Gaussian: tilting `𝓝(m, v)` by `x ↦ t x` gives
`𝓝(m + v t, v)`. -/
theorem gaussianReal_tilted_mul (m t : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).tilted (fun x => t * x) = gaussianReal (m + v * t) v := by
  have hZ : ∫ x, exp (t * x) ∂gaussianReal m v = exp (m * t + v * t ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := m) (v := v)) t
  rw [Measure.tilted, hZ, gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [mul_div_assoc, ← exp_sub, mul_assoc, ← exp_add]
  congr 2
  field_simp
  ring

/-- The **Kullback–Leibler divergence between real Gaussians of equal variance** `v ≠ 0` is
`(m₀ - m₁)² / (2 v)`, in nats. -/
theorem klDiv_gaussianReal (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianReal m₀ v) (gaussianReal m₁ v) = ENNReal.ofReal ((m₀ - m₁) ^ 2 / (2 * v)) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  set ν := gaussianReal m₁ v
  set t := (m₀ - m₁) / v
  have ht : (v : ℝ) * t = m₀ - m₁ := by
    simp only [t]
    field_simp
  have hT : gaussianReal m₀ v = ν.tilted (fun x => t * x) := by
    rw [gaussianReal_tilted_mul _ _ hv]
    congr 1
    linarith
  have hZ : log (∫ x, exp (t * x) ∂ν) = m₁ * t + v * t ^ 2 / 2 := by
    have h : ∫ x, exp (t * x) ∂ν = exp (m₁ * t + v * t ^ 2 / 2) := by
      simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := m₁) (v := v)) t
    rw [h, log_exp]
  have hac : gaussianReal m₀ v ≪ ν := hT ▸ tilted_absolutelyContinuous ν _
  have hll : llr (gaussianReal m₀ v) ν =ᵐ[gaussianReal m₀ v]
      fun x => t * x - (m₁ * t + v * t ^ 2 / 2) := by
    rw [hT]
    refine (tilted_absolutelyContinuous ν _).ae_le ?_
    filter_upwards [llr_tilted_left (f := fun x => t * x) Measure.AbsolutelyContinuous.rfl
      (integrable_exp_mul_gaussianReal t) (by fun_prop), llr_self ν] with x h1 h2
    simp only [h1, h2, hZ, Pi.zero_apply, add_zero]
  have hid : Integrable (fun x => x) (gaussianReal m₀ v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
  have hint : Integrable (llr (gaussianReal m₀ v) ν) (gaussianReal m₀ v) :=
    ((hid.const_mul t).sub (integrable_const _)).congr hll.symm
  rw [klDiv_of_ac_of_integrable hac hint, integral_congr_ae hll,
    integral_sub (hid.const_mul t) (integrable_const _), integral_const_mul,
    integral_id_gaussianReal]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  congr 1
  rw [eq_div_iff (mul_ne_zero two_ne_zero hv')]
  linear_combination (m₀ - m₁ - v * t) * ht

/-- The **Kullback–Leibler divergence between Gaussian vectors** with independent coordinates of
a common variance `v ≠ 0` (covariance `v • 1`) is `∑ i, (m₀ i - m₁ i)² / (2 v)`, in nats. -/
theorem klDiv_pi_gaussianReal {n : ℕ} (m₀ m₁ : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (Measure.pi fun i => gaussianReal (m₀ i) v) (Measure.pi fun i => gaussianReal (m₁ i) v) =
      ENNReal.ofReal (∑ i, (m₀ i - m₁ i) ^ 2 / (2 * v)) := by
  rw [klDiv_pi, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  exact Finset.sum_congr rfl fun i _ => klDiv_gaussianReal _ _ hv

end Cslib.Probability
