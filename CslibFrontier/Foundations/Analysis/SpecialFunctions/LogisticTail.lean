/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The logistic tail and the budget of one column

A single column at a unit site with bias `θ` has threshold rank
`p_θ(s) = 1 / (1 + e^{s - θ})` at threshold `s` [OpenAI2026HamiltonianPermanent, Section 9.1]
(`Cslib.Logistic.tail`). Its integral over `[0, ∞)` is the budget
`A(1, θ) = log (1 + e^θ)` (`Cslib.Logistic.budget`, `Cslib.Logistic.tendsto_integral_tail`), and
its tails decay exponentially (`Cslib.Logistic.tail_le_exp`, `Cslib.Logistic.one_sub_tail_le_exp`).

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Sections 8 and 9.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter Topology

namespace Cslib.Logistic

/-- The logistic tail `p_θ(s) = 1 / (1 + e^{s - θ})`. -/
@[expose] noncomputable def tail (θ s : ℝ) : ℝ := 1 / (1 + Real.exp (s - θ))

/-- The budget `A(1, θ) = log (1 + e^θ)` of one column at a unit site. -/
@[expose] noncomputable def budget (θ : ℝ) : ℝ := Real.log (1 + Real.exp θ)

theorem hasDerivAt_neg_log (θ s : ℝ) :
    HasDerivAt (fun s => -Real.log (1 + Real.exp (θ - s))) (tail θ s) s := by
  have h1 : HasDerivAt (fun s => 1 + Real.exp (θ - s)) (-Real.exp (θ - s)) s := by
    have := ((hasDerivAt_id s).const_sub θ).exp
    simpa using this.const_add 1
  have h2 := (h1.log (by positivity)).neg
  convert h2 using 1
  rw [tail]
  field_simp
  rw [show s - θ = -(θ - s) by ring, Real.exp_neg]
  field_simp
  ring

/-- **The integral of the logistic tail.** -/
theorem integral_tail (θ T : ℝ) :
    ∫ s in (0 : ℝ)..T, tail θ s = budget θ - Real.log (1 + Real.exp (θ - T)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_neg_log θ s)]
  · simp [budget]
    ring
  · refine (Continuous.intervalIntegrable ?_ _ _)
    exact continuous_const.div (continuous_const.add (Real.continuous_exp.comp
      (continuous_id.sub continuous_const))) fun s => by positivity

/-- **The budget is the integral of the logistic tail over `[0, ∞)`.** -/
theorem tendsto_integral_tail (θ : ℝ) :
    Tendsto (fun T => ∫ s in (0 : ℝ)..T, tail θ s) atTop (𝓝 (budget θ)) := by
  simp only [integral_tail]
  have h : Tendsto (fun T : ℝ => Real.log (1 + Real.exp (θ - T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (θ - T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ θ tendsto_neg_atTop_atBot
        |>.congr fun T => by ring)
    have h2 : Tendsto (fun T : ℝ => 1 + Real.exp (θ - T)) atTop (𝓝 1) := by
      simpa using h1.const_add 1
    have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
    rw [Real.log_one] at h3
    exact h3
  simpa using tendsto_const_nhds.sub h

theorem tail_nonneg (θ s : ℝ) : 0 ≤ tail θ s := by
  unfold tail
  positivity

theorem tail_le_exp (θ s : ℝ) : tail θ s ≤ Real.exp (θ - s) := by
  rw [tail, div_le_iff₀ (by positivity), show θ - s = -(s - θ) by ring, Real.exp_neg]
  have := Real.exp_pos (s - θ)
  rw [mul_add, inv_mul_cancel₀ this.ne']
  have : 0 ≤ (Real.exp (s - θ))⁻¹ := by positivity
  linarith

theorem one_sub_tail_le_exp (θ s : ℝ) : 1 - tail θ s ≤ Real.exp (s - θ) := by
  have hpos := Real.exp_pos (s - θ)
  rw [tail, one_sub_div (by positivity), add_sub_cancel_left, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.exp (s - θ))]

end Cslib.Logistic
