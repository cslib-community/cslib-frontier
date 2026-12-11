/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.PACBayes.Basic
import CslibFrontier.MachineLearning.PACBayes.KL
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for PAC-Bayes and PAC-Bayes-kl bounds

Checks Occam and posterior-averaged PAC-Bayes bounds, PAC-Bayes-kl binary relative entropy bounds,
sample-size boundary hypotheses (`m = 1` and `m = 0`), infinite KL off-support, and non-convexity
of `binaryKL`'s junk values at `p = 1, q = 0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PACBayes

open Cslib.Probability Cslib.MachineLearning Cslib.MachineLearning.PACBayes MeasureTheory
  InformationTheory
open scoped ENNReal

private noncomputable def noisy : Measure (Bool × Bool) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (false, false)

private instance : IsProbabilityMeasure noisy := by
  constructor
  simp only [noisy, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

private def zeroOne (b : Bool) (z : Bool × Bool) : ℝ := if b = z.2 then 0 else 1

private theorem measurable_zeroOne (b : Bool) : Measurable (zeroOne b) :=
  measurable_of_countable _

private theorem zeroOne_mem_Icc (b : Bool) (z : Bool × Bool) : zeroOne b z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold zeroOne
  split_ifs <;> norm_num

private noncomputable def prior : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure prior := by
  constructor
  simp only [prior, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

private theorem prior_singleton (b : Bool) : prior {b} = 2⁻¹ := by
  cases b <;> simp [prior]

private theorem trueRisk_noisy (b : Bool) : trueRisk zeroOne noisy b = 1 / 2 := by
  rw [trueRisk_def, noisy, integral_add_measure (Integrable.of_finite.smul_measure (by simp))
      (Integrable.of_finite.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  cases b <;> norm_num [zeroOne]

example (b : Bool) : empiricalRisk zeroOne ![((false, true) : Bool × Bool), (false, false)] b =
    1 / 2 := by
  cases b <;> norm_num [empiricalRisk_eq_sum_div, zeroOne, Fin.sum_univ_two]

private theorem sqrt_margin_lt (c : ℝ) (hc : c ≤ 15) :
    Real.sqrt (c / (2 * ((1024 : ℕ) - 1 : ℝ))) < 1 / 10 := by
  rw [Real.sqrt_lt' (by norm_num)]
  push_cast
  rw [div_lt_iff₀ (by norm_num)]
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  linarith

private theorem exists_add_lt {ι : Type*} {p : ι → Prop} {a e t : ι → ℝ} {c : ℝ}
    (hp : ∀ i, p i) (h : ∀ i, c + e i ≤ t i) : (∃ i, a i < c) → ∃ i, p i ∧ a i + e i < t i :=
  fun ⟨i, hi⟩ => ⟨i, hp i, by linarith [h i]⟩

-- Occam corollary and posterior-averaged bound at `m = 1024`, `δ = 1 / 16`.
example : Measure.pi (fun _ : Fin 1024 => noisy)
    {S | ∃ b, empiricalRisk zeroOne S b < 2 / 5} ≤ ENNReal.ofReal (1 / 16) := by
  refine (measure_mono fun S => ?_).trans (measure_pi_exists_risk_gt (D := noisy)
    measurable_zeroOne zeroOne_mem_Icc (by norm_num) prior (by norm_num : (0 : ℝ) < 1 / 16))
  refine exists_add_lt (fun b => by rw [prior_singleton]; norm_num) fun b => ?_
  have hreal : prior.real {b} = 1 / 2 := by
    rw [measureReal_def, prior_singleton]; norm_num
  have hlog : Real.log (1 / prior.real {b}) + Real.log ((1024 : ℕ) / (1 / 16)) ≤ 15 := by
    rw [hreal, show (1 : ℝ) / (1 / 2) = 2 ^ 1 by norm_num,
      show ((1024 : ℕ) : ℝ) / (1 / 16) = 2 ^ 14 by norm_num, Real.log_pow, Real.log_pow]
    push_cast
    linarith [log_two_le_one]
  rw [trueRisk_noisy]
  linarith [sqrt_margin_lt _ hlog]

example : Measure.pi (fun _ : Fin 1024 => noisy)
    {S | ∫ b, empiricalRisk zeroOne S b ∂prior < 2 / 5} ≤ ENNReal.ofReal (1 / 16) := by
  refine (measure_mono fun S hS => ?_).trans (measure_pi_exists_integral_risk_gt_log_div
    (D := noisy) measurable_zeroOne zeroOne_mem_Icc (by norm_num) prior
    (by norm_num : (0 : ℝ) < 1 / 16))
  refine ⟨prior, inferInstance, by simp [klDiv_self], ?_⟩
  have hlog : (klDiv prior prior).toReal + Real.log ((1024 : ℕ) / (1 / 16)) ≤ 15 := by
    rw [klDiv_self, ENNReal.toReal_zero, zero_add,
      show ((1024 : ℕ) : ℝ) / (1 / 16) = 2 ^ 14 by norm_num, Real.log_pow]
    push_cast
    linarith [log_two_le_one]
  have hrisk : ∫ b, trueRisk zeroOne noisy b ∂prior = 1 / 2 := by
    simp only [trueRisk_noisy, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hrisk]
  linarith [sqrt_margin_lt _ hlog, show ∫ b, empiricalRisk zeroOne S b ∂prior < 2 / 5 from hS]

example : klDiv (Measure.dirac true) (Measure.dirac false) = ⊤ :=
  klDiv_of_not_ac fun h => by simpa using h (s := {true})

-- Hypothesis `2 ≤ m` is needed: at `m = 1` the margin divides by `0` and vanishes.
example (c : ℝ) : empiricalRisk zeroOne ![((false, true) : Bool × Bool)] true +
    Real.sqrt (c / (2 * ((1 : ℕ) - 1 : ℝ))) < trueRisk zeroOne noisy true := by
  rw [trueRisk_noisy, Nat.cast_one, sub_self, mul_zero, div_zero, Real.sqrt_zero]
  norm_num [empiricalRisk_eq_sum_div, zeroOne]

/-! ### PAC-Bayes-kl and binary relative entropy -/

private theorem binaryKL_zero_half : binaryKL 0 (1 / 2) = Real.log 2 := by
  rw [binaryKL_def, klFun_apply, klFun_apply]
  norm_num
  ring

example : Measure.pi (fun _ : Fin 1023 => noisy)
    {S | ∃ b, empiricalRisk zeroOne S b = 0} ≤ ENNReal.ofReal (1 / 16) := by
  refine (measure_mono fun S hS => ?_).trans (measure_pi_exists_binaryKL_risk_gt (D := noisy)
    measurable_zeroOne zeroOne_mem_Icc (by norm_num) prior (by norm_num : (0 : ℝ) < 1 / 16))
  obtain ⟨b, hb⟩ := hS
  refine ⟨b, by rw [prior_singleton]; norm_num, ?_⟩
  have hreal : prior.real {b} = 1 / 2 := by
    rw [measureReal_def, prior_singleton]; norm_num
  rw [hb, trueRisk_noisy, binaryKL_zero_half, hreal,
    show (1 : ℝ) / (1 / 2) = 2 ^ 1 by norm_num,
    show ((1023 : ℕ) : ℝ) + 1 = 2 ^ 10 by norm_num,
    show (2 : ℝ) ^ 10 / (1 / 16) = 2 ^ 14 by norm_num, Real.log_pow, Real.log_pow]
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  push_cast
  rw [div_lt_iff₀ (by norm_num)]
  linarith

-- Hypothesis `0 < m` is needed, and `binaryKL`'s junk values at `p = 1, q = 0` are not convex.
example (c : ℝ) : c / ((0 : ℕ) : ℝ) <
    binaryKL (empiricalRisk zeroOne (![] : Fin 0 → Bool × Bool) true)
      (trueRisk zeroOne noisy true) := by
  rw [trueRisk_noisy, Nat.cast_zero, div_zero,
    show empiricalRisk zeroOne (![] : Fin 0 → Bool × Bool) true = 0 by
      simp [empiricalRisk_eq_sum_div],
    binaryKL_zero_half]
  exact Real.log_pos (by norm_num)

example : binaryKL 1 0 = 1 ∧ (binaryKL 1 0 + binaryKL 1 1) / 2 < binaryKL 1 (1 / 2) := by
  have h1 : binaryKL 1 0 = 1 := by simp [binaryKL_def, klFun_zero]
  refine ⟨h1, ?_⟩
  have h : binaryKL 1 (1 / 2) = Real.log 2 := by
    rw [binaryKL_def, klFun_apply, klFun_apply]
    norm_num
    ring
  rw [h, binaryKL_self, h1]
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

example : ((2 : ℕ).choose 1 : ℝ) * (1 / 2) ^ 1 * (1 - 1 / 2) ^ (2 - 1) *
    Real.exp ((2 : ℕ) * binaryKL ((1 : ℕ) / (2 : ℕ)) (1 / 2)) ≤ 1 :=
  choose_mul_pow_mul_exp_binaryKL_le_one (by norm_num) (by norm_num) (by norm_num)

end CslibFrontierTests.PACBayes
