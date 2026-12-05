/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.FilterCapacity

/-!
# Tests for the reduction of a filter specification to two-slit capacities

* **A satisfying instance.** The first-order low-pass `H(s) = 1 / (s + 1)` has squared gain
  `1 / (1 + ω ^ 2)`. It meets the specification with passband `[0, 1 / 2]`, stopband `[3, ∞)`,
  reference level `1`, passband ratio `5 / 4` and stopband ratio `10`, so the reduction applies to
  it with `d = 1`.
* **A certified lower bound.** No real-rational `P / Q` of degree at most `2` meets the
  specification with passband `[0, 4]`, stopband `[5, ∞)`, passband ratio `101 / 100` (about
  `0.043` dB) and stopband ratio `101` (about `20.04` dB). The two rings are those of the last test
  in `LandenCapacity.lean` (inner plates `16 / 25` and `1 / 10000`), and so is the certificate.
* **Decibel enclosures.** `1.25 ≤ 10 ^ (1 / 10) ≤ 1.26`, the power ratio of `1` dB.
-/

public section

open Polynomial Complex

/-- The squared gain of `1 / (s + 1)` is `1 / (1 + ω ^ 2)`. -/
theorem gainSq_one_X_add_one (ω : ℝ) : gainSq (C 1) (X + 1) ω = 1 / (1 + ω ^ 2) := by
  simp [gainSq, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- `1 / (s + 1)` has no pole on the imaginary axis. -/
theorem aeval_X_add_one_ne_zero (ω : ℝ) : aeval ((ω : ℂ) * I) (X + 1 : ℝ[X]) ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

/-- The first-order low-pass `1 / (s + 1)` meets the gain specification with passband `[0, 1 / 2]`,
stopband `[3, ∞)`, ratios `5 / 4` and `10`, and reference level `1`. -/
theorem meetsGainSpec_one_X_add_one : MeetsGainSpec (C 1) (X + 1) (1 / 2) 3 (5 / 4) 10 1 where
  pass ω hω := by
    refine ⟨aeval_X_add_one_ne_zero ω, ?_, ?_⟩ <;> rw [gainSq_one_X_add_one]
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [hω.1, hω.2]
    · rw [div_le_one (by positivity)]
      nlinarith
  stop ω hω := by
    refine ⟨aeval_X_add_one_ne_zero ω, ?_⟩
    rw [gainSq_one_X_add_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℝ) ≤ ω := hω
    nlinarith

/-- The reduction applied to `1 / (s + 1)`: its two-slit rings compare with `d = 1`. -/
example : twoSlitCap ((1 / 2 / 3) ^ 2) ≤ (1 : ℕ) * twoSlitCap ((5 / 4 - 1) / (10 - 1)) :=
  twoSlitCap_le_mul_of_meetsGainSpec meetsGainSpec_one_X_add_one one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by simp) (by compute_degree!)

/-- No real-rational filter of degree at most `2` has squared gain within a factor `101 / 100` of
its reference level on `[0, 4]` and `101` times below it on `[5, ∞)`. -/
example {P Q : ℝ[X]} {c : ℝ} (h : MeetsGainSpec P Q 4 5 (101 / 100) 101 c) (hc : 0 < c) :
    2 < max P.natDegree Q.natDegree := by
  have h' : MeetsGainSpec P Q ((4 : ℚ) : ℝ) ((5 : ℚ) : ℝ) (101 / 100) 101 c := by
    norm_num
    exact h
  exact lt_max_natDegree_of_filterCertOk (e2 := 1 / 100) (a2 := 101)
    (cert := ⟨[4 / 5], [], 1 / 39000, 10 ^ 20, 10, 5, 21 / 2, 3141593 / 1000000⟩)
    (by decide +kernel) h' hc (by norm_num) (by norm_num) (by norm_num)

/-- The power ratio of `1` dB lies in `[1.25, 1.26]`. -/
example : (5 / 4 : ℝ) ≤ (10 : ℝ) ^ (((1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ∧
    (10 : ℝ) ^ (((1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ≤ 63 / 50 :=
  ⟨Real.le_rpow_div_of_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_div_le_of_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
