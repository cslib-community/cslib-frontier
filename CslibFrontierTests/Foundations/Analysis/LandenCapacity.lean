/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.LandenCertificate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the Landen bounds on the capacity of a two-slit ring

The base bounds put the capacity of the two-slit ring with plates `[0, 16 / 25]` and `[1, ∞]`
in `[0.85, 4.6]` (see `CondenserCapacity.lean`). One Landen step on each side tightens this:

* up-chain `[4 / 5]`: the inner plate becomes `16 / 5 / (81 / 25) = 80 / 81`, and the semicircle
  bound there, halved, is `log 161 / π ≈ 1.617`;
* down-chain `[1 / 4]` with annulus parameter `1 / 60`: `16 / 25 = 4 t / (1 + t) ^ 2` at
  `t = 1 / 4`, the next inner plate is `1 / 16 ≤ 240 / 3721 = 4 b / (1 + b) ^ 2` at `b = 1 / 60`,
  and the bound is `2 * (2 π / log 60) ≈ 3.069`.

The test certifies that the capacity lies in `[1.5, 3.2]`. The chain conditions are decided by the
kernel on `ℚ`; the logarithm and `π` inequalities use Mathlib's bounds on `e` and `π`.

A whole comparison is checked by `landenCertOk` alone: no rational map of degree at
most 2 sends this ring into the one with inner plate `[0, 1 / 10000]`. The certificate is the
up-chain `[4 / 5]`, an empty down-chain with annulus parameter `1 / 39000`, `log 161 ≥ 5`,
`log 39000 ≥ 10.5` (each by 10 squarings on the grid `10⁻²⁰`) and `π ≤ 3.141593`; the check is
`2 * 2 * 3.141593² ≈ 39.5 < 52.5`.
-/

open Complex Real

/-- The up-chain `[4 / 5]` is valid for the inner plate `[0, 16 / 25]` and ends at `80 / 81`. -/
example : upChainOk (16 / 25) [4 / 5] = true ∧ upEnd (16 / 25) [4 / 5] = 80 / 81 := by
  decide +kernel

/-- The down-chain `[1 / 4]` with annulus parameter `1 / 60` is valid for `[0, 16 / 25]`. -/
example : downChainOk (16 / 25) [1 / 4] (1 / 60) = true := by
  decide +kernel

/-- One Landen step on each side sandwiches the capacity of the two-slit ring at `κ = 4 / 5` in
`[1.5, 3.2]`, against `[0.85, 4.6]` from the base bounds alone. -/
example :
    ENNReal.ofReal (3 / 2) ≤ twoSlitCap (16 / 25) ∧
      twoSlitCap (16 / 25) ≤ ENNReal.ofReal (16 / 5) := by
  have he := Real.exp_one_lt_d9
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_gt_three
  have hs : ((16 / 25 : ℚ) : ℝ) = 16 / 25 := by norm_num
  constructor
  · have h := ofReal_div_two_pow_le_twoSlitCap (16 / 25) [4 / 5] (by decide +kernel)
    have hend : upEnd (16 / 25) [4 / 5] = 80 / 81 := by decide +kernel
    rw [hend, hs] at h
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    have hlog : 5 < Real.log 161 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num),
        show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      have h0 := Real.exp_pos 1
      calc Real.exp 1 ^ 5 < 2.7182818286 ^ 5 := by gcongr
        _ < 161 := by norm_num
    have h161 : (1 + ((80 / 81 : ℚ) : ℝ)) / (1 - ((80 / 81 : ℚ) : ℝ)) = 161 := by norm_num
    rw [h161, List.length_singleton, pow_one, div_mul_eq_mul_div, div_div,
      le_div_iff₀ (by positivity)]
    nlinarith
  · have h := twoSlitCap_le_two_pow_mul (16 / 25) [1 / 4] (1 / 60) (by decide +kernel)
    rw [hs] at h
    refine h.trans ?_
    have hlog : 4 < Real.log 60 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      have h0 := Real.exp_pos 1
      calc Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := by gcongr
        _ < 60 := by norm_num
    have h60 : (1 : ℝ) / ((1 / 60 : ℚ) : ℝ) = 60 := by norm_num
    rw [h60, List.length_singleton, pow_one, show (2 : ENNReal) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith

/-- The logarithm check rejects the endpoint where the exponential estimate divides by zero. -/
example : Real.logLowerOk 1 3 100 (2 ^ 3) = false := by
  decide +kernel

/-- No rational map of degree at most 2 sends the two-slit ring with inner plate `[0, 16 / 25]`
into the one with inner plate `[0, 1 / 10000]`: the capacity comparison of the pull-back lemma
is refuted by a kernel-checked Landen certificate. -/
example : ¬ twoSlitCap (16 / 25) ≤ 2 * twoSlitCap (1 / 10000) := by
  have h := not_twoSlitCap_le_mul (s := 16 / 25) (s' := 1 / 10000) (d := 2) (ts := [4 / 5])
    (us := []) (b := 1 / 39000) (D := 10 ^ 20) (r := 10) (ℓA := 5) (ℓB := 21 / 2)
    (p := 3141593 / 1000000) (by decide +kernel)
  norm_num at h
  exact not_le.mpr h
