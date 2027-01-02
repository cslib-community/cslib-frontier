/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (the `Real` lemmas to Mathlib, `Mathlib/Analysis/SpecialFunctions/Log/Base`;
-- `Cslib.BitString.logb_card` to cslib, beside `Cslib/Foundations/Data/BitString.lean`)

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow

/-!
# Logarithms of powers of the base

Mathlib's `Real.logb_rpow` computes `logb b (b ^ x) = x` for a real exponent. Counting,
entropy and amplification arguments meet the natural-number power `b ^ k` instead, usually
with `b = 2`. This file states that case once, together with a base-two logarithmic gap bound
and a real-power bound used by the same calculations.

## Main results

* `Real.logb_self_pow`: `logb b (b ^ k) = k` for a natural-number exponent, with base-two case
  `Real.logb_two_pow`. `Cslib.BitString.logb_card` reads it as `n` bits in a string of `n`
  bits.
* `Real.logb_le_logb_add_of_le_mul_pow` converts a positive count bounded by `a * b ^ k`
  into the logarithmic bound `logb b a + k` when `1 < b`.
* `Real.two_rpow_le_half_pow`: `2 ^ x ≤ (1 / 2) ^ n` for real `x ≤ -n`, the real-power twin of
  `Real.exp_le_half_pow` in `SpecialFunctions/ExpBounds`. It lives here because it needs real
  powers, which `Log/Base` already imports and `ExpBounds` does not.
* `Real.sub_div_le_logb_sub`: `(b - a) / b ≤ log₂ b - log₂ a` for `0 < a ≤ b`. Since
  `log₂ (b / a) = -log₂ (1 - (b - a) / b)` and `log 2 ≤ 1`, this is the base-two form of
  `-log (1 - t) ≥ t`.
* `Real.div_logb_monoOn`: `x ↦ x / log_b x` is monotone on `[e, ∞)` for every base `1 < b`.
* `Cslib.ForMathlib.Real.log_le_logb_two`: `log x ≤ log₂ x` for `1 ≤ x`, since `log 2 < 1`.

`Real.logb_self_pow` is not `@[simp]`: existing `simp` calls in clients would change normal form.
-/

public section

namespace Real

/-- `logb b (b ^ k) = k` for a natural-number exponent; the `ℕ`-power form of
`Real.logb_rpow`. -/
theorem logb_self_pow {b : ℝ} (b_pos : 0 < b) (b_ne_one : b ≠ 1) (k : ℕ) :
    logb b (b ^ k) = k := by
  rw [← rpow_natCast, logb_rpow b_pos b_ne_one]

/-- Taking logarithms of a bound by a multiple of a natural-number power of the base. -/
theorem logb_le_logb_add_of_le_mul_pow {b x a : ℝ} {k : ℕ} (hb : 1 < b) (hx : 0 < x)
    (h : x ≤ a * b ^ k) : logb b x ≤ logb b a + k := by
  have hb' := zero_lt_one.trans hb
  have ha := pos_of_mul_pos_left (hx.trans_le h) (pow_nonneg hb'.le k)
  simpa only [logb_mul ha.ne' (pow_pos hb' k).ne', logb_self_pow hb' hb.ne'] using
    logb_le_logb_of_le hb hx h

/-- `log₂ (2 ^ k) = k`. -/
theorem logb_two_pow (k : ℕ) : logb 2 ((2 : ℝ) ^ k) = k :=
  logb_self_pow two_pos one_lt_two.ne' k

/-- `2 ^ x ≤ (1 / 2) ^ n` whenever the real exponent satisfies `x ≤ -n`. -/
theorem two_rpow_le_half_pow (n : ℕ) {x : ℝ} (hx : x ≤ -(n : ℝ)) :
    (2 : ℝ) ^ x ≤ (1 / 2 : ℝ) ^ n :=
  calc (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (-(n : ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = ((2 : ℝ) ^ (n : ℝ))⁻¹ := rpow_neg (by norm_num) (n : ℝ)
    _ = (1 / 2 : ℝ) ^ n := by rw [rpow_natCast, one_div, inv_pow]

/-- The relative gap `(b - a) / b` is at most the base-two logarithmic gap `log₂ b - log₂ a` for
`0 < a ≤ b`. -/
theorem sub_div_le_logb_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ logb 2 b - logb 2 a := by
  have hb : 0 < b := ha.trans_le hab
  have hlog : (b - a) / b ≤ log b - log a := by
    have h := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at h
    rw [sub_div, div_self hb.ne']
    linarith
  have ht : 0 ≤ (b - a) / b := div_nonneg (sub_nonneg.mpr hab) hb.le
  rw [logb, logb, ← sub_div, le_div_iff₀ (log_pos one_lt_two)]
  linarith [mul_le_mul_of_nonneg_left log_two_lt_one.le ht]

/-- `x ↦ x / log_b x` is monotone on `[e, ∞)` for every base `1 < b`. -/
theorem div_logb_monoOn {b : ℝ} (hb : 1 < b) :
    MonotoneOn (fun x : ℝ => x / logb b x) (Set.Ici (exp 1)) := by
  intro x hx y hy hxy
  dsimp only
  have hx0 : 0 < x := (exp_pos 1).trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlogx : 1 ≤ log x := (le_log_iff_exp_le hx0).mpr hx
  have hlogy : 0 < log y := by linarith [log_le_log hx0 hxy]
  have hsub : log y - log x ≤ y / x - 1 := by
    rw [← log_div hy0.ne' hx0.ne']
    exact log_le_sub_one_of_pos (div_pos hy0 hx0)
  have hmul : x * (log y - log x) ≤ y - x := by
    have h := mul_le_mul_of_nonneg_left hsub hx0.le
    rwa [mul_sub x (y / x) 1, mul_div_cancel₀ _ hx0.ne', mul_one] at h
  have hdiv : x / log x ≤ y / log y := by
    refine (div_le_div_iff₀ (by linarith) hlogy).mpr ?_
    have hle : y - x ≤ (y - x) * log x := le_mul_of_one_le_right (sub_nonneg.mpr hxy) hlogx
    linarith
  rw [logb, logb, div_div_eq_mul_div, div_div_eq_mul_div, mul_comm x, mul_comm y,
    mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hdiv (log_pos hb).le

end Real

/-- A string of `n` bits carries `n` bits: `log₂ |BitString n| = n`. -/
theorem Cslib.BitString.logb_card (n : ℕ) :
    Real.logb 2 (Fintype.card (Cslib.BitString n)) = n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_two_pow]

/-- `log x ≤ log₂ x` for `1 ≤ x`, since `log 2 < 1`. -/
theorem Cslib.ForMathlib.Real.log_le_logb_two {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ Real.logb 2 x :=
  (le_div_iff₀ (Real.log_pos one_lt_two)).2 <|
    mul_le_of_le_one_right (Real.log_nonneg hx) Real.log_two_lt_one.le
