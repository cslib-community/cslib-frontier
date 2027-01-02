/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt

/-!
# Optimization of a Chernoff parameter

The upper bound obtained by balancing the two terms also holds when one coefficient
vanishes and the infimum need not be attained.
-/

open Real

namespace Cslib.ForMathlib.Real

/-- If `x ≤ c / t + t d` for every `t > 0`, then `x ≤ 2 √(c d)`: the optimization of a Chernoff
parameter. -/
public theorem le_two_mul_sqrt_of_forall_le {x c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 < t → x ≤ c / t + t * d) : x ≤ 2 * √(c * d) := by
  rcases hc.lt_or_eq with hc | rfl
  · rcases hd.lt_or_eq with hd | rfl
    · have hsc := Real.sqrt_pos.2 hc
      have hsd := Real.sqrt_pos.2 hd
      calc x ≤ c / (√c / √d) + √c / √d * d := h (√c / √d) (div_pos hsc hsd)
        _ = 2 * √(c * d) := by
          rw [Real.sqrt_mul hc.le]
          field_simp
          rw [Real.sq_sqrt hc.le, Real.sq_sqrt hd.le]
          ring
    · by_contra hx
      push Not at hx
      rw [mul_zero, Real.sqrt_zero, mul_zero] at hx
      have := h ((c + 1) / x) (by positivity)
      rw [mul_zero, add_zero, div_div_eq_mul_div] at this
      have : x * (c + 1) ≤ c * x := by
        rwa [le_div_iff₀ (by positivity)] at this
      linarith [show x * (c + 1) = c * x + x by ring]
  · by_contra hx
    push Not at hx
    rw [zero_mul, Real.sqrt_zero, mul_zero] at hx
    have := h (x / (2 * d + 1)) (by positivity)
    rw [zero_div, zero_add] at this
    have h1 : x / (2 * d + 1) * d < x := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have hpos : 0 < x * (d + 1) := by positivity
      linarith [show x * (2 * d + 1) - x * d = x * (d + 1) by ring]
    linarith

end Cslib.ForMathlib.Real
