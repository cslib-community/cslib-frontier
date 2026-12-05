/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.AreaMultiplicity

/-!
# Tests for the weighted area inequalities with multiplicity

The cases checked in review of the multiplicity layer: a quotient with a root of the numerator
excluded from the off-pole fibre (`p = X ^ 2`, `q = X`, `d = 2`), a constant quotient
(`p = q = 1`, `d = 0`), the totalized zero denominator (`q = 0`, `d = 0`), each with an
arbitrary extended nonnegative weight, and the two-value criterion.
-/

open MeasureTheory Polynomial
open scoped ENNReal

/-- `z ^ 2 / z` takes each value at most twice off `0`; any weight is allowed. -/
example (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, ‖deriv (fun z => (X ^ 2 : ℂ[X]).eval z / (X : ℂ[X]).eval z) z‖ₑ ^ 2 *
        g ((X ^ 2 : ℂ[X]).eval z / (X : ℂ[X]).eval z) ≤ 2 * ∫⁻ w, g w :=
  lintegral_enorm_deriv_sq_mul_comp_div_le (by simp) (natDegree_X_le.trans (by norm_num))

/-- A constant quotient has derivative zero off the poles, so degree `0` suffices. -/
example (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, ‖deriv (fun z => (1 : ℂ[X]).eval z / (1 : ℂ[X]).eval z) z‖ₑ ^ 2 *
        g ((1 : ℂ[X]).eval z / (1 : ℂ[X]).eval z) ≤ (0 : ℕ) * ∫⁻ w, g w :=
  lintegral_enorm_deriv_sq_mul_comp_div_le (by simp) (by simp)

/-- With `q = 0` the totalized quotient `p / 0 = 0` is constant. -/
example (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, ‖deriv (fun z => (C 3 : ℂ[X]).eval z / (0 : ℂ[X]).eval z) z‖ₑ ^ 2 *
        g ((C 3 : ℂ[X]).eval z / (0 : ℂ[X]).eval z) ≤ (0 : ℕ) * ∫⁻ w, g w :=
  lintegral_enorm_deriv_sq_mul_comp_div_le (by simp) (by simp)

/-- `z ^ 2 / z` takes the values `1` and `2`, so it is not a constant multiple of `X`. -/
example (w : ℂ) : (X ^ 2 : ℂ[X]) - C w * X ≠ 0 :=
  forall_sub_C_mul_ne_zero_of_eval_div_ne (z₁ := 1) (z₂ := 2) (by simp) (by simp)
    (by norm_num) w
