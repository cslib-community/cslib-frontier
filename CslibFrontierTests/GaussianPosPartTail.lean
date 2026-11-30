/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Foundations.Probability.Gaussian.PosPartTail

/-! Tests for the expected excess of a standard Gaussian: the bound at the threshold `0` and the
bound at `t = √(2 log n)` for `n = 8`. -/

public section

namespace CslibFrontierTests.GaussianPosPartTail

open ProbabilityTheory MeasureTheory Real

-- At the threshold `0`, the expected positive part of `G` is at most the peak density.
example : ∫ x, max (x - 0) 0 ∂gaussianReal 0 1 ≤ (√(2 * π))⁻¹ := by
  simpa [gaussianPDFReal_zero_one] using integral_posPart_sub_le_gaussianPDFReal le_rfl

-- Eight points: the threshold `√(2 log 8)` and an excess of at most `1 / √(2π)`.
example : √(2 * log 8) + 8 * ∫ x, max (x - √(2 * log 8)) 0 ∂gaussianReal 0 1 ≤
    √(2 * log 8) + (√(2 * π))⁻¹ := by
  exact_mod_cast sqrt_two_log_add_mul_integral_posPart_le (n := 8) (by norm_num)

end CslibFrontierTests.GaussianPosPartTail
