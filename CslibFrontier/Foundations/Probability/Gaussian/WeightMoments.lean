/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pointwise Gaussian moment bounds

A wider Gaussian dominates the first two radial moments. The same estimates
control discrete sums and derivatives of convolutions against general laws.
-/

public section

namespace Cslib.ForMathlib.ProbabilityTheory

open _root_.ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E]

private theorem gaussianWeight_mul_exp_three_quarters (s : ℝ) (x : E) :
    Real.exp (3 * Real.pi / 4 * (‖x‖ / s) ^ 2) * gaussianWeight s x =
      gaussianWeight (2 * s) x := by
  real_log [gaussianWeight]

/-- Doubling the width absorbs one factor of the norm. -/
theorem norm_mul_gaussianWeight_le (s : ℝ) (hs : 0 < s) (x : E) :
    ‖x‖ * gaussianWeight s x ≤ s * gaussianWeight (2 * s) x := by
  rw [← gaussianWeight_mul_exp_three_quarters s x, ← mul_assoc]
  set r := ‖x‖ / s
  have hexp : r ≤ Real.exp (3 * Real.pi / 4 * r ^ 2) := by
    nlinarith [Real.pi_gt_three, sq_nonneg r, sq_nonneg (r - 1 / 2),
      Real.add_one_le_exp (3 * Real.pi / 4 * r ^ 2)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hs).mp hexp) (gaussianWeight_pos s x).le

/-- Doubling the width absorbs two factors of the norm. -/
theorem norm_sq_mul_gaussianWeight_le (s : ℝ) (hs : 0 < s) (x : E) :
    ‖x‖ ^ 2 * gaussianWeight s x ≤ s ^ 2 * gaussianWeight (2 * s) x := by
  rw [← gaussianWeight_mul_exp_three_quarters s x, ← mul_assoc]
  set r := ‖x‖ / s
  have hexp : r ^ 2 ≤ Real.exp (3 * Real.pi / 4 * r ^ 2) := by
    nlinarith [Real.pi_gt_three, sq_nonneg r, Real.add_one_le_exp (3 * Real.pi / 4 * r ^ 2)]
  have hexp' : ‖x‖ ^ 2 / s ^ 2 ≤ Real.exp (3 * Real.pi / 4 * r ^ 2) := by
    rwa [← div_pow]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' (sq_pos_of_pos hs)).mp hexp')
    (gaussianWeight_pos s x).le

end Cslib.ForMathlib.ProbabilityTheory
