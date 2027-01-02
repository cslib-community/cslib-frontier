/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Second moment about a fixed point
-/

public section

namespace Cslib.ForMathlib.ProbabilityTheory

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]

/-- Bound the second moment about a fixed point using the moment about zero. -/
theorem integral_sq_dist_le (hi : MemLp id 2 μ) (y : E) :
    (∫ x, ‖y - x‖ ^ 2 ∂μ) ≤ 2 * ‖y‖ ^ 2 + 2 * ∫ x, ‖x‖ ^ 2 ∂μ := by
  have hsq : Integrable (fun x => ‖y - x‖ ^ 2) μ :=
    ((memLp_const y).sub hi).norm.integrable_sq
  have hb := integral_mono hsq
    ((integrable_const (2 * ‖y‖ ^ 2)).add (hi.norm.integrable_sq.const_mul 2)) (fun x => by
      change ‖y - x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x‖ ^ 2
      nlinarith [norm_sub_le y x, norm_nonneg (y - x), sq_nonneg (‖y‖ - ‖x‖)])
  erw [integral_add (integrable_const _) (hi.norm.integrable_sq.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hb
  exact hb

end Cslib.ForMathlib.ProbabilityTheory
