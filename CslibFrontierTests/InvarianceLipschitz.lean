/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

import CslibFrontier.Foundations.Analysis.Calculus.LipschitzSmoothing
import CslibFrontier.Foundations.Probability.LevyDistance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Smoothing and Lévy-step boundary checks

Checks concrete values of `Real.movingAverage` on `|·|`, `Real.stepSmoothing` at boundary points,
and the `δ = 0` (right-continuity) boundary of `measureReal_le_le_add_of_forall_contDiff`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.InvarianceLipschitz

open MeasureTheory ProbabilityTheory

/-- The moving average of `|·|` over `[0, 1]` at `0` is `∫₀¹ |t| dt = 1 / 2`. -/
example : Real.movingAverage 1 (fun u : ℝ => |u|) 0 = 1 / 2 := by
  rw [Real.movingAverage_def, inv_one, one_mul]
  simp only [zero_add]
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => t) fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact abs_of_nonneg ht.1]
  norm_num

/-- Three-fold smoothed step boundary values and third-derivative bound `4`. -/
example : Real.stepSmoothing 3 0 1 0 = 1 ∧ Real.stepSmoothing 3 0 1 4 = 0 ∧
    ∀ s, |iteratedDeriv 3 (Real.stepSmoothing 3 0 1) s| ≤ 4 := by
  refine ⟨Real.stepSmoothing_eq_one_of_le one_pos le_rfl,
    Real.stepSmoothing_eq_zero_of_le one_pos (by norm_num), fun s => ?_⟩
  have h := Real.abs_iteratedDeriv_stepSmoothing_le 3 0 one_pos s
  norm_num at h
  exact h

/-- The `δ = 0` (right-continuity) boundary of the general Lévy step (`B = 0`). -/
example (P : Measure ℝ) [IsProbabilityMeasure P] (u : ℝ) :
    P.real {x | id x ≤ u} ≤ P.real {x | id x ≤ u + 0} + 0 :=
  measureReal_le_le_add_of_forall_contDiff (m := 1) (B := 0) aemeasurable_id aemeasurable_id
    (fun φ C _ _ => by simp) le_rfl (by simp) u

end CslibFrontierTests.InvarianceLipschitz
