/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the null set of starts that lead to an unstable equilibrium)

import CslibFrontier.Foundations.Analysis.ODE.UnstableEquilibrium
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for unstable equilibria: a saddle whose growing direction saturates

The field is `(max (-1) (min x 1), -y)`. It is the linear saddle `(x, -y)` on the unit ball. The
starts on the line `x = 0` converge to the origin, and `Cslib.ForMathlib` proves that the starts
that converge to it form a null set.
-/

set_option linter.privateModule false

open MeasureTheory Set Filter Topology Matrix NormedSpace Metric Cslib.ForMathlib
open scoped NNReal

namespace CslibFrontierTests.UnstableEquilibrium

/-- The saddle with a saturating growing direction. -/
def saddle (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![max (-1) (min (x 0) 1), -x 1]

theorem lipschitzWith_saddle : LipschitzWith 1 saddle := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg, Fin.forall_fin_two]
  have hsat : LipschitzWith 1 fun a : ℝ => max (-1) (min a 1) :=
    (LipschitzWith.id.min_const 1).const_max (-1)
  constructor
  · exact ((hsat.dist_le_mul (x 0) (y 0)).trans_eq (by simp)).trans (dist_le_pi_dist x y 0)
  · simpa [saddle] using dist_le_pi_dist x y 1

theorem saddle_eq (x : Fin 2 → ℝ) (hx : x ∈ closedBall (0 : Fin 2 → ℝ) 1) :
    saddle x = diagonal ![1, -1] *ᵥ x + 0 := by
  have h := abs_le.1 ((norm_le_pi_norm x 0).trans (mem_closedBall_zero_iff.1 hx))
  ext i
  fin_cases i <;> simp [saddle, mulVec_diagonal, h.1, h.2]

theorem growing (C : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ C < ‖exp (t • (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![1, 0]‖ := by
  refine ⟨|C|, abs_nonneg C, ?_⟩
  have h := norm_le_pi_norm
    (exp (|C| • (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![1, 0]) 0
  refine lt_of_lt_of_le ?_ h
  rw [← diagonal_smul, exp_diagonal, mulVec_diagonal]
  simp only [Pi.coe_exp, Pi.smul_apply, cons_val_zero, smul_eq_mul, mul_one, ← Real.exp_eq_exp_ℝ,
    Real.norm_eq_abs, Real.abs_exp]
  linarith [le_abs_self C, Real.add_one_le_exp |C|]

/-- Almost no start leads to the origin, or to any other point of the unit ball. -/
example : volume {a | ∃ x : ℝ → Fin 2 → ℝ, x 0 = a ∧
    IsIntegralCurveOn x (fun _ => saddle) (Ici 0) ∧ ∃ z ∈ ball 0 1, Tendsto x atTop (𝓝 z)} = 0 :=
  volume_setOf_tendsto_eq_zero lipschitzWith_saddle isOpen_ball
    (fun x hx => saddle_eq x (ball_subset_closedBall hx)) growing

/-- The null set is not empty: every start on the line `x = 0` leads to the origin. -/
example (y : ℝ) : ![0, y] ∈ {a | ∃ x : ℝ → Fin 2 → ℝ, x 0 = a ∧
    IsIntegralCurveOn x (fun _ => saddle) (Ici 0) ∧ ∃ z ∈ ball 0 1, Tendsto x atTop (𝓝 z)} := by
  refine ⟨fun t => ![0, y * Real.exp (-t)], by simp, fun t _ => ?_, 0,
    mem_ball_self one_pos, ?_⟩
  · refine (hasDerivAt_pi.2 fun i => ?_).hasDerivWithinAt
    fin_cases i
    · simpa [saddle] using hasDerivAt_const t (0 : ℝ)
    · simpa [saddle] using ((hasDerivAt_neg t).exp.const_mul y)
  · refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · simp
    · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul y)

end CslibFrontierTests.UnstableEquilibrium
