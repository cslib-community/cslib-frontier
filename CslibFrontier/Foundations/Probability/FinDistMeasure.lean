/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.FinDist
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Measure-Theoretic Bridges for `FinDist`

Connects `Cslib.Probability.FinDist` (which stays free of `MeasureTheory` imports) to Bochner
integration against `FinDist.toPMF.toMeasure`.

## Main results

* `Cslib.Probability.FinDist.integral_toPMF_toMeasure`: Bochner integration of a real-valued
  function against `D.toPMF.toMeasure` coincides with `D.expect`.
-/

public section

open MeasureTheory

namespace Cslib.Probability.FinDist

/-- Bochner integration against `D.toPMF.toMeasure` coincides with `D.expect`.
Not `simp`: `PMF.integral_toMeasure_fintype` already rewrites the left-hand side. -/
@[scoped grind =]
theorem integral_toPMF_toMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (D : FinDist ℝ α) (f : α → ℝ) :
    ∫ x, f x ∂D.toPMF.toMeasure = D.expect f := by
  simpa only [FinDist.expect, smul_eq_mul, D.toPMF_apply_toReal] using D.toPMF.integral_eq_sum f

end Cslib.Probability.FinDist
