/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Foundations.BooleanAnalysis.IndicatorComponent

/-! Tests for the component of an indicator polynomial at its number of ones. -/

public section

namespace CslibFrontierTests.BooleanAnalysisIndicatorComponent

open Cslib.BitString MvPolynomial Finset

-- The component of degree one of the indicator polynomial `x₀ (1 - x₁)` is `x₀`.
example :
    homogeneousComponent 1 (indicatorPoly ![true, false] : MvPolynomial (Fin 2) ℚ) = X 0 := by
  have h := homogeneousComponent_indicatorPoly (R := ℚ) ![true, false]
  have hc : #{i | (![true, false] : Fin 2 → Bool) i = true} = 1 := by decide
  rw [hc] at h
  rw [h, Fin.prod_univ_two]
  simp

end CslibFrontierTests.BooleanAnalysisIndicatorComponent
