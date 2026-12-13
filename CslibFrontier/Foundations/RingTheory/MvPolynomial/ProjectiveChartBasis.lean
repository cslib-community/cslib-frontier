/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.MvPolynomial.ProjectiveChartJacobian
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Standard projective chart coordinates form a transcendence basis

Changing the pivot replaces its coordinate by its inverse and divides all other
coordinates by it. Applying the same change twice recovers the original coordinates.
`chartCoordinates` evaluates the chart fractions from `ProjectiveChartJacobian`.
`chartCoordinates_involution` supplies both inclusions of the fields used in
`isTranscendenceBasis_chartCoordinates`.
-/

public section

namespace MvPolynomial

variable {k F I : Type*} [Field k] [Field F] [Algebra k F] [DecidableEq I]

/-- Evaluate the coordinate fractions in the chart with pivot `a`. -/
@[expose] noncomputable def chartCoordinates (a : I) (x : I → F) (i : I) : F :=
  eval x (chartNumerator (some a) i) / eval x (chartDenominator (some a))

theorem chartCoordinates_apply (a : I) (x : I → F) (i : I) :
    chartCoordinates a x i = (if i = a then 1 else x i) / x a := by
  simp [chartCoordinates, chartNumerator, chartDenominator, apply_ite (eval x), eq_comm]

/-- Changing the pivot twice recovers the coordinates on the overlap. -/
theorem chartCoordinates_involution (a : I) (x : I → F) (ha : x a ≠ 0) :
    chartCoordinates a (chartCoordinates a x) = x := by
  funext i
  by_cases hi : i = a <;> simp [chartCoordinates_apply, hi, ha]

private theorem adjoin_chartCoordinates_le (a : I) (x : I → F) :
    IntermediateField.adjoin k (Set.range (chartCoordinates a x)) ≤
      IntermediateField.adjoin k (Set.range x) := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i, rfl⟩
  let E := IntermediateField.adjoin k (Set.range x)
  have h (j : I) : x j ∈ E := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  rw [chartCoordinates_apply]
  apply E.div_mem _ (h a)
  by_cases hi : i = a <;> simp [hi, h]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- The transition to a standard chart preserves a finite transcendence basis. -/
theorem isTranscendenceBasis_chartCoordinates [Finite I] (a : I) (x : I → F)
    (hx : IsTranscendenceBasis k x) :
    IsTranscendenceBasis k (chartCoordinates a x) := by
  let z := chartCoordinates a x
  have he : IntermediateField.adjoin k (Set.range z) =
      IntermediateField.adjoin k (Set.range x) := by
    apply le_antisymm (adjoin_chartCoordinates_le a x)
    simpa only [z, chartCoordinates_involution a x (hx.1.ne_zero a)] using
      (adjoin_chartCoordinates_le (k := k) a z)
  let : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range z)) F :=
    he ▸ hx.isAlgebraic_field
  let := Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range z))
    (IntermediateField.adjoin k (Set.range z)) F
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k z
    hx.1.lift_cardinalMk_le_trdeg

end MvPolynomial
