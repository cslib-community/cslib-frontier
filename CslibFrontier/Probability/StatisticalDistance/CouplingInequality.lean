/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.StatisticalDistance.Coupling

/-!
# The coupling inequality on every type

Two functions `f₁` and `f₂` of one sample from `μ` give laws `μ.map f₁` and `μ.map f₂` within the
probability under `μ` that `f₁` and `f₂` differ: the joint law of `(f₁ x, f₂ x)` couples them.
`Cslib.Probability.PMF.dist_map_map_le` states this for the distance on a finite codomain; here it
is stated as `CloseTo`, on every codomain.

## Main results

* `Cslib.Probability.PMF.closeTo_map_map`:
  `CloseTo (μ.map f₁) (μ.map f₂) (μ.toOuterMeasure {x | f₁ x ≠ f₂ x})`.
-/

public section

namespace Cslib.Probability.PMF

/-- **Two images of one law** are within the probability that the two maps differ. -/
theorem closeTo_map_map {α β : Type*} (μ : PMF α) (f₁ f₂ : α → β) :
    CloseTo (μ.map f₁) (μ.map f₂) (μ.toOuterMeasure {x | f₁ x ≠ f₂ x}) :=
  CoupledWithin.closeTo ⟨μ.map fun a => (f₁ a, f₂ a),
    by simp only [PMF.map_comp, Function.comp_def], by simp only [PMF.map_comp, Function.comp_def],
    (PMF.toOuterMeasure_map_apply _ _ _).le⟩

end Cslib.Probability.PMF
