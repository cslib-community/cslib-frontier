/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, next to `Convexity.StdSimplex.total_of_fintype`)

public import CslibFrontier.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

/-!
# Standard simplex points from finite weight functions

On a finite index type, nonnegative coordinates summing to one determine a point of the
standard simplex. `Convexity.StdSimplex.ofFintype` accepts the ordinary finite sum and its
weights reduce to the original coordinates. For a uniform distribution on a finite subset,
`subBarycenter_weights_apply` gives the mass of a coordinate both on and off the subset.
-/

namespace Convexity.StdSimplex

variable {R X : Type*} [AddCommMonoid R] [One R] [LE R] [Fintype X]

/-- The point of the standard simplex with the given coordinate weights. -/
@[expose] public noncomputable def ofFintype (w : X → R) (hn : ∀ x, 0 ≤ w x)
    (hs : ∑ x, w x = 1) : StdSimplex R X where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg := hn
  total := (Finsupp.sum_fintype _ _ fun _ => rfl).trans hs

@[simp] public theorem weights_ofFintype (w : X → R) (hn : ∀ x, 0 ≤ w x)
    (hs : ∑ x, w x = 1) (x : X) : (ofFintype w hn hs).weights x = w x := rfl

/-- The barycenter of a nonempty finite set gives every member equal weight. -/
public theorem subBarycenter_weights_apply {K M : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (S : Finset M) (hS : S.Nonempty) (m : M) [Decidable (m ∈ S)] :
    (subBarycenter (K := K) S hS).weights m = if m ∈ S then (S.card : K)⁻¹ else 0 := by
  classical
  simp [weights_subBarycenter, Finsupp.single_apply]

end Convexity.StdSimplex
