/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix

/-!
# Mapping shortest distances and potentials

A monotone additive map preserves shortest distances and feasible potentials when applied to
the finite weights of a graph. Missing arcs stay missing, and distinct finite weights can
become equal.

## Main results

* `IsShortestDistanceMatrix.map` transports shortest distances.
* `isFeasiblePotential_distanceGraph_map` transports feasible potentials.

## References

This is an independent formulation using the distance matrix and walk realization API in
`CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix`.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
  {D d : V → V → WithTop A}

private theorem exists_walk_map (f : A →+ B) {i j : V} {p}
    (hp : (distanceGraph D).IsWalk (fun _ => True) i j p) :
    ∃ q, (distanceGraph (fun u v => (D u v).map f)).IsWalk (fun _ => True) i j q ∧
      ((distanceGraph (fun u v => (D u v).map f)).walkWeight q : WithTop B) =
        ((distanceGraph D).walkWeight p : WithTop A).map f := by
  induction p generalizing i with
  | nil => exact ⟨[], hp, by simp⟩
  | cons a p ih =>
    obtain ⟨ha, -, hp⟩ := hp
    obtain ⟨q, hq, hw⟩ := ih hp
    let b : {e : V × V // (D e.1 e.2).map f ≠ ⊤} :=
      ⟨a.val, fun he => a.property (WithTop.map_eq_top_iff.mp he)⟩
    refine ⟨b :: q, ⟨ha, trivial, hq⟩, ?_⟩
    rw [ArcGraph.walkWeight_cons, ArcGraph.walkWeight_cons, WithTop.coe_add, WithTop.coe_add,
      WithTop.map_add f, coe_distanceGraph_weight, coe_distanceGraph_weight, hw]

variable [LinearOrder A] [LinearOrder B]

/-- Applying a monotone additive map to all finite entries preserves shortest distances.
The same walks realize the mapped distances, including when the map ties distinct weights. -/
theorem IsShortestDistanceMatrix.map (hd : IsShortestDistanceMatrix D d) (f : A →+ B)
    (hf : Monotone f) :
    IsShortestDistanceMatrix (fun i j => (D i j).map f) fun i j => (d i j).map f where
  self i := by simp only [hd.self, ← WithTop.coe_zero, WithTop.map_coe, map_zero]
  tri i j k := by
    rw [← WithTop.map_add f]
    exact (WithTop.monotone_map_iff.mpr hf) (hd.tri i j k)
  le i j := (WithTop.monotone_map_iff.mpr hf) (hd.le i j)
  walk i j w hw := by
    obtain ⟨a, ha, hfa⟩ := WithTop.map_eq_some_iff.mp hw
    obtain ⟨p, hp, hweight⟩ := hd.walk i j a ha
    obtain ⟨q, hq, hqweight⟩ := exists_walk_map f hp
    rw [hweight, WithTop.map_coe, hfa] at hqweight
    exact ⟨q, hq, WithTop.coe_injective hqweight⟩

/-- A monotone additive map takes a feasible potential to a feasible potential for the graph
with mapped finite weights. -/
theorem isFeasiblePotential_distanceGraph_map {h : V → A}
    (hh : (distanceGraph D).IsFeasiblePotential (fun _ => True) h) (f : A →+ B)
    (hf : Monotone f) :
    (distanceGraph (fun i j => (D i j).map f)).IsFeasiblePotential (fun _ => True)
      (fun v => f (h v)) := by
  apply isFeasiblePotential_distanceGraph_iff.mpr
  intro i j
  have hle := (WithTop.monotone_map_iff.mpr hf)
    (isFeasiblePotential_distanceGraph_iff.mp hh i j)
  simpa only [WithTop.map_coe, WithTop.map_add f] using hle

end Cslib.Algorithms.ShortestPaths
