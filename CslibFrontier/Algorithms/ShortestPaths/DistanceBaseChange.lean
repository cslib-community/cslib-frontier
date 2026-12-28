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
# Mapping realized walk weights and feasible potentials

An additive map preserves walk realizations when applied to the finite weights of a graph.
Missing arcs stay missing. Monotonicity also preserves feasible potentials.

## Main results

* `IsRealizedByWalks.map` transports realizations of finite entries.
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

/-- An additive map sends the walks realizing finite entries to walks realizing their images. -/
theorem IsRealizedByWalks.map (hd : IsRealizedByWalks D d) (f : A →+ B) :
    IsRealizedByWalks (fun i j => (D i j).map f) fun i j => (d i j).map f := by
  intro i j w hw
  obtain ⟨a, ha, hfa⟩ := WithTop.map_eq_some_iff.mp hw
  obtain ⟨p, hp, hweight⟩ := hd i j a ha
  obtain ⟨q, hq, hqweight⟩ := exists_walk_map f hp
  rw [hweight, WithTop.map_coe, hfa] at hqweight
  exact ⟨q, hq, WithTop.coe_injective hqweight⟩

variable [Preorder A] [Preorder B]

/-- A monotone additive map takes a feasible potential to a feasible potential for the graph
with mapped finite weights. -/
theorem isFeasiblePotential_distanceGraph_map {h : V → A}
    (hh : (distanceGraph D).IsFeasiblePotential (fun _ => True) h) (f : A →+ B)
    (hf : Monotone f) :
    (distanceGraph (fun i j => (D i j).map f)).IsFeasiblePotential (fun _ => True)
      (fun v => f (h v)) := by
  intro e _
  let a : {a : V × V // D a.1 a.2 ≠ ⊤} :=
    ⟨e.val, fun he => e.property (by rw [he, WithTop.map_top])⟩
  have hw : (distanceGraph (fun i j => (D i j).map f)).weight e =
      f ((distanceGraph D).weight a) := by
    apply WithTop.coe_injective
    rw [coe_distanceGraph_weight, ← WithTop.map_coe, coe_distanceGraph_weight]
  rw [hw, ← map_add]
  exact hf (hh a trivial)

end Cslib.Algorithms.ShortestPaths
