/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT.ExactOne.GeometryCollarData
public import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
import Mathlib.Data.Fintype.Pi

/-!
# Certified annular routing for ordered clause ports

All 24 ordered injections into the four side midpoints have three mutually disjoint
simple orthogonal connector routes. Every connector meets the closed inner template square
only at its prescribed endpoint. The certificates control entire real supports.

## Main definitions

* `routeBoxContactCheck`: a finite route/closed-square contact certificate.
* `CollarCheck`: endpoint, simplicity, bounds, disjointness, and inner-square checks.

## Main results

* `collar_check`: complete finite certificates for every valid ordered assignment.
* `collar_core_contact`, `collar_disjoint`: full continuous isolation consequences.

## References

The finite annular routing certificates and proofs are original.
-/

@[expose] public section

namespace Cslib.Complexity.SAT.ExactOne

open Orthogonal

/-- A bounding-box contact test between every route segment and a closed square. -/
def routeBoxContactCheck (allowed : List Point) (r : Route) (c : Point) (radius : ℕ) : Bool :=
  (segmentPieces r).all fun e => segmentContactCheck allowed e.1 e.2
    (c.1 - radius, c.2 - radius) (c.1 + radius, c.2 + radius)

/-- The finite square checker controls all real points of the route. -/
theorem routeBoxContactCheck_sound {allowed : List Point} {r : Route} {c : Point}
    {radius : ℕ} (h : routeBoxContactCheck allowed r c radius = true)
    {p : ℝ × ℝ} (hp : p ∈ support r) (hc : inPointBox c radius p) :
    ∃ q ∈ allowed, p = realPoint q := by
  obtain ⟨e, he, hp⟩ := mem_support_iff_segmentPieces.mp hp
  have hlo₁ : c.1 - (radius : ℤ) ≤ c.1 + radius := by omega
  have hlo₂ : c.2 - (radius : ℤ) ≤ c.2 + radius := by omega
  exact segmentContactCheck_sound_of_bounds (List.all_eq_true.mp h e he) hp
    (by simpa only [min_eq_left hlo₁, max_eq_right hlo₁, Int.cast_sub, Int.cast_add,
      Int.cast_natCast] using And.intro hc.1 hc.2.1)
    (by simpa only [min_eq_left hlo₂, max_eq_right hlo₂, Int.cast_sub, Int.cast_add,
      Int.cast_natCast] using hc.2.2)

/-- Complete finite conditions on the annular connector family. -/
def CollarCheck (s : PortAssignment) : Prop :=
  (collarRoutes s).length = 3 ∧
  ∀ i : Fin 3,
    let r := (collarRoutes s).getD i []
    r.head? = some (collarOuterPort (s.side i)) ∧
      r.getLast? = some (collarInnerPort (collarReflected s) i) ∧
      IsOrthogonal r ∧ LocalGeometry.SimpleCheck r ∧
      (∀ p ∈ r, 0 ≤ p.1 ∧ p.1 ≤ 540000 ∧ 0 ≤ p.2 ∧ p.2 ≤ 540000) ∧
      (∀ p ∈ r.tail, 0 < p.1 ∧ p.1 < 540000 ∧ 0 < p.2 ∧ p.2 < 540000) ∧
      routeBoxContactCheck [collarInnerPort (collarReflected s) i] r
        (270000, 270000) 90000 = true ∧
      ∀ j : Fin 3, i ≠ j →
        routeContactCheck [] r ((collarRoutes s).getD j []) = true

instance (s : PortAssignment) : Decidable (CollarCheck s) := by
  unfold CollarCheck
  refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

/-- Every ordered injection has its complete annular routing certificate. -/
theorem collar_check : ∀ s : PortAssignment, s.Distinct → CollarCheck s := by
  decide +kernel

/-- Every collar route is continuously simple. -/
theorem collar_isSimple {s : PortAssignment} (hs : s.Distinct) (i : Fin 3) :
    IsSimple ((collarRoutes s).getD i []) :=
  LocalGeometry.isSimple_of_check ((collar_check s hs).2 i).2.2.2.1

/-- Distinct collar routes have disjoint full real supports. -/
theorem collar_disjoint {s : PortAssignment} (hs : s.Distinct) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (support ((collarRoutes s).getD i [])) (support ((collarRoutes s).getD j [])) :=
  disjoint_support_of_routeContactCheck (((collar_check s hs).2 i).2.2.2.2.2.2.2 j hij)

/-- A collar route meets the closed inner template square only at its prescribed endpoint. -/
theorem collar_core_contact {s : PortAssignment} (hs : s.Distinct) {i : Fin 3}
    {p : ℝ × ℝ} (hp : p ∈ support ((collarRoutes s).getD i []))
    (hc : inPointBox (270000, 270000) 90000 p) :
    p = realPoint (collarInnerPort (collarReflected s) i) := by
  obtain ⟨q, hq, hpq⟩ := routeBoxContactCheck_sound
    (((collar_check s hs).2 i).2.2.2.2.2.2.1) hp hc
  exact List.mem_singleton.mp hq ▸ hpq

/-- Each connector has at most seven segments and wire length at most 600000. -/
theorem collar_route_costs : ∀ s : PortAssignment, s.Distinct → ∀ i : Fin 3,
    ((collarRoutes s).getD i []).consecutivePairs.length ≤ 7 ∧
      wireLength ((collarRoutes s).getD i []) ≤ 600000 := by
  decide +kernel

/-- The entire three-connector family has wire length at most 1780000. -/
theorem collar_total_wireLength : ∀ s : PortAssignment, s.Distinct →
    ((collarRoutes s).map wireLength).sum ≤ 1780000 := by
  decide +kernel

end Cslib.Complexity.SAT.ExactOne
