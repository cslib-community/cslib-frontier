/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PeriodicGraph.Incidence
public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicDrawing

/-!
# Orienting periodic routes at their incidences

At a source incidence the lifted route is traversed from its original head. At a target
incidence it is traversed in reverse. This lets local vertex constructions inspect both ends
of a loop independently, using the same outward orientation for every incidence.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d}

/-- The lifted route oriented away from the chosen edge end. -/
@[expose] def incidenceRoute (D : PeriodicDrawing G) (i : PeriodicGraph.Incidence G.EdgeCopy) :
    Route :=
  if i.atTarget then (D.liftRoute i.edge).reverse else D.liftRoute i.edge

/-- The oriented route starts at the position of its incident vertex copy. -/
theorem incidenceRoute_head {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (i : PeriodicGraph.Incidence G.EdgeCopy) :
    (D.incidenceRoute i).head? = some (D.liftPoint i.vertexCopy) := by
  obtain ⟨hs, ht⟩ := D.liftRoute_endpoints hD i.edge
  cases h : i.atTarget <;> simp [incidenceRoute, PeriodicGraph.Incidence.vertexCopy, h,
    List.head?_reverse, hs, ht]

/-- Orienting the lifted route retains its original number of listed points. -/
theorem incidenceRoute_length (D : PeriodicDrawing G) (i : PeriodicGraph.Incidence G.EdgeCopy) :
    (D.incidenceRoute i).length = (D.protoRoute i.edge.index).length := by
  cases h : i.atTarget <;> simp [incidenceRoute, h, liftRoute, translate]

/-- The route at either end of an orthogonal drawing is still orthogonal. -/
theorem IsOrthogonal.incidenceRoute {D : PeriodicDrawing G} (hD : D.IsOrthogonal)
    (i : PeriodicGraph.Incidence G.EdgeCopy) : Orthogonal.IsOrthogonal (D.incidenceRoute i) := by
  cases h : i.atTarget <;>
    simpa [PeriodicDrawing.incidenceRoute, h, isOrthogonal_reverse_iff] using hD.lift i.edge

end Cslib.Orthogonal.PeriodicDrawing
