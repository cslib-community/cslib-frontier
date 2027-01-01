/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicBendSubdivision
public import CslibFrontier.Foundations.Geometry.Orthogonal.SegmentRasterization

/-!
# Fans and anchors for the periodic bend subdivision

Original vertices use rectangle connectors and inserted bends use sign-preserving connectors.
Both are chosen by the actual protoedge end and have a common bound on their extent. Lifting
places the connector at the scaled vertex copy, giving the anchors for the incident edge cores.

## Main definitions

* `bendSubdivisionFanRoute` chooses a connector for a protoedge end.
* `bendSubdivisionLiftedFan` places the connector at a lifted incidence.
* `bendSubdivisionRasterCore` rasterizes the edge between its lifted anchors.

## Main results

* `bendSubdivisionFanRoute_contact` separates the connectors outside their common center.
* `bendSubdivisionLiftedFan_endpoints` and `bendSubdivisionRasterCore_endpoints` identify
  the shared anchors used to concatenate the routes.

## References

Adapted from `PeriodicGridDrawingRawBendFanAssignment` and
`PeriodicGridDrawingRawBendFanGeometry` in the lean-trominoes companion at revision
`96661a4d0aec857da619478f5f6ac0e3b4011f9c`.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d} [DecidableEq V]

/-- The local connector associated with an actual incidence of the bend subdivision. -/
@[expose] def bendSubdivisionFanRoute (D : PeriodicDrawing G) {v : V ⊕ Bend D} :
    D.bendSubdivisionGraph.degree v ≤ 4 → D.bendSubdivisionGraph.ProtoEnds v → Route :=
  match v with
  | Sum.inl _ => fun h i => D.bendSubdivisionRectangleRoute h i
  | Sum.inr b => fun _ i => b.fanRoute (b.clockwiseSlot i)

/-- The outer endpoint of a local fan connector. -/
@[expose] def bendSubdivisionFanAnchor (D : PeriodicDrawing G) {v : V ⊕ Bend D}
    (h : D.bendSubdivisionGraph.degree v ≤ 4) (i : D.bendSubdivisionGraph.ProtoEnds v) : Point :=
  (D.bendSubdivisionFanRoute h i).getLast?.getD 0

/-- A local connector joins the origin to its incidence's fan anchor. -/
theorem bendSubdivisionFanRoute_endpoints (D : PeriodicDrawing G) {v : V ⊕ Bend D}
    (h : D.bendSubdivisionGraph.degree v ≤ 4) (i : D.bendSubdivisionGraph.ProtoEnds v) :
    (D.bendSubdivisionFanRoute h i).head? = some 0 ∧
      (D.bendSubdivisionFanRoute h i).getLast? = some (D.bendSubdivisionFanAnchor h i) := by
  have hh : (D.bendSubdivisionFanRoute h i).head? = some 0 := by
    cases v with
    | inl v => exact RectangleAnchors.route_head _ _
    | inr b => exact (BendFan.Profile.endpoints _ _).1
  have hn : D.bendSubdivisionFanRoute h i ≠ [] := fun he => by
    simp only [he, List.head?_nil, reduceCtorEq] at hh
  exact ⟨hh, by
    simp only [bendSubdivisionFanAnchor, List.getLast?_eq_getLast_of_ne_nil hn, Option.getD_some]⟩

/-- The local fan routes of a planar drawing are proper orthogonal routes. -/
theorem bendSubdivisionFanRoute_orthogonal {D : PeriodicDrawing G} (hD : D.IsPlanar)
    {v : V ⊕ Bend D} (h : D.bendSubdivisionGraph.degree v ≤ 4)
    (i : D.bendSubdivisionGraph.ProtoEnds v) :
    Orthogonal.IsOrthogonal (D.bendSubdivisionFanRoute h i) := by
  cases v with
  | inl v => exact RectangleAnchors.route_orthogonal _ _
  | inr b => exact BendFan.Profile.route_orthogonal (b.fanProfile_valid hD) _

/-- Both kinds of local fan connector are continuously simple. -/
theorem bendSubdivisionFanRoute_simple {D : PeriodicDrawing G} (hD : D.IsPlanar)
    {v : V ⊕ Bend D} (h : D.bendSubdivisionGraph.degree v ≤ 4)
    (i : D.bendSubdivisionGraph.ProtoEnds v) : IsSimple (D.bendSubdivisionFanRoute h i) := by
  cases v with
  | inl v => exact RectangleAnchors.route_simple _ _
  | inr b => exact BendFan.Profile.route_simple (b.fanProfile_valid hD) _

/-- Distinct incidents at one vertex have fan routes that meet only at the center. -/
theorem bendSubdivisionFanRoute_contact {D : PeriodicDrawing G} (hD : D.IsPlanar)
    {v : V ⊕ Bend D} (h : D.bendSubdivisionGraph.degree v ≤ 4)
    {i j : D.bendSubdivisionGraph.ProtoEnds v} (hne : i ≠ j) {p : ℝ × ℝ}
    (hi : p ∈ support (D.bendSubdivisionFanRoute h i))
    (hj : p ∈ support (D.bendSubdivisionFanRoute h j)) : p = realPoint 0 := by
  cases v with
  | inl v => exact bendSubdivisionRectangleRoute_contact hD h hne hi hj
  | inr b =>
    have hslot := b.clockwiseSlot_injective.ne hne
    change p ∈ support (b.fanRoute (b.clockwiseSlot i)) at hi
    change p ∈ support (b.fanRoute (b.clockwiseSlot j)) at hj
    cases hi' : b.clockwiseSlot i <;> cases hj' : b.clockwiseSlot j
    · exact (hslot (hi'.trans hj'.symm)).elim
    · exact b.fanRoutes_contact hD (by rwa [hi'] at hi) (by rwa [hj'] at hj)
    · exact b.fanRoutes_contact hD (by rwa [hj'] at hj) (by rwa [hi'] at hi)
    · exact (hslot (hi'.trans hj'.symm)).elim

/-- The full continuous local connector stays inside the fixed fan rectangle. -/
theorem bendSubdivisionFanRoute_bounds {D : PeriodicDrawing G} {v : V ⊕ Bend D}
    {h : D.bendSubdivisionGraph.degree v ≤ 4} {i : D.bendSubdivisionGraph.ProtoEnds v}
    {p : ℝ × ℝ} (hp : p ∈ support (D.bendSubdivisionFanRoute h i)) :
    -5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -10 ≤ p.2 ∧ p.2 ≤ 10 := by
  cases v with
  | inl v => exact RectangleAnchors.route_support_bounds hp
  | inr b => exact BendFan.Profile.route_support_bounds hp

/-- The fan anchor differs from its center by at most five horizontally and ten vertically. -/
theorem bendSubdivisionFanAnchor_bounds (D : PeriodicDrawing G) {v : V ⊕ Bend D}
    (h : D.bendSubdivisionGraph.degree v ≤ 4) (i : D.bendSubdivisionGraph.ProtoEnds v) :
    |(D.bendSubdivisionFanAnchor h i).1| ≤ 5 ∧ |(D.bendSubdivisionFanAnchor h i).2| ≤ 10 := by
  have hend := D.bendSubdivisionFanRoute_endpoints h i
  have hn : D.bendSubdivisionFanRoute h i ≠ [] := fun he => by
    have hh := hend.1
    simp only [he, List.head?_nil, reduceCtorEq] at hh
  have he := hend.2
  rw [List.getLast?_eq_getLast_of_ne_nil hn] at he
  have hm := Option.some.inj he ▸ List.getLast_mem hn
  have hp := bendSubdivisionFanRoute_bounds (D := D) (h := h) (i := i) (p :=
    realPoint (D.bendSubdivisionFanAnchor h i)) (Or.inl ⟨_, hm, rfl⟩)
  have hb : -5 ≤ (D.bendSubdivisionFanAnchor h i).1 ∧ (D.bendSubdivisionFanAnchor h i).1 ≤ 5 ∧
      -10 ≤ (D.bendSubdivisionFanAnchor h i).2 ∧ (D.bendSubdivisionFanAnchor h i).2 ≤ 10 := by
    simp only [realPoint] at hp
    exact_mod_cast hp
  exact ⟨abs_le.mpr ⟨hb.1, hb.2.1⟩, abs_le.mpr hb.2.2⟩

/-- Place an incidence connector at the corresponding scaled vertex copy. -/
@[expose] def bendSubdivisionPlacedFan (D : PeriodicDrawing G) (k : ℕ)
    (v : PeriodicGraph.VertexCopy (V ⊕ Bend D) d)
    (h : D.bendSubdivisionGraph.degree v.vertex ≤ 4)
    (i : D.bendSubdivisionGraph.ProtoEnds v.vertex) : Route :=
  translate (k • D.bendSubdivisionDrawing.liftPoint v) (D.bendSubdivisionFanRoute h i)

/-- A placed incidence connector runs from the scaled vertex to its translated anchor. -/
theorem bendSubdivisionPlacedFan_endpoints (D : PeriodicDrawing G) (k : ℕ)
    (v : PeriodicGraph.VertexCopy (V ⊕ Bend D) d)
    (h : D.bendSubdivisionGraph.degree v.vertex ≤ 4)
    (i : D.bendSubdivisionGraph.ProtoEnds v.vertex) :
    (D.bendSubdivisionPlacedFan k v h i).head? = some (k • D.bendSubdivisionDrawing.liftPoint v) ∧
      (D.bendSubdivisionPlacedFan k v h i).getLast? =
        some (D.bendSubdivisionFanAnchor h i + k • D.bendSubdivisionDrawing.liftPoint v) := by
  obtain ⟨hh, hl⟩ := D.bendSubdivisionFanRoute_endpoints h i
  simp only [bendSubdivisionPlacedFan, translate, List.head?_map, List.getLast?_map, hh, hl,
    Option.map_some, zero_add, and_true]

private theorem bendSubdivision_liftDegree {D : PeriodicDrawing G} (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    D.bendSubdivisionGraph.degree i.vertexCopy.vertex ≤ 4 := by
  obtain ⟨hs, ht⟩ := i.edge.endpoints_mem (D.bendSubdivisionGraph_wellFormed hG)
  apply hd
  obtain ⟨e, _ | _⟩ := i
  · exact hs
  · exact ht

private def bendSubdivisionProtoEnd (D : PeriodicDrawing G)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    D.bendSubdivisionGraph.ProtoEnds i.vertexCopy.vertex :=
  (D.bendSubdivisionGraph.incidenceEquiv i.vertexCopy).symm ⟨i, rfl⟩

/-- The fan anchor at a lifted incidence, after scaling the subdivision vertices. -/
def bendSubdivisionLiftedAnchor (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) : Point :=
  D.bendSubdivisionFanAnchor (bendSubdivision_liftDegree hG hd i) (D.bendSubdivisionProtoEnd i) +
    k • D.bendSubdivisionDrawing.liftPoint i.vertexCopy

/-- The fan connector placed at the scaled position of the indicated lifted incidence. -/
def bendSubdivisionLiftedFan (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) : Route :=
  D.bendSubdivisionPlacedFan k i.vertexCopy
    (bendSubdivision_liftDegree hG hd i) (D.bendSubdivisionProtoEnd i)

/-- The lifted fan joins the scaled vertex to the anchor used by the incident core. -/
theorem bendSubdivisionLiftedFan_endpoints (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    (D.bendSubdivisionLiftedFan hG hd k i).head? =
      some (k • D.bendSubdivisionDrawing.liftPoint i.vertexCopy) ∧
    (D.bendSubdivisionLiftedFan hG hd k i).getLast? =
      some (D.bendSubdivisionLiftedAnchor hG hd k i) :=
  D.bendSubdivisionPlacedFan_endpoints k i.vertexCopy _ _

/-- A lifted anchor perturbs the scaled straight-edge endpoint by at most five horizontally
and ten vertically. -/
theorem bendSubdivisionLiftedAnchor_offset (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    let δ := D.bendSubdivisionLiftedAnchor hG hd k i -
      k • D.bendSubdivisionDrawing.liftPoint i.vertexCopy
    |δ.1| ≤ 5 ∧ |δ.2| ≤ 10 := by
  simp only [bendSubdivisionLiftedAnchor, add_sub_cancel_right]
  exact D.bendSubdivisionFanAnchor_bounds _ _

/-- Rasterize the straight segment between the two fan anchors of a lifted subdivision edge. -/
@[expose] def bendSubdivisionRasterCore (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    (e : D.bendSubdivisionGraph.EdgeCopy) : Route :=
  rasterSegment (D.bendSubdivisionLiftedAnchor hG hd k ⟨e, false⟩)
    (D.bendSubdivisionLiftedAnchor hG hd k ⟨e, true⟩)

/-- The raster core starts and ends at the corresponding lifted fan anchors. -/
theorem bendSubdivisionRasterCore_endpoints (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ) (e : D.bendSubdivisionGraph.EdgeCopy) :
    (D.bendSubdivisionRasterCore hG hd k e).head? =
      some (D.bendSubdivisionLiftedAnchor hG hd k ⟨e, false⟩) ∧
    (D.bendSubdivisionRasterCore hG hd k e).getLast? =
      some (D.bendSubdivisionLiftedAnchor hG hd k ⟨e, true⟩) :=
  rasterSegment_endpoints _ _

end Cslib.Orthogonal.PeriodicDrawing
