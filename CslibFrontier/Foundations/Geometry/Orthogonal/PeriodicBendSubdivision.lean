/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicCellIndex
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# Subdivision at the bends of a periodic drawing

Use a separate protovertex for each internal point occurrence of a protoedge route.
Successive points give straight lifted edges, with offsets obtained by subtracting the
canonical cells of their ends. The original vertex positions and period are retained.
The lifted straight edges preserve all original segments, including those on period seams.

Adapted from the lean-trominoes raw bend subdivision, revision
96661a4d0aec857da619478f5f6ac0e3b4011f9c, module
LeanTrominoes.Graphs.Drawings.Refinement.Polygonal.PeriodicGridDrawingRawBendSubdivision.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d}

/-- An internal point occurrence, distinguished by its protoedge and its position on the route. -/
structure Bend (D : PeriodicDrawing G) where
  /-- The protoedge containing this bend. -/
  edge : Fin G.edges.length
  /-- The index among the internal points, starting at the point after the source. -/
  index : Fin ((D.protoRoute edge).length - 2)

instance {D : PeriodicDrawing G} : DecidableEq (Bend D) := fun a b =>
  decidable_of_iff (a.edge = b.edge ∧ a.index.val = b.index.val) (by
    rcases a with ⟨e, i⟩
    rcases b with ⟨f, j⟩
    constructor
    · rintro ⟨he, hi⟩
      cases he
      cases Fin.ext hi
      rfl
    · intro h
      exact ⟨congrArg Bend.edge h, congrArg (fun b => b.index.val) h⟩)

/-- The position of the bend in the lift of its protoedge starting in the base cell. -/
def Bend.point {D : PeriodicDrawing G} (b : Bend D) : Point :=
  (D.protoRoute b.edge)[b.index.val + 1]'(by have := b.index.isLt; omega)

private def bendPosition (D : PeriodicDrawing G) : V ⊕ Bend D → Point :=
  Sum.elim D.vertexPosition fun b => D.cellRepresentative b.point

private def bendOccurrence (D : PeriodicDrawing G) (e : Fin G.edges.length)
    (i : Fin (D.protoRoute e).length) : PeriodicGraph.VertexCopy (V ⊕ Bend D) d :=
  if h : i.val = 0 then ⟨Sum.inl G.edges[e].source, 0⟩ else
    if h' : i.val + 1 = (D.protoRoute e).length then
      ⟨Sum.inl G.edges[e].target, G.edges[e].offset⟩
    else
      ⟨Sum.inr ⟨e, ⟨i.val - 1, by have := i.isLt; omega⟩⟩,
        D.cellIndex (D.protoRoute e)[i.val]⟩

private theorem bendOccurrence_position {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (e : Fin G.edges.length) (i : Fin (D.protoRoute e).length) :
    bendPosition D (D.bendOccurrence e i).vertex + D.cellOffset (D.bendOccurrence e i).cell =
      (D.protoRoute e)[i.val] := by
  unfold bendOccurrence
  split
  · next h =>
    have he := (hD e).1
    rw [List.head?_eq_getElem?] at he
    have hp := (List.getElem_eq_iff (by have := i.isLt; omega : 0 < (D.protoRoute e).length)).mpr he
    simpa only [bendPosition, Sum.elim_inl, cellOffset_zero, add_zero, h] using hp.symm
  · next h =>
    split
    · next h' =>
      have hi : i.val = (D.protoRoute e).length - 1 := by omega
      have he := (hD e).2
      rw [List.getLast?_eq_getElem?] at he
      have hp := (List.getElem_eq_iff
        (by have := i.isLt; omega : (D.protoRoute e).length - 1 < (D.protoRoute e).length)).mpr he
      simpa only [bendPosition, Sum.elim_inl, hi] using hp.symm
    · have hi : i.val - 1 + 1 = i.val := by omega
      simp only [bendPosition, Sum.elim_inr, Bend.point, hi]
      exact D.cellRepresentative_add_offset _

/-- One original straight segment, indexed within a protoedge route. -/
structure BendSegment (D : PeriodicDrawing G) where
  /-- The protoedge carrying this segment. -/
  edge : Fin G.edges.length
  /-- The index of the source point of the segment. -/
  index : Fin ((D.protoRoute edge).length - 1)

private def BendSegment.source {D : PeriodicDrawing G} (s : BendSegment D) :
    PeriodicGraph.VertexCopy (V ⊕ Bend D) d :=
  D.bendOccurrence s.edge ⟨s.index.val, by have := s.index.isLt; omega⟩

private def BendSegment.target {D : PeriodicDrawing G} (s : BendSegment D) :
    PeriodicGraph.VertexCopy (V ⊕ Bend D) d :=
  D.bendOccurrence s.edge ⟨s.index.val + 1, by have := s.index.isLt; omega⟩

private def BendSegment.record {D : PeriodicDrawing G} (s : BendSegment D) :
    PeriodicProtoedge (V ⊕ Bend D) d :=
  ⟨s.source.vertex, s.target.vertex, s.target.cell - s.source.cell⟩

private def bendSegments (D : PeriodicDrawing G) : List (BendSegment D) :=
  (List.finRange G.edges.length).flatMap fun e =>
    List.ofFn fun i : Fin ((D.protoRoute e).length - 1) => (⟨e, i⟩ : BendSegment D)

/-- The periodic graph obtained by inserting a protovertex at each internal point occurrence. -/
def bendSubdivisionGraph (D : PeriodicDrawing G) : PeriodicGraph (V ⊕ Bend D) d where
  vertices := G.vertices.map Sum.inl ++ (List.finRange G.edges.length).flatMap fun e =>
    List.ofFn fun i : Fin ((D.protoRoute e).length - 2) => Sum.inr (⟨e, i⟩ : Bend D)
  edges := D.bendSegments.map BendSegment.record

/-- The straight-segment drawing after subdividing at all internal points. -/
def bendSubdivisionDrawing (D : PeriodicDrawing G) : PeriodicDrawing D.bendSubdivisionGraph where
  gridSize := D.gridSize
  vertexPosition := D.bendPosition
  protoRoute i :=
    let e := D.bendSubdivisionGraph.edges[i]
    [D.bendPosition e.source, D.bendPosition e.target + D.cellOffset e.offset]

/-- Every route of the subdivision reaches the designated vertices in the designated cells. -/
theorem bendSubdivisionDrawing_endpoints (D : PeriodicDrawing G) :
    D.bendSubdivisionDrawing.HasEndpoints := by
  intro i
  change (some (D.bendPosition _) = some (D.bendPosition _)) ∧
    some (D.bendPosition _ + D.cellOffset _) =
      some (D.bendPosition _ + D.bendSubdivisionDrawing.cellOffset _)
  rw [cellOffset_eq_of_gridSize_eq (D := D.bendSubdivisionDrawing) (D' := D) rfl]
  exact ⟨rfl, rfl⟩

/-- In any period cell, a segment of an original edge is the route of a straight edge
of the bend subdivision, with both grid endpoints retained. -/
theorem exists_liftRoute_bendSubdivision {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (s : BendSegment D) (z : Fin d → ℤ) :
    ∃ e : D.bendSubdivisionGraph.EdgeCopy,
      D.bendSubdivisionDrawing.liftRoute e = translate (D.cellOffset z)
        [(D.protoRoute s.edge)[s.index.val]'(by have := s.index.isLt; omega),
          (D.protoRoute s.edge)[s.index.val + 1]'(by have := s.index.isLt; omega)] := by
  have hs : s ∈ D.bendSegments := by
    exact List.mem_flatMap.mpr ⟨s.edge, List.mem_finRange _, List.mem_ofFn.mpr ⟨s.index, rfl⟩⟩
  have hm : s.record ∈ D.bendSubdivisionGraph.edges := List.mem_map.mpr ⟨s, hs, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  let e : D.bendSubdivisionGraph.EdgeCopy := ⟨i, s.source.cell⟩
  have hoffset (w : Fin d → ℤ) : D.bendSubdivisionDrawing.cellOffset w = D.cellOffset w :=
    cellOffset_eq_of_gridSize_eq (D := D.bendSubdivisionDrawing) (D' := D) rfl w
  refine ⟨e.translate z, ?_⟩
  rw [liftRoute_translate, hoffset]
  congr 1
  have hcell : D.cellOffset (s.target.cell - s.source.cell) + D.cellOffset s.source.cell =
      D.cellOffset s.target.cell := by rw [← D.cellOffset_add, sub_add_cancel]
  change translate (D.bendSubdivisionDrawing.cellOffset s.source.cell)
    [D.bendPosition (D.bendSubdivisionGraph.edges.get i).source,
      D.bendPosition (D.bendSubdivisionGraph.edges.get i).target +
        D.cellOffset (D.bendSubdivisionGraph.edges.get i).offset] = _
  rw [hi, hoffset]
  simp only [BendSegment.record, translate, List.map_cons, List.map_nil, add_assoc, hcell]
  exact congrArg₂ (fun x y => [x, y]) (bendOccurrence_position hD _ _)
    (bendOccurrence_position hD _ _)

end Cslib.Orthogonal.PeriodicDrawing
