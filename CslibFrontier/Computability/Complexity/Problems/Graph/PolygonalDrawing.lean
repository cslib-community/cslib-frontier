/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem
public import CslibFrontier.Foundations.Geometry.Polygonal.Route

/-!
# Polygonal drawings of listed multigraphs

Each listed edge occurrence has its own finite polygonal route in the real plane `ℂ`.
Both ends of a loop remain distinct route parameters. Repeated declarations of the same
natural number name the same point; only distinct declared names must have distinct points.
There is no constraint on undeclared names and no degree bound.

Embedding is expressed entirely by actual real segment intersections and route parameters.
It excludes self-intersections, visits to unrelated vertices and intersections of different
edge interiors. It does not contain a rotation, numerical genus or a drawing provider.

## Main definitions

* `Cslib.Complexity.Graph.PolygonalDrawing`: coordinates and finite edge routes.
* `Cslib.Complexity.Graph.PolygonalDrawing.IsEmbedding`: genuine nonintersection conditions.
-/

public section

namespace Cslib.Complexity.Graph

/-- An actual finite polygonal drawing of the existing indexed listed graph. The endpoint
equations hold even before requiring the endpoints to be among the declared names. -/
structure PolygonalDrawing (G : Graph) where
  /-- The point of each vertex name; undeclared names have no geometric restrictions. -/
  vertex : ℕ → ℂ
  /-- One route per listed edge occurrence, without identifying equal edge pairs. -/
  route : Fin G.edges.length → Polygonal.Route
  /-- The two route ends are the corresponding named graph endpoints. -/
  endpoint_eq : ∀ e b, (route e).endpoint b = vertex (Dart.vertex (e, b))

namespace PolygonalDrawing

variable {G : Graph} (D : PolygonalDrawing G)

/-- The union of the declared vertex points and the continuous supports of all routes. -/
@[expose] noncomputable def support : Set ℂ :=
  D.vertex '' {v | v ∈ G.vertices} ∪ ⋃ e, (D.route e).support

/-- An actual outgoing end-segment vector, with both germs retained at a loop. -/
@[expose] def germ (d : Dart G) : ℂ := (D.route d.1).germ d.2

/-- The actual direction of an outgoing segment in the oriented real plane. -/
@[expose] noncomputable def direction (d : Dart G) : Real.Angle := (D.germ d).arg

/-- An actual listed segment, retaining its edge occurrence and its position on that route. -/
structure SegmentIndex where
  /-- The listed edge occurrence. -/
  edge : Fin G.edges.length
  /-- The segment index along `D.route edge`. -/
  segment : Fin (D.route edge).segments

/-- Two segment indices are equal when they select the same edge and segment position. -/
@[ext]
theorem SegmentIndex.ext {D : PolygonalDrawing G} :
    ∀ {a b : D.SegmentIndex}, a.edge = b.edge → a.segment.val = b.segment.val → a = b
  | ⟨e, _⟩, ⟨f, _⟩, hedge, hseg => by
    obtain rfl : e = f := hedge
    exact congrArg (SegmentIndex.mk e) (Fin.ext hseg)

instance : DecidableEq D.SegmentIndex := fun a b =>
  decidable_of_iff (a.edge = b.edge ∧ a.segment.val = b.segment.val)
    ⟨fun ⟨he, hs⟩ => SegmentIndex.ext he hs, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Equivalence between `D.SegmentIndex` and the dependent pair of edge and segment indices. -/
@[expose] def segmentIndexEquiv :
    D.SegmentIndex ≃ (e : Fin G.edges.length) × Fin (D.route e).segments where
  toFun s := ⟨s.edge, s.segment⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype D.SegmentIndex :=
  Fintype.ofEquiv _ D.segmentIndexEquiv.symm

/-- Sum over all listed segments grouped by edge occurrence and segment position. -/
theorem sum_segmentIndex {M : Type*} [AddCommMonoid M] (f : D.SegmentIndex → M) :
    ∑ s : D.SegmentIndex, f s = ∑ e, ∑ i : Fin (D.route e).segments, f ⟨e, i⟩ :=
  (D.segmentIndexEquiv.symm.sum_comp f).symm.trans (Fintype.sum_sigma _)

/-- First listed point of an actual segment. -/
@[expose] def segmentStart (s : D.SegmentIndex) : ℂ := (D.route s.edge).point s.segment.castSucc

/-- Second listed point of an actual segment. -/
@[expose] def segmentFinish (s : D.SegmentIndex) : ℂ := (D.route s.edge).point s.segment.succ

/-- Geometric embedding of the indexed multigraph. Every intersection below is tested at
arbitrary real parameters of actual straight segments. Endpoint closure of an individual
loop is permitted by `simple`; different edge routes may meet only at common named ends. -/
structure IsEmbedding : Prop where
  /-- Distinct declared names, including isolates, have distinct points. -/
  vertices_injective : Set.InjOn D.vertex {v | v ∈ G.vertices}
  /-- Each route is simple except for its intended loop closure. -/
  simple : ∀ e, (D.route e).IsSimple
  /-- A declared vertex on an edge route must occur at the corresponding original end. -/
  vertex_contacts : ∀ e (i : Fin (D.route e).segments) (t : ℝ), t ∈ Set.Icc 0 1 →
    ∀ v ∈ G.vertices, (D.route e).eval i t = D.vertex v →
      ∃ b, (D.route e).AtEnd i t b ∧ Dart.vertex (e, b) = v
  /-- Different indexed edge occurrences intersect only at common original endpoints. -/
  edge_contacts : ∀ e f, e ≠ f → ∀ (i : Fin (D.route e).segments)
    (j : Fin (D.route f).segments) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    (D.route e).eval i s = (D.route f).eval j t →
      ∃ b c, (D.route e).AtEnd i s b ∧ (D.route f).AtEnd j t c ∧
        Dart.vertex (e, b) = Dart.vertex (f, c)

/-- A geometric embedding has nonzero outgoing end segments. -/
theorem IsEmbedding.germ_ne_zero {D : PolygonalDrawing G} (hD : D.IsEmbedding) (d : Dart G) :
    D.germ d ≠ 0 := (hD.simple d.1).germ_ne_zero d.2

/-- Declared isolated vertices are separated just like all other distinct declared names. -/
theorem IsEmbedding.vertex_ne {D : PolygonalDrawing G} (hD : D.IsEmbedding)
    {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) (huv : u ≠ v) :
    D.vertex u ≠ D.vertex v := fun h => huv (hD.vertices_injective hu hv h)

end PolygonalDrawing
end Cslib.Complexity.Graph
