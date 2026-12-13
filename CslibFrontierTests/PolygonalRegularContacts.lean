/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: local-only (ordinary-import regular-contact regression)

import CslibFrontier.Computability.Complexity.Problems.Graph.ClosedPassages.Polygonal
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.CutVertex
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.PathMarker
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SeparatorSide
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Star
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Subdrawing
import CslibFrontier.Computability.Complexity.Problems.Graph.CutComponent
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Converse
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity

set_option linter.privateModule false

/-! Regular contacts and parity for split stars and two triangles sharing one vertex. -/

namespace CslibFrontierTests.PolygonalRegularContacts

open Cslib.Complexity.Graph Cslib.Polygonal
open Cslib.Complexity.Graph.PolygonalDrawing Cslib.Complexity.Graph.RotationSystem

private abbrev D (n : ℕ) : PolygonalDrawing (starGraph n) := PolygonalDrawing.star n

variable {n : ℕ}

private theorem edge_injective : Function.Injective (fun i : (D n).SegmentIndex => i.edge) := by
  rintro ⟨e, i⟩ ⟨f, j⟩ he
  change e = f at he
  subst f
  have hi : i = j := Subsingleton.elim (α := Fin 1) i j
  rw [hi]

private theorem segment_end (i : (D n).SegmentIndex) (b : Bool) :
    (if b then (D n).segmentFinish i else (D n).segmentStart i) =
      (D n).vertex (Dart.vertex (i.edge, b)) := by
  rcases i with ⟨e, i⟩
  have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst i
  cases b
  · exact (D n).endpoint_eq e false
  · exact (D n).endpoint_eq e true

private theorem endpoints_declared (e : Fin (starGraph n).edges.length) (b : Bool) :
    Dart.vertex (G := starGraph n) (e, b) ∈ (starGraph n).vertices :=
  vertex_mem (starGraph_endpoints_declared n) (e, b)

private theorem vertex_avoids (i : (D n).SegmentIndex) (b : Bool) (j : (D n).SegmentIndex) :
    (if b then (D n).segmentFinish i else (D n).segmentStart i) ∉
      openSegment ℝ ((D n).segmentStart j) ((D n).segmentFinish j) := by
  rw [segment_end]
  exact (D n).vertex_notMem_openSegment_of_vertex_contacts _
    (fun e k t ht => (star_isEmbedding n).vertex_contacts e k t ht _ (endpoints_declared _ _)) j

private theorem open_disjoint (i j : (D n).SegmentIndex) (hij : i ≠ j) {z : ℂ}
    (hi : z ∈ openSegment ℝ ((D n).segmentStart i) ((D n).segmentFinish i)) :
    z ∉ openSegment ℝ ((D n).segmentStart j) ((D n).segmentFinish j) := by
  intro hj
  rw [openSegment_eq_image_lineMap] at hi hj
  obtain ⟨s, hs, hsz⟩ := hi
  obtain ⟨t, ht, htz⟩ := hj
  obtain ⟨b, _, he, _, _⟩ := (star_isEmbedding n).edge_contacts i.edge j.edge
    (edge_injective.ne hij) i.segment j.segment s t
    ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩ (hsz.trans htz.symm)
  exact ((D n).route i.edge).not_atEnd_of_mem_Ioo i.segment hs b he

private theorem regular (n : ℕ) : (D n).HasRegularContacts where
  points_injective e := by
    intro i j h
    change Fin 2 at i j
    fin_cases i <;> fin_cases j
    · rfl
    · change (⟨(e.val : ℝ) + 1, 1⟩ : ℂ) = 0 at h
      have hi := congrArg Complex.im h
      norm_num at hi
    · change (0 : ℂ) = ⟨(e.val : ℝ) + 1, 1⟩ at h
      have hi := congrArg Complex.im h
      norm_num at hi
    · rfl
  vertex_contacts := (star_isEmbedding n).vertex_contacts
  endpoints_avoid_interiors i j := ⟨vertex_avoids i false j, vertex_avoids i true j⟩
  lines_ne_at_intersections i j hij _ hi hj := (open_disjoint i j hij hi hj).elim
  no_open_triple f _ h := open_disjoint (f 0) (f 1) (f.injective.ne (by decide)) (h 0) (h 1)
  shared_ends_are_vertices := by
    intro i j hij s t hs ht he
    have htimes : ({0, 1} : Set ℝ) ⊆ Set.Icc 0 1 :=
      Set.pair_subset_iff.mpr ⟨Set.left_mem_Icc.mpr zero_le_one, Set.right_mem_Icc.mpr zero_le_one⟩
    obtain ⟨b, _, hb, _, _⟩ := (star_isEmbedding n).edge_contacts i.edge j.edge hij
      i.segment j.segment s t (htimes hs) (htimes ht) he
    have hi := ((D n).route i.edge).at_eq_endpoint i.segment (htimes hs) b hb
    exact ⟨Dart.vertex (i.edge, b), endpoints_declared _ _,
      (hi.trans ((D n).endpoint_eq i.edge b)).symm⟩

private abbrev splitStar : Cslib.Complexity.Graph :=
  ⟨5 :: (starGraph 4).vertices, [(0, 5), (1, 5), (2, 4), (3, 4)]⟩

private abbrev splitLabels := Function.update (id : ℕ → ℕ) 5 4

private theorem star_even (n : ℕ) (marked : ℕ → Prop) : (D n).EvenCrossings marked := by
  intro e f hef _
  classical
  change (Route.line ⟨(e.val : ℝ) + 1, 1⟩ 0).intersectionParity
    (Route.line ⟨(f.val : ℝ) + 1, 1⟩ 0) = false
  rw [Route.intersectionParity_line_line]
  apply decide_eq_false
  rintro ⟨z, hz, hz'⟩
  exact open_disjoint (n := n) ⟨e, (0 : Fin 1)⟩ ⟨f, (0 : Fin 1)⟩
    (fun h => hef (congrArg SegmentIndex.edge h)) hz hz'

-- The second spoke is traversed in reverse, and the third is retained.
example :
    let i : Fin (starGraph 3).edges.length := ⟨0, by decide⟩
    let j : Fin (starGraph 3).edges.length := ⟨1, by decide⟩
    let k : Fin (starGraph 3).edges.length := ⟨2, by decide⟩
    let p := (D 3).dartSequenceRoute (n := 1) (fun a => if a = 0 then (i, false) else (j, true))
    ∃ q : Route, q.IsSimple ∧ q.start = p.start ∧ q.finish = p.finish ∧
      q.intersectionParity ((D 3).route k) = p.intersectionParity ((D 3).route k) := by
  intro i j k p
  let path : Fin (1 + 1) → Dart (starGraph 3) := fun a =>
    if a = 0 then (i, false) else (j, true)
  let site : Fin (1 + 1 + 1) → ℕ := fun a => if a = 0 then 0 else if a = 1 then 3 else 1
  have hedges : Function.Injective fun a => (path a).1 := by
    unfold Function.Injective
    decide
  have hsite : Function.Injective site := by
    unfold Function.Injective
    decide
  have hfrom : ∀ a, (path a).vertex = site a.castSucc := by decide
  have hto : ∀ a, (path a).reverse.vertex = site a.succ := by decide
  have hkeep : ∀ a, (path a).1 ∉ ({k} : Finset _) := by decide
  obtain ⟨q, hq, _, hstart, hfinish, _, hcontacts⟩ :=
    (regular 3).exists_dartSequenceRoute_replacement path hedges site hsite hfrom hto {k} hkeep
  refine ⟨q, hq, hstart, hfinish, hcontacts.parity_eq ((D 3).route k) ?_⟩
  intro z hz
  exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k, Finset.mem_singleton_self k⟩, hz⟩)

-- The reversed first spoke becomes a marker incident with the retained spoke at the marked center.
example : ∃ A : PolygonalDrawing ⟨[0, 1, 2], [(2, 0), (1, 2)]⟩,
    (A.route 0).IsSimple ∧ A.HasRegularContacts ∧
      (A.route 0).intersectionParity (A.route 1) = false := by
  let H : Cslib.Complexity.Graph := ⟨[0, 1, 2], [(1, 2)]⟩
  let k : Fin (starGraph 2).edges.length := ⟨1, by decide⟩
  let edges : Fin H.edges.length ↪ Fin (starGraph 2).edges.length :=
    ⟨fun _ => k, fun x y _ => (Fin.fin_one_eq_zero x).trans (Fin.fin_one_eq_zero y).symm⟩
  let path : Fin (0 + 1) → Dart (starGraph 2) := fun _ => (⟨0, by decide⟩, true)
  let site : Fin (0 + 1 + 1) → ℕ := fun i => if i = 0 then 2 else 0
  have hEnds : ∀ e b, Dart.vertex (G := starGraph 2) (edges e, b) =
      Dart.vertex (G := H) (e, b) := by decide
  have hdecl : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices := by
    intro v hv
    change v ∈ [1, 2] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> decide
  have hsite : Function.Injective site := by
    unfold Function.Injective
    decide
  have hedges : Function.Injective fun i => (path i).1 :=
    fun x y _ => (Fin.fin_one_eq_zero x).trans (Fin.fin_one_eq_zero y).symm
  have hV : ∀ w ∈ H.vertices, w ∈ (starGraph 2).vertices := fun _ hw => hw
  obtain ⟨A, _, _, _, hsimple, hreg, _, heven⟩ := (regular 2).exists_even_path_marker
    (star_even 2 (fun v => v = 2)) edges hEnds hdecl hV path hedges
    site hsite (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun e ⟨b, h⟩ => by
      have he : ∀ e b c, Dart.vertex (G := H) (e, b) = site 0 →
          Dart.vertex (G := H) (e, c) ≠ site (Fin.last 1) := by decide
      exact fun c => he e b c h)
  exact ⟨A, hsimple, hreg, heven 0 1 (by decide) (.inr ⟨false, true, rfl, rfl⟩)⟩

private abbrev diamond : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3], [(0, 2), (2, 1), (0, 3), (3, 1), (0, 1)]⟩

-- The edge into vertex 2 belongs to exactly one actual separator side.
example :
    ∃! C, (⟨0, by decide⟩ : Fin diamond.edges.length) ∈
      diamond.separatorSideEdges 0 1 (diamond.separatorComponentVertices 0 1 C) := by
  have hG : ∀ w ∈ diamond.incidenceVertices, w ∈ diamond.vertices := by decide
  rcases separatorSideEdges_partition 0 1 hG ⟨0, by decide⟩ with h | h
  · exact ((by decide : ¬(2 = 0 ∨ 2 = 1)) (h.1 true)).elim
  · exact h

private abbrev parallelDiamond : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3], [(0, 2), (2, 1), (0, 3), (3, 1), (0, 1), (1, 0)]⟩

-- A component and two parallel direct edges give distinct pieces of the partition.
example :
    let v : {w : ℕ // w ≠ 0} := ⟨1, by decide⟩
    let K := parallelDiamond.toSimpleGraph.induce {w | w ≠ 0 ∧ w ≠ 1}
    let two : {w : ℕ // w ≠ 0 ∧ w ≠ 1} := ⟨2, by decide⟩
    let arm : parallelDiamond.SeparatorPiece 0 v := .inl (K.connectedComponentMk two)
    let first : parallelDiamond.SeparatorPiece 0 v := .inr 4
    let second : parallelDiamond.SeparatorPiece 0 v := .inr 5
    arm ∈ parallelDiamond.separatorPieces 0 v ∧ first ∈ parallelDiamond.separatorPieces 0 v ∧
      second ∈ parallelDiamond.separatorPieces 0 v ∧
      Disjoint (parallelDiamond.separatorPieceEdges 0 v arm)
        (parallelDiamond.separatorPieceEdges 0 v first) ∧
      Disjoint (parallelDiamond.separatorPieceEdges 0 v first)
        (parallelDiamond.separatorPieceEdges 0 v second) ∧
      ∀ p ∈ parallelDiamond.separatorPieces 0 v,
        0 ∈ parallelDiamond.separatorPieceEdges 0 v p ↔ p = arm := by
  intro v K two arm first second
  have hG : ∀ w ∈ parallelDiamond.incidenceVertices, w ∈ parallelDiamond.vertices := by decide
  have harm : arm ∈ parallelDiamond.separatorPieces 0 v :=
    (parallelDiamond.mem_separatorPieces_component 0 v _).mpr ⟨two, rfl, by decide⟩
  have hfirst : first ∈ parallelDiamond.separatorPieces 0 v :=
    (parallelDiamond.mem_separatorPieces_edge 0 v _).mpr (by decide)
  have hsecond : second ∈ parallelDiamond.separatorPieces 0 v :=
    (parallelDiamond.mem_separatorPieces_edge 0 v _).mpr (by decide)
  have hne : first ≠ second := fun h =>
    (by decide : (4 : Fin parallelDiamond.edges.length) ≠ 5) (Sum.inr.inj h)
  have hbridge : 0 ∈ parallelDiamond.separatorPieceEdges 0 v arm :=
    (mem_separatorSideEdges_component (K.connectedComponentMk two) hG 0).mpr
      (.inr ((mem_separatorComponentVertices _ 2).mpr ⟨by decide, ⟨two, rfl, rfl⟩⟩))
  refine ⟨harm, hfirst, hsecond, disjoint_separatorPieceEdges v hG harm hfirst Sum.inl_ne_inr,
    disjoint_separatorPieceEdges v hG hfirst hsecond hne, ?_⟩
  intro p hp
  obtain ⟨_, _, huniq⟩ := existsUnique_separatorPiece_of_edge v hG 0
  exact ⟨fun h => (huniq p ⟨hp, h⟩).trans (huniq arm ⟨harm, hbridge⟩).symm,
    fun he => he.symm ▸ hbridge⟩

private theorem star_two_opposite (w : ℕ) :
    Function.Injective fun d : {d : Dart (starGraph 2) // d.vertex = w} =>
      d.val.reverse.vertex := by
  have h : ∀ d f : Dart (starGraph 2), d.vertex = f.vertex →
      d.reverse.vertex = f.reverse.vertex → d = f := by decide
  exact fun d f he => Subtype.ext (h d.val f.val (d.property.trans f.property.symm) he)

-- Each side retains one edge for every marking of the center and leaves.
example (marked : ℕ → Prop) : ∃ t : RotationSystem (starGraph 2), t.NumericalGenusZero ∧
    ∀ d, marked d.vertex → t.rotate d = (star_isEmbedding 2).rotation.rotate d := by
  refine (regular 2).exists_numericalGenusZero_of_cutVertex
    (star_isEmbedding 2).realizes_rotation (star_isEmbedding 2).simple
    (star_isEmbedding 2).vertices_injective (starGraph_endpoints_declared 2) star_two_opposite
    (star_even 2 marked) (v := 2) ?_ ?_
  · have reachable (u : Fin 2) : (starGraph 2).toSimpleGraph.Reachable 2 u.val := by
      apply SimpleGraph.Adj.reachable
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj,
        show (starGraph 2).edges = [(0, 2), (1, 2)] by decide]
      fin_cases u <;> decide
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, reachable 0, reachable 1, ?_⟩
    have hdeleted : ((starGraph 2).toSimpleGraph.induce {v | v ≠ 2}) = ⊥ := by
      ext u v
      have hu : u.val ≠ 2 := u.property
      have hv : v.val ≠ 2 := v.property
      change (starGraph 2).toSimpleGraph.Adj u.val v.val ↔ False
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj,
        show (starGraph 2).edges = [(0, 2), (1, 2)] by decide]
      simp [hu, hv]
    rw [hdeleted, SimpleGraph.reachable_bot]
    exact fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Subtype.val h)
  · intro H hlt A s m hreg hR hs _ hdecl _ _
    refine ⟨s, hreg.numericalGenusZero_of_pairwise_even_crossings hs ?_ hR hdecl, fun _ _ => rfl⟩
    intro i j hne
    have hsize : H.edges.length < 2 := hlt
    exact (hne (Fin.ext (by omega))).elim

-- Of two components and a direct terminal edge, only the selected component is retained.
example :
    let J : Cslib.Complexity.Graph := ⟨[0, 1, 2, 3], [(0, 2), (2, 1), (0, 3), (3, 1), (0, 1)]⟩
    J.separatorSideEdges 0 1 {2} = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide

-- The two spokes through the center supply one marker between the leaves.
example :
    let a := starDartEquiv 2 (0, false)
    let b := starDartEquiv 2 (1, false)
    let J := (starGraph 2).separatorSideWithMarker a.vertex b.vertex ∅
    J.edges.length < (starGraph 2).edges.length ∧
      ∃ (A : PolygonalDrawing J) (r : RotationSystem J),
        A.HasRegularContacts ∧ A.EvenCrossings (fun v => v = 2) ∧ A.Realizes r ∧
          A.direction (0, false) = (D 2).direction a ∧
          A.direction (0, true) = (D 2).direction b := by
  intro a b J
  let T : Set ℕ := {2}
  have ha : a.reverse.vertex ∈ T := by decide
  have hb : b.reverse.vertex ∈ T := by decide
  have hr : ((starGraph 2).toSimpleGraph.induce T).Reachable
      ⟨a.reverse.vertex, ha⟩ ⟨b.reverse.vertex, hb⟩ := by
    have he : (⟨a.reverse.vertex, ha⟩ : T) = ⟨b.reverse.vertex, hb⟩ :=
      Subtype.ext rfl
    rw [he]
  obtain ⟨side⟩ :=
    (regular 2).exists_smaller_separatorSide
    (star_even 2 (fun v => v = 2)) (star_isEmbedding 2).simple
    (star_isEmbedding 2).vertices_injective
    (starGraph_endpoints_declared 2) star_two_opposite
    a b (by decide) ∅ (by simp) (by decide) (by simp) ha hb hr
  refine ⟨side.fewerEdges, side.drawing, side.rotation, side.regular, side.even,
    side.realizes, ?_, ?_⟩
  · simpa only [side.lift_marker false, Bool.false_eq_true, ↓reduceIte]
      using (side.lift_vertex_direction (0, false)).2
  · simpa only [side.lift_marker true, ↓reduceIte] using (side.lift_vertex_direction (0, true)).2

private theorem split_center_pair (root : ℕ) (e f : Fin splitStar.edges.length)
    (hef : e ≠ f) (he : Dart.vertex (G := splitStar) (e, true) = root)
    (hf : Dart.vertex (G := splitStar) (f, true) = root) :
    ∃ i j : Fin (splitStar.componentGraph root).edges.length, i ≠ j ∧
      Dart.vertex (G := splitStar.componentGraph root) (i, true) = root ∧
      Dart.vertex (G := splitStar.componentGraph root) (j, true) = root := by
  have hdecl : ∀ v ∈ splitStar.incidenceVertices, v ∈ splitStar.vertices := by decide
  have keep (k : Fin splitStar.edges.length)
      (hk : Dart.vertex (G := splitStar) (k, true) = root) :
      k ∈ splitStar.componentEdgeSet root := by
    rw [splitStar.mem_componentEdgeSet_iff root hdecl k true,
      mem_componentVertexSet_dart root hdecl (k, true), hk]
    exact RotationCertificate.SameComponent.refl (hk ▸ vertex_mem hdecl (k, true))
  let indices := splitStar.componentEdgeEquiv root
  refine ⟨indices.symm ⟨e, keep e he⟩, indices.symm ⟨f, keep f hf⟩, ?_, ?_, ?_⟩
  · exact indices.symm.injective.ne (fun eq => hef (congrArg Subtype.val eq))
  · rwa [splitStar.vertex_componentEdgeEquiv, indices.apply_symm_apply]
  · rwa [splitStar.vertex_componentEdgeEquiv, indices.apply_symm_apply]

-- In each component, the parity hypothesis applies to two different spokes at its center.
example :
    (∃ i j : Fin (splitStar.componentGraph 5).edges.length, i ≠ j ∧
      Dart.vertex (G := splitStar.componentGraph 5) (i, true) = 5 ∧
      Dart.vertex (G := splitStar.componentGraph 5) (j, true) = 5) ∧
    (∃ i j : Fin (splitStar.componentGraph 4).edges.length, i ≠ j ∧
      Dart.vertex (G := splitStar.componentGraph 4) (i, true) = 4 ∧
      Dart.vertex (G := splitStar.componentGraph 4) (j, true) = 4) :=
  ⟨split_center_pair 5 0 1 (by decide) rfl rfl, split_center_pair 4 2 3 (by decide) rfl rfl⟩

example :
    ∃ (A : PolygonalDrawing (splitStar.componentGraph 5))
      (B : PolygonalDrawing (splitStar.componentGraph 4)),
      A.HasRegularContacts ∧ B.HasRegularContacts ∧ A.vertex 5 = B.vertex 4 ∧
        A.EvenCrossings ((fun v => v = 4) ∘ splitLabels) ∧
        B.EvenCrossings ((fun v => v = 4) ∘ splitLabels) := by
  let selected (d : Dart (starGraph 4)) := d.2 = true ∧ d.1.val < 2
  let E : Fin (starGraph 4).edges.length ≃ Fin splitStar.edges.length := Equiv.refl _
  have hEnds (d : Dart (starGraph 4)) :
      Dart.vertex (G := splitStar) (E d.1, d.2) =
        if selected d then 5 else d.vertex := by
    exact (by decide : ∀ d : Dart (starGraph 4),
      Dart.vertex (G := splitStar) (E d.1, d.2) =
        if selected d then 5 else d.vertex) d
  have hdecl := split_darts_endpoints_declared (starGraph_endpoints_declared 4)
    5 selected E rfl hEnds
  have hback := vertex_preimage_split_darts (G := starGraph 4) (H := splitStar) 4 5
    (by decide) selected (by decide) E hEnds
  have hsep : ¬RotationCertificate.SameComponent splitStar 5 4 := by
    intro h
    have he := Dart.eq_of_sameComponent (G := splitStar) (fun d => decide (d.1.val < 2))
      (by decide) (by decide) (d := (0, true)) (e := (2, true)) h
    cases he
  have restrict (root : ℕ) : ∃ A : PolygonalDrawing (splitStar.componentGraph root),
      A.HasRegularContacts ∧ A.vertex = (D 4).vertex ∘ splitLabels ∧
        A.EvenCrossings ((fun v => v = 4) ∘ splitLabels) := by
    obtain ⟨A, hA, _, hv, _, _, hParity⟩ := (regular 4).exists_component_subdrawing
      E.symm.toEmbedding 5 4 (by decide) hsep hdecl (fun _ h => List.mem_cons.mp h) hback root
    exact ⟨A, hA, hv, hParity _ (star_even 4 _)⟩
  obtain ⟨A, hA, hvA, heA⟩ := restrict 5
  obtain ⟨B, hB, hvB, heB⟩ := restrict 4
  exact ⟨A, B, hA, hB, by rw [hvA, hvB]; rfl, heA, heB⟩

private abbrev leftSpoke : (D 2).SegmentIndex := ⟨⟨0, by decide⟩, (0 : Fin 1)⟩
private abbrev rightSpoke : (D 2).SegmentIndex := ⟨⟨1, by decide⟩, (0 : Fin 1)⟩

example : ∃ b c, ((D 2).route leftSpoke.edge).AtEnd leftSpoke.segment 1 b ∧
    ((D 2).route rightSpoke.edge).AtEnd rightSpoke.segment 1 c ∧
    Dart.vertex (leftSpoke.edge, b) = Dart.vertex (rightSpoke.edge, c) := by
  have he : ((D 2).route leftSpoke.edge).eval leftSpoke.segment 1 =
      ((D 2).route rightSpoke.edge).eval rightSpoke.segment 1 := by
    change AffineMap.lineMap _ (0 : ℂ) (1 : ℝ) = AffineMap.lineMap _ (0 : ℂ) (1 : ℝ)
    simp only [AffineMap.lineMap_apply_one]
  rcases (regular 2).edge_contact_cases leftSpoke rightSpoke (by decide)
      (by simp) (by simp) he with h | h
  · obtain ⟨hs, _⟩ := h
    exact (lt_irrefl _ hs.2).elim
  · exact h

private def emptyPassages : ClosedPassages (starGraph 2) (fun _ => false) := by
  letI : IsEmpty {d : Dart (starGraph 2) // (false : Bool) = true} :=
    ⟨fun d => Bool.noConfusion d.property⟩
  exact ⟨0, Equiv.equivOfIsEmpty _ _, fun i => Fin.elim0 i⟩

-- The result is usable with empty support even when the drawing itself has two incident edges.
example : (star_isEmbedding 2).rotation.intersectionParity emptyPassages emptyPassages = false := by
  let hD := star_isEmbedding 2
  rw [emptyPassages.intersectionParity_eq_sum_route_intersectionParity emptyPassages
    hD.realizes_rotation (regular 2) hD.simple hD.vertices_injective
    (vertex_mem (starGraph_endpoints_declared 2)) (fun _ h _ => Bool.noConfusion h)]
  simp [← Bool.zero_eq_false]

private abbrev bowtie : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]⟩

private abbrev leftSupport (e : Fin bowtie.edges.length) : Bool := decide (e.val < 3)
private abbrev rightSupport (e : Fin bowtie.edges.length) : Bool := decide (3 ≤ e.val)

private def leftEdges : Fin 3 ≃ {e : Fin bowtie.edges.length // leftSupport e = true} where
  toFun i := ⟨⟨i.val, i.isLt.trans (by decide)⟩, decide_eq_true i.isLt⟩
  invFun e := ⟨e.val.val, of_decide_eq_true e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def rightEdges : Fin 3 ≃ {e : Fin bowtie.edges.length // rightSupport e = true} where
  toFun i := ⟨⟨i.val + 3, by have := i.isLt; change i.val + 3 < 6; omega⟩,
    decide_eq_true (Nat.le_add_left 3 i.val)⟩
  invFun e := ⟨e.val.val - 3, by have h : e.val.val < 6 := e.val.isLt; omega⟩
  left_inv i := Fin.ext (Nat.add_sub_cancel i.val 3)
  right_inv e := by
    have h : 3 ≤ e.val.val := of_decide_eq_true e.property
    exact Subtype.ext (Fin.ext (Nat.sub_add_cancel h))

private def leftTriangle : ClosedPassages bowtie leftSupport :=
  ClosedPassages.ofCyclicEdges leftEdges (fun _ => false) (by decide)

private def rightTriangle : ClosedPassages bowtie rightSupport :=
  ClosedPassages.ofCyclicEdges rightEdges (fun _ => false) (by decide)

private abbrev leftShared : Fin leftTriangle.count := ⟨0, by decide⟩
private abbrev rightShared : Fin rightTriangle.count := ⟨0, by decide⟩

-- Each triangle gives a nonempty system. Their passages at vertex zero are their only meeting.
example : 0 < leftTriangle.count ∧ 0 < rightTriangle.count ∧
    (leftTriangle.dart leftShared false).vertex = (rightTriangle.dart rightShared false).vertex :=
  by decide

open scoped BigOperators in
example {A : PolygonalDrawing bowtie} {r : RotationSystem bowtie}
    (hr : A.Realizes r) (hregular : A.HasRegularContacts)
    (hsimple : ∀ e, (A.route e).IsSimple)
    (hvertices : Set.InjOn A.vertex {v | v ∈ bowtie.vertices})
    (heven : ∀ e f, leftSupport e = true → rightSupport f = true →
      (A.route e).intersectionParity (A.route f) = false) :
    (r.intersectionParity leftTriangle rightTriangle =
      ∑ f, rightSupport f * ∑ e, leftSupport e * (A.route e).intersectionParity (A.route f)) ∧
    ¬r.Alternates (leftTriangle.dart leftShared false) (leftTriangle.dart leftShared true)
      (rightTriangle.dart rightShared false) (rightTriangle.dart rightShared true) := by
  have hdeclared : ∀ d : Dart bowtie, d.vertex ∈ bowtie.vertices := by decide
  have hdisjoint : ∀ e, leftSupport e = true → rightSupport e = true → False := by decide
  exact ⟨leftTriangle.intersectionParity_eq_sum_route_intersectionParity rightTriangle
      hr hregular hsimple hvertices hdeclared hdisjoint,
    leftTriangle.not_alternates_of_unique_shared_passages rightTriangle
      hr hregular hsimple hvertices hdeclared hdisjoint heven leftShared rightShared (by decide)⟩

open Classical in
-- The two triangles share only vertex zero. Their edges away from zero drop out of the sum.
example {A : PolygonalDrawing bowtie} {r : RotationSystem bowtie}
    (hr : A.Realizes r) (hregular : A.HasRegularContacts)
    (hsimple : ∀ e, (A.route e).IsSimple)
    (hvertices : Set.InjOn A.vertex {v | v ∈ bowtie.vertices})
    (heven : A.EvenCrossings (fun _ => False)) :
    decide (r.Alternates (leftTriangle.dart leftShared false) (leftTriangle.dart leftShared true)
      (rightTriangle.dart rightShared false) (rightTriangle.dart rightShared true)) =
      ((A.route 0).intersectionParity (A.route 3) + (A.route 2).intersectionParity (A.route 3)) +
      ((A.route 0).intersectionParity (A.route 5) +
        (A.route 2).intersectionParity (A.route 5)) := by
  have hdeclared : ∀ d : Dart bowtie, d.vertex ∈ bowtie.vertices := by decide
  have hdisjoint : ∀ e, leftSupport e = true → rightSupport e = true → False := by decide
  have h := leftTriangle.decide_alternates_eq_sum_crossings_of_unique_shared_passages rightTriangle
    hr hregular hsimple hvertices hdeclared hdisjoint heven leftShared rightShared (by decide)
  change _ = ∑ f ∈ ({3, 5} : Finset (Fin 6)), ∑ e ∈ ({0, 2} : Finset (Fin 6)),
    (A.route e).intersectionParity (A.route f) at h
  simpa only [Finset.sum_pair (by decide : (3 : Fin 6) ≠ 5),
    Finset.sum_pair (by decide : (0 : Fin 6) ≠ 2)] using h

end CslibFrontierTests.PolygonalRegularContacts
