/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RegularContacts
public import CslibFrontier.Foundations.Geometry.Polygonal.CrossingSplice
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath

/-!
# Regular contacts after a single route replacement

A simple replacement may follow a single edge or a trail. Protected visits and open segments
lift through that source route, while the other routes retain their original edge occurrences.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Polygonal Set

/-- Transfer regular contacts to a drawing retaining some original edges and a simple
replacement of a source route. The protected set covers the retained routes and target
vertices. The source segments belong to omitted edges, and any target vertex on the
source route must be an endpoint of the replacement edge. -/
theorem HasRegularContacts.of_replaced_route_preserving_contacts {G H : Graph}
    {D : PolygonalDrawing G} {A : PolygonalDrawing H} (hD : D.HasRegularContacts)
    {e : Fin H.edges.length} (kept : {f : Fin H.edges.length // f ≠ e} ↪ Fin G.edges.length)
    (hvertex : A.vertex = D.vertex)
    (hroute : ∀ f, A.route f.val = D.route (kept f))
    (hends : ∀ f b, Dart.vertex (G := G) (kept f, b) = Dart.vertex (G := H) (f.val, b))
    (hdecl : ∀ f b, Dart.vertex (G := G) (kept f, b) ∈ G.vertices →
      Dart.vertex (G := H) (f.val, b) ∈ H.vertices)
    (hV : ∀ v ∈ H.vertices, v ∈ G.vertices)
    (hsimple : (A.route e).IsSimple) (hq : (A.route e).HasRegularSelfContacts)
    {p : Route} {K : Set ℂ} (hcontacts : p.PreservesContactsOn (A.route e) K)
    (hKvertex : ∀ v ∈ H.vertices, D.vertex v ∈ K)
    (hKroute : ∀ f, (D.route (kept f)).support ⊆ K)
    (hsource_vertex : ∀ v ∈ H.vertices, D.vertex v ∈ p.support →
      ∃ b, Dart.vertex (G := H) (e, b) = v)
    (label : Fin p.segments ↪ D.SegmentIndex)
    (hlabel : ∀ k f, (label k).edge ≠ kept f)
    (hlabel_ends : ∀ k, (p.point k.castSucc = D.segmentStart (label k) ∧
        p.point k.succ = D.segmentFinish (label k)) ∨
      (p.point k.castSucc = D.segmentFinish (label k) ∧
        p.point k.succ = D.segmentStart (label k))) :
    A.HasRegularContacts := by
  classical
  have hprotected (f : Fin H.edges.length) (hf : f ≠ e) : (A.route f).support ⊆ K :=
    hroute ⟨f, hf⟩ ▸ hKroute ⟨f, hf⟩
  let source (f : Fin H.edges.length) (i : D.SegmentIndex) : Prop :=
    if hf : f = e then i ∈ range label else i.edge = kept ⟨f, hf⟩
  have hdistinct {f g : Fin H.edges.length} (hfg : f ≠ g) {i j : D.SegmentIndex}
      (hi : source f i) (hj : source g j) : i.edge ≠ j.edge := by
    by_cases hf : f = e <;> by_cases hg : g = e
    · exact (hfg (hf.trans hg.symm)).elim
    · simp only [source, dite_eq_left hf, dite_eq_right hg] at hi hj
      obtain ⟨k, rfl⟩ := hi
      exact fun h => hlabel k ⟨g, hg⟩ (h.trans hj)
    · simp only [source, dite_eq_right hf, dite_eq_left hg] at hi hj
      obtain ⟨k, rfl⟩ := hj
      exact fun h => hlabel k ⟨f, hf⟩ (h.symm.trans hi)
    · simp only [source, dite_eq_right hf, dite_eq_right hg] at hi hj
      exact fun h => hfg (congrArg Subtype.val (kept.injective (hi.symm.trans (h.trans hj))))
  have hvisit (f : Fin H.edges.length) :
      ∀ (i : Fin (A.route f).segments) {s : ℝ}, s ∈ Icc 0 1 → (A.route f).eval i s ∈ K →
        ∃ j : D.SegmentIndex, ∃ t ∈ Icc (0 : ℝ) 1,
          (D.route j.edge).eval j.segment t = (A.route f).eval i s ∧
            (s ∈ Ioo 0 1 ↔ t ∈ Ioo 0 1) ∧ source f j := by
    by_cases hf : f = e
    · subst f
      intro i s hs hz
      obtain ⟨k, t, ht, heq, ho⟩ := hcontacts.visits i hs hz
      have hk : source e (label k) := by simp only [source, dite_eq_left rfl, mem_range_self]
      rcases hlabel_ends k with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨label k, t, ht, ?_, ho, hk⟩
        change AffineMap.lineMap (D.segmentStart (label k)) (D.segmentFinish (label k)) t = _
        rwa [← ha, ← hb]
      · refine ⟨label k, 1 - t, Route.endTime_mem true ht, ?_, ho.trans ?_, hk⟩
        · change AffineMap.lineMap (D.segmentStart (label k)) (D.segmentFinish (label k))
            (1 - t) = _
          rwa [AffineMap.lineMap_apply_one_sub, ← ha, ← hb]
        · constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · rw [hroute ⟨f, hf⟩]
      intro i s hs _
      exact ⟨⟨kept ⟨f, hf⟩, i⟩, s, hs, rfl, Iff.rfl, by simp only [source, dite_eq_right hf]⟩
  refine hD.of_simple_route_and_segment_lifts (e := e) (K := K) hsimple ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz
    have hlift (f : Fin H.edges.length) :
        ∃ lift : (A.route f).OpenSegmentsThrough z ↪ D.SegmentIndex, ∀ i,
          z ∈ D.segmentInterior (lift i) ∧ A.segmentLine ⟨f, i.val⟩ = D.segmentLine (lift i) ∧
            source f (lift i) := by
      dsimp only [segmentLine, segmentStart, segmentFinish]
      by_cases hf : f = e
      · subst f
        obtain ⟨g, hg⟩ := hcontacts.open_segments z hz
        refine ⟨g.trans ((Function.Embedding.subtype _).trans label), fun i => ?_⟩
        let k := (g i).val
        have hi := (g i).property
        change z ∈ openSegment ℝ (p.point k.castSucc) (p.point k.succ) at hi
        change z ∈ D.segmentInterior (label k) ∧ A.segmentLine ⟨e, i.val⟩ =
          D.segmentLine (label k) ∧ source e (label k)
        refine ⟨?_, (hg i).trans ?_, by simp only [source, dite_eq_left rfl, mem_range_self]⟩ <;>
          rcases hlabel_ends k with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simpa only [ha, hb] using hi
        · rw [ha, hb, openSegment_symm] at hi
          exact hi
        · rw [ha, hb]
        · rw [ha, hb, Set.pair_comm]
      · rw [hroute ⟨f, hf⟩]
        refine ⟨⟨fun i => ⟨kept ⟨f, hf⟩, i.val⟩, fun i j h =>
          Subtype.ext (Fin.ext (congrArg (fun k : D.SegmentIndex => k.segment.val) h))⟩,
          fun i => ⟨i.property, rfl, by
            change source f ⟨kept ⟨f, hf⟩, i.val⟩
            simp only [source, dite_eq_right hf]⟩⟩
    choose lift hlift using hlift
    refine ⟨⟨fun i => lift i.val.edge ⟨i.val.segment, i.property⟩, ?_⟩, ?_⟩
    · rintro ⟨⟨f, i⟩, hi⟩ ⟨⟨g, j⟩, hj⟩ heq
      by_cases hfg : f = g
      · subst g
        exact Subtype.ext (congrArg (fun k => (⟨f, k.val⟩ : A.SegmentIndex))
          ((lift f).injective heq))
      · exact (hdistinct hfg (hlift f ⟨i, hi⟩).2.2 (hlift g ⟨j, hj⟩).2.2
          (congrArg SegmentIndex.edge heq)).elim
    · rintro ⟨⟨f, i⟩, hi⟩
      exact ⟨(hlift f ⟨i, hi⟩).1, (hlift f ⟨i, hi⟩).2.1⟩
  · intro z hz i hi
    by_contra hf
    exact hz (hprotected i.edge hf (mem_iUnion.mpr
      ⟨i.segment, openSegment_subset_segment ℝ _ _ hi⟩))
  · intro i j hij s t hs ht he
    have hz : (A.route i.edge).eval i.segment s ∈ K := by
      by_cases hi : i.edge = e
      · exact he ▸ hprotected j.edge (hij.symm.trans_eq hi) ((A.route j.edge).at_mem_support _ ht)
      · exact hprotected i.edge hi ((A.route i.edge).at_mem_support _ hs)
    obtain ⟨a, u, hu, ha, hsu, hsa⟩ := hvisit i.edge i.segment hs hz
    obtain ⟨b, v, hv, hb, htv, hsb⟩ := hvisit j.edge j.segment ht (he ▸ hz)
    have hab := hdistinct hij hsa hsb
    have hOld := ha.trans (he.trans hb.symm)
    rcases hD.edge_contact_cases a b hab hu hv hOld with ⟨hu', hv'⟩ | ⟨c, d, hc, hd, _⟩
    · exact .inl ⟨hsu.mpr hu', htv.mpr hv'⟩
    · have hu' := fun ho => (D.route a.edge).not_atEnd_of_mem_Ioo a.segment ho c hc
      have hv' := fun ho => (D.route b.edge).not_atEnd_of_mem_Ioo b.segment ho d hd
      refine .inr ⟨fun ho => hu' (hsu.mp ho), fun ho => hv' (htv.mp ho), ?_⟩
      obtain ⟨w, hw, hwEq⟩ := hD.shared_ends_are_vertices a b hab
        (by rw [← Icc_sdiff_Ioo_same zero_le_one]; exact ⟨hu, hu'⟩)
        (by rw [← Icc_sdiff_Ioo_same zero_le_one]; exact ⟨hv, hv'⟩) hOld
      have hretained {f : Fin H.edges.length} (hf : f ≠ e) (k : D.SegmentIndex)
          {r : ℝ} (hr : r ∈ Icc 0 1) (hk : source f k)
          (hwk : (D.route k.edge).eval k.segment r = D.vertex w) : w ∈ H.vertices := by
        simp only [source, dite_eq_right hf] at hk
        obtain ⟨tag, _, hname⟩ := hD.vertex_contacts k.edge k.segment r hr w hw hwk
        rw [hk] at hname
        exact ((hends ⟨f, hf⟩ tag).symm.trans hname) ▸ hdecl ⟨f, hf⟩ tag (hname.symm ▸ hw)
      refine ⟨w, ?_, (congrFun hvertex w).trans (hwEq.trans ha)⟩
      by_cases hi : i.edge = e
      · exact hretained (hij.symm.trans_eq hi) b hv hsb (hOld.symm.trans hwEq.symm)
      · exact hretained hi a hu hsa hwEq.symm
  · intro f
    by_cases hf : f = e
    · subst f
      exact hq.points_injective
    · rw [hroute ⟨f, hf⟩]
      exact hD.points_injective _
  · intro f
    by_cases hf : f = e
    · subst f
      intro i t ht w hw he
      rw [hvertex] at he
      have hm : D.vertex w ∈ (A.route e).support ∩ K :=
        ⟨he ▸ (A.route e).at_mem_support i ht, hKvertex w hw⟩
      rw [hcontacts.support_eq] at hm
      obtain ⟨b, hb⟩ := hsource_vertex w hw hm.1
      have hne : (A.route e).start ≠ (A.route e).finish := fun h =>
        Fin.succ_ne_zero (Fin.last (A.route e).bends) (hq.points_injective h).symm
      refine ⟨b, hsimple.atEnd_of_eval_eq_endpoint hne i ht b ?_, hb⟩
      rwa [A.endpoint_eq, hvertex, hb]
    · rw [hroute ⟨f, hf⟩, hvertex]
      intro i t ht w hw he
      obtain ⟨b, hb, heq⟩ := hD.vertex_contacts (kept ⟨f, hf⟩) i t ht w (hV w hw) he
      exact ⟨b, hb, (hends ⟨f, hf⟩ b).symm.trans heq⟩
  · intro f
    dsimp only [segmentInterior, segmentStart, segmentFinish]
    by_cases hf : f = e
    · subst f
      exact fun i j => ⟨hq.points_avoid_open i.castSucc j, hq.points_avoid_open i.succ j⟩
    · rw [hroute ⟨f, hf⟩]
      exact fun i j => hD.endpoints_avoid_interiors ⟨kept ⟨f, hf⟩, i⟩ ⟨kept ⟨f, hf⟩, j⟩

end Cslib.Complexity.Graph.PolygonalDrawing
