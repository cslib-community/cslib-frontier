/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI, Dave Golland, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RegularContacts
public import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity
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
replacement with distinct ends. The protected set covers the retained routes and target
vertices. The source segments belong to omitted edges, and any target vertex on the
source route must be an endpoint of the replacement edge. Segment labels need not be
injective: simplicity gives at most one replacement segment interior through a point.
The helper uses the contact data in `PreservesContactsOn`; callers also use the same
certificate's parity field to preserve crossing parity. -/
theorem HasRegularContacts.of_replaced_route_preserving_contacts {G H : Graph}
    {D : PolygonalDrawing G} {A : PolygonalDrawing H} (hD : D.HasRegularContacts)
    {e : Fin H.edges.length} (kept : {f : Fin H.edges.length // f ≠ e} ↪ Fin G.edges.length)
    (hvertex : ∀ w ∈ H.vertices, A.vertex w = D.vertex w)
    (hroute : ∀ f, A.route f.val = D.route (kept f))
    (hdecl : ∀ f b, Dart.vertex (G := G) (kept f, b) ∈ G.vertices →
      Dart.vertex (G := H) (f.val, b) ∈ H.vertices)
    (hV : ∀ v ∈ H.vertices, v ∈ G.vertices)
    (hsimple : (A.route e).IsSimple) (hne : (A.route e).start ≠ (A.route e).finish)
    {p : Route} {K : Set ℂ} (hcontacts : p.PreservesContactsOn (A.route e) K)
    (hKvertex : ∀ v ∈ H.vertices, D.vertex v ∈ K)
    (hKroute : ∀ f, (D.route (kept f)).support ⊆ K)
    (hsource_vertex : ∀ v ∈ H.vertices, D.vertex v ∈ p.support →
      ∃ b, Dart.vertex (G := H) (e, b) = v)
    (label : Fin p.segments → D.SegmentIndex)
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
  have hsourceLabel (k : Fin p.segments) : source e (label k) := by
    simp only [source, dite_eq_left rfl, mem_range_self]
  have hsourceKept (f : Fin H.edges.length) (hf : f ≠ e)
      (i : Fin (D.route (kept ⟨f, hf⟩)).segments) :
      source f ⟨kept ⟨f, hf⟩, i⟩ := by
    simp only [source, dite_eq_right hf]
  have hretained {f : Fin H.edges.length} (hf : f ≠ e) (k : D.SegmentIndex) (hk : source f k)
      {t : ℝ} (ht : t ∈ Icc 0 1) {w : ℕ} (hw : w ∈ G.vertices)
      (he : (D.route k.edge).eval k.segment t = D.vertex w) :
      w ∈ H.vertices ∧
        ∃ b, (D.route k.edge).AtEnd k.segment t b ∧ Dart.vertex (G := H) (f, b) = w := by
    obtain ⟨g, i⟩ := k
    simp only [source, dite_eq_right hf] at hk
    subst g
    let r := D.route (kept ⟨f, hf⟩)
    obtain ⟨b, hb, hname⟩ := hD.vertex_contacts _ i t ht w hw he
    have hm := hdecl ⟨f, hf⟩ b (hname.symm ▸ hw)
    have he' : r.eval i t = D.vertex (Dart.vertex (G := H) (f, b)) := by
      rw [r.at_eq_endpoint i ht b hb, show r = A.route f from (hroute ⟨f, hf⟩).symm,
        A.endpoint_eq, hvertex _ hm]
    obtain ⟨c, hc, hname'⟩ := hD.vertex_contacts _ i t ht _ (hV _ hm) he'
    have htag : c = b := by
      have hh := hc.symm.trans hb
      cases c <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hh ⊢ <;>
        linarith [show 0 < (r.segments : ℝ) by positivity]
    subst c
    exact ⟨(hname'.symm.trans hname) ▸ hm, b, hb, hname'.symm.trans hname⟩
  have hopen (i j : Fin (A.route e).segments) {s : ℝ} (hs : s ∈ Icc 0 1)
      (hj : (A.route e).eval i s ∈ A.segmentInterior ⟨e, j⟩) : j = i ∧ s ∈ Ioo 0 1 := by
    obtain ⟨t, ht, he⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hj
    obtain ⟨hij, hts⟩ := hsimple.index_time_eq_of_eval_eq_of_mem_Ioo j i ht hs he
    exact ⟨hij, hts ▸ ht⟩
  have hlabelInterior (k : Fin p.segments) :
      openSegment ℝ (p.point k.castSucc) (p.point k.succ) = D.segmentInterior (label k) ∧
      affineSpan ℝ ({p.point k.castSucc, p.point k.succ} : Set ℂ) = D.segmentLine (label k) := by
    rcases hlabel_ends k with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨by rw [ha, hb], by rw [ha, hb]⟩
    · exact ⟨by rw [ha, hb, openSegment_symm], by rw [ha, hb, Set.pair_comm]⟩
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
      rcases hlabel_ends k with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨label k, t, ht, ?_, ho, hsourceLabel k⟩
        change AffineMap.lineMap (D.segmentStart (label k)) (D.segmentFinish (label k)) t = _
        rwa [← ha, ← hb]
      · refine ⟨label k, 1 - t, Icc.one_sub_mem ht, ?_, ho.trans Ioo.mem_iff_one_sub_mem,
          hsourceLabel k⟩
        change AffineMap.lineMap (D.segmentStart (label k)) (D.segmentFinish (label k)) (1 - t) = _
        rwa [AffineMap.lineMap_apply_one_sub, ← ha, ← hb]
    · rw [hroute ⟨f, hf⟩]
      intro i s hs _
      exact ⟨⟨kept ⟨f, hf⟩, i⟩, s, hs, rfl, Iff.rfl, hsourceKept f hf i⟩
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
        refine ⟨⟨fun i => label (g i).val, ?_⟩, fun i => ?_⟩
        · intro i j _
          obtain ⟨s, hs, he⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset i.property
          change (A.route e).eval i.val s = z at he
          exact Subtype.ext (hopen i.val j.val (Ioo_subset_Icc_self hs)
            (by rw [he]; exact j.property)).1.symm
        obtain ⟨hseg, hline⟩ := hlabelInterior (g i).val
        exact ⟨hseg ▸ (g i).property, (hg i).trans hline, hsourceLabel (g i).val⟩
      · rw [hroute ⟨f, hf⟩]
        refine ⟨⟨fun i => ⟨kept ⟨f, hf⟩, i.val⟩, fun i j h =>
          Subtype.ext (Fin.ext (congrArg (fun k : D.SegmentIndex => k.segment.val) h))⟩,
          fun i => ⟨i.property, rfl, hsourceKept f hf i.val⟩⟩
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
      have hw' : w ∈ H.vertices := by
        by_cases hi : i.edge = e
        · exact (hretained (hij.symm.trans_eq hi) b hsb hv hw (hOld.symm.trans hwEq.symm)).1
        · exact (hretained hi a hsa hu hw hwEq.symm).1
      exact ⟨w, hw', (hvertex w hw').trans (hwEq.trans ha)⟩
  · intro f
    by_cases hf : f = e
    · subst f
      intro i j hij
      obtain ⟨k, s, hs, hi, hki⟩ := (A.route e).point_eval_position i
      obtain ⟨l, t, ht, hj, hlj⟩ := (A.route e).point_eval_position j
      have h := hsimple.position_eq_of_eval_eq hne k l hs ht (hi.trans (hij.trans hj.symm))
      exact Fin.ext (by exact_mod_cast hki.symm.trans (h.trans hlj))
    · rw [hroute ⟨f, hf⟩]
      exact hD.points_injective _
  · intro f
    by_cases hf : f = e
    · subst f
      intro i t ht w hw he
      rw [hvertex w hw] at he
      have hm : D.vertex w ∈ (A.route e).support ∩ K :=
        ⟨he ▸ (A.route e).at_mem_support i ht, hKvertex w hw⟩
      rw [hcontacts.support_eq] at hm
      obtain ⟨b, hb⟩ := hsource_vertex w hw hm.1
      refine ⟨b, hsimple.atEnd_of_eval_eq_endpoint hne i ht b ?_, hb⟩
      rwa [A.endpoint_eq, hb, hvertex w hw]
    · rw [hroute ⟨f, hf⟩]
      intro i t ht w hw he
      exact (hretained hf _ (hsourceKept f hf i) ht (hV w hw) (he.trans (hvertex w hw))).2
  · intro f
    by_cases hf : f = e
    · subst f
      intro i j
      simpa only [segmentStart, segmentFinish, Route.eval_zero, Route.eval_one] using
        And.intro (fun h => (by simp : (0 : ℝ) ∉ Ioo 0 1)
          (hopen i j (left_mem_Icc.mpr zero_le_one) h).2)
          (fun h => (by simp : (1 : ℝ) ∉ Ioo 0 1)
            (hopen i j (right_mem_Icc.mpr zero_le_one) h).2)
    · dsimp only [segmentInterior, segmentStart, segmentFinish]
      rw [hroute ⟨f, hf⟩]
      exact fun i j => hD.endpoints_avoid_interiors ⟨kept ⟨f, hf⟩, i⟩ ⟨kept ⟨f, hf⟩, j⟩

end Cslib.Complexity.Graph.PolygonalDrawing
