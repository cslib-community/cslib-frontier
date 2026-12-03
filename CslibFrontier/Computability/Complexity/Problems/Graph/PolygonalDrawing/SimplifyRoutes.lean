/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RegularContacts
public import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.DartSequenceReplacement
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Geometry.Polygonal.RouteInterior
import Mathlib.Data.Fin.VecNotation

/-!
# Simplifying all routes in a regular polygonal drawing

Apply the simple path replacement to one edge at a time, protecting all
declared vertices and all other routes. The drawing retains regular contacts,
outgoing directions, and the parity between each pair of distinct edges.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Polygonal Set

private abbrev RouteThrough (p : Route) (w : ℂ) :=
  {i : Fin p.segments // w ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ)}

private theorem HasRegularContacts.exists_replace_simple_route {G : Graph}
    {D : PolygonalDrawing G} (hD : D.HasRegularContacts) (e : Fin G.edges.length) :
    ∃ E : PolygonalDrawing G, E.vertex = D.vertex ∧ E.HasRegularContacts ∧
      (E.route e).IsSimple ∧ (∀ f, f ≠ e → E.route f = D.route f) ∧
      (∀ b, ∃ c : ℝ, 0 < c ∧ (E.route e).germ b = c • (D.route e).germ b) ∧
      ∀ f g, f ≠ g → (E.route f).intersectionParity (E.route g) =
        (D.route f).intersectionParity (D.route g) := by
  classical
  let path : Fin 1 → Dart G := fun _ => (e, false)
  let site : Fin 2 → ℕ := ![Dart.vertex (G := G) (e, false), Dart.vertex (G := G) (e, true)]
  have hsite : Function.Injective site := by
    have hne : Dart.vertex (G := G) (e, true) ≠ Dart.vertex (e, false) :=
      hD.reverse_vertex_ne (e, false)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [site, hne, Ne.symm hne]
  let keep := Finset.univ.erase e
  let K := D.vertex '' {v | v ∈ G.vertices} ∪ ⋃ f : keep, (D.route f.val).support
  have hpath : D.dartSequenceRoute path = D.route e := by
    rw [D.dartSequenceRoute_zero]
    rfl
  obtain ⟨q, hsimple, hq, hstart, hfinish, hgerm, hcontacts⟩ :=
    hD.exists_dartSequenceRoute_replacement path (fun i j _ =>
      (Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm)
      site hsite (fun i => by rw [Fin.fin_one_eq_zero i]; rfl)
      (fun i => by rw [Fin.fin_one_eq_zero i]; rfl)
      keep (fun _ => Finset.notMem_erase e _)
  rw [hpath] at hstart hfinish hgerm hcontacts
  have hend (b : Bool) : q.endpoint b = (D.route e).endpoint b := by
    cases b
    · exact hstart
    · exact hfinish
  let E : PolygonalDrawing G := {
    vertex := D.vertex
    route := Function.update D.route e q
    endpoint_eq := by
      intro f b
      by_cases hf : f = e
      · subst f
        rw [Function.update_self, hend, D.endpoint_eq]
      · rw [Function.update_of_ne hf, D.endpoint_eq] }
  have he : E.route e = q := Function.update_self e q D.route
  have hold (f : Fin G.edges.length) (hf : f ≠ e) : E.route f = D.route f :=
    Function.update_of_ne hf q D.route
  have hprotected (f : Fin G.edges.length) (hf : f ≠ e) : (D.route f).support ⊆ K :=
    fun z hz => Or.inr (mem_iUnion.mpr ⟨⟨f, Finset.mem_erase.mpr ⟨hf, Finset.mem_univ _⟩⟩, hz⟩)
  have hvisit (f : Fin G.edges.length) :
      ∀ (i : Fin (E.route f).segments) {t : ℝ}, t ∈ Icc 0 1 → (E.route f).eval i t ∈ K →
        ∃ (j : Fin (D.route f).segments) (u : ℝ), u ∈ Icc 0 1 ∧
          (D.route f).eval j u = (E.route f).eval i t ∧ (t ∈ Ioo 0 1 ↔ u ∈ Ioo 0 1) := by
    by_cases hf : f = e
    · subst f
      rw [he]
      exact hcontacts.visits
    · rw [hold f hf]
      exact fun i t ht _ => ⟨i, t, ht, rfl, Iff.rfl⟩
  have hpair (i j : E.SegmentIndex) (hij : i.1 ≠ j.1) {s t : ℝ}
      (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
      (h : (E.route i.1).eval i.2 s = (E.route j.1).eval j.2 t) :
      (s ∈ Ioo 0 1 ∧ t ∈ Ioo 0 1) ∨
        (s ∉ Ioo 0 1 ∧ t ∉ Ioo 0 1 ∧
          (E.route i.1).eval i.2 s ∈ E.vertex '' {v | v ∈ G.vertices}) := by
    have hw : (E.route i.1).eval i.2 s ∈ K := by
      by_cases hi : i.1 = e
      · rw [h]
        have hj := hij.symm.trans_eq hi
        exact hprotected j.1 hj (hold j.1 hj ▸ (E.route j.1).at_mem_support j.2 ht)
      · exact hprotected i.1 hi (hold i.1 hi ▸ (E.route i.1).at_mem_support i.2 hs)
    obtain ⟨a, u, hu, ha, hsu⟩ := hvisit i.1 i.2 hs hw
    obtain ⟨b, v, hv, hb, htv⟩ := hvisit j.1 j.2 ht (h ▸ hw)
    have hOld := ha.trans (h.trans hb.symm)
    rcases hD.edge_contact_cases ⟨i.1, a⟩ ⟨j.1, b⟩ hij hu hv hOld with
      ⟨hu', hv'⟩ | ⟨_, _, haEnd, hbEnd, _⟩
    · exact Or.inl ⟨hsu.mpr hu', htv.mpr hv'⟩
    · have hu' : u ∉ Ioo 0 1 := fun hi => (D.route i.1).not_atEnd_of_mem_Ioo a hi _ haEnd
      have hv' : v ∉ Ioo 0 1 := fun hi => (D.route j.1).not_atEnd_of_mem_Ioo b hi _ hbEnd
      refine Or.inr ⟨fun hs' => hu' (hsu.mp hs'), fun ht' => hv' (htv.mp ht'), ?_⟩
      rw [← ha]
      exact hD.shared_ends_are_vertices ⟨i.1, a⟩ ⟨j.1, b⟩ hij
        (by rw [← Icc_sdiff_Ioo_same zero_le_one]; exact ⟨hu, hu'⟩)
        (by rw [← Icc_sdiff_Ioo_same zero_le_one]; exact ⟨hv, hv'⟩) hOld
  have hreg : E.HasRegularContacts := by
    refine hD.of_simple_route_and_segment_lifts (A := E) (e := e) (K := K) (he ▸ hsimple)
      ?_ ?_ hpair ?_ ?_ ?_
    · intro w hw
      have hroute (f : Fin G.edges.length) :
          ∃ g : RouteThrough (E.route f) w ↪ RouteThrough (D.route f) w,
            ∀ i, E.segmentLine ⟨f, i.val⟩ = D.segmentLine ⟨f, (g i).val⟩ := by
        dsimp only [segmentLine, segmentStart, segmentFinish]
        by_cases hf : f = e
        · subst f
          rw [he]
          exact hcontacts.open_segments w hw
        · rw [hold f hf]
          exact ⟨Function.Embedding.refl _, fun _ => rfl⟩
      choose g hg using hroute
      let forget : ((f : Fin G.edges.length) × RouteThrough (D.route f) w) ↪ D.SegmentIndex :=
        (Function.Embedding.refl _).sigmaMap fun _ => Function.Embedding.subtype _
      let lift := ((Function.Embedding.refl _).sigmaMap g).trans forget
      refine ⟨⟨fun i => lift ⟨i.val.1, ⟨i.val.2, i.property⟩⟩, fun i j hij =>
        Subtype.ext (congrArg (fun k => (⟨k.1, k.2.val⟩ : E.SegmentIndex)) (lift.injective hij))⟩,
        ?_⟩
      rintro ⟨⟨f, i⟩, hi⟩
      exact ⟨(g f ⟨i, hi⟩).property, hg f ⟨i, hi⟩⟩
    · intro w hw i hi
      by_contra hf
      apply hw
      apply hprotected i.1 hf
      rw [← hold i.1 hf]
      exact mem_iUnion.mpr ⟨i.2, openSegment_subset_segment ℝ _ _ hi⟩
    · intro f
      by_cases hf : f = e
      · subst f
        rw [he]
        exact hq.points_injective
      · rw [hold f hf]
        exact hD.points_injective f
    · intro f
      by_cases hf : f = e
      · subst f
        rw [he]
        intro i t ht v hv h
        obtain ⟨j, u, hu, huEq, _⟩ := hcontacts.visits i ht
          (h.symm ▸ Or.inl ⟨v, hv, rfl⟩ : q.eval i t ∈ K)
        obtain ⟨b, _, hb⟩ := hD.vertex_contacts e j u hu v hv (huEq.trans h)
        have hne : q.start ≠ q.finish := fun h =>
          Fin.succ_ne_zero (Fin.last q.bends) (hq.points_injective h).symm
        refine ⟨b, hsimple.atEnd_of_eval_eq_endpoint hne i ht b ?_, hb⟩
        rwa [hend, D.endpoint_eq, hb]
      · rw [hold f hf]
        exact hD.vertex_contacts f
    · intro f
      dsimp only [segmentInterior, segmentStart, segmentFinish]
      by_cases hf : f = e
      · subst f
        rw [he]
        exact fun i j => ⟨hq.points_avoid_open i.castSucc j, hq.points_avoid_open i.succ j⟩
      · rw [hold f hf]
        exact fun i j => hD.endpoints_avoid_interiors ⟨f, i⟩ ⟨f, j⟩
  refine ⟨E, rfl, hreg, he ▸ hsimple, hold, he ▸ hgerm, ?_⟩
  intro f g hfg
  by_cases hf : f = e
  · subst f
    rw [he, hold g hfg.symm]
    exact hcontacts.parity_eq _ (hprotected g hfg.symm)
  by_cases hg : g = e
  · subst g
    rw [he, hold f hf, Route.intersectionParity_symm (D.route f) q,
      hcontacts.parity_eq _ (hprotected f hf), Route.intersectionParity_symm]
  rw [hold f hf, hold g hg]

/-- Simplify the routes of a regular drawing while retaining vertex coordinates, outgoing
directions, and crossing parity between distinct edges. Already simple routes stay fixed. -/
theorem HasRegularContacts.exists_simple_routes {G : Graph} {D : PolygonalDrawing G}
    (hD : D.HasRegularContacts) :
    ∃ E : PolygonalDrawing G, E.vertex = D.vertex ∧ E.HasRegularContacts ∧
      (∀ e, (E.route e).IsSimple) ∧
      (∀ e, (D.route e).IsSimple → E.route e = D.route e) ∧
      (∀ e b, ∃ c : ℝ, 0 < c ∧ (E.route e).germ b = c • (D.route e).germ b) ∧
      ∀ e f, e ≠ f → (E.route e).intersectionParity (E.route f) =
        (D.route e).intersectionParity (D.route f) := by
  classical
  have h (S : Finset (Fin G.edges.length)) :
      ∃ E : PolygonalDrawing G, E.vertex = D.vertex ∧ E.HasRegularContacts ∧
        (∀ e ∈ S, (E.route e).IsSimple) ∧
        (∀ e, (D.route e).IsSimple → E.route e = D.route e) ∧
        (∀ e b, ∃ c : ℝ, 0 < c ∧ (E.route e).germ b = c • (D.route e).germ b) ∧
        ∀ e f, e ≠ f → (E.route e).intersectionParity (E.route f) =
          (D.route e).intersectionParity (D.route f) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨D, rfl, hD, by simp, fun _ _ => rfl,
        fun e b => ⟨1, zero_lt_one, (one_smul ℝ ((D.route e).germ b)).symm⟩, fun _ _ _ => rfl⟩
    | @insert e S _ ih =>
      obtain ⟨E, hE, hreg, hs, hkeep, hgerm, hparity⟩ := ih
      by_cases he : (E.route e).IsSimple
      · exact ⟨E, hE, hreg, fun f hf => (Finset.mem_insert.mp hf).elim
          (fun h => h.symm ▸ he) (hs f), hkeep, hgerm, hparity⟩
      obtain ⟨F, hF, hreg', hs', hkeep', hgerm', hparity'⟩ := hreg.exists_replace_simple_route e
      refine ⟨F, hF.trans hE, hreg', ?_, ?_, ?_, fun f g hfg =>
        (hparity' f g hfg).trans (hparity f g hfg)⟩
      · intro f hf
        by_cases hfe : f = e
        · exact hfe.symm ▸ hs'
        · rw [hkeep' f hfe]
          exact hs f ((Finset.mem_insert.mp hf).resolve_left hfe)
      · intro f hf
        have hfe : f ≠ e := fun h => he (h ▸ (hkeep f hf).symm ▸ hf)
        exact (hkeep' f hfe).trans (hkeep f hf)
      · intro f b
        obtain ⟨c, hc, hcg⟩ := hgerm f b
        by_cases hf : f = e
        · subst f
          obtain ⟨d, hd, hdg⟩ := hgerm' b
          exact ⟨d * c, mul_pos hd hc, by rw [hdg, hcg, smul_smul]⟩
        · exact ⟨c, hc, by rw [hkeep' f hf, hcg]⟩
  obtain ⟨E, hE, hreg, hs, hkeep, hgerm, hparity⟩ := h Finset.univ
  exact ⟨E, hE, hreg, fun e => hs e (Finset.mem_univ _), hkeep, hgerm, hparity⟩

end Cslib.Complexity.Graph.PolygonalDrawing
