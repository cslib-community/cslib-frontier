/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.DartSequenceReplacement
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.ReplaceRouteContacts
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Adding a separator edge from an alternate path

An alternate path contributes a simple marker route to a retained subgraph. Its first and
last rays give the marker directions, and its crossing parity against each retained edge
is the sum of the parities along the path.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal

private def prependRoute {G H : Graph} (D : PolygonalDrawing G)
    (edges : Fin H.edges.length ↪ Fin G.edges.length)
    (hEnds : ∀ e b, Dart.vertex (G := G) (edges e, b) = Dart.vertex (G := H) (e, b))
    (u v : ℕ) (q : Route) (hfirst : q.start = D.vertex u) (hlast : q.finish = D.vertex v) :
    PolygonalDrawing ⟨H.vertices, (u, v) :: H.edges⟩ :=
  ⟨D.vertex, Fin.cases q (fun e => D.route (edges e)), by
    intro i b
    refine Fin.cases ?_ (fun e => ?_) i
    · cases b
      · exact hfirst
      · exact hlast
    · exact (D.endpoint_eq (edges e) b).trans (congrArg D.vertex (hEnds e b))⟩

/-- Add a marker edge in place of an alternate path. The path meets the retained declarations
only at its ends, and the retained subgraph has no direct edge between the ends. The resulting
drawing retains regular contacts, marked even crossings, and the literal retained routes.
The marker is simple and has the same outgoing rays as the original first and last path darts. -/
theorem HasRegularContacts.exists_even_path_marker {G H : Graph} {D : PolygonalDrawing G}
    (hD : D.HasRegularContacts) {marked : ℕ → Prop} (heven : D.EvenCrossings marked)
    (edges : Fin H.edges.length ↪ Fin G.edges.length)
    (hEnds : ∀ e b, Dart.vertex (G := G) (edges e, b) = Dart.vertex (G := H) (e, b))
    (hdecl : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (hV : ∀ w ∈ H.vertices, w ∈ G.vertices) {n : ℕ}
    (path : Fin (n + 1) → Dart G) (hedges : Function.Injective fun i => (path i).1)
    (site : Fin (n + 1 + 1) → ℕ) (hsite : Function.Injective site)
    (hfrom : ∀ i, (path i).vertex = site i.castSucc)
    (hto : ∀ i, (path i).reverse.vertex = site i.succ)
    (hu : site 0 ∈ H.vertices) (hv : site (Fin.last (n + 1)) ∈ H.vertices)
    (haway : ∀ i, site i ∈ H.vertices → i = 0 ∨ i = Fin.last (n + 1))
    (hkeep : ∀ i e, (path i).1 ≠ edges e)
    (hno : ∀ e, (∃ b, Dart.vertex (G := H) (e, b) = site 0) →
      ∀ b, Dart.vertex (G := H) (e, b) ≠ site (Fin.last (n + 1))) :
    let J : Graph := ⟨H.vertices, (site 0, site (Fin.last (n + 1))) :: H.edges⟩
    ∃ A : PolygonalDrawing J, (∀ w ∈ J.incidenceVertices, w ∈ J.vertices) ∧
      A.vertex = D.vertex ∧
      (∀ e : Fin H.edges.length, A.route e.succ = D.route (edges e)) ∧
      (A.route 0).IsSimple ∧ A.HasRegularContacts ∧
      (∀ b : Bool, ∃ c : ℝ, 0 < c ∧ (A.route 0).germ b =
        c • (if b then D.germ (path (Fin.last n)).reverse else D.germ (path 0))) ∧
      A.EvenCrossings marked := by
  intro J
  let keep := (Finset.univ : Finset (Fin H.edges.length)).map edges
  have hk (i : Fin (n + 1)) : (path i).1 ∉ keep := by
    intro h
    obtain ⟨e, _, he⟩ := Finset.mem_map.mp h
    exact hkeep i e he.symm
  obtain ⟨q, hsimple, hq, hstart, hfinish, hgerm, hcontacts⟩ :=
    hD.exists_dartSequenceRoute_replacement path hedges site hsite hfrom hto keep hk
  have hstep (i : Fin n) : (path i.castSucc).reverse.vertex = (path i.succ).vertex :=
    (hto i.castSucc).trans ((congrArg site (Fin.ext rfl)).trans (hfrom i.succ).symm)
  obtain ⟨hpstart, hpfinish, hpfirst, hplast, hsupport, hsum⟩ :=
    D.dartSequenceRoute_spec path hstep
  let u := site 0
  let v := site (Fin.last (n + 1))
  have hfirst : q.start = D.vertex u := by
    rw [hstart, hpstart, hfrom 0, Fin.castSucc_zero]
  have hlast : q.finish = D.vertex v := by
    rw [hfinish, hpfinish, hto, Fin.succ_last]
  have hzero (b : Bool) : Dart.vertex (G := J) (0, b) = if b then v else u := by
    cases b <;> rfl
  have hsucc (e : Fin H.edges.length) (b : Bool) :
      Dart.vertex (G := J) (e.succ, b) = Dart.vertex (G := H) (e, b) := by
    rfl
  let A : PolygonalDrawing J := prependRoute D edges hEnds u v q hfirst hlast
  let K := D.vertex '' {w | w ∈ G.vertices} ∪ ⋃ f : keep, (D.route f.val).support
  have hobs (e : Fin H.edges.length) : (D.route (edges e)).support ⊆ K := by
    intro z hz
    exact .inr (Set.mem_iUnion.mpr
      ⟨⟨edges e, Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩, hz⟩)
  have hsides (i : Fin (n + 1)) (b : Bool) (hmem : Dart.vertex ((path i).1, b) ∈ H.vertices) :
      Dart.vertex ((path i).1, b) = u ∨ Dart.vertex ((path i).1, b) = v := by
    have hport {k : Fin (n + 1 + 1)} (h : Dart.vertex ((path i).1, b) = site k) :
        Dart.vertex ((path i).1, b) = u ∨ Dart.vertex ((path i).1, b) = v := by
      rcases haway k (h ▸ hmem) with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    rcases Dart.eq_or_eq_reverse_of_edge_eq (d := ((path i).1, b)) (e := path i) rfl
      with hd | hd
    · exact hport ((congrArg Dart.vertex hd).trans (hfrom i))
    · exact hport ((congrArg Dart.vertex hd).trans (hto i))
  refine ⟨A, ?_, rfl, fun _ => rfl, hsimple, ?_, ?_, ?_⟩
  · intro w hw
    change w ∈ u :: v :: H.incidenceVertices at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hu
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hv
    · exact hdecl w hw
  · obtain ⟨label, hlabel, hends⟩ := D.exists_dartSequenceRoute_segment_embedding path hstep hedges
    let retained : {f : Fin J.edges.length // f ≠ 0} ↪ Fin G.edges.length :=
      ⟨fun f => edges (f.val.pred f.property), fun i j h => by
        apply Subtype.ext
        simpa only [Fin.succ_pred] using congrArg Fin.succ (edges.injective h)⟩
    have hret (f : Fin J.edges.length) (hf : f ≠ 0) :
        A.route f = D.route (retained ⟨f, hf⟩) ∧
          ∀ b, Dart.vertex (G := G) (retained ⟨f, hf⟩, b) = Dart.vertex (G := J) (f, b) ∧
            Dart.vertex (G := J) (f, b) ∈ H.vertices := by
      rcases Fin.eq_zero_or_eq_succ f with rfl | ⟨f, rfl⟩
      · exact (hf rfl).elim
      · exact ⟨rfl, fun b => ⟨hEnds f b, RotationSystem.vertex_mem hdecl (f, b)⟩⟩
    refine hD.of_replaced_route_preserving_contacts (A := A) (e := 0) retained rfl
      (fun f => (hret f.val f.property).1) (fun f b => ((hret f.val f.property).2 b).1)
      (fun f b _ => ((hret f.val f.property).2 b).2) hV hsimple hq hcontacts
      (fun w hw => .inl ⟨w, hV w hw, rfl⟩) ?_ ?_ label ?_ hends
    · intro f hf
      rw [(hret f hf).1]
      exact hobs (f.pred hf)
    · intro w hw hp
      rw [hsupport] at hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      obtain ⟨j, t, ht, he⟩ := ((D.route (path i).1).mem_support_iff _).mp hi
      obtain ⟨b, _, heq⟩ := hD.vertex_contacts _ j t ht w (hV w hw) he
      rcases hsides i b (heq.symm ▸ hw) with he | he
      · exact ⟨false, (hzero false).trans (he.symm.trans heq)⟩
      · exact ⟨true, (hzero true).trans (he.symm.trans heq)⟩
    · intro k f
      obtain ⟨i, hi⟩ := hlabel k
      rw [hi]
      exact hkeep i (f.val.pred f.property)
  · intro b
    obtain ⟨c, hc, he⟩ := hgerm b
    cases b
    · exact ⟨c, hc, he.trans (congrArg (c • ·) hpfirst)⟩
    · exact ⟨c, hc, he.trans (congrArg (c • ·) hplast)⟩
  have hmarker (e : Fin H.edges.length)
      (hc : (∀ b c, Dart.vertex (G := J) (0, b) ≠ Dart.vertex (G := J) (e.succ, c)) ∨
        ∃ b c, Dart.vertex (G := J) (0, b) = Dart.vertex (G := J) (e.succ, c) ∧
          marked (Dart.vertex (G := J) (0, b))) :
      q.intersectionParity (D.route (edges e)) = false := by
    rw [hcontacts.parity_eq _ (hobs e), hsum]
    suffices hterms : ∀ i, (D.route (path i).1).intersectionParity (D.route (edges e)) = false by
      simp only [hterms, ← Bool.zero_eq_false, Finset.sum_const_zero]
    intro i
    apply heven _ _ (hkeep i e)
    by_cases hall : ∀ t c, Dart.vertex ((path i).1, t) ≠ Dart.vertex (edges e, c)
    · exact Or.inl hall
    push Not at hall
    obtain ⟨t, c, he⟩ := hall
    have hw := he.trans (hEnds e c)
    have hboundary := hsides i t (hw.symm ▸ RotationSystem.vertex_mem hdecl (e, c))
    rcases hc with hind | ⟨b, d, hbd, hm⟩
    · rcases hboundary with hau | hav
      · exact (hind false c (hau.symm.trans (hw.trans (hsucc e c).symm))).elim
      · exact (hind true c (hav.symm.trans (hw.trans (hsucc e c).symm))).elim
    · right
      refine ⟨t, c, he, ?_⟩
      have hside := hbd.trans (hsucc e d)
      rcases hboundary with hau | hav <;> cases b
      · exact hau.symm ▸ hm
      · exact (hno e ⟨c, hw.symm.trans hau⟩ d hside.symm).elim
      · exact (hno e ⟨d, hside.symm⟩ c (hw.symm.trans hav)).elim
      · exact hav.symm ▸ hm
  intro e f hef hpair
  rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ f with rfl | ⟨j, rfl⟩
  · exact (hef rfl).elim
  · exact hmarker j hpair
  · change (D.route (edges i)).intersectionParity q = false
    rw [Route.intersectionParity_symm]
    apply hmarker
    rcases hpair with hi | ⟨b, c, he, hm⟩
    · exact Or.inl fun c b he => hi b c he.symm
    · exact Or.inr ⟨c, b, he.symm, he ▸ hm⟩
  · apply heven _ _ (edges.injective.ne (fun h => hef (congrArg Fin.succ h)))
    simpa only [hsucc, ← hEnds] using hpair

end Cslib.Complexity.Graph.PolygonalDrawing
