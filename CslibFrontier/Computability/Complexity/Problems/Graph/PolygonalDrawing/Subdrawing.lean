/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.IntersectionParity
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RegularContacts
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ComponentRestriction
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Basic
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CutInterval
import Mathlib.Logic.Embedding.Basic

/-!
# Regular contacts of polygonal subdrawings

`PolygonalDrawing.subdrawing` retains literal routes at selected indexed edges.
`HasRegularContacts.subdrawing` shows that
regular contacts persist when selecting actual edge occurrences and identifying declared
vertex names with distinct source names. Each resulting segment is a literal source segment.
`EvenCrossings.of_route_restriction` carries even crossings and vertex marks to those routes.
This allows components of a cut graph to reuse the routes of the original drawing
in [issue #3091](https://github.com/cslib-community/cslib-frontier/issues/3091).
`Cslib.Complexity.Graph.PolygonalDrawing.HasRegularContacts.exists_component_subdrawing`
applies both restrictions when the two copies of the cut vertex lie in different components.
`Realizes.of_cutInterval_subdrawing` carries the clockwise rotation to such a component.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open RotationCertificate

/-- Keep the literal routes of selected edge occurrences, reading each target vertex at
its corresponding source label. The endpoint compatibility retains the original end tags. -/
@[expose] def subdrawing {G H : Graph} (D : PolygonalDrawing G)
    (edges : Fin H.edges.length ↪ Fin G.edges.length)
    (label : ℕ → ℕ)
    (hEnds : ∀ i b, Dart.vertex (G := G) (edges i, b) = label (Dart.vertex (G := H) (i, b))) :
    PolygonalDrawing H where
  vertex := D.vertex ∘ label
  route i := D.route (edges i)
  endpoint_eq i b := (D.endpoint_eq (edges i) b).trans (congrArg D.vertex (hEnds i b))

/-- A subdrawing inherits regular contacts when its declared vertex labels inject into
the source declarations and every selected endpoint is declared in the subgraph. -/
theorem HasRegularContacts.subdrawing {G H : Graph} {D : PolygonalDrawing G}
    (hD : D.HasRegularContacts) (edges : Fin H.edges.length ↪ Fin G.edges.length) (label : ℕ → ℕ)
    (hEnds : ∀ i b, Dart.vertex (G := G) (edges i, b) = label (Dart.vertex (G := H) (i, b)))
    (hdecl : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (hlabel : Set.MapsTo label {v | v ∈ H.vertices} {v | v ∈ G.vertices})
    (hinj : Set.InjOn label {v | v ∈ H.vertices}) :
    (D.subdrawing edges label hEnds).HasRegularContacts := by
  let A := D.subdrawing edges label hEnds
  let seg : A.SegmentIndex ↪ D.SegmentIndex := ⟨fun s => ⟨edges s.edge, s.segment⟩, fun _ _ h =>
    SegmentIndex.ext (edges.injective (congrArg (·.edge) h)) (congrArg (·.segment.val) h)⟩
  refine ⟨fun i => hD.points_injective (edges i),
    fun i j s hs v hv he =>
      let ⟨b, hb, hvb⟩ := hD.vertex_contacts (edges i) j s hs (label v) (hlabel hv) he
      ⟨b, hb, hinj (RotationSystem.vertex_mem hdecl (i, b)) hv ((hEnds i b).symm.trans hvb)⟩,
    fun i j => hD.endpoints_avoid_interiors (seg i) (seg j),
    fun i j hij z hzi hzj =>
      hD.lines_ne_at_intersections (seg i) (seg j) (seg.injective.ne hij) z hzi hzj,
    fun k z h => hD.no_open_triple (k.trans seg) z h, fun i j hij s t hs ht he => ?_⟩
  obtain ⟨v, hv, hvEq⟩ := hD.shared_ends_are_vertices (seg i) (seg j)
    (edges.injective.ne hij) hs ht he
  obtain ⟨b, _, hvb⟩ := hD.vertex_contacts (edges i.edge) i.segment s
    (Set.pair_subset_iff.mpr ⟨Set.left_mem_Icc.mpr zero_le_one,
      Set.right_mem_Icc.mpr zero_le_one⟩ hs) v hv hvEq.symm
  exact ⟨Dart.vertex (G := H) (i.edge, b), RotationSystem.vertex_mem hdecl (i.edge, b),
    (congrArg D.vertex (hEnds i.edge b).symm).trans ((congrArg D.vertex hvb).trans hvEq)⟩

/-- Selecting literal routes transports even crossings and the marked vertices. Injectivity
on the retained vertex labels ensures that two independent edges remain independent in the
source graph. -/
theorem EvenCrossings.of_route_restriction {G H : Graph} {D : PolygonalDrawing G}
    {A : PolygonalDrawing H} {marked : ℕ → Prop} (hD : D.EvenCrossings marked)
    (edges : Fin H.edges.length ↪ Fin G.edges.length) (label : ℕ → ℕ)
    (hEnds : ∀ i b, Dart.vertex (G := G) (edges i, b) = label (Dart.vertex (G := H) (i, b)))
    (hdecl : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (hinj : Set.InjOn label {v | v ∈ H.vertices}) (hroute : ∀ i, A.route i = D.route (edges i)) :
    A.EvenCrossings (marked ∘ label) := by
  intro i j hij hpair
  rw [hroute i, hroute j]
  apply hD (edges i) (edges j) (edges.injective.ne hij)
  rcases hpair with h | ⟨b, c, he, hm⟩
  · exact .inl fun b c he => h b c (hinj (RotationSystem.vertex_mem hdecl (i, b))
      (RotationSystem.vertex_mem hdecl (j, c)) (by rwa [← hEnds i b, ← hEnds j c]))
  · exact .inr ⟨b, c, by rw [hEnds i b, hEnds j c, he], by rwa [hEnds i b]⟩

/-- A component of a split graph inherits the source routes and vertex points when identifying
the two split labels recovers their original incidences and the labels are in different
components. Both component drawings can reuse one original vertex point. Marked even
crossings are inherited by pulling the marks back along the vertex labels. -/
theorem HasRegularContacts.exists_component_subdrawing {G H : Graph} {D : PolygonalDrawing G}
    (hD : D.HasRegularContacts) (edges : Fin H.edges.length ↪ Fin G.edges.length)
    (w v : ℕ) (hv : v ∈ G.vertices) (hsep : ¬SameComponent H w v)
    (hdecl : ∀ u ∈ H.incidenceVertices, u ∈ H.vertices)
    (hvertices : ∀ u ∈ H.vertices, u = w ∨ u ∈ G.vertices)
    (hEnds : ∀ i b, Dart.vertex (G := G) (edges i, b) =
      Function.update id w v (Dart.vertex (G := H) (i, b))) (root : ℕ) :
    ∃ A : PolygonalDrawing (H.componentGraph root), A.HasRegularContacts ∧
      (∀ i, A.route i = D.route (edges (H.componentEdgeEquiv root i).val)) ∧
      A.vertex = D.vertex ∘ Function.update id w v ∧
      Set.MapsTo (Function.update id w v) {u | u ∈ (H.componentGraph root).vertices}
        {u | u ∈ G.vertices} ∧
      Set.InjOn (Function.update id w v) {u | u ∈ (H.componentGraph root).vertices} ∧
      (∀ marked, D.EvenCrossings marked → A.EvenCrossings (marked ∘ Function.update id w v)) := by
  let K := H.componentGraph root
  let label := Function.update id w v
  let e : Fin K.edges.length ↪ Fin G.edges.length :=
    (H.componentEdgeEquiv root).toEmbedding.trans ((Function.Embedding.subtype _).trans edges)
  have hcoord (i : Fin K.edges.length) (b : Bool) :
      Dart.vertex (G := G) (e i, b) = label (Dart.vertex (G := K) (i, b)) := by
    rw [H.vertex_componentEdgeEquiv root i b]
    exact hEnds _ _
  have hmem {u : ℕ} (hu : u ∈ K.vertices) : u ∈ H.vertices ∧ SameComponent H root u := by
    simpa only [K, H.mem_componentGraph_vertices, Graph.componentVertexSet, Finset.mem_filter,
      List.mem_toFinset] using hu
  have hmap : Set.MapsTo label {u | u ∈ K.vertices} {u | u ∈ G.vertices} := fun u hu => by
    by_cases huw : u = w
    · simpa only [Set.mem_ofPred_eq, label, huw, Function.update_self] using hv
    · simpa only [Set.mem_ofPred_eq, label, Function.update_of_ne huw, id_eq] using
        (hvertices u (hmem hu).1).resolve_left huw
  have hinj : Set.InjOn label {u | u ∈ K.vertices} := fun a ha b hb he => by
    by_cases haw : a = w <;> by_cases hbw : b = w
    · exact haw.trans hbw.symm
    · have hvb : v = b := by
        simpa only [label, haw, Function.update_self, Function.update_of_ne hbw, id_eq] using he
      have hsc := (hmem ha).2.symm.trans (hmem hb).2
      rw [haw, ← hvb] at hsc
      exact (hsep hsc).elim
    · have hav : a = v := by
        simpa only [label, hbw, Function.update_self, Function.update_of_ne haw, id_eq] using he
      have hsc := (hmem hb).2.symm.trans (hmem ha).2
      rw [hbw, hav] at hsc
      exact (hsep hsc).elim
    · simpa only [label, Function.update_of_ne haw, Function.update_of_ne hbw, id_eq] using he
  have hKdecl := H.componentGraph_endpoints_declared root hdecl
  exact ⟨D.subdrawing e label hcoord, hD.subdrawing e label hcoord hKdecl hmap hinj,
    fun _ => rfl, rfl, hmap, hinj, fun _ hm =>
      hm.of_route_restriction e label hcoord hKdecl hinj (fun _ => rfl)⟩

private theorem Realizes.of_germ_restriction {G H : Graph} {D : PolygonalDrawing G}
    {A : PolygonalDrawing H} {r : RotationSystem G} {s : RotationSystem H}
    (hD : D.Realizes r) (e : Dart H ↪ Dart G)
    (hvertex : ∀ p q, p.vertex = q.vertex → (e p).vertex = (e q).vertex)
    (hgerm : ∀ d, A.germ d = D.germ (e d))
    (horder : ∀ p q t, p.vertex = q.vertex → q.vertex = t.vertex → p ≠ q → q ≠ t → p ≠ t →
      (e q ∈ r.rotationInterval (e p) (e t) ↔ q ∈ s.rotationInterval p t)) : A.Realizes s := by
  have hdir (d : Dart H) : A.direction d = D.direction (e d) :=
    congrArg (fun z : ℂ => (z.arg : Real.Angle)) (hgerm d)
  refine ⟨fun d => (hgerm d).symm ▸ hD.nonzero _, fun p q hpq heq => ?_,
    fun p q t hpq hqt hnepq hneqt hnept => ?_⟩
  · apply e.injective (hD.directions_injective _ _ (hvertex p q hpq) ?_)
    rwa [← hdir, ← hdir]
  · rw [hdir, hdir, hdir]
    exact (hD.clockwise _ _ _ (hvertex p q hpq) (hvertex q t hqt)
      (e.injective.ne hnepq) (e.injective.ne hneqt) (e.injective.ne hnept)).trans
      (horder p q t hpq hqt hnepq hneqt hnept)

/-- A drawing using the literal routes of one component realizes the restricted rotation
of the original drawing. -/
theorem Realizes.of_component_subdrawing {G : Graph} {D : PolygonalDrawing G}
    {r : RotationSystem G} (hD : D.Realizes r) (root : ℕ)
    (hdecl : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices)
    {A : PolygonalDrawing (G.componentGraph root)}
    (hroute : ∀ i, A.route i = D.route (G.componentEdgeEquiv root i).val) :
    A.Realizes (r.component root hdecl) := by
  let sub : Dart (G.componentGraph root) ↪ Dart G :=
    (G.componentDartEquiv root hdecl).toEmbedding.trans (Function.Embedding.subtype _)
  have hvertex (d : Dart (G.componentGraph root)) : (sub d).vertex = d.vertex :=
    G.vertex_componentDartEquiv root hdecl d
  have hcoord (d : Dart (G.componentGraph root)) :
      sub d = ((G.componentEdgeEquiv root d.1).val, d.2) := G.val_componentDartEquiv root hdecl d
  refine hD.of_germ_restriction sub (fun p q hpq => ?_) (fun d => ?_) (fun p q t _ _ _ _ _ => ?_)
  · rw [hvertex, hvertex, hpq]
  · simpa only [germ, hcoord] using congrArg (fun route => route.germ d.2) (hroute d.1)
  · exact (r.component root hdecl).mem_rotationInterval_iff_of_semiconj r sub
      (r.componentDartEquiv_rotate root hdecl) p q t

/-- Literal source routes on a component of an interval cut realize the restricted cut
rotation. The split may relabel endpoints, provided the labels map back to the original
endpoints of the retained indexed routes. -/
theorem Realizes.of_cutInterval_subdrawing {G H : Graph} {D : PolygonalDrawing G}
    {r : RotationSystem G} (hD : D.Realizes r) (s : RotationSystem H)
    (E : Fin G.edges.length ≃ Fin H.edges.length) (a b : Dart G) (hab : a.vertex = b.vertex)
    (hproper : r.rotate b ≠ a)
    (hcut : s.rotate = (E.prodCongr (Equiv.refl Bool)).permCongr
      (r.rotate * Equiv.swap b (r.rotate.symm a)))
    (root : ℕ) (hdecl : ∀ u ∈ H.incidenceVertices, u ∈ H.vertices)
    (label : ℕ → ℕ)
    (hEnds : ∀ i c, Dart.vertex (G := G) (E.symm i, c) = label (Dart.vertex (G := H) (i, c)))
    {A : PolygonalDrawing (H.componentGraph root)}
    (hroute : ∀ i, A.route i = D.route (E.symm (H.componentEdgeEquiv root i).val)) :
    A.Realizes (s.component root hdecl) := by
  let e : Dart G ≃ Dart H := E.prodCongr (Equiv.refl Bool)
  let sub : Dart (H.componentGraph root) ↪ Dart H :=
    (H.componentDartEquiv root hdecl).toEmbedding.trans (Function.Embedding.subtype _)
  let step := s.component root hdecl
  have hcutStep : Function.Semiconj e (r.rotate * Equiv.swap b (r.rotate.symm a) :
      Equiv.Perm (Dart G)) s.rotate := by
    intro d
    rw [hcut]
    change _ = e.permCongr _ (e d)
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
  have hsubStep : Function.Semiconj sub step.rotate s.rotate :=
    s.componentDartEquiv_rotate root hdecl
  have hsubVertex (d : Dart (H.componentGraph root)) : (sub d).vertex = d.vertex :=
    H.vertex_componentDartEquiv root hdecl d
  have hcoord (d : Dart (H.componentGraph root)) :
      e.symm (sub d) = (E.symm (H.componentEdgeEquiv root d.1).val, d.2) := by
    change e.symm (H.componentDartEquiv root hdecl d).val = _
    rw [H.val_componentDartEquiv]
    rfl
  have hvertex (d : Dart (H.componentGraph root)) :
      (e.symm (sub d)).vertex = label d.vertex := by
    rw [hcoord, hEnds, H.vertex_componentEdgeEquiv]
  have hgerm (d : Dart (H.componentGraph root)) : A.germ d = D.germ (e.symm (sub d)) := by
    simpa only [germ, hcoord] using congrArg (fun route => route.germ d.2) (hroute d.1)
  let orig := sub.trans e.symm.toEmbedding
  refine hD.of_germ_restriction orig (fun p q hpq => ?_) hgerm ?_
  · change (e.symm (sub p)).vertex = (e.symm (sub q)).vertex
    rw [hvertex, hvertex, hpq]
  · intro p q t hpq hqt hnepq hneqt hnept
    have subEq {p q : Dart (H.componentGraph root)} (he : p.vertex = q.vertex) :
        (e (orig p)).vertex = (e (orig q)).vertex := by
      change (e (e.symm (sub p))).vertex = (e (e.symm (sub q))).vertex
      rw [e.apply_symm_apply, e.apply_symm_apply, hsubVertex, hsubVertex, he]
    have horder := r.mem_rotationInterval_iff_of_cutInterval s e.toEmbedding a b hab hproper
      hcutStep (orig p) (orig q) (orig t) (subEq hpq) (subEq (hpq.trans hqt))
      (orig.injective.ne hnepq) (orig.injective.ne hneqt) (orig.injective.ne hnept)
    change e (e.symm (sub q)) ∈ s.rotationInterval (e (e.symm (sub p))) (e (e.symm (sub t))) ↔
      _ at horder
    simp only [e.apply_symm_apply] at horder
    exact horder.symm.trans (step.mem_rotationInterval_iff_of_semiconj s sub hsubStep p q t)

end Cslib.Complexity.Graph.PolygonalDrawing
