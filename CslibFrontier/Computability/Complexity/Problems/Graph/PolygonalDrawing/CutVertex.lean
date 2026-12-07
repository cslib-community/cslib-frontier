/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Subdrawing
import CslibFrontier.Computability.Complexity.Problems.Graph.ClosedPassages.ComponentOrder
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ComponentEuler
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Transport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CutIntervalGenus

/-!
# The cut-vertex induction step

At a marked cut vertex, even crossings give a component whose incident darts form a
proper clockwise interval. Its split separates the two copies of the vertex. The smaller
component drawings inherit even crossings and the restricted rotations, so genus-zero
solutions for the smaller drawings can be rejoined with all marked successors preserved.
At an unmarked cut vertex the split may use interleaved darts, and the reference rotation
is read again from the outgoing directions of the split drawing.

This is the rotation-system form of [FulekKynclPalvolgyi2017], §3, Case 1.
The regular polygonal drawing supplies the input drawing, and the marked
vertices specify the clockwise orders to preserve. The induction is on the
indexed edge count, and reassembly gives numerical genus zero.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open RotationCertificate

/-- The cut-vertex case reduces to strictly smaller even-crossing drawings. The two
witness vertices are reachable from the cut vertex and disconnected after deleting it.
The induction premise is on the number of indexed edges and has the same drawing and
incidence hypotheses as the input. -/
theorem HasRegularContacts.exists_numericalGenusZero_of_cutVertex {G : Graph}
    {D : PolygonalDrawing G} (hreg : D.HasRegularContacts) {r : RotationSystem G}
    (hR : D.Realizes r) (hsimple : ∀ i, (D.route i).IsSimple)
    (hvertices : Set.InjOn D.vertex {u | u ∈ G.vertices})
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices)
    (hopposite : ∀ u, Function.Injective fun d : {d : Dart G // d.vertex = u} =>
      d.val.reverse.vertex)
    {marked : ℕ → Prop} (heven : D.EvenCrossings marked) {v : ℕ}
    (hcut : ∃ x y : {u : ℕ // u ≠ v}, G.toSimpleGraph.Reachable v x.val ∧
      G.toSimpleGraph.Reachable v y.val ∧
      ¬(G.toSimpleGraph.induce {u | u ≠ v}).Reachable x y)
    (ih : ∀ {H : Graph}, H.edges.length < G.edges.length →
      ∀ {A : PolygonalDrawing H} {s : RotationSystem H} {m : ℕ → Prop},
        A.HasRegularContacts → A.Realizes s → (∀ i, (A.route i).IsSimple) →
        Set.InjOn A.vertex {u | u ∈ H.vertices} →
        (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) →
        (∀ u, Function.Injective fun d : {d : Dart H // d.vertex = u} => d.val.reverse.vertex) →
        A.EvenCrossings m → ∃ t : RotationSystem H, t.NumericalGenusZero ∧
          ∀ d, m d.vertex → t.rotate d = s.rotate d) :
    ∃ t : RotationSystem G, t.NumericalGenusZero ∧
      ∀ d, marked d.vertex → t.rotate d = r.rotate d := by
  have hports : ∃ d f : Dart G, ∃ hd : d.vertex = v, ∃ hf : f.vertex = v,
      ¬(G.toSimpleGraph.induce {u | u ≠ v}).Reachable
        ⟨d.reverse.vertex, hd ▸ hreg.reverse_vertex_ne d⟩
        ⟨f.reverse.vertex, hf ▸ hreg.reverse_vertex_ne f⟩ := by
    obtain ⟨x, y, hx, hy, hxy⟩ := hcut
    obtain ⟨d, hd, _, hdx⟩ := Dart.exists_of_reachable_away x.property hx
    obtain ⟨f, hf, _, hfy⟩ := Dart.exists_of_reachable_away y.property hy
    exact ⟨d, f, hd, hf, fun h => hxy (hdx.symm.trans (h.trans hfy))⟩
  clear hcut
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset G.vertices.toFinset
  have hfresh (d : Dart G) : d.vertex ≠ w :=
    fun h => hw (List.mem_toFinset.mpr (h ▸ RotationSystem.vertex_mem hG d))
  have hv_mem : v ∈ G.vertices := by
    obtain ⟨d, _, hd, _, _⟩ := hports
    exact hd ▸ RotationSystem.vertex_mem hG d
  let label := Function.update id w v
  have solveSplit {H : Graph} (E : Fin G.edges.length ≃ Fin H.edges.length)
      (s : RotationSystem H) (hdecl : H.vertices = w :: G.vertices)
      (hH : ∀ u ∈ H.incidenceVertices, u ∈ H.vertices)
      (hback : ∀ i b, Dart.vertex (G := G) (E.symm i, b) = label (Dart.vertex (G := H) (i, b)))
      (hsep : ¬SameComponent H w v)
      (hsmall : ∀ root, (H.componentGraph root).edges.length < G.edges.length)
      (realizes : ∀ root {A : PolygonalDrawing (H.componentGraph root)},
        (∀ i, A.route i = D.route (E.symm (H.componentEdgeEquiv root i).val)) →
        A.Realizes (s.component root hH)) :
      ∃ t : RotationSystem H, t.NumericalGenusZero ∧
        ∀ d, (marked ∘ label) d.vertex → t.rotate d = s.rotate d := by
    refine s.exists_numericalGenusZero_agreeing_on_of_components hH
      (marked ∘ label) fun root _ => ?_
    obtain ⟨A, hA, hroute, hvertex, hmap, hinj, hparity⟩ :=
      hreg.exists_component_subdrawing E.symm.toEmbedding w v hv_mem hsep hH
        (fun u hu => List.mem_cons.mp (hdecl ▸ hu)) hback root
    let emb (d : Dart (H.componentGraph root)) : Dart G :=
      (E.symm (H.componentEdgeEquiv root d.1).val, d.2)
    have hve (d : Dart (H.componentGraph root)) : (emb d).vertex = label d.vertex := by
      rw [hback, H.vertex_componentEdgeEquiv]
    have hOpp (u : ℕ) : Function.Injective fun d : {d : Dart (H.componentGraph root) //
        d.vertex = u} => d.val.reverse.vertex := fun d f hdf => by
      have heq : emb d.val = emb f.val := congrArg Subtype.val <|
        hopposite (label u) (a₁ := ⟨emb d.val, (hve d.val).trans (congrArg label d.property)⟩)
          (a₂ := ⟨emb f.val, (hve f.val).trans (congrArg label f.property)⟩)
          ((hve d.val.reverse).trans ((congrArg label hdf).trans (hve f.val.reverse).symm))
      exact Subtype.ext <| Prod.ext
        ((H.componentEdgeEquiv root).injective
          (Subtype.ext (E.symm.injective (congrArg Prod.fst heq))))
        (congrArg (Prod.snd : Dart G → Bool) heq)
    exact ih (hsmall root) hA (realizes root hroute) (fun i => hroute i ▸ hsimple _)
      (hvertex ▸ hvertices.comp hinj hmap) (H.componentGraph_endpoints_declared root hH) hOpp
      (hparity marked heven)
  by_cases hm : marked v
  · have evenAt (i j : Fin G.edges.length) (hij : i ≠ j)
        (h : ∀ x y : Bool, Dart.vertex (i, x) = Dart.vertex (j, y) → Dart.vertex (i, x) = v) :
        (D.route i).intersectionParity (D.route j) = false :=
      heven i j hij <| (em (∃ x y, Dart.vertex (i, x) = Dart.vertex (j, y))).elim
        (fun ⟨x, y, hxy⟩ => Or.inr ⟨x, y, hxy, (h x y hxy).symm ▸ hm⟩)
        (fun hne => Or.inl fun x y hxy => hne ⟨x, y, hxy⟩)
    have hv : ∃ d : Dart G, d.vertex = v := by
      obtain ⟨d, _, hd, _, _⟩ := hports
      exact ⟨d, hd⟩
    obtain ⟨a, b, ha, hb, ha', hranks⟩ := ClosedPassages.exists_consecutive_component_darts
      hR hreg hsimple hvertices (RotationSystem.vertex_mem hG) evenAt hv
    subst v
    have hab : a.vertex = b.vertex := hb.symm
    let away (d : Dart G) (hd : d.vertex = a.vertex) : d.reverse.vertex ≠ a.vertex :=
      hd ▸ hreg.reverse_vertex_ne d
    have hle : r.portRank a ≤ r.portRank b :=
      ((hranks a rfl ha').mp SimpleGraph.Reachable.rfl).2
    have hinterval (d : Dart G) (hd : d.vertex = a.vertex) :
        (G.toSimpleGraph.induce {u | u ≠ a.vertex}).Reachable
          ⟨a.reverse.vertex, away a rfl⟩ ⟨d.reverse.vertex, away d hd⟩ ↔
          r.rotationDistance a d ≤ r.rotationDistance a b :=
      (hranks d hd (away d hd)).trans
        (r.rotationDistance_le_iff_portRank_between a b d hab hd.symm hle).symm
    have hproper : r.rotate b ≠ a := fun hclose => by
      have hb_last := r.rotationDistance_of_rotate_eq a b hab hclose
      have hall (d : Dart G) (hd : d.vertex = a.vertex) :=
        (hinterval d hd).mpr <| by
          have := r.rotationDistance_lt_period hd.symm
          omega
      obtain ⟨d, f, hd, hf, hdf⟩ := hports
      exact hdf ((hall d hd).symm.trans (hall f hf))
    obtain ⟨H, E, s, hdecl, hEnds, hrotate⟩ := r.exists_split_cutInterval a b hab hproper w hfresh
    let selected (d : Dart G) := d.vertex = a.vertex ∧
      r.rotationDistance a d ≤ r.rotationDistance a b
    have hH := split_darts_endpoints_declared hG w selected E hdecl hEnds
    have hback := vertex_preimage_split_darts a.vertex w hfresh selected (fun _ h => h.1) E hEnds
    obtain ⟨hsep, hsmall, rejoin⟩ := r.cutInterval_components_and_rejoin s a b hab hproper w
      hfresh away hinterval E hEnds hrotate hG hH marked
    obtain ⟨t, ht, htagree⟩ := solveSplit E s hdecl hH hback hsep hsmall (fun root {_} hroute =>
      hR.of_cutInterval_subdrawing s E a b hab hproper hrotate root hH _ hback hroute)
    exact rejoin t ht htagree
  · classical
    obtain ⟨a, b, ha, hb, hdisc⟩ := hports
    subst v
    let away (d : Dart G) (hd : d.vertex = a.vertex) : d.reverse.vertex ≠ a.vertex :=
      hd ▸ hreg.reverse_vertex_ne d
    let K := G.toSimpleGraph.induce {u | u ≠ a.vertex}
    let selected (d : Dart G) : Prop := ∃ hd : d.vertex = a.vertex,
      K.Reachable ⟨a.reverse.vertex, away a rfl⟩ ⟨d.reverse.vertex, away d hd⟩
    have hclass (d : Dart G) (hd : d.vertex = a.vertex) :
        selected d ↔ K.Reachable ⟨a.reverse.vertex, away a rfl⟩
          ⟨d.reverse.vertex, away d hd⟩ :=
      ⟨fun ⟨_, hr⟩ => hr, fun hr => ⟨hd, hr⟩⟩
    have hsa : selected a := ⟨rfl, .rfl⟩
    have hsb : ¬selected b := fun h => hdisc ((hclass b hb).mp h)
    obtain ⟨H, E, hdecl, hEnds⟩ := G.exists_split_darts selected w
    have hH := split_darts_endpoints_declared hG w selected E hdecl hEnds
    have hback := vertex_preimage_split_darts a.vertex w hfresh selected (fun _ h => h.1)
      E hEnds
    obtain ⟨hsep, hsmall⟩ := split_component_separates a b hb w hfresh away selected hsb
      (fun _ h => h.1) hclass E hEnds hH
    let e : Dart G ≃ Dart H := E.prodCongr (Equiv.refl Bool)
    -- The two split names use the same point globally. Directions are compared within fibers.
    let Q := D.subdrawing E.symm.toEmbedding label hback
    have hlabel (d : Dart G) : label (e d).vertex = d.vertex := by
      have h := hback (E d.1) d.2
      rw [E.symm_apply_apply] at h
      exact h.symm
    have hgerm (d : Dart G) : Q.germ (e d) = D.germ d := by
      change (D.route (E.symm (E d.1))).germ d.2 = (D.route d.1).germ d.2
      rw [E.symm_apply_apply]
    have hdir (d : Dart G) : Q.direction (e d) = D.direction d :=
      congrArg (fun z : ℂ => (z.arg : Real.Angle)) (hgerm d)
    have hQdir (d f : Dart H) (hv : d.vertex = f.vertex)
        (hray : Q.direction d = Q.direction f) : d = f := by
      obtain ⟨d, rfl⟩ := e.surjective d
      obtain ⟨f, rfl⟩ := e.surjective f
      exact congrArg e <| hR.directions_injective d f
        (by simpa only [hlabel] using congrArg label hv) (by rwa [hdir, hdir] at hray)
    let s := Q.rotationOfDirections hQdir
    have hQ : Q.Realizes s := Q.realizes_rotationOfDirections (fun d => by
      obtain ⟨d, rfl⟩ := e.surjective d
      exact (hgerm d).symm ▸ hR.nonzero d) hQdir
    obtain ⟨t, ht, htagree⟩ := solveSplit E s hdecl hH hback hsep hsmall
      (fun root {_} hroute => hQ.of_component_subdrawing root hH hroute)
    let c := e b
    let k := e a
    have hc : c.vertex = a.vertex := (hEnds b).trans ((ite_eq_right hsb).trans hb)
    have hk : k.vertex = w := (hEnds a).trans (ite_eq_left hsa)
    have hck : c.vertex ≠ k.vertex := hc ▸ hk ▸ hfresh a
    let m := RotationSystem.mergeDartEquiv c k
    let g := m.symm.trans e.symm
    have hgv (d : Dart (RotationSystem.mergeGraph c k)) : (g d).vertex = d.vertex := by
      obtain ⟨d, rfl⟩ := m.surjective d
      obtain ⟨d, rfl⟩ := e.surjective d
      simpa only [g, m, Equiv.trans_apply, Equiv.symm_apply_apply,
        RotationSystem.vertex_mergeDartEquiv, hc, hk] using (hlabel d).symm
    have hcoord (d f : Dart (RotationSystem.mergeGraph c k)) :
        (g d).vertex = (g f).vertex ↔ d.vertex = f.vertex := by
      rw [hgv, hgv]
    let u := (t.mergeVertices c k hck).transport g hcoord
    have hjoin (d : Dart H) : e.symm ((t.rotate * Equiv.swap c k) d) = u.rotate (e.symm d) := by
      have hgm (x : Dart H) : g (m x) = e.symm x := by
        simp only [g, Equiv.trans_apply, Equiv.symm_apply_apply]
      change e.symm ((t.rotate * Equiv.swap c k) d) =
        g.permCongr (t.mergeVertices c k hck).rotate (e.symm d)
      rw [← hgm d, Equiv.permCongr_apply, g.symm_apply_apply,
        RotationSystem.rotate_mergeVertices, Equiv.permCongr_apply, m.symm_apply_apply, hgm]
    obtain ⟨u', hu', hu'agree⟩ := t.exists_numericalGenusZero_agreeing_on_of_join_swap t u
      hH hG (by assumption) c k (hc ▸ hk ▸ fun h => hsep h.symm) e.symm (fun _ => rfl) hjoin
      marked (fun _ _ => rfl)
    refine ⟨u', hu', fun d hmd => (hu'agree d hmd).trans ?_⟩
    have hd : d.vertex ≠ a.vertex := fun he => hm (he ▸ hmd)
    have hnc : e d ≠ c := fun he => hd ((congrArg Dart.vertex (e.injective he)).trans hb)
    have hnk : e d ≠ k := fun he => hd (congrArg Dart.vertex (e.injective he))
    have hfiber (x : Dart G) : x.vertex = d.vertex ↔ (e x).vertex = (e d).vertex :=
      ⟨fun hx => by
          have hout (y : Dart G) (hy : y.vertex ≠ a.vertex) : (e y).vertex = y.vertex :=
            (hEnds y).trans (ite_eq_right fun hs => hy hs.1)
          rw [hout x (hx.trans_ne hd), hout d hd, hx],
        fun hx => by simpa only [hlabel] using congrArg label hx⟩
    have hrot := hR.rotate_eq_of_equiv hQ e d hfiber (fun x _ => hdir x)
    have htd : t.rotate (e d) = s.rotate (e d) :=
      htagree (e d) (by simpa only [Function.comp_apply, hlabel] using hmd)
    calc
      u.rotate d = u.rotate (e.symm (e d)) := congrArg u.rotate (e.symm_apply_apply d).symm
      _ = e.symm ((t.rotate * Equiv.swap c k) (e d)) := (hjoin (e d)).symm
      _ = e.symm (t.rotate (e d)) := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnc hnk]
      _ = r.rotate d := by rw [htd, ← hrot, e.symm_apply_apply]

end Cslib.Complexity.Graph.PolygonalDrawing
