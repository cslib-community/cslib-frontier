/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerFaces
public import CslibFrontier.Foundations.GroupTheory.Perm.SelectedOrbits
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FaceCounts
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.GroupTheory.Perm.SelectedOrbitJoin
import CslibFrontier.Foundations.Logic.Function.UpdateKernel

/-!
# Numerical genus under corner insertion

The numerical Euler argument uses the actual generated rotation and the exact face counts.
The componentwise theorem includes loops, parallel edges, repeated boundary vertices and
coincident corners. An edge between two components merges their selected face cycles and
preserves numerical genus zero. The selected corners are existing darts.
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

open RotationCertificate

/-- Every appended edge endpoint is declared if all old endpoints were declared. -/
theorem cornerGraph_endpoints_declared {G : Graph} (h k : Dart G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∀ v ∈ (cornerGraph h k).incidenceVertices, v ∈ (cornerGraph h k).vertices := by
  intro v hv
  have hv : v ∈ G.incidenceVertices ∨ v = h.vertex ∨ v = k.vertex := by
    simpa [cornerGraph, Graph.incidenceVertices] using hv
  rcases hv with hv | rfl | rfl
  · exact hG v hv
  · exact vertex_mem hG h
  · exact vertex_mem hG k

/-- Old edge paths remain edge paths after appending the edge. -/
theorem sameComponent_cornerGraph_of_old {G : Graph} (h k : Dart G) {u v : ℕ}
    (hc : SameComponent G u v) : SameComponent (cornerGraph h k) u v := by
  obtain ⟨hu, hv, hp⟩ := hc
  refine ⟨hu, hv, hp.mono fun x y hxy => ?_⟩
  rw [show G.induced.Adj x y ↔ G.toSimpleGraph.Adj x.val y.val from Iff.rfl,
    Graph.toSimpleGraph_adj] at hxy
  exact (Graph.toSimpleGraph_adj).mpr
    ⟨hxy.1, hxy.2.imp (List.mem_append_left _) (List.mem_append_left _)⟩

/-- A corner edge joins the components of its endpoints. Other components are preserved. -/
theorem sameComponent_cornerGraph_iff_join {G : Graph} (h k : Dart G)
    (hh : h.vertex ∈ G.vertices) (hk : k.vertex ∈ G.vertices) (u v : ℕ) :
    SameComponent (cornerGraph h k) u v ↔ SameComponent G u v ∨
      (SameComponent G u h.vertex ∧ SameComponent G k.vertex v) ∨
      (SameComponent G u k.vertex ∧ SameComponent G h.vertex v) := by
  classical
  let a : {w // w ∈ G.vertices} := ⟨h.vertex, hh⟩
  let b : {w // w ∈ G.vertices} := ⟨k.vertex, hk⟩
  let key := G.induced.connectedComponentMk
  let join := Function.update id (key b) (key a)
  have hjoin : join (key a) = join (key b) :=
    (Function.update_id_apply_eq_iff _ _ _ _).mpr (.inr (.inl ⟨rfl, rfl⟩))
  have hedge {x y : {w // w ∈ G.vertices}}
      (hxy : (cornerGraph h k).induced.Adj x y) : join (key x) = join (key y) := by
    obtain ⟨hne, he⟩ := (Graph.toSimpleGraph_adj).mp hxy
    simp only [cornerGraph, List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | (he | he)
    · exact congrArg join (SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Adj.reachable ((Graph.toSimpleGraph_adj).mpr ⟨hne, Or.inl he⟩)))
    · obtain ⟨hx, hy⟩ := Prod.mk.inj he
      have hx' : x = a := Subtype.ext hx
      have hy' : y = b := Subtype.ext hy
      simpa only [hx', hy'] using hjoin
    · exact congrArg join (SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Adj.reachable ((Graph.toSimpleGraph_adj).mpr ⟨hne, Or.inr he⟩)))
    · obtain ⟨hy, hx⟩ := Prod.mk.inj he
      have hx' : x = b := Subtype.ext hx
      have hy' : y = a := Subtype.ext hy
      simpa only [hx', hy'] using hjoin.symm
  constructor
  · rintro ⟨hu, hv, ⟨path⟩⟩
    have he : join (key ⟨u, hu⟩) = join (key ⟨v, hv⟩) :=
      path.rec rfl fun hadj _ ih => (hedge hadj).trans ih
    have hc (x y : {w // w ∈ G.vertices}) (hxy : key x = key y) :
        SameComponent G x.val y.val :=
      ⟨x.property, y.property, SimpleGraph.ConnectedComponent.exact hxy⟩
    rcases (Function.update_id_apply_eq_iff _ _ _ _).mp he with he | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl (hc _ _ he)
    · exact .inr (.inl ⟨hc _ _ h₁, hc _ _ h₂.symm⟩)
    · exact .inr (.inr ⟨hc _ _ h₁, hc _ _ h₂.symm⟩)
  · have hab : SameComponent (cornerGraph h k) h.vertex k.vertex := by
      by_cases hEq : h.vertex = k.vertex
      · rw [hEq]
        exact .refl b.property
      · exact ⟨a.property, b.property,
          SimpleGraph.Adj.reachable ((Graph.toSimpleGraph_adj).mpr
            ⟨hEq, Or.inl (List.mem_append_right _ (List.mem_singleton_self _))⟩)⟩
    rintro (hc | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact sameComponent_cornerGraph_of_old h k hc
    · exact (sameComponent_cornerGraph_of_old h k h₁).trans
        (hab.trans (sameComponent_cornerGraph_of_old h k h₂))
    · exact (sameComponent_cornerGraph_of_old h k h₁).trans
        (hab.symm.trans (sameComponent_cornerGraph_of_old h k h₂))

/-- Insertion inside one old component preserves precisely all old connected components. -/
theorem sameComponent_cornerGraph_iff {G : Graph} (h k : Dart G)
    (hc : SameComponent G h.vertex k.vertex) (u v : ℕ) :
    SameComponent (cornerGraph h k) u v ↔ SameComponent G u v := by
  rw [sameComponent_cornerGraph_iff_join h k hc.1 hc.2.1]
  refine ⟨?_, Or.inl⟩
  rintro (huv | ⟨hu, hv⟩ | ⟨hu, hv⟩)
  · exact huv
  · exact hu.trans (hc.trans hv)
  · exact hu.trans (hc.symm.trans hv)

/-- The declared-vertex finite set in every component is literally unchanged. -/
theorem componentVertexSet_cornerGraph {G : Graph} (h k : Dart G)
    (hc : SameComponent G h.vertex k.vertex) (root : ℕ) :
    (cornerGraph h k).componentVertexSet root = G.componentVertexSet root := by
  classical
  simp only [Graph.componentVertexSet, cornerGraph]
  congr 1
  funext v
  exact propext (sameComponent_cornerGraph_iff h k hc root v)

open Classical in
/-- The new edge contributes one indexed occurrence precisely in its selected component. -/
theorem card_componentEdgeSet_cornerGraph {G : Graph} (h k : Dart G)
    (hc : SameComponent G h.vertex k.vertex) (root : ℕ) :
    ((cornerGraph h k).componentEdgeSet root).card = (G.componentEdgeSet root).card +
      if SameComponent G root h.vertex then 1 else 0 := by
  classical
  rw [Graph.card_componentEdgeSet, Graph.card_componentEdgeSet]
  simp only [sameComponent_cornerGraph_iff h k hc]
  change (G.edges ++ [(h.vertex, k.vertex)]).countP
      (fun edge => decide (SameComponent G root edge.1)) = _
  simp

/-- The actual component selection agrees with the old dart selection extended to the two
new edge ends. No injectivity of vertices or boundary labels is used. -/
theorem component_cornerDartEquiv {G : Graph} (h k : Dart G)
    (hc : SameComponent G h.vertex k.vertex) (root : ℕ) (z : Option (Option (Dart G))) :
    SameComponent (cornerGraph h k) root ((cornerDartEquiv h k).symm z).vertex ↔
      Equiv.Perm.SelectedOrbits.extendedPredicate (fun d : Dart G => SameComponent G root d.vertex)
        (SameComponent G root h.vertex) z := by
  rcases z with _ | (_ | d)
  · change SameComponent (cornerGraph h k) root (newCornerDart h k true).vertex ↔ _
    rw [vertex_newCornerDart, sameComponent_cornerGraph_iff h k hc]
    exact ⟨fun h => h.trans hc.symm, fun h => h.trans hc⟩
  · change SameComponent (cornerGraph h k) root (newCornerDart h k false).vertex ↔ _
    rw [vertex_newCornerDart, sameComponent_cornerGraph_iff h k hc]
    rfl
  · change SameComponent (cornerGraph h k) root (oldCornerDart h k d).vertex ↔ _
    rw [vertex_oldCornerDart, sameComponent_cornerGraph_iff h k hc]
    rfl

private theorem card_componentFace_insertEdge_of_selection {G : Graph}
    (r : RotationSystem G) (h k : Dart G) (root : ℕ) (p : Dart G → Prop) (hit : Prop)
    (hp : ∀ z, SameComponent (cornerGraph h k) root ((cornerDartEquiv h k).symm z).vertex ↔
      Equiv.Perm.SelectedOrbits.extendedPredicate p hit z) :
    Nat.card (ComponentFace (r.insertEdge h k) root) =
      Nat.card (Equiv.Perm.SelectedOrbits.OrbitOn (Equiv.Perm.CycleSurgery.splice r.faceNext h k)
        (Equiv.Perm.SelectedOrbits.extendedPredicate p hit)) := by
  have hm (d) : cornerDartEquiv h k ((r.insertEdge h k).faceNext d) =
      Equiv.Perm.CycleSurgery.splice r.faceNext h k (cornerDartEquiv h k d) := by
    simpa only [Equiv.permCongr_apply, Equiv.symm_apply_apply] using
      congrArg (fun f => f (cornerDartEquiv h k d)) (r.faceNext_insertEdge h k)
  exact Nat.card_congr (Equiv.Perm.SelectedOrbits.orbitOnEquiv (cornerDartEquiv h k)
    (r.insertEdge h k).faceNext (Equiv.Perm.CycleSurgery.splice r.faceNext h k) hm
    _ _ (fun d => by simpa only [Equiv.symm_apply_apply] using hp (cornerDartEquiv h k d)))

open Classical in
/-- Exact component face count for cofacial insertion. The selected component gains a face. -/
theorem card_componentFace_insertEdge {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (h k : Dart G)
    (hf : r.faceNext.SameCycle h k) (root : ℕ) :
    Nat.card (ComponentFace (r.insertEdge h k) root) = Nat.card (ComponentFace r root) +
      if SameComponent G root h.vertex then 1 else 0 := by
  classical
  have hc := r.sameComponent_of_sameFace hG hf
  rw [card_componentFace_insertEdge_of_selection r h k root _ _
    (component_cornerDartEquiv h k hc root)]
  exact Equiv.Perm.SelectedOrbits.card_orbitOn_splice r.faceNext
    (fun d => SameComponent G root d.vertex)
    (r.component_faceNext_iff hG root) h k ⟨(·.trans hc), (·.trans hc.symm)⟩ hf

/-- Every new dart vertex is an old dart vertex. This uses occurrence corners, so distinct
visits to a repeated vertex are retained and never require injective boundary labels. -/
theorem exists_oldCornerVertex {G : Graph} (h k : Dart G)
    (d : Dart (cornerGraph h k)) : ∃ a : Dart G, d.vertex = a.vertex := by
  obtain ⟨z, rfl⟩ := (cornerDartEquiv h k).symm.surjective d
  rcases z with _ | (_ | a)
  · exact ⟨k, vertex_newCornerDart h k true⟩
  · exact ⟨h, vertex_newCornerDart h k false⟩
  · exact ⟨a, vertex_oldCornerDart h k a⟩

/-- Insertion at cofacial existing corners preserves componentwise numerical genus zero.
Disconnected closed components and declared point components remain in the same predicate;
there is no connectedness, distinct-vertex or distinct-corner hypothesis. -/
theorem numericalGenusZero_insertEdge {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero)
    (h k : Dart G) (hf : r.faceNext.SameCycle h k) :
    (r.insertEdge h k).NumericalGenusZero := by
  classical
  have hG' := cornerGraph_endpoints_declared h k hG
  have hc := r.sameComponent_of_sameFace hG hf
  apply ((r.insertEdge h k).numericalGenusZero_iff_component_cards hG').mpr
  intro d
  obtain ⟨a, ha⟩ := exists_oldCornerVertex h k d
  rw [ha]
  have he := (r.numericalGenusZero_iff_component_cards hG).mp hr a
  rw [card_componentFaceIndices, r.count_faceRepresentatives_eq_card_componentFace hG] at he
  rw [card_componentFaceIndices,
    (r.insertEdge h k).count_faceRepresentatives_eq_card_componentFace hG',
    componentVertexSet_cornerGraph h k hc, card_componentEdgeSet_cornerGraph h k hc,
    card_componentFace_insertEdge r hG h k hf]
  omega

open Classical in
private theorem countP_component_union {G : Graph} {u v : ℕ} (hsep : ¬ SameComponent G u v)
    {α : Type} (l : List α) (vertex : α → ℕ) :
    l.countP (fun a => decide (SameComponent G u (vertex a) ∨ SameComponent G v (vertex a))) =
      l.countP (fun a => decide (SameComponent G u (vertex a))) +
        l.countP (fun a => decide (SameComponent G v (vertex a))) := by
  classical
  let p (a : α) := SameComponent G u (vertex a)
  let q (a : α) := SameComponent G v (vertex a)
  have hl (a) : (¬ q a ∧ (p a ∨ q a)) ↔ p a := by
    have hd : ¬ (p a ∧ q a) := fun ⟨hp, hq⟩ => hsep (hp.trans hq.symm)
    tauto
  have hr (a) : ((p a ∨ q a) ∧ q a) ↔ q a := by tauto
  simpa only [hl, hr] using
    (List.countP_and_not_add_countP_and (fun a => p a ∨ q a) q l).symm

open Equiv.Perm.SelectedOrbits in
/-- Appending an edge at corners in different components preserves numerical genus zero.
The joined component acquires the edge and merges the two selected face cycles. -/
theorem numericalGenusZero_insertEdge_of_not_sameComponent {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero)
    (h k : Dart G) (hsep : ¬ SameComponent G h.vertex k.vertex) :
    (r.insertEdge h k).NumericalGenusZero := by
  classical
  let H := cornerGraph h k
  let s := r.insertEdge h k
  let V (v : ℕ) := (G.componentVertexSet v).card
  let E (v : ℕ) := (G.componentEdgeSet v).card
  let F (v : ℕ) := Nat.card (ComponentFace r v)
  have hH := cornerGraph_endpoints_declared h k hG
  have hjoin := sameComponent_cornerGraph_iff_join h k (vertex_mem hG h) (vertex_mem hG k)
  have hleft (v : ℕ) :
      SameComponent H h.vertex v ↔ SameComponent G h.vertex v ∨ SameComponent G k.vertex v := by
    rw [hjoin]
    simp only [hsep, false_and, or_false]
    exact ⟨fun hc => hc.imp id And.right, fun hc =>
      hc.imp id fun hc => ⟨.refl (vertex_mem hG h), hc⟩⟩
  have hbridge := (hleft k.vertex).mpr (.inr (.refl (vertex_mem hG k)))
  have heuler (d : Dart G) : V d.vertex + F d.vertex = E d.vertex + 2 := by
    have he := (r.numericalGenusZero_iff_component_cards hG).mp hr d
    rwa [card_componentFaceIndices, r.count_faceRepresentatives_eq_card_componentFace hG] at he
  apply (s.numericalGenusZero_iff_component_cards hH).mpr
  intro d
  obtain ⟨a, ha⟩ := exists_oldCornerVertex h k d
  rw [ha, card_componentFaceIndices, s.count_faceRepresentatives_eq_card_componentFace hH]
  change (H.componentVertexSet a.vertex).card + Nat.card (ComponentFace s a.vertex) =
    (H.componentEdgeSet a.vertex).card + 2
  let p (v : ℕ) := SameComponent H a.vertex v
  let hit := p h.vertex
  have hhit : p k.vertex ↔ hit := ⟨(·.trans hbridge.symm), (·.trans hbridge)⟩
  have hselected (v : ℕ) : p v ↔
      if hit then SameComponent G h.vertex v ∨ SameComponent G k.vertex v else
        SameComponent G a.vertex v := by
    by_cases hh : hit
    · rw [ite_eq_left hh, ← hleft]
      exact ⟨hh.symm.trans, hh.trans⟩
    · have no_h : ¬ SameComponent G a.vertex h.vertex :=
        hh ∘ sameComponent_cornerGraph_of_old h k
      have no_k : ¬ SameComponent G a.vertex k.vertex :=
        hh ∘ hhit.mp ∘ sameComponent_cornerGraph_of_old h k
      simp only [ite_eq_right hh, p, H, hjoin, no_h, no_k, false_and, or_false]
  have hcount {α : Type} (l : List α) (vertex : α → ℕ) :
      l.countP (fun x => decide (p (vertex x))) =
        if hit then
          l.countP (fun x => decide (SameComponent G h.vertex (vertex x))) +
            l.countP (fun x => decide (SameComponent G k.vertex (vertex x)))
        else l.countP (fun x => decide (SameComponent G a.vertex (vertex x))) := by
    simp only [hselected]
    by_cases hh : hit
    · simpa only [ite_eq_left hh] using countP_component_union hsep l vertex
    · simp only [ite_eq_right hh]
  have hV : (H.componentVertexSet a.vertex).card =
      if hit then V h.vertex + V k.vertex else V a.vertex := by
    simp only [Graph.card_componentVertexSet, V]
    exact hcount G.distinctVertices id
  have hE : (H.componentEdgeSet a.vertex).card =
      if hit then E h.vertex + E k.vertex + 1 else E a.vertex := by
    simp only [Graph.card_componentEdgeSet, E]
    change (G.edges ++ [(h.vertex, k.vertex)]).countP (fun e => decide (p e.1)) = _
    rw [List.countP_append, hcount G.edges Prod.fst, List.countP_singleton]
    by_cases hh : hit <;> simp [hh, hit]
  let q (d : Dart G) := p d.vertex
  have hq (d : Dart G) : q (r.faceNext d) ↔ q d := by
    simp only [q, hselected, r.component_faceNext_iff hG]
  have hF : Nat.card (ComponentFace s a.vertex) + (if hit then 1 else 0) =
      if hit then F h.vertex + F k.vertex else F a.vertex := by
    rw [card_componentFace_insertEdge_of_selection r h k a.vertex q hit (by
      rintro (_ | (_ | b))
      · change p (newCornerDart h k true).vertex ↔ hit
        rw [vertex_newCornerDart]
        exact hhit
      · change p (newCornerDart h k false).vertex ↔ hit
        simp only [vertex_newCornerDart, Bool.false_eq_true, ite_false, hit]
      · change p (oldCornerDart h k b).vertex ↔ p b.vertex
        rw [vertex_oldCornerDart])]
    by_cases hh : hit
    · simp only [ite_eq_left hh]
      have hne : ¬ r.faceNext.SameCycle h k := hsep ∘ r.sameComponent_of_sameFace hG
      rw [show hit = True from propext (iff_true_intro hh),
        card_orbitOn_splice_selected_of_not_sameCycle r.faceNext q hq h k
          hh (hhit.mpr hh) hne]
      have hq' : q = fun b => SameComponent G h.vertex b.vertex ∨
          SameComponent G k.vertex b.vertex := by
        funext b
        exact propext (by simpa only [ite_eq_left hh] using hselected b.vertex)
      rw [hq']
      exact card_orbitOn_union r.faceNext _ _ (r.component_faceNext_iff hG h.vertex)
        (fun _ ht hs b hb => hsep ((ht b hb).trans (hs b hb).symm))
    · simp only [ite_eq_right hh, Nat.add_zero]
      rw [show hit = False from propext (iff_false_intro hh),
        card_orbitOn_splice_unselected r.faceNext q hq h k hh (hh ∘ hhit.mp)]
      have hq' : q = fun b => SameComponent G a.vertex b.vertex := by
        funext b
        exact propext (by simpa only [ite_eq_right hh] using hselected b.vertex)
      rw [hq']
  have hh := heuler h
  have hk := heuler k
  have ha' := heuler a
  split_ifs at hV hE hF <;> omega

end Cslib.Complexity.Graph.RotationSystem
