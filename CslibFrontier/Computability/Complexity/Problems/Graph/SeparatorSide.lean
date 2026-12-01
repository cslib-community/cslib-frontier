/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.Dart
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Sort

/-!
# Indexed graph sides at two separator vertices

The side specified by an interior vertex set retains the declared interior and terminal
vertices. It takes all listed edges within this set that touch the interior, preserving
their occurrence order and end tags. Direct edges between the terminals are separate pieces.
When the interior is a whole component after deleting the terminals, every occurrence
with a nonterminal endpoint belongs to exactly one such side.
-/

public section

namespace Cslib.Complexity.Graph

/-- The listed edge occurrences within the side that touch an interior vertex. -/
@[expose] def separatorSideEdges (G : Graph) (u v : ℕ) (S : Finset ℕ) :
    Finset (Fin G.edges.length) :=
  Finset.univ.filter fun e =>
    (Dart.vertex (e, false) ∈ S ∨ Dart.vertex (e, true) ∈ S) ∧
      ∀ b : Bool, Dart.vertex (e, b) ∈ S ∨ Dart.vertex (e, b) = u ∨ Dart.vertex (e, b) = v

/-- Membership tests the two original dart labels. -/
theorem mem_separatorSideEdges (G : Graph) (u v : ℕ) (S : Finset ℕ) (e : Fin G.edges.length) :
    e ∈ G.separatorSideEdges u v S ↔
      (Dart.vertex (e, false) ∈ S ∨ Dart.vertex (e, true) ∈ S) ∧
        ∀ b : Bool, Dart.vertex (e, b) ∈ S ∨ Dart.vertex (e, b) = u ∨ Dart.vertex (e, b) = v := by
  simp [separatorSideEdges]

/-- The side on an interior vertex set and two terminal vertices, with edges in
their original list order. -/
@[expose] noncomputable def separatorSide (G : Graph) (u v : ℕ) (S : Finset ℕ) : Graph :=
  let es := G.separatorSideEdges u v S
  ⟨G.vertices.filter (fun w => decide (w ∈ S ∨ w = u ∨ w = v)),
    List.ofFn fun i : Fin es.card => G.edges[es.orderEmbOfFin rfl i]⟩

/-- The side with a marker at edge index zero, directed from the first terminal to the second. -/
noncomputable abbrev separatorSideWithMarker (G : Graph) (u v : ℕ) (S : Finset ℕ) : Graph :=
  ⟨(G.separatorSide u v S).vertices, (u, v) :: (G.separatorSide u v S).edges⟩

/-- The side declares just the original names in the interior or at a terminal. -/
theorem mem_separatorSide_vertices (G : Graph) (u v : ℕ) (S : Finset ℕ) (w : ℕ) :
    w ∈ (G.separatorSide u v S).vertices ↔ w ∈ G.vertices ∧ (w ∈ S ∨ w = u ∨ w = v) := by
  simp [separatorSide]

/-- Each side position corresponds to one retained original edge occurrence. -/
@[expose] noncomputable def separatorSideEdgeEquiv (G : Graph) (u v : ℕ) (S : Finset ℕ) :
    Fin (G.separatorSide u v S).edges.length ≃ ↥(G.separatorSideEdges u v S) :=
  ((G.separatorSideEdges u v S).orderIsoOfFin List.length_ofFn.symm).toEquiv

/-- Retaining an edge retains the label at each end. -/
theorem vertex_separatorSideEdgeEquiv (G : Graph) (u v : ℕ) (S : Finset ℕ)
    (e : Fin (G.separatorSide u v S).edges.length) (b : Bool) :
    Dart.vertex (G := G) ((G.separatorSideEdgeEquiv u v S e).val, b) =
      Dart.vertex (G := G.separatorSide u v S) (e, b) := by
  have he : G.edges[(G.separatorSideEdgeEquiv u v S e).val] =
      (G.separatorSide u v S).edges[e] := by
    change G.edges[(G.separatorSideEdgeEquiv u v S e).val] =
      (List.ofFn fun i : Fin (G.separatorSideEdges u v S).card =>
        G.edges[(G.separatorSideEdges u v S).orderEmbOfFin rfl i])[e.val]
    rw [List.getElem_ofFn]
    rfl
  rw [Dart.edge_eq_vertices, Dart.edge_eq_vertices] at he
  cases b
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

/-- The side still declares every edge endpoint when the source graph does. -/
theorem separatorSide_endpoints_declared (G : Graph) (u v : ℕ) (S : Finset ℕ)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) :
    ∀ w ∈ (G.separatorSide u v S).incidenceVertices, w ∈ (G.separatorSide u v S).vertices := by
  let H := G.separatorSide u v S
  have hend (e : Fin H.edges.length) (b : Bool) : Dart.vertex (G := H) (e, b) ∈ H.vertices := by
    rw [← G.vertex_separatorSideEdgeEquiv u v S e b, G.mem_separatorSide_vertices]
    let i := G.separatorSideEdgeEquiv u v S e
    exact ⟨RotationSystem.vertex_mem hG (i.val, b),
      ((G.mem_separatorSideEdges u v S i.val).mp i.property).2 b⟩
  intro w hw
  obtain ⟨p, hp, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  change w ∈ [H.edges[i].1, H.edges[i].2] at hw
  rw [Dart.edge_eq_vertices] at hw
  rcases (by simpa using hw : w = _ ∨ w = _) with rfl | rfl
  · exact hend i false
  · exact hend i true

open Classical in
/-- The declared labels belonging to a component after deleting two terminals. -/
@[expose] noncomputable def separatorComponentVertices (G : Graph) (u v : ℕ)
    (C : (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}).ConnectedComponent) :
    Finset ℕ :=
  G.vertices.toFinset.filter (fun w => w ∈ Subtype.val '' C.supp)

/-- Membership in the finite interior records both declaration and component membership. -/
theorem mem_separatorComponentVertices {G : Graph} {u v : ℕ}
    (C : (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}).ConnectedComponent) (w : ℕ) :
    w ∈ G.separatorComponentVertices u v C ↔
      w ∈ G.vertices ∧ w ∈ Subtype.val '' C.supp := by
  classical
  simp [separatorComponentVertices]

/-- The side of a separating component contains exactly the occurrences touching its interior. -/
theorem mem_separatorSideEdges_component {G : Graph} {u v : ℕ}
    (C : (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}).ConnectedComponent)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (e : Fin G.edges.length) :
    let S := G.separatorComponentVertices u v C
    e ∈ G.separatorSideEdges u v S ↔
      Dart.vertex (e, false) ∈ S ∨ Dart.vertex (e, true) ∈ S := by
  intro S
  rw [mem_separatorSideEdges]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have opposite (tag : Bool) (ht : Dart.vertex (G := G) (e, tag) ∈ S) :
      Dart.vertex (G := G) (e, !tag) ∈ S ∨
        Dart.vertex (G := G) (e, !tag) = u ∨ Dart.vertex (G := G) (e, !tag) = v := by
    let d : Dart G := (e, tag)
    change d.reverse.vertex ∈ S ∨ d.reverse.vertex = u ∨ d.reverse.vertex = v
    by_cases hu : d.reverse.vertex = u
    · exact Or.inr (Or.inl hu)
    by_cases hv : d.reverse.vertex = v
    · exact Or.inr (Or.inr hv)
    obtain ⟨x, hx, hxval⟩ := ((mem_separatorComponentVertices C _).mp ht).2
    let z : {w : ℕ // w ≠ u ∧ w ≠ v} := ⟨d.reverse.vertex, hu, hv⟩
    have hz : z ∈ C.supp := by
      by_cases he : d.vertex = d.reverse.vertex
      · have h : x = z := Subtype.ext (hxval.trans he)
        exact h ▸ hx
      · have hadj := d.adj_vertex_reverse he
        rw [← hxval] at hadj
        exact (C.mem_supp_congr_adj (v := x) (w := z) hadj).mp hx
    exact Or.inl ((mem_separatorComponentVertices C _).mpr
      ⟨RotationSystem.vertex_mem hG d.reverse, ⟨z, hz, rfl⟩⟩)
  intro tag
  rcases h with h | h <;> cases tag
  · exact Or.inl h
  · exact opposite false h
  · exact opposite true h
  · exact Or.inl h

/-- An indexed edge with a nonterminal endpoint belongs to exactly one separator side.
Edges with both endpoints at the terminals are excluded from every side. -/
theorem separatorSideEdges_partition {G : Graph} (u v : ℕ)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (e : Fin G.edges.length) :
    ((∀ b : Bool, Dart.vertex (e, b) = u ∨ Dart.vertex (e, b) = v) ∧
      ∀ C, e ∉ G.separatorSideEdges u v (G.separatorComponentVertices u v C)) ∨
    ∃! C, e ∈ G.separatorSideEdges u v (G.separatorComponentVertices u v C) := by
  let K := G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}
  by_cases ht : ∀ b : Bool, Dart.vertex (e, b) = u ∨ Dart.vertex (e, b) = v
  · left
    refine ⟨ht, fun C he => ?_⟩
    obtain ⟨b, hb⟩ : ∃ b : Bool, Dart.vertex (G := G) (e, b) ∈
        G.separatorComponentVertices u v C :=
      ((mem_separatorSideEdges_component C hG e).mp he).elim
        (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    obtain ⟨x, _, hx⟩ := ((mem_separatorComponentVertices C _).mp hb).2
    exact (ht b).elim (fun h => x.property.1 (hx.trans h)) (fun h => x.property.2 (hx.trans h))
  · right
    push Not at ht
    obtain ⟨b, hu, hv⟩ := ht
    let x : {w : ℕ // w ≠ u ∧ w ≠ v} := ⟨Dart.vertex (e, b), hu, hv⟩
    let C := K.connectedComponentMk x
    refine ⟨C, ?_, ?_⟩
    · have hx : Dart.vertex (G := G) (e, b) ∈ G.separatorComponentVertices u v C :=
        (mem_separatorComponentVertices C _).mpr
          ⟨RotationSystem.vertex_mem hG (e, b), ⟨x, rfl, rfl⟩⟩
      apply (mem_separatorSideEdges_component C hG e).mpr
      cases b
      · exact Or.inl hx
      · exact Or.inr hx
    · intro E he
      have hx := (((mem_separatorSideEdges G u v _ e).mp he).2 b).resolve_right
        (fun h => h.elim hu hv)
      obtain ⟨y, hy, hyval⟩ := ((mem_separatorComponentVertices E _).mp hx).2
      have hyx : y = x := Subtype.ext hyval
      exact ((E.mem_supp_iff x).mp (hyx ▸ hy)).symm

/-- Two-connectivity on declared vertices provides paths between surviving declared
vertices in the ambient graph with one label deleted. -/
theorem reachable_delete_of_isVertexConnected {G : Graph}
    (hconn : G.induced.IsVertexConnected 2)
    {u v x : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) (hx : x ∈ G.vertices)
    (hu' : u ≠ x) (hv' : v ≠ x) :
    (G.toSimpleGraph.induce {w | w ≠ x}).Reachable ⟨u, hu'⟩ ⟨v, hv'⟩ := by
  let x' : {w // w ∈ G.vertices} := ⟨x, hx⟩
  let X : Set {w // w ∈ G.vertices} := {x'}
  let H := G.toSimpleGraph.induce {w | w ≠ x}
  let f : G.induced.induce Xᶜ →g H :=
    ⟨fun w => ⟨w.val.val, fun h => w.property (show w.val = x' from Subtype.ext h)⟩,
      fun h => h⟩
  have hu'' : (⟨u, hu⟩ : {w // w ∈ G.vertices}) ∈ Xᶜ :=
    fun h => hu' (congrArg Subtype.val h)
  have hv'' : (⟨v, hv⟩ : {w // w ∈ G.vertices}) ∈ Xᶜ :=
    fun h => hv' (congrArg Subtype.val h)
  exact ((hconn.2 X (by simp [X])).preconnected ⟨⟨u, _⟩, hu''⟩ ⟨⟨v, _⟩, hv''⟩).map f

/-- Every component of the graph with two declared terminals removed that contains a
declared vertex receives an actual indexed dart from each terminal. -/
theorem Dart.exists_into_separating_component {G : Graph}
    (hconn : G.induced.IsVertexConnected 2)
    {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) (huv : u ≠ v)
    (C : (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}).ConnectedComponent)
    (hC : ∃ x ∈ C.supp, x.val ∈ G.vertices) :
    ∃ a b : Dart G, a.vertex = u ∧ b.vertex = v ∧
      a.reverse.vertex ∈ Subtype.val '' C.supp ∧ b.reverse.vertex ∈ Subtype.val '' C.supp := by
  obtain ⟨x, hx, hxG⟩ := hC
  let K := G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}
  have enter {t s : ℕ} (ht : t ∈ G.vertices) (hs : s ∈ G.vertices) (hts : t ≠ s)
      (hxt : x.val ≠ t) (hxs : x.val ≠ s)
      (inside : ∀ w, w ≠ t → w ≠ s → w ≠ u ∧ w ≠ v) :
      ∃ d : Dart G, d.vertex = t ∧ d.reverse.vertex ∈ Subtype.val '' C.supp := by
    let H := G.toSimpleGraph.induce {w | w ≠ s}
    let a : {w : ℕ // w ≠ s} := ⟨t, hts⟩
    let b : {w : ℕ // w ≠ s} := ⟨x.val, hxs⟩
    have hreach : H.Reachable a b :=
      reachable_delete_of_isVertexConnected hconn ht hxG hs hts hxs
    obtain ⟨p, hp, hr⟩ := hreach.exists_adj_reachable_after_delete
      (fun h => hxt (congrArg Subtype.val h))
    let project : (H.induce {w | w ≠ a}) →g K :=
      ⟨fun w => ⟨w.val.val, inside _ (fun h => w.property (Subtype.ext h)) w.val.property⟩,
        fun h => h⟩
    have hpC : project p ∈ C.supp :=
      (SimpleGraph.ConnectedComponent.eq.mpr (hr.map project)).trans hx
    obtain ⟨d, hd, hend⟩ := Dart.exists_of_adj (show G.toSimpleGraph.Adj t p.val.val from hp)
    exact ⟨d, hd, project p, hpC, hend.symm⟩
  obtain ⟨a, ha, haC⟩ := enter hu hv huv x.property.1 x.property.2 (fun _ ht hs => ⟨ht, hs⟩)
  obtain ⟨b, hb, hbC⟩ := enter hv hu huv.symm x.property.2 x.property.1 (fun _ ht hs => ⟨hs, ht⟩)
  exact ⟨a, b, ha, hb, haC, hbC⟩

end Cslib.Complexity.Graph
