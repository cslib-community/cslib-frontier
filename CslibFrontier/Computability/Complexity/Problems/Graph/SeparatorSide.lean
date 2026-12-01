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
@[expose] noncomputable def separatorComponentVertices (G : Graph) (u : ℕ)
    (v : {w : ℕ // w ≠ u})
    (C : ((G.toSimpleGraph.induce {w | w ≠ u}).induce {w | w ≠ v}).ConnectedComponent) :
    Finset ℕ :=
  G.vertices.toFinset.filter (fun w => w ∈ Subtype.val '' (Subtype.val '' C.supp))

/-- Membership in the finite interior records both declaration and component membership. -/
theorem mem_separatorComponentVertices {G : Graph} {u : ℕ} (v : {w : ℕ // w ≠ u})
    (C : ((G.toSimpleGraph.induce {w | w ≠ u}).induce {w | w ≠ v}).ConnectedComponent) (w : ℕ) :
    w ∈ G.separatorComponentVertices u v C ↔
      w ∈ G.vertices ∧ w ∈ Subtype.val '' (Subtype.val '' C.supp) := by
  classical
  simp [separatorComponentVertices]

/-- The side of a separating component contains exactly the occurrences touching its interior. -/
theorem mem_separatorSideEdges_component {G : Graph} {u : ℕ} (v : {w : ℕ // w ≠ u})
    (C : ((G.toSimpleGraph.induce {w | w ≠ u}).induce {w | w ≠ v}).ConnectedComponent)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (e : Fin G.edges.length) :
    let S := G.separatorComponentVertices u v C
    e ∈ G.separatorSideEdges u v.val S ↔
      Dart.vertex (e, false) ∈ S ∨ Dart.vertex (e, true) ∈ S := by
  intro S
  rw [mem_separatorSideEdges]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have opposite (tag : Bool) (ht : Dart.vertex (G := G) (e, tag) ∈ S) :
      Dart.vertex (G := G) (e, !tag) ∈ S ∨
        Dart.vertex (G := G) (e, !tag) = u ∨ Dart.vertex (G := G) (e, !tag) = v.val := by
    let d : Dart G := (e, tag)
    change d.reverse.vertex ∈ S ∨ d.reverse.vertex = u ∨ d.reverse.vertex = v.val
    by_cases hu : d.reverse.vertex = u
    · exact Or.inr (Or.inl hu)
    by_cases hv : d.reverse.vertex = v.val
    · exact Or.inr (Or.inr hv)
    rcases ((mem_separatorComponentVertices v C _).mp ht).2 with ⟨y, ⟨x, hx, rfl⟩, hxval⟩
    let z : {w : {w : ℕ // w ≠ u} // w ≠ v} :=
      ⟨⟨d.reverse.vertex, hu⟩, fun he => hv (congrArg Subtype.val he)⟩
    have hz : z ∈ C.supp := by
      by_cases he : d.vertex = d.reverse.vertex
      · have h : x = z := Subtype.ext (Subtype.ext (hxval.trans he))
        exact h ▸ hx
      · have hadj := d.adj_vertex_reverse he
        rw [← hxval] at hadj
        exact (C.mem_supp_congr_adj (v := x) (w := z) hadj).mp hx
    exact Or.inl ((mem_separatorComponentVertices v C _).mpr
      ⟨RotationSystem.vertex_mem hG d.reverse, ⟨z.val, ⟨z, hz, rfl⟩, rfl⟩⟩)
  intro tag
  rcases h with h | h <;> cases tag
  · exact Or.inl h
  · exact opposite false h
  · exact opposite true h
  · exact Or.inl h

/-- An indexed edge with a nonterminal endpoint belongs to exactly one separator side.
Edges with both endpoints at the terminals are excluded from every side. -/
theorem separatorSideEdges_partition {G : Graph} {u : ℕ} (v : {w : ℕ // w ≠ u})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (e : Fin G.edges.length) :
    ((∀ b : Bool, Dart.vertex (e, b) = u ∨ Dart.vertex (e, b) = v.val) ∧
      ∀ C, e ∉ G.separatorSideEdges u v.val (G.separatorComponentVertices u v C)) ∨
    ∃! C, e ∈ G.separatorSideEdges u v.val (G.separatorComponentVertices u v C) := by
  let K := (G.toSimpleGraph.induce {w | w ≠ u}).induce {w | w ≠ v}
  by_cases ht : ∀ b : Bool, Dart.vertex (e, b) = u ∨ Dart.vertex (e, b) = v.val
  · left
    refine ⟨ht, fun C he => ?_⟩
    obtain ⟨b, hb⟩ : ∃ b : Bool, Dart.vertex (G := G) (e, b) ∈
        G.separatorComponentVertices u v C :=
      ((mem_separatorSideEdges_component v C hG e).mp he).elim
        (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    obtain ⟨_, ⟨x, _, rfl⟩, hx⟩ := ((mem_separatorComponentVertices v C _).mp hb).2
    exact (ht b).elim (fun h => x.val.property (hx.trans h))
      (fun h => x.property (Subtype.ext (hx.trans h)))
  · right
    push Not at ht
    obtain ⟨b, hu, hv⟩ := ht
    let x : {w : {w : ℕ // w ≠ u} // w ≠ v} :=
      ⟨⟨Dart.vertex (e, b), hu⟩, fun h => hv (congrArg Subtype.val h)⟩
    let C := K.connectedComponentMk x
    refine ⟨C, ?_, ?_⟩
    · have hx : Dart.vertex (G := G) (e, b) ∈ G.separatorComponentVertices u v C :=
        (mem_separatorComponentVertices v C _).mpr
          ⟨RotationSystem.vertex_mem hG (e, b), ⟨x.val, ⟨x, rfl, rfl⟩, rfl⟩⟩
      apply (mem_separatorSideEdges_component v C hG e).mpr
      cases b
      · exact Or.inl hx
      · exact Or.inr hx
    · intro E he
      have hx := (((mem_separatorSideEdges G u v.val _ e).mp he).2 b).resolve_right
        (fun h => h.elim hu hv)
      obtain ⟨_, ⟨y, hy, rfl⟩, hyval⟩ := ((mem_separatorComponentVertices v E _).mp hx).2
      have hyx : y = x := Subtype.ext (Subtype.ext hyval)
      exact ((E.mem_supp_iff x).mp (hyx ▸ hy)).symm

/-- Swapping the deleted terminals gives the same adjacency on the surviving labels. -/
def separatorSwapIso (G : Graph) (u : ℕ) (v : {w : ℕ // w ≠ u}) :
    ((G.toSimpleGraph.induce {w | w ≠ u}).induce {w | w ≠ v}) ≃g
      ((G.toSimpleGraph.induce {w | w ≠ v.val}).induce
        {w | w ≠ (⟨u, v.property.symm⟩ : {w : ℕ // w ≠ v.val})}) where
  toEquiv :=
    ⟨fun x => ⟨⟨x.val.val, fun h => x.property (Subtype.ext h)⟩,
        fun h => x.val.property (congrArg Subtype.val h)⟩,
      fun x => ⟨⟨x.val.val, fun h => x.property (Subtype.ext h)⟩,
        fun h => x.val.property (congrArg Subtype.val h)⟩,
      fun _ => Subtype.ext (Subtype.ext rfl), fun _ => Subtype.ext (Subtype.ext rfl)⟩
  map_rel_iff' := Iff.rfl

/-- Reversing the order of deletion preserves the labeled interior of each component. -/
theorem separatorComponentVertices_swap (G : Graph) (u : ℕ) (v : {w : ℕ // w ≠ u})
    (C : ((G.toSimpleGraph.induce {w | w ≠ u}).induce {w | w ≠ v}).ConnectedComponent) :
    G.separatorComponentVertices v.val ⟨u, v.property.symm⟩
      ((G.separatorSwapIso u v).connectedComponentEquiv C) =
        G.separatorComponentVertices u v C := by
  let e := C.isoEquivSupp (G.separatorSwapIso u v)
  ext w
  simp only [mem_separatorComponentVertices, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
    let y := e.symm ⟨x, hx⟩
    exact ⟨y.val.val, ⟨y.val, y.property, rfl⟩, he⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
    let y := e ⟨x, hx⟩
    exact ⟨y.val.val, ⟨y.val, y.property, rfl⟩, he⟩

/-- The side retains the same indexed occurrences when the terminal names are exchanged. -/
theorem separatorSideEdges_comm (G : Graph) (u v : ℕ) (S : Finset ℕ) :
    G.separatorSideEdges u v S = G.separatorSideEdges v u S := by
  ext e
  simp only [mem_separatorSideEdges]
  constructor <;> intro h <;> exact
    ⟨h.1, fun b => (h.2 b).elim Or.inl (fun h' => Or.inr (Or.comm.mp h'))⟩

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
    {u : ℕ} (v : {w : ℕ // w ≠ u}) (hu : u ∈ G.vertices) (hv : v.val ∈ G.vertices)
    (C : ((G.toSimpleGraph.induce {w | w ≠ u}).induce {w | w ≠ v}).ConnectedComponent)
    (hC : ∃ x ∈ C.supp, x.val.val ∈ G.vertices) :
    ∃ a b : Dart G, a.vertex = u ∧ b.vertex = v.val ∧
      a.reverse.vertex ∈ Subtype.val '' (Subtype.val '' C.supp) ∧
      b.reverse.vertex ∈ Subtype.val '' (Subtype.val '' C.supp) := by
  obtain ⟨x, hx, hxG⟩ := hC
  let K := (G.toSimpleGraph.induce {w | w ≠ u}).induce {w | w ≠ v}
  have hxv : x.val.val ≠ v.val := fun h => x.property (Subtype.ext h)
  have hvReach : (G.toSimpleGraph.induce {w | w ≠ u}).Reachable v x.val :=
    reachable_delete_of_isVertexConnected hconn hv hxG hu v.property x.val.property
  obtain ⟨p, hp, hr⟩ := hvReach.exists_adj_reachable_after_delete x.property
  obtain ⟨b, hb, hb'⟩ := Dart.exists_of_adj (show G.toSimpleGraph.Adj v.val p.val.val from hp)
  have hpC : p ∈ C.supp :=
    (SimpleGraph.ConnectedComponent.eq.mpr hr).trans hx
  let u' : {w : ℕ // w ≠ v.val} := ⟨u, v.property.symm⟩
  let x' : {w : ℕ // w ≠ v.val} := ⟨x.val.val, hxv⟩
  have huReach : (G.toSimpleGraph.induce {w | w ≠ v.val}).Reachable u' x' :=
    reachable_delete_of_isVertexConnected hconn hu hxG hv v.property.symm hxv
  have hx' : x' ≠ u' := fun h => x.val.property (congrArg Subtype.val h)
  obtain ⟨q, hq, hqr⟩ := huReach.exists_adj_reachable_after_delete hx'
  obtain ⟨a, ha, ha'⟩ := Dart.exists_of_adj (show G.toSimpleGraph.Adj u q.val.val from hq)
  let flip := (G.separatorSwapIso u v).symm.toHom
  have hqC : flip q ∈ C.supp := by
    have hmap : K.Reachable (flip q) x := hqr.map flip
    exact (SimpleGraph.ConnectedComponent.eq.mpr hmap).trans hx
  exact ⟨a, b, ha, hb, ⟨(flip q).val, ⟨flip q, hqC, rfl⟩, ha'.symm⟩,
    ⟨p.val, ⟨p, hpC, rfl⟩, hb'.symm⟩⟩

end Cslib.Complexity.Graph
