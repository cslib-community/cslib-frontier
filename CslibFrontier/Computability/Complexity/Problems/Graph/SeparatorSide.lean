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
import Mathlib.Data.Finset.Sum

/-!
# Indexed graph sides at two separator vertices

The side specified by an interior vertex set retains the declared interior and terminal
vertices. It takes all listed edges within this set that touch the interior, preserving
their occurrence order and end tags. The finite enumeration includes each component that
meets the declared vertices and each indexed edge whose endpoints are both terminals.
When the interior is a whole component after deleting the terminals, every occurrence
with a nonterminal endpoint belongs to exactly one such side.
-/

public section

namespace Cslib.Complexity.Graph

open Cslib.ForMathlib.SimpleGraph (IsVertexConnected)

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

private theorem notMem_separatorSideEdges_of_terminal_ends {G : Graph} {u v : ℕ}
    (e : Fin G.edges.length)
    (ht : ∀ b : Bool, Dart.vertex (G := G) (e, b) = u ∨ Dart.vertex (e, b) = v)
    (C : (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}).ConnectedComponent) :
    e ∉ G.separatorSideEdges u v (G.separatorComponentVertices u v C) := by
  intro he
  have h := ((G.mem_separatorSideEdges u v _ e).mp he).1
  obtain ⟨b, hb⟩ : ∃ b : Bool, Dart.vertex (G := G) (e, b) ∈
      G.separatorComponentVertices u v C := h.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  obtain ⟨x, _, hx⟩ := ((mem_separatorComponentVertices C _).mp hb).2
  exact (ht b).elim (fun h => x.property.1 (hx.trans h)) (fun h => x.property.2 (hx.trans h))

/-- An indexed edge with a nonterminal endpoint belongs to exactly one separator side.
Edges with both endpoints at the terminals are excluded from every side. -/
theorem separatorSideEdges_partition {G : Graph} (u v : ℕ)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (e : Fin G.edges.length) :
    ((∀ b : Bool, Dart.vertex (e, b) = u ∨ Dart.vertex (e, b) = v) ∧
      ∀ C, e ∉ G.separatorSideEdges u v (G.separatorComponentVertices u v C)) ∨
    ∃! C, e ∈ G.separatorSideEdges u v (G.separatorComponentVertices u v C) := by
  let K := G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v}
  by_cases ht : ∀ b : Bool, Dart.vertex (e, b) = u ∨ Dart.vertex (e, b) = v
  · exact Or.inl ⟨ht, notMem_separatorSideEdges_of_terminal_ends e ht⟩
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
    (hconn : IsVertexConnected G.induced 2)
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
    (hconn : IsVertexConnected G.induced 2)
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

/-- A separator piece is a component after deleting the two terminals, or a single
indexed edge with both ends at the terminals. -/
abbrev SeparatorPiece (G : Graph) (u : ℕ) (v : {w : ℕ // w ≠ u}) :=
  (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v.val}).ConnectedComponent ⊕
    Fin G.edges.length

open Classical in
/-- Enumerate the components meeting the declarations, and the indexed terminal-only edges.
Each surviving declared vertex contributes its component, with duplicates removed. -/
noncomputable def separatorPieces (G : Graph) (u : ℕ) (v : {w : ℕ // w ≠ u}) :
    Finset (G.SeparatorPiece u v) :=
  let K := G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v.val}
  let labels := G.vertices.toFinset.filter fun w => w ≠ u ∧ w ≠ v.val
  let components := labels.attach.image fun w =>
    let ⟨_, hneU, hneV⟩ := Finset.mem_filter.mp w.property
    K.connectedComponentMk ⟨w.val, hneU, hneV⟩
  components.disjSum (Finset.univ.filter fun e =>
    ∀ tag : Bool, Dart.vertex (G := G) (e, tag) = u ∨ Dart.vertex (e, tag) = v.val)

/-- A component occurs in the enumeration precisely when it contains a declared label. -/
theorem mem_separatorPieces_component (G : Graph) (u : ℕ) (v : {w : ℕ // w ≠ u})
    (C : (G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v.val}).ConnectedComponent) :
    Sum.inl C ∈ G.separatorPieces u v ↔ ∃ x ∈ C.supp, x.val ∈ G.vertices := by
  classical
  rw [separatorPieces, Finset.inl_mem_disjSum, Finset.mem_image]
  constructor
  · rintro ⟨w, _, hC⟩
    have hw := Finset.mem_filter.mp w.property
    exact ⟨⟨w.val, hw.2.1, hw.2.2⟩,
      (C.mem_supp_iff _).mpr hC, List.mem_toFinset.mp hw.1⟩
  · rintro ⟨x, hx, hdecl⟩
    have hw : x.val ∈ G.vertices.toFinset.filter (fun w => w ≠ u ∧ w ≠ v.val) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hdecl, x.property⟩
    exact ⟨⟨x.val, hw⟩, Finset.mem_attach _ _, (C.mem_supp_iff _).mp hx⟩

/-- A singleton edge piece occurs precisely when both its endpoints are terminals. -/
theorem mem_separatorPieces_edge (G : Graph) (u : ℕ) (v : {w : ℕ // w ≠ u})
    (e : Fin G.edges.length) : Sum.inr e ∈ G.separatorPieces u v ↔
      ∀ tag : Bool, Dart.vertex (G := G) (e, tag) = u ∨ Dart.vertex (e, tag) = v.val := by
  classical
  rw [separatorPieces, Finset.inr_mem_disjSum, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Read the original indexed edge occurrences in a separator piece. -/
@[expose] noncomputable def separatorPieceEdges (G : Graph) (u : ℕ) (v : {w : ℕ // w ≠ u}) :
    G.SeparatorPiece u v → Finset (Fin G.edges.length)
  | .inl C => G.separatorSideEdges u v.val (G.separatorComponentVertices u v.val C)
  | .inr e => {e}

/-- The enumerated pieces partition the indexed edges when all endpoints are declared. -/
theorem existsUnique_separatorPiece_of_edge {G : Graph} {u : ℕ} (v : {w : ℕ // w ≠ u})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (e : Fin G.edges.length) :
    ∃! p, p ∈ G.separatorPieces u v ∧ e ∈ G.separatorPieceEdges u v p := by
  rcases separatorSideEdges_partition u v.val hG e with ⟨ht, hnone⟩ | ⟨C, hC, huniq⟩
  · refine ⟨.inr e, ⟨(G.mem_separatorPieces_edge u v e).mpr ht, Finset.mem_singleton_self e⟩, ?_⟩
    rintro (E | f) ⟨_, hp⟩
    · exact (hnone E hp).elim
    · exact congrArg Sum.inr (Finset.mem_singleton.mp hp).symm
  · have hlabel : ∃ x ∈ C.supp, x.val ∈ G.vertices := by
      have h := ((G.mem_separatorSideEdges u v.val _ e).mp hC).1
      have hex : ∃ w, w ∈ G.separatorComponentVertices u v.val C :=
        h.elim (fun hx => ⟨_, hx⟩) (fun hx => ⟨_, hx⟩)
      obtain ⟨w, hw⟩ := hex
      obtain ⟨hd, x, hx, rfl⟩ := (mem_separatorComponentVertices C w).mp hw
      exact ⟨x, hx, hd⟩
    refine ⟨.inl C, ⟨(G.mem_separatorPieces_component u v C).mpr hlabel, hC⟩, ?_⟩
    rintro (E | f) ⟨hf, hp⟩
    · exact congrArg Sum.inl (huniq E hp)
    · have he : e = f := Finset.mem_singleton.mp hp
      subst f
      exact (notMem_separatorSideEdges_of_terminal_ends e
        ((G.mem_separatorPieces_edge u v e).mp hf) C hC).elim

/-- Different enumerated pieces retain disjoint edge occurrences. -/
theorem disjoint_separatorPieceEdges {G : Graph} {u : ℕ} (v : {w : ℕ // w ≠ u})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) {p q : G.SeparatorPiece u v}
    (hp : p ∈ G.separatorPieces u v) (hq : q ∈ G.separatorPieces u v) (hne : p ≠ q) :
    Disjoint (G.separatorPieceEdges u v p) (G.separatorPieceEdges u v q) := by
  apply Finset.disjoint_left.mpr
  intro e hep heq
  obtain ⟨_, _, huniq⟩ := existsUnique_separatorPiece_of_edge v hG e
  exact hne ((huniq p ⟨hp, hep⟩).trans (huniq q ⟨hq, heq⟩).symm)

/-- Two separator pieces that meet at a nonterminal dart vertex are the same piece. -/
theorem separatorPiece_eq_of_common_interior {G : Graph} {u : ℕ}
    (v : {w : ℕ // w ≠ u}) {p q : G.SeparatorPiece u v}
    (hp : p ∈ G.separatorPieces u v) (hq : q ∈ G.separatorPieces u v)
    {d e : Dart G} (hd : d.1 ∈ G.separatorPieceEdges u v p)
    (he : e.1 ∈ G.separatorPieceEdges u v q)
    (hv : d.vertex = e.vertex) (hu : d.vertex ≠ u) (hneq : d.vertex ≠ v.val) : p = q := by
  let K := G.toSimpleGraph.induce {w | w ≠ u ∧ w ≠ v.val}
  let x : {w : ℕ // w ≠ u ∧ w ≠ v.val} := ⟨d.vertex, hu, hneq⟩
  have component {p : G.SeparatorPiece u v} (hp : p ∈ G.separatorPieces u v)
      (f : Dart G) (hf : f.1 ∈ G.separatorPieceEdges u v p)
      (h : f.vertex = d.vertex) : p = .inl (K.connectedComponentMk x) := by
    rcases p with C | i
    · have hm : f.vertex ∈ G.separatorComponentVertices u v.val C :=
        (((G.mem_separatorSideEdges u v.val _ f.1).mp hf).2 f.2).resolve_right
          (fun ht => ht.elim (fun hf' => hu (h.symm.trans hf'))
            (fun hf' => hneq (h.symm.trans hf')))
      obtain ⟨y, hy, heq⟩ := ((mem_separatorComponentVertices C _).mp hm).2
      have hyx : y = x := Subtype.ext (heq.trans h)
      exact congrArg Sum.inl ((C.mem_supp_iff x).mp (hyx ▸ hy)).symm
    · have hi : f.1 = i := Finset.mem_singleton.mp hf
      have ht := (G.mem_separatorPieces_edge u v i).mp hp f.2
      rw [← hi] at ht
      exact (ht.elim (fun ht => hu (h.symm.trans ht)) (fun ht => hneq (h.symm.trans ht))).elim
  exact (component hp d hd rfl).trans (component hq e he hv.symm).symm

/-- Read an original dart from the enumerated piece containing its indexed edge.
The inverse records that unique piece and keeps the original end tag. -/
@[expose] noncomputable def separatorPieceDartEquiv (G : Graph) (u : ℕ) (v : {w : ℕ // w ≠ u})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) :
    (Σ p : ↥(G.separatorPieces u v), {d : Dart G // d.1 ∈ G.separatorPieceEdges u v p.val}) ≃
      Dart G :=
  Equiv.ofBijective (fun x => x.2.val) ⟨by
    rintro ⟨p, d, hd⟩ ⟨q, e, he⟩ h
    change d = e at h
    subst e
    obtain ⟨_, _, unique⟩ := existsUnique_separatorPiece_of_edge v hG d.1
    have hpq : p = q := Subtype.ext ((unique p.val ⟨p.property, hd⟩).trans
      (unique q.val ⟨q.property, he⟩).symm)
    subst q
    rfl, by
    intro d
    obtain ⟨p, ⟨hp, hd⟩, _⟩ := existsUnique_separatorPiece_of_edge v hG d.1
    exact ⟨⟨⟨p, hp⟩, ⟨d, hd⟩⟩, rfl⟩⟩

/-- In a loopless 2-connected graph, each enumerated piece has an outgoing representative
at each terminal. The representatives enter the component or are the two ends of the edge. -/
theorem exists_darts_separatorPiece {G : Graph} {u : ℕ} (v : {w : ℕ // w ≠ u})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    (hconn : IsVertexConnected G.induced 2)
    (hloop : ∀ d : Dart G, d.reverse.vertex ≠ d.vertex) (hu : u ∈ G.vertices)
    (hv : v.val ∈ G.vertices) (p : G.SeparatorPiece u v) (hp : p ∈ G.separatorPieces u v) :
    ∃ a b : Dart G, a.vertex = u ∧ b.vertex = v.val ∧
      a.1 ∈ G.separatorPieceEdges u v p ∧ b.1 ∈ G.separatorPieceEdges u v p ∧
      match p with
      | .inl C => (a.reverse.vertex ∈ Subtype.val '' C.supp) ∧
          b.reverse.vertex ∈ Subtype.val '' C.supp
      | .inr _ => b = a.reverse := by
  rcases p with C | e
  · obtain ⟨a, b, ha, hb, haC, hbC⟩ := Dart.exists_into_separating_component hconn hu hv
      v.property.symm C ((G.mem_separatorPieces_component u v C).mp hp)
    have enters (d : Dart G) (hd : d.reverse.vertex ∈ Subtype.val '' C.supp) :
        d.1 ∈ G.separatorPieceEdges u v (Sum.inl C) := by
      have h := (mem_separatorComponentVertices C _).mpr
        ⟨RotationSystem.vertex_mem hG d.reverse, hd⟩
      apply (mem_separatorSideEdges_component C hG d.1).mpr
      rcases d with ⟨_, _ | _⟩
      · exact Or.inr h
      · exact Or.inl h
    exact ⟨a, b, ha, hb, enters a haC, enters b hbC, haC, hbC⟩
  · have ht := (G.mem_separatorPieces_edge u v e).mp hp
    have hf := Finset.mem_singleton_self e
    rcases ht false with ha | ha
    · have hb := (ht true).resolve_left (fun h => hloop (e, false) (h.trans ha.symm))
      exact ⟨(e, false), (e, true), ha, hb, hf, hf, rfl⟩
    · have hb := (ht true).resolve_right (fun h => hloop (e, false) (h.trans ha.symm))
      exact ⟨(e, true), (e, false), hb, ha, hf, hf, rfl⟩

end Cslib.Complexity.Graph
