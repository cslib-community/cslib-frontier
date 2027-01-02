/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Reachability when edges are added or deleted

Adding the edge `uv` to a graph connects `x` and `y` exactly when they were connected before, or
one of them was connected to `u` and the other one to `v`. In a forest, deleting two sets of edges
separates no pair of vertices that neither deletion separates on its own, because a forest has only
one path between two vertices. In a cycle this fails: with one edge deleted on each of the two
paths between `x` and `y`, both single deletions leave `x` and `y` connected.

## Main results

* `Cslib.ForMathlib.SimpleGraph.reachable_sup_edge_iff`: reachability after adding one edge.
* `Cslib.ForMathlib.SimpleGraph.reachable_deleteEdges_union_iff_of_isAcyclic`: reachability in a
  forest after deleting two sets of edges.
* `Cslib.ForMathlib.SimpleGraph.reachable_fromRel_eq_eqvGen`: reachability in the graph of a
  relation is the equivalence relation that it generates.
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

variable {V : Type*}

/-- After the edge `uv` is added, `x` and `y` are connected exactly when they were connected before
or the new edge joins their two components. -/
theorem reachable_sup_edge_iff {G : SimpleGraph V} {u v x y : V} :
    (G ⊔ edge u v).Reachable x y ↔ G.Reachable x y ∨
      (G.Reachable x u ∧ G.Reachable v y) ∨ (G.Reachable x v ∧ G.Reachable u y) := by
  have hle : G ≤ G ⊔ edge u v := le_sup_left
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .inl .rfl
    | @cons x w y h _ ih =>
      have hx : G.Reachable x x := .rfl
      rw [sup_adj, edge_adj] at h
      rcases h with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact ih.imp h.reachable.trans <| .imp (.imp_left h.reachable.trans)
          (.imp_left h.reachable.trans)
      all_goals tauto
  · have huv : (G ⊔ edge u v).Reachable u v := by
      obtain rfl | h := eq_or_ne u v
      exacts [.rfl, Adj.reachable (.inr (by simp [edge_adj, h]))]
    rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [h.mono hle, (h₁.mono hle).trans (huv.trans (h₂.mono hle)),
      (h₁.mono hle).trans (huv.symm.trans (h₂.mono hle))]

/-- If neither of two deletions of edges separates `x` and `y` in a forest, then both together do
not separate them: the only path from `x` to `y` avoids both sets of edges. -/
theorem reachable_deleteEdges_union_iff_of_isAcyclic {F : SimpleGraph V} (hF : F.IsAcyclic)
    {s t : Set (Sym2 V)} {x y : V} : (F.deleteEdges (s ∪ t)).Reachable x y ↔
      (F.deleteEdges s).Reachable x y ∧ (F.deleteEdges t).Reachable x y := by
  refine ⟨fun h => ⟨h.mono (F.deleteEdges_anti Set.subset_union_left),
    h.mono (F.deleteEdges_anti Set.subset_union_right)⟩, fun ⟨hs, ht⟩ => ?_⟩
  obtain ⟨p, hp⟩ := hs.exists_isPath
  obtain ⟨q, hq⟩ := ht.exists_isPath
  have hpq : p.mapLe (F.deleteEdges_le s) = q.mapLe (F.deleteEdges_le t) :=
    congrArg Subtype.val ((hF.subsingleton_path x y).elim ⟨_, hp.mapLe _⟩ ⟨_, hq.mapLe _⟩)
  refine ⟨(p.mapLe (F.deleteEdges_le s)).toDeleteEdges _ fun e he => ?_⟩
  have h₁ := p.edges_subset_edgeSet (Walk.edges_mapLe_eq_edges (F.deleteEdges_le s) p ▸ he)
  have h₂ := q.edges_subset_edgeSet
    (Walk.edges_mapLe_eq_edges (F.deleteEdges_le t) q ▸ hpq ▸ he)
  rw [edgeSet_deleteEdges] at h₁ h₂
  exact fun h => h.elim h₁.2 h₂.2

/-- Reachability in the graph of a relation is the equivalence relation that it generates. -/
theorem reachable_fromRel_eq_eqvGen (r : V → V → Prop) :
    (fromRel r).Reachable = Relation.EqvGen r := by
  rw [show fromRel r = fromRel (Relation.SymmGen r) by ext; simp [Relation.SymmGen, or_comm],
    reachable_fromRel_eq_reflTransGen, ← Relation.eqvGen_eq_reflTransGen, Relation.eqvGen_symmGen]

end Cslib.ForMathlib.SimpleGraph
