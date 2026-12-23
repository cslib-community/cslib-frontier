/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.MultigraphDefs
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

/-! # Degrees, cuts and the adjacency matrix of a multigraph, and neighborhoods in a bipartite graph

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset _root_.Matrix

namespace Multigraph
variable {V E R : Type*} (G : Multigraph V E)

@[simp] theorem toSimpleGraph_adj {v w : V} : G.toSimpleGraph.Adj v w ↔ (∃ e, G.ends e = s(v,
    w)) ∧ v ≠ w := Iff.rfl

@[simp] theorem mem_ends {e : E} {v : V} : v ∈ G.ends e ↔ v = G.tail e ∨ v = G.head e :=
    Sym2.mem_iff

/-- The same graph in Mathlib's terms, without the order of the ends. -/
def toGraph : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e v w := G.ends e = s(v, w)
  isLink_symm _ _ := ⟨fun _ _ h => h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h k :=
      (Sym2.eq_iff.1 (h.symm.trans k)).imp And.left And.left
  edge_mem_iff_exists_isLink _ := iff_of_true trivial ⟨_, _, rfl⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp] theorem toGraph_isLink {e : E} {v w : V} : G.toGraph.IsLink e v w ↔ G.ends e = s(v, w) :=
    Iff.rfl

variable [Fintype E]

@[simp] theorem mem_cut {S : Finset V} {e : E} : e ∈ G.cut S ↔ (G.tail e ∈ S ↔ G.head e ∉ S) :=
    by simp [cut]

@[simp] theorem mem_edgesWithin {S : Finset V} {e : E} : e ∈ G.edgesWithin S ↔ G.tail e ∈ S
    ∧ G.head e ∈ S := by
  simp [edgesWithin]

@[simp] theorem cut_empty : G.cut ∅ = ∅ := by ext; simp

@[simp] theorem cut_univ [Fintype V] : G.cut univ = ∅ := by ext; simp

@[simp] theorem cut_compl [Fintype V] [DecidableEq V] (S : Finset V) : G.cut Sᶜ = G.cut S := by
  ext; simp only [mem_cut, mem_compl]; tauto

@[simp] theorem transpose_adjMatrix [NatCast R] : (G.adjMatrix R)ᵀ = G.adjMatrix R := by
  ext v w; simp only [adjMatrix, transpose_apply, of_apply, Nat.add_comm]

variable [Fintype V]

end Multigraph

namespace Bipartite
variable {L R : Type*} (N : L → Finset R) {S : Finset L} {v : R}

@[simp] theorem mem_neighbors : v ∈ neighbors N S ↔ ∃ i ∈ S, v ∈ N i := by simp [neighbors]

@[simp] theorem mem_uniqueNeighbors : v ∈ uniqueNeighbors N S ↔ ∃! i, i ∈ S ∧ v ∈ N i := by
  simp only [uniqueNeighbors, mem_filter, mem_neighbors]
  exact ⟨And.right, fun h => ⟨h.exists, h⟩⟩

end Bipartite

end Cslib.CryptoNotes
