/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.MultigraphDefs
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.Walks
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

theorem ends_eq_iff {e : E} {v w : V} :
    G.ends e = s(v, w) ↔ G.tail e = v ∧ G.head e = w ∨ G.tail e = w ∧ G.head e = v := Sym2.eq_iff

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

/-- Every graph of Mathlib that uses all the vertices and edges arises in this way. -/
theorem exists_toGraph_eq (H : Graph V E) (hV : H.vertexSet = Set.univ) (hE : H.edgeSet
    = Set.univ) :
    ∃ G : Multigraph V E, G.toGraph = H := by
  choose tail head h using fun e => (H.edge_mem_iff_exists_isLink e).1 (hE ▸ Set.mem_univ e)
  exact ⟨⟨tail, head⟩, Graph.ext hV.symm fun e _ _ => (h e).isLink_iff_sym2_eq.symm⟩

theorem toGraph_loopless_iff : G.toGraph.Loopless ↔ G.IsLoopless :=
  ⟨fun h e eq => h.not_isLoopAt e (G.head e) (G.ends_eq_iff.2 (.inl ⟨eq, rfl⟩)),
    fun h =>
        ⟨fun e _ loop =>
        h e ((G.ends_eq_iff.1 loop).elim (fun a =>
        a.1.trans a.2.symm) fun a => a.1.trans a.2.symm)⟩⟩

theorem toGraph_simple_iff : G.toGraph.Simple ↔ G.IsSimple :=
  ⟨fun h =>
      ⟨G.toGraph_loopless_iff.1 h.toLoopless, fun _ f eq =>
          h.eq_of_isLink (x := G.tail f) (y := G.head f) eq rfl⟩,
    fun h =>
        have := G.toGraph_loopless_iff.2 h.1; ⟨fun _ _ _ _ a b => h.2 (Eq.trans a (Eq.symm b))⟩⟩

theorem reachable_tail_head (e : E) : G.toSimpleGraph.Reachable (G.tail e) (G.head e) := by
  by_cases h : G.tail e = G.head e
  · rw [h]
  · exact SimpleGraph.Adj.reachable ⟨⟨e, rfl⟩, h⟩

/-- A function that agrees at the two ends of every edge is constant on each component. -/
theorem apply_eq_of_reachable {W : Type*} {f : V → W} (h : ∀ e,
    f (G.tail e) = f (G.head e)) {u v : V}
    (r : G.toSimpleGraph.Reachable u v) : f u = f v :=
  SimpleGraph.Reachable.apply_eq r fun a b ⟨⟨e, he⟩, _⟩ =>
      by have := h e; rw [ends_eq_iff] at he; grind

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

theorem card_cut [DecidableEq V] (S : Finset V) : #(G.cut S) = ∑ e,
    if G.tail e ∈ S ↔ G.head e ∉ S then 1 else 0 := by
  rw [← card_filter]; congr 1; ext; simp

theorem card_edgesWithin [DecidableEq V] (S : Finset V) :
    #(G.edgesWithin S) = ∑ e, if G.tail e ∈ S ∧ G.head e ∈ S then 1 else 0 := by
  rw [← card_filter]; congr 1; ext; simp

/-- The size of a cut is submodular. -/
theorem card_cut_union_add_card_cut_inter_le [DecidableEq V] (S T : Finset V) :
    #(G.cut (S ∪ T)) + #(G.cut (S ∩ T)) ≤ #(G.cut S) + #(G.cut T) := by
  simp only [card_cut, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases G.tail e ∈ S <;>
      by_cases G.head e ∈ S <;> by_cases G.tail e ∈ T <;> by_cases G.head e ∈ T <;> simp [*]

theorem preconnected_iff_cut_nonempty [Finite V] :
    G.toSimpleGraph.Preconnected ↔ ∀ S : Finset V, ∀ u ∈ S, ∀ v ∉ S, (G.cut S).Nonempty := by
  have := Fintype.ofFinite V
  classical
  refine ⟨fun h S u hu v hv => by_contra fun n => ?_, fun h u v => by_contra fun hv => ?_⟩
  · refine hv ((G.apply_eq_of_reachable (f := (· ∈ S)) (fun e => ?_) (h u v)).mp hu)
    have : e ∉ G.cut S := fun he => n ⟨e, he⟩
    rw [mem_cut] at this
    exact propext (by tauto)
  · obtain ⟨e, he⟩ := h {w | G.toSimpleGraph.Reachable u w} u (by simp) v (by simpa)
    simp only [mem_cut, mem_filter, mem_univ, true_and] at he
    have : G.toSimpleGraph.Reachable u (G.tail e) ↔ G.toSimpleGraph.Reachable u (G.head e) :=
      ⟨(·.trans (G.reachable_tail_head e)), (·.trans (G.reachable_tail_head e).symm)⟩
    tauto

theorem degree_eq [DecidableEq V] (v : V) : G.degree v = #{e |
    G.tail e = v} + #{e | G.head e = v} := by
  unfold degree; congr 2 <;> ext <;> simp

theorem sum_degree_mul [Fintype V] [Semiring R] (f : V → R) :
    ∑ v, G.degree v * f v = ∑ e, (f (G.tail e) + f (G.head e)) := by
  classical
  simp only [degree_eq, card_filter, ← sum_add_distrib, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  simp [add_mul, sum_add_distrib]

/-- The handshake lemma. -/
theorem sum_degrees_eq_twice_card_edges [Fintype V] : ∑ v, G.degree v = 2 * Fintype.card E := by
  simpa [mul_comm] using G.sum_degree_mul fun _ => (1 : ℕ)

theorem sum_degree_eq [Finite V] (S : Finset V) : ∑ v ∈ S,
    G.degree v = 2 * #(G.edgesWithin S) + #(G.cut S) := by
  have := Fintype.ofFinite V
  classical
  have := G.sum_degree_mul fun v => if v ∈ S then (1 : ℕ) else 0
  simp only [Nat.cast_id, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter] at this
  rw [this, card_cut, card_edgesWithin, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by by_cases G.tail e ∈ S <;> by_cases G.head e ∈ S <;> simp [*]

theorem adjMatrix_apply [DecidableEq V] [Semiring R] (v w : V) : G.adjMatrix R v w =
    ∑ e, ((if G.tail e = v ∧ G.head e = w then 1 else 0) + if G.tail e = w ∧ G.head e
        = v then 1 else 0) := by
  simp only [adjMatrix, of_apply, card_filter, ← sum_add_distrib, Nat.cast_sum]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp [one_add_one_eq_two]

@[simp] theorem transpose_adjMatrix [NatCast R] : (G.adjMatrix R)ᵀ = G.adjMatrix R := by
  ext v w; simp only [adjMatrix, transpose_apply, of_apply, Nat.add_comm]

variable [Fintype V]

theorem adjMatrix_mulVec_apply [DecidableEq V] [Semiring R] (x : V
    → R) (v : V) : (G.adjMatrix R *ᵥ x) v =
    ∑ e, ((if G.tail e = v then x (G.head e) else 0) + if G.head e = v then x (G.tail e) else 0) :=
        by
  simp only [mulVec, dotProduct, adjMatrix_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [add_mul, sum_add_distrib]
  congr 1 <;> split_ifs with h <;> simp [h]

theorem dotProduct_adjMatrix_mulVec [CommSemiring R] (x y : V → R) :
    x ⬝ᵥ G.adjMatrix R *ᵥ y = ∑ e, (x (G.tail e) * y (G.head e) + x (G.head e) * y (G.tail e)) := by
  classical
  simp only [dotProduct, adjMatrix_mulVec_apply, mul_sum]
  rw [sum_comm]
  simp [mul_add, sum_add_distrib]

theorem sum_adjMatrix [Semiring R] (v : V) : ∑ w, G.adjMatrix R v w = G.degree v := by
  classical
  simpa [mulVec, dotProduct, degree_eq, sum_add_distrib] using G.adjMatrix_mulVec_apply (fun _ =>
      (1 : R)) v

/-- The quadratic form of the Laplacian. -/
theorem sum_sq_sub [CommRing R] (x : V → R) :
    ∑ e, (x (G.tail e) - x (G.head e)) ^ 2 = ∑ v,
        G.degree v * (x v * x v) - x ⬝ᵥ G.adjMatrix R *ᵥ x := by
  rw [sum_degree_mul, dotProduct_adjMatrix_mulVec, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ => by ring

end Multigraph

namespace Bipartite
variable {L R : Type*} (N : L → Finset R) {S : Finset L} {v : R}

@[simp] theorem mem_neighbors : v ∈ neighbors N S ↔ ∃ i ∈ S, v ∈ N i := by simp [neighbors]

theorem neighbors_eq [DecidableEq R] (S : Finset L) : neighbors N S = S.biUnion N := by ext; simp

theorem neighbors_mono {T : Finset L} (h : S ⊆ T) : neighbors N S ⊆ neighbors N T := fun v => by
  simp only [mem_neighbors]; exact fun ⟨i, hi, hv⟩ => ⟨i, h hi, hv⟩

@[simp] theorem mem_uniqueNeighbors : v ∈ uniqueNeighbors N S ↔ ∃! i, i ∈ S ∧ v ∈ N i := by
  simp only [uniqueNeighbors, mem_filter, mem_neighbors]
  exact ⟨And.right, fun h => ⟨h.exists, h⟩⟩

theorem mem_uniqueNeighbors_iff_card [DecidableEq R] : v ∈ uniqueNeighbors N S ↔ #{i ∈ S |
    v ∈ N i} = 1 := by
  simp only [mem_uniqueNeighbors, card_eq_one, eq_singleton_iff_unique_mem, mem_filter,
      ExistsUnique]

theorem uniqueNeighbors_subset : uniqueNeighbors N S ⊆ neighbors N S := fun _ h =>
  (mem_neighbors N).2 ((mem_uniqueNeighbors N).1 h).exists

/-- Every neighbor that is not unique uses up two edges. -/
theorem two_mul_card_neighbors_le (S : Finset L) :
    2 * #(neighbors N S) ≤ ∑ i ∈ S, #(N i) + #(uniqueNeighbors N S) := by
  classical
  have count {T : Finset R} (h : T ⊆ neighbors N S) : #T = ∑ v ∈ neighbors N S,
      if v ∈ T then 1 else 0 := by
    rw [sum_ite_mem, inter_eq_right.2 h, card_eq_sum_ones]
  rw [sum_congr rfl fun i hi =>
      count (T := N i) fun v hv => (mem_neighbors N).2 ⟨i, hi, hv⟩, sum_comm,
    count (uniqueNeighbors_subset N), ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨i, hi⟩ := (mem_neighbors N).1 hv
  have : 0 < #{i ∈ S | v ∈ N i} := card_pos.2 ⟨i, mem_filter.2 hi⟩
  simp only [← card_filter, mem_uniqueNeighbors_iff_card]
  split_ifs <;> omega

/-- With left degrees at most `k`, expansion `c` gives boundary expansion `2c - k`. -/
theorem IsExpander.isBoundaryExpander {N : L
    → Finset R} {r c : ℝ} {k : ℕ} (h : IsExpander N r c) (hk : ∀ i, #(N i) ≤ k) :
    IsBoundaryExpander N r (2 * c - k) := fun S hS => by
  have : ∑ i ∈ S, #(N i) ≤ #S * k := by simpa using sum_le_sum (s := S) fun i _ => hk i
  have : (2 * #(neighbors N S) : ℝ) ≤ #S * k + #(uniqueNeighbors N S) := by
    exact_mod_cast (two_mul_card_neighbors_le N S).trans (Nat.add_le_add_right this _)
  linarith [h S hS]

theorem IsBoundaryExpander.isExpander {N : L
    → Finset R} {r c : ℝ} (h : IsBoundaryExpander N r c) : IsExpander N r c :=
  fun S hS => (h S hS).trans (by exact_mod_cast card_le_card (uniqueNeighbors_subset N))

end Bipartite

end Cslib.CryptoNotes
