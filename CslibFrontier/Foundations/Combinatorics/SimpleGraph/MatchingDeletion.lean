/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Tutte
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Matching estimates under vertex deletion

Deleting a set of vertices destroys at most one matched edge per deletion. In the remaining
graph, assign one unit to each component, two extra units to each odd component, and allow two
units of slack for each isolate. This total fits in the vertex count. These two estimates
let us apply Tutte–Berge to the crossing graph of a subcube partition.

## Main results

* `SimpleGraph.ncard_isolated_univ` preserves isolated vertex count under full-set induction.
* `SimpleGraph.Subgraph.IsMatching.exists_subset_compl` retains a large matching.
* `SimpleGraph.oddComponents_add_components_le` bounds the weighted component count.
-/

public section

namespace SimpleGraph

open Finset

/-- Restricting to the full vertex set leaves the number of isolated vertices unchanged. -/
theorem ncard_isolated_univ {V : Type*} (G : SimpleGraph V) :
    {i | (G.induce Set.univ).IsIsolated i}.ncard = {i | G.IsIsolated i}.ncard := by
  apply Set.ncard_congr (fun i _ => i.val)
  · exact fun i hi j => hi ⟨j, trivial⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun i hi => ⟨⟨i, trivial⟩, fun j => hi j, rfl⟩

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Removing a vertex set destroys at most one edge of a matching per removed vertex. -/
theorem Subgraph.IsMatching.exists_subset_compl {M : G.Subgraph} (h : M.IsMatching) (S : Set V) :
    ∃ N : G.Subgraph, N.IsMatching ∧ N.verts ⊆ Sᶜ ∧
      M.edgeSet.ncard ≤ N.edgeSet.ncard + S.ncard := by
  classical
  let N : G.Subgraph :=
    { verts := {x | x ∉ S ∧ ∃ y ∉ S, M.Adj x y}
      Adj := fun x y => x ∉ S ∧ y ∉ S ∧ M.Adj x y
      adj_sub := fun hxy => M.adj_sub hxy.2.2
      edge_vert := fun hxy => ⟨hxy.1, _, hxy.2⟩
      symm := ⟨fun _ _ hxy => ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩⟩ }
  have hn : N.IsMatching := by
    rintro v ⟨hv, w, hw, ha⟩
    exact ⟨w, ⟨hv, hw, ha⟩, fun y hy => h.eq_of_adj_left hy.2.2 ha⟩
  refine ⟨N, hn, fun _ hx => hx.1, ?_⟩
  -- A covered vertex lost outside S has its unique partner in S.
  let partner (x : V) := if hx : x ∈ M.verts then (h hx).exists.choose else x
  have hsub : M.verts ⊆ N.verts ∪ (S ∪ partner '' S) := by
    intro x hx
    by_cases hxs : x ∈ S
    · exact Or.inr (Or.inl hxs)
    obtain ⟨y, hy, -⟩ := h hx
    by_cases hys : y ∈ S
    · have hm := M.edge_vert hy.symm
      refine Or.inr (Or.inr ⟨y, hys, ?_⟩)
      dsimp only [partner]
      rw [dite_eq_left hm]
      exact h.eq_of_adj_left (h hm).exists.choose_spec hy.symm
    exact Or.inl ⟨hxs, y, hys, hy⟩
  have := Set.ncard_le_ncard hsub
  have := Set.ncard_union_le N.verts (S ∪ partner '' S)
  have := Set.ncard_union_le S (partner '' S)
  have := Set.ncard_image_le (f := partner) (s := S)
  have := hn.ncard_verts_eq_two_mul
  have := h.ncard_verts_eq_two_mul
  omega

private theorem singleton_components_le (G : SimpleGraph V) :
    {c : G.ConnectedComponent | c.supp.ncard = 1}.ncard ≤
      {v : V | G.IsIsolated v}.ncard := by
  classical
  choose v hv using fun c : G.ConnectedComponent => c.nonempty_supp
  refine Set.ncard_le_ncard_of_injOn v (fun c hc w hw => ?_)
    (fun c _ d _ h => ConnectedComponent.eq_of_common_vertex (hv c) (h.symm ▸ hv d))
    (Set.toFinite _)
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hc
  have hvx := hv c
  have hwx := (c.mem_supp_congr_adj hw).mp hvx
  rw [hx, Set.mem_singleton_iff] at hvx hwx
  exact hw.ne (hvx.trans hwx.symm)

/-- An odd component other than a singleton has at least three vertices. An even component
pays only for its own contribution to the total number of components. -/
theorem oddComponents_add_components_le (G : SimpleGraph V) :
    2 * G.oddComponents.ncard + Nat.card G.ConnectedComponent ≤
      Nat.card V + 2 * {v : V | G.IsIsolated v}.ncard := by
  classical
  let := Fintype.ofFinite G.ConnectedComponent
  have bound (c : G.ConnectedComponent) :
      2 * (if c ∈ G.oddComponents then 1 else 0) + 1 ≤
        c.supp.ncard + 2 * (if c.supp.ncard = 1 then 1 else 0) := by
    have := (Set.ncard_pos (Set.toFinite _)).mpr c.nonempty_supp
    simp only [oddComponents, Set.mem_ofPred_eq, Nat.odd_iff]
    split_ifs <;> omega
  have count (p : Set G.ConnectedComponent) [DecidablePred (· ∈ p)] :
      (∑ c, if c ∈ p then 1 else 0 : ℕ) = p.ncard := by
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    simp
  have hs := sum_le_sum (s := univ) fun c _ => bound c
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, count, sum_const, card_univ,
    smul_eq_mul, mul_one, G.sum_connectedComponent_ncard_supp] at hs
  have hsing := count {c : G.ConnectedComponent | c.supp.ncard = 1}
  simp only [Set.mem_ofPred_eq] at hsing
  rw [hsing] at hs
  rw [Nat.card_eq_fintype_card]
  exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (singleton_components_le G)) _)

end SimpleGraph
