/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Finset.FirstMissing
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.PerfectElimination
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Greedy coloring along a vertex order

`greedy adj order` colors the tail of `order` first and assigns its head the smallest natural
number absent from its later neighbors. Vertices outside the list retain color zero.
Boolean adjacency need agree with the graph only between listed vertices.
On a distinct list the resulting coloring is proper on its induced subgraph. On a perfect
elimination order, each assigned color is smaller than the size of a clique contained in the
list: the later neighbors of that vertex, together with the vertex itself
([Penev2022, Lemmas 13.3.6 and 13.3.9, pp. 216, 218]). Colors here start at zero rather than one.

## Main definitions

* `Cslib.Algorithms.Lean.GreedyColoring.greedy`: reverse-order greedy coloring.
* `Cslib.Algorithms.Lean.GreedyColoring.coloring`: the proper coloring on the listed vertices.

## Main results

* `Cslib.Algorithms.Lean.GreedyColoring.exists_clique`: a clique certificate for each assigned
  color on a perfect elimination order.
* `Cslib.Algorithms.Lean.GreedyColoring.lt_of_coloring`: optimality against any proper coloring
  of the listed induced subgraph.
* `Cslib.Algorithms.Lean.GreedyColoring.lt_cliqueNum`: the finite ambient clique-number bound.
-/

public section

namespace Cslib.Algorithms.Lean.GreedyColoring

variable {V : Type*} [DecidableEq V]

/-- Colors used by the neighbors of `v` among the vertices in `order`. -/
@[expose] def neighborColors (adj : V → V → Bool) (order : List V) (color : V → ℕ)
    (v : V) : Finset ℕ :=
  (order.toFinset.filter fun w => adj v w).image color

/-- Color from the end of `order` to its beginning, choosing the smallest unused neighbor
color at each vertex. Vertices outside `order` have color zero. -/
@[expose] def greedy (adj : V → V → Bool) : List V → V → ℕ
  | [] => fun _ => 0
  | v :: order =>
    let color := greedy adj order
    let used := neighborColors adj order color v
    Function.update color v (Finset.firstMissing used.card used)

/-- Greedy coloring leaves vertices outside its input list at color zero. -/
theorem greedy_eq_zero_of_notMem {adj : V → V → Bool} {order : List V} {v : V}
    (hv : v ∉ order) : greedy adj order v = 0 := by
  induction order with
  | nil => rfl
  | cons w order ih =>
    rw [List.mem_cons, not_or] at hv
    simpa only [greedy, Function.update_of_ne hv.1] using ih hv.2

variable {G : SimpleGraph V} {adj : V → V → Bool}

private theorem greedy_valid :
    ∀ {order : List V}, (∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v) →
      order.Nodup → ∀ {u v}, u ∈ order → v ∈ order → G.Adj u v →
        greedy adj order u ≠ greedy adj order v := by
  intro order
  induction order with
  | nil => simp
  | cons w order ih =>
    intro hadj horder u v hu hv huv
    obtain ⟨hw, horder⟩ := List.nodup_cons.mp horder
    have hadj' : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v :=
      fun u hu v hv => hadj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
    have hnew := Finset.firstMissing_notMem
      (le_refl (neighborColors adj order (greedy adj order) w).card)
    have hne (v) (hv : v ∈ order) : v ≠ w := fun h => hw (h ▸ hv)
    have hnew_ne (v) (hv : v ∈ order) (hwv : G.Adj w v) :
        Finset.firstMissing (neighborColors adj order (greedy adj order) w).card
          (neighborColors adj order (greedy adj order) w) ≠ greedy adj order v := by
      intro heq
      apply hnew
      rw [heq]
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,
        (hadj w List.mem_cons_self v (List.mem_cons_of_mem _ hv)).mpr hwv⟩, rfl⟩
    simp only [List.mem_cons] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact (G.ne_of_adj huv rfl).elim
    · simpa only [greedy, Function.update_self, Function.update_of_ne (hne _ hv)]
        using hnew_ne v hv huv
    · simpa only [greedy, Function.update_self, Function.update_of_ne (hne _ hu)]
        using (hnew_ne u hu huv.symm).symm
    · simpa only [greedy, Function.update_of_ne (hne _ hu),
        Function.update_of_ne (hne _ hv)] using ih hadj' horder hu hv huv

/-- The greedy algorithm gives a proper coloring of the subgraph induced by any distinct
vertex list; a perfect elimination order is not required for properness. -/
@[expose] def coloring (order : List V)
    (hadj : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v) (horder : order.Nodup) :
    (G.induce {v | v ∈ order}).Coloring ℕ :=
  SimpleGraph.Coloring.mk (fun v => greedy adj order v)
    (fun {u v} huv => by exact greedy_valid hadj horder u.property v.property huv)

/-- On a perfect elimination order, every assigned color is smaller than the size of a
clique contained in the listed vertices. -/
theorem exists_clique {order : List V}
    (hadj : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v)
    (horder : G.IsPerfectEliminationOrder order) {v : V} (hv : v ∈ order) :
    ∃ s : Finset V, (∀ w ∈ s, w ∈ order) ∧ G.IsClique s ∧ greedy adj order v < s.card := by
  induction order with
  | nil => simp at hv
  | cons w order ih =>
    obtain ⟨hw, hnodup⟩ := List.nodup_cons.mp horder.nodup
    rcases List.mem_cons.mp hv with rfl | hv
    · let neighbors := order.toFinset.filter fun u => adj v u
      have hnv : v ∉ neighbors := fun h => hw (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      have hn (u) : u ∈ neighbors ↔ u ∈ order ∧ G.Adj v u := by
        simp only [neighbors, Finset.mem_filter, List.mem_toFinset]
        exact and_congr_right fun hu =>
          hadj v List.mem_cons_self u (List.mem_cons_of_mem _ hu)
      refine ⟨insert v neighbors, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((hn u).mp hu).1
      · rw [Finset.coe_insert]
        apply SimpleGraph.IsClique.insert
        · intro a ha b hb hab
          exact horder.adj_of_cons ((hn a).mp ha).1 ((hn b).mp hb).1 hab
            ((hn a).mp ha).2 ((hn b).mp hb).2
        · intro u hu _
          exact ((hn u).mp hu).2
      · rw [Finset.card_insert_of_notMem hnv, greedy, Function.update_self]
        exact (Finset.firstMissing_lt _ _).trans_le
          (Nat.add_le_add_right Finset.card_image_le 1)
    · obtain ⟨s, hs, hc, hbound⟩ := ih
        (fun u hu v hv => hadj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
        horder.of_cons hv
      refine ⟨s, fun u hu => List.mem_cons_of_mem _ (hs u hu), hc, ?_⟩
      simpa only [greedy, Function.update_of_ne (show v ≠ w from fun h => hw (h ▸ hv))]
        using hbound

/-- Greedy coloring along a perfect elimination order uses fewer than `k` at every listed
vertex whenever the induced subgraph admits a proper coloring with `k` colors. -/
theorem lt_of_coloring {order : List V}
    (hadj : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v)
    (horder : G.IsPerfectEliminationOrder order) {k : ℕ}
    (c : (G.induce {v | v ∈ order}).Coloring (Fin k)) {v : V} (hv : v ∈ order) :
    greedy adj order v < k := by
  obtain ⟨s, hs, hc, hbound⟩ := exists_clique hadj horder hv
  let f : s → Fin k := fun w => c ⟨w, hs w w.property⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    exact c.valid (v := ⟨a, hs a a.property⟩) (w := ⟨b, hs b b.property⟩)
      (hc a.property b.property hne) hab
  have hcard : s.card ≤ k := by simpa using Fintype.card_le_of_injective f hf
  exact hbound.trans_le hcard

/-- On a finite ambient graph, greedy coloring along a perfect elimination order is bounded
by the graph's clique number, even when the order lists only some vertices. -/
theorem lt_cliqueNum [Finite V] {order : List V}
    (hadj : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v)
    (horder : G.IsPerfectEliminationOrder order) {v : V} (hv : v ∈ order) :
    greedy adj order v < G.cliqueNum := by
  obtain ⟨s, -, hc, hbound⟩ := exists_clique hadj horder hv
  exact hbound.trans_le hc.card_le_cliqueNum

end Cslib.Algorithms.Lean.GreedyColoring
