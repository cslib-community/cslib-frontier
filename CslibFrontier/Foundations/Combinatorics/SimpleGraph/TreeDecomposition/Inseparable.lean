/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeSide
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Finset.Card

/-!
# Treewidth inseparability and weighted tree centroids

Graph-theoretic separator infrastructure for finite simple graphs and trees, following
[RobertsonSeymour1986], [CyganEtAl2015], and [ItsyksonSmirnov2026]:

1. **Treewidth–inseparability duality (`SimpleGraph.exists_isInseparable_of_lt_treewidth`):**
   Every finite simple graph with `4 * k < G.treewidth` contains a vertex subset `W` of size
   `3 * k + 1` (`SimpleGraph.IsInseparable`) such that removing any set `S` of at most `k`
   vertices leaves a connected component of `G - S` (`SimpleGraph.induceComp`) meeting `W` in more
   than `2 * k` vertices. Proved elementarily by strong induction constructing a
   `SimpleGraph.RootedTreeDecomposition` of width `≤ 4 * k` from balanced separators.
2. **Weighted tree centroid (`SimpleGraph.exists_weighted_tree_centroid`):**
   Every finite tree `T` with nonnegative integer vertex weights `w` has a centroid vertex `c`
   whose incident branches `hT.treeSide u c` each carry at most half of the total weight.

## Main definitions

* `SimpleGraph.induceComp`: connected component of a vertex in an induced subgraph `G[U]`.
* `SimpleGraph.IsInseparable`: `(k, 3k + 1)`-inseparable vertex subset.

## Main results

* `SimpleGraph.mem_induceComp`: membership characterization for `induceComp`.
* `SimpleGraph.exists_isInseparable_of_lt_treewidth`: `4 * k < G.treewidth` yields a
  `k`-inseparable vertex subset.
* `SimpleGraph.exists_weighted_tree_centroid`: every finite weighted tree has a balanced centroid.

## References

* [N. Robertson, P. D. Seymour, *Graph Minors. II. Algorithmic Aspects of
  Tree-Width*][RobertsonSeymour1986]
* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
-/

public section

open Finset

namespace SimpleGraph

section SubRooted

variable {V : Type*} [DecidableEq V]

/-- A rooted tree decomposition covering an induced subset `U : Finset V` of vertices of `G`,
represented as a parent array on `Fin (n + 1)` whose bags lie inside `U`. -/
private structure SubRootedDecomp (G : SimpleGraph V) (U : Finset V) (n : ℕ) where
  parent : Fin (n + 1) → Fin (n + 1)
  parent_zero : parent 0 = 0
  parent_lt : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i
  bag : Fin (n + 1) → Finset V
  bag_subset : ∀ i, bag i ⊆ U
  exists_mem_bag : ∀ v ∈ U, ∃ i, v ∈ bag i
  exists_adj_mem_bag : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  top_unique : ∀ v (i j : Fin (n + 1)),
    v ∈ bag i → (i = 0 ∨ v ∉ bag (parent i)) →
    v ∈ bag j → (j = 0 ∨ v ∉ bag (parent j)) → i = j

private def SubRootedDecomp.cast {G : SimpleGraph V} {U U' : Finset V} {n : ℕ}
    (h : U = U') (D : SubRootedDecomp G U n) : SubRootedDecomp G U' n where
  parent := D.parent
  parent_zero := D.parent_zero
  parent_lt := D.parent_lt
  bag := D.bag
  bag_subset i := h ▸ D.bag_subset i
  exists_mem_bag v hv := D.exists_mem_bag v (h ▸ hv)
  exists_adj_mem_bag u hu v hv huv := D.exists_adj_mem_bag u (h ▸ hu) v (h ▸ hv) huv
  top_unique := D.top_unique

private def SubRootedDecomp.singleBag (G : SimpleGraph V) (B : Finset V) :
    SubRootedDecomp G B 0 where
  parent _ := 0
  parent_zero := rfl
  parent_lt i hi := absurd (Fin.eq_zero i) hi
  bag _ := B
  bag_subset _ := Finset.Subset.rfl
  exists_mem_bag _ hv := ⟨0, hv⟩
  exists_adj_mem_bag _ hu _ hv _ := ⟨0, hu, hv⟩
  top_unique _ i j _ _ _ _ := (Fin.eq_zero i).trans (Fin.eq_zero j).symm

/-- Parent function for gluing `D₂` as a child of the root of `D₁`. -/
private def glueParent {n₁ n₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (n₁ + 1))
    (p₂ : Fin (n₂ + 1) → Fin (n₂ + 1)) (i : Fin (n₁ + n₂ + 2)) : Fin (n₁ + n₂ + 2) :=
  if hi : i.val ≤ n₁ then
    ⟨(p₁ ⟨i.val, by omega⟩).val, by have := (p₁ ⟨i.val, by omega⟩).isLt; omega⟩
  else if _ : i.val = n₁ + 1 then
    0
  else
    ⟨n₁ + 1 + (p₂ ⟨i.val - (n₁ + 1), by omega⟩).val,
      by have := (p₂ ⟨i.val - (n₁ + 1), by omega⟩).isLt; omega⟩

/-- Bag function for gluing `D₂` onto `D₁`. -/
private def glueBag {n₁ n₂ : ℕ} (b₁ : Fin (n₁ + 1) → Finset V) (b₂ : Fin (n₂ + 1) → Finset V)
    (i : Fin (n₁ + n₂ + 2)) : Finset V :=
  if hi : i.val ≤ n₁ then b₁ ⟨i.val, by omega⟩
  else b₂ ⟨i.val - (n₁ + 1), by omega⟩

omit [DecidableEq V] in
private theorem glue_parent_lt {G : SimpleGraph V} {U₁ U₂ : Finset V} {n₁ n₂ : ℕ}
    (D₁ : SubRootedDecomp G U₁ n₁) (D₂ : SubRootedDecomp G U₂ n₂)
    (i : Fin (n₁ + n₂ + 2)) (hi : i ≠ 0) : glueParent D₁.parent D₂.parent i < i := by
  dsimp only [glueParent]
  split_ifs with h1 h2
  · exact Fin.lt_def.2 (Fin.lt_def.1 (D₁.parent_lt ⟨i.val, by omega⟩
      fun h => hi (Fin.ext (congrArg (Fin.val : Fin (n₁ + 1) → ℕ) h))))
  · exact Fin.lt_def.2 (by dsimp; omega)
  · have hne : (⟨i.val - (n₁ + 1), by omega⟩ : Fin (n₂ + 1)) ≠ 0 := fun h =>
      h2 (by have := congrArg (Fin.val : Fin (n₂ + 1) → ℕ) h; dsimp at this; omega)
    have hlt := Fin.lt_def.1 (D₂.parent_lt _ hne)
    exact Fin.lt_def.2 (by dsimp at hlt ⊢; omega)

private theorem glue_exists_mem_bag {G : SimpleGraph V} {U₁ U₂ : Finset V} {n₁ n₂ : ℕ}
    (D₁ : SubRootedDecomp G U₁ n₁) (D₂ : SubRootedDecomp G U₂ n₂)
    (v : V) (hv : v ∈ U₁ ∪ U₂) : ∃ i, v ∈ glueBag D₁.bag D₂.bag i := by
  rcases Finset.mem_union.1 hv with h1 | h2
  · obtain ⟨i, hi⟩ := D₁.exists_mem_bag v h1
    exact ⟨⟨i.val, by omega⟩, by simp [glueBag, Nat.le_of_lt_succ i.isLt, hi]⟩
  · obtain ⟨i, hi⟩ := D₂.exists_mem_bag v h2
    refine ⟨⟨n₁ + 1 + i.val, by omega⟩, ?_⟩
    have hnot : ¬ (n₁ + 1 + i.val ≤ n₁) := by omega
    simp only [glueBag, hnot, ↓reduceDIte]
    simpa [Nat.add_sub_cancel_left] using hi

private theorem glue_exists_adj_mem_bag {G : SimpleGraph V} {U₁ U₂ : Finset V} {n₁ n₂ : ℕ}
    (D₁ : SubRootedDecomp G U₁ n₁) (D₂ : SubRootedDecomp G U₂ n₂)
    (hnoedge : ∀ u ∈ U₁, ∀ v ∈ U₂, G.Adj u v → u ∈ U₂ ∨ v ∈ U₁)
    (u : V) (hu : u ∈ U₁ ∪ U₂) (v : V) (hv : v ∈ U₁ ∪ U₂) (huv : G.Adj u v) :
    ∃ i, u ∈ glueBag D₁.bag D₂.bag i ∧ v ∈ glueBag D₁.bag D₂.bag i := by
  have fromD1 (hu1 : u ∈ U₁) (hv1 : v ∈ U₁) :
      ∃ i, u ∈ glueBag D₁.bag D₂.bag i ∧ v ∈ glueBag D₁.bag D₂.bag i := by
    obtain ⟨i, hi1, hi2⟩ := D₁.exists_adj_mem_bag u hu1 v hv1 huv
    exact ⟨⟨i.val, by omega⟩, by simp [glueBag, Nat.le_of_lt_succ i.isLt, hi1, hi2]⟩
  have fromD2 (hu2 : u ∈ U₂) (hv2 : v ∈ U₂) :
      ∃ i, u ∈ glueBag D₁.bag D₂.bag i ∧ v ∈ glueBag D₁.bag D₂.bag i := by
    obtain ⟨i, hi1, hi2⟩ := D₂.exists_adj_mem_bag u hu2 v hv2 huv
    refine ⟨⟨n₁ + 1 + i.val, by omega⟩, ?_⟩
    have hnot : ¬ (n₁ + 1 + i.val ≤ n₁) := by omega
    simp only [glueBag, hnot, ↓reduceDIte]
    simpa [Nat.add_sub_cancel_left] using ⟨hi1, hi2⟩
  rcases Finset.mem_union.1 hu with hu1 | hu2 <;> rcases Finset.mem_union.1 hv with hv1 | hv2
  · exact fromD1 hu1 hv1
  · exact (hnoedge u hu1 v hv2 huv).elim (fun hu2' => fromD2 hu2' hv2) (fun hv1' => fromD1 hu1 hv1')
  · exact (hnoedge v hv1 u hu2 huv.symm).elim
      (fun hv2' => fromD2 hu2 hv2') (fun hu1' => fromD1 hu1' hv1)
  · exact fromD2 hu2 hv2

omit [DecidableEq V] in
private theorem glue_top_unique {G : SimpleGraph V} {U₁ U₂ : Finset V} {n₁ n₂ : ℕ}
    (D₁ : SubRootedDecomp G U₁ n₁) (D₂ : SubRootedDecomp G U₂ n₂)
    (hinter : ∀ v, v ∈ U₁ → v ∈ U₂ → v ∈ D₁.bag 0 ∧ v ∈ D₂.bag 0)
    (v : V) (i j : Fin (n₁ + n₂ + 2))
    (hi : v ∈ glueBag D₁.bag D₂.bag i)
    (hit : i = 0 ∨ v ∉ glueBag D₁.bag D₂.bag (glueParent D₁.parent D₂.parent i))
    (hj : v ∈ glueBag D₁.bag D₂.bag j)
    (hjt : j = 0 ∨ v ∉ glueBag D₁.bag D₂.bag (glueParent D₁.parent D₂.parent j)) : i = j := by
  have htop1 : ∀ k : Fin (n₁ + n₂ + 2), ∀ hk : k.val ≤ n₁,
      v ∈ glueBag D₁.bag D₂.bag k →
      (k = 0 ∨ v ∉ glueBag D₁.bag D₂.bag (glueParent D₁.parent D₂.parent k)) →
      v ∈ D₁.bag ⟨k.val, by omega⟩ ∧
        (⟨k.val, by omega⟩ = (0 : Fin (n₁ + 1)) ∨ v ∉ D₁.bag (D₁.parent ⟨k.val, by omega⟩)) := by
    intro k hk hvk hvkt
    simp only [glueBag, glueParent, hk, ↓reduceDIte] at hvk hvkt
    have hple : (D₁.parent ⟨k.val, by omega⟩).val ≤ n₁ :=
      Nat.le_of_lt_succ (D₁.parent ⟨k.val, by omega⟩).isLt
    simp only [hple, ↓reduceDIte] at hvkt
    have hfin : (⟨(D₁.parent ⟨k.val, by omega⟩).val, Nat.lt_succ_of_le hple⟩ : Fin (n₁ + 1)) =
        D₁.parent ⟨k.val, by omega⟩ := Fin.ext rfl
    rw [hfin] at hvkt
    rcases hvkt with rfl | hnp
    · exact ⟨hvk, Or.inl rfl⟩
    · exact ⟨hvk, Or.inr hnp⟩
  have htop2 : ∀ k : Fin (n₁ + n₂ + 2), ∀ hk : ¬ (k.val ≤ n₁),
      v ∈ glueBag D₁.bag D₂.bag k →
      (k = 0 ∨ v ∉ glueBag D₁.bag D₂.bag (glueParent D₁.parent D₂.parent k)) →
      v ∈ D₂.bag ⟨k.val - (n₁ + 1), by omega⟩ ∧
        (⟨k.val - (n₁ + 1), by omega⟩ = (0 : Fin (n₂ + 1)) ∨
          v ∉ D₂.bag (D₂.parent ⟨k.val - (n₁ + 1), by omega⟩)) ∧
        (k.val = n₁ + 1 → v ∉ D₁.bag 0) := by
    intro k hk hvk hvkt
    simp only [glueBag, glueParent, hk, ↓reduceDIte] at hvk hvkt
    have hk0 : k ≠ 0 := fun h => hk (by rw [h]; exact Nat.zero_le _)
    have hnp := hvkt.resolve_left hk0
    by_cases hkeq : k.val = n₁ + 1
    · simp only [hkeq, ↓reduceDIte, Fin.val_zero, Nat.zero_le] at hnp
      exact ⟨hvk, Or.inl (Fin.ext (by dsimp; omega)), fun _ => hnp⟩
    · simp only [hkeq, ↓reduceDIte] at hnp
      have hnot : ¬ (n₁ + 1 + (D₂.parent ⟨k.val - (n₁ + 1), by omega⟩).val ≤ n₁) := by omega
      simp only [hnot, ↓reduceDIte] at hnp
      refine ⟨hvk, Or.inr ?_, fun h => absurd h hkeq⟩
      have heq : (⟨n₁ + 1 + (D₂.parent ⟨k.val - (n₁ + 1), by omega⟩).val - (n₁ + 1),
          by omega⟩ : Fin (n₂ + 1)) = D₂.parent ⟨k.val - (n₁ + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [heq] at hnp
  by_cases hi1 : i.val ≤ n₁ <;> by_cases hj1 : j.val ≤ n₁
  · obtain ⟨hi', hit'⟩ := htop1 i hi1 hi hit
    obtain ⟨hj', hjt'⟩ := htop1 j hj1 hj hjt
    exact Fin.ext (congrArg (Fin.val : Fin (n₁ + 1) → ℕ)
      (D₁.top_unique v _ _ hi' hit' hj' hjt'))
  · obtain ⟨hi', -⟩ := htop1 i hi1 hi hit
    obtain ⟨hj', hjt', hnot0⟩ := htop2 j hj1 hj hjt
    obtain ⟨hb1, hb2⟩ := hinter v (D₁.bag_subset _ hi') (D₂.bag_subset _ hj')
    have h0eq := D₂.top_unique v _ 0 hj' hjt' hb2 (Or.inl rfl)
    have hjeq : j.val = n₁ + 1 := by
      have := congrArg (Fin.val : Fin (n₂ + 1) → ℕ) h0eq; dsimp at this; omega
    exact absurd hb1 (hnot0 hjeq)
  · obtain ⟨hi', hit', hnot0⟩ := htop2 i hi1 hi hit
    obtain ⟨hj', -⟩ := htop1 j hj1 hj hjt
    obtain ⟨hb1, hb2⟩ := hinter v (D₁.bag_subset _ hj') (D₂.bag_subset _ hi')
    have h0eq := D₂.top_unique v _ 0 hi' hit' hb2 (Or.inl rfl)
    have hieq : i.val = n₁ + 1 := by
      have := congrArg (Fin.val : Fin (n₂ + 1) → ℕ) h0eq; dsimp at this; omega
    exact absurd hb1 (hnot0 hieq)
  · obtain ⟨hi', hit', -⟩ := htop2 i hi1 hi hit
    obtain ⟨hj', hjt', -⟩ := htop2 j hj1 hj hjt
    have heq := congrArg (Fin.val : Fin (n₂ + 1) → ℕ) (D₂.top_unique v _ _ hi' hit' hj' hjt')
    dsimp at heq
    exact Fin.ext (by omega)

/-- Glue `D₂` (covering `U₂`) as a child of the root `0` of `D₁` (covering `U₁`), whenever all
shared vertices `U₁ ∩ U₂` lie in both root bags and no edge crosses between `U₁ \ U₂` and
`U₂ \ U₁`. -/
private def SubRootedDecomp.glue {G : SimpleGraph V} {U₁ U₂ : Finset V} {n₁ n₂ : ℕ}
    (D₁ : SubRootedDecomp G U₁ n₁) (D₂ : SubRootedDecomp G U₂ n₂)
    (hinter : ∀ v, v ∈ U₁ → v ∈ U₂ → v ∈ D₁.bag 0 ∧ v ∈ D₂.bag 0)
    (hnoedge : ∀ u ∈ U₁, ∀ v ∈ U₂, G.Adj u v → u ∈ U₂ ∨ v ∈ U₁) :
    SubRootedDecomp G (U₁ ∪ U₂) (n₁ + n₂ + 1) where
  parent := glueParent D₁.parent D₂.parent
  parent_zero := Fin.ext (by
    simp only [glueParent, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact congrArg (Fin.val : Fin (n₁ + 1) → ℕ) D₁.parent_zero)
  parent_lt := glue_parent_lt D₁ D₂
  bag := glueBag D₁.bag D₂.bag
  bag_subset i := by
    dsimp only [glueBag]; split_ifs
    · exact (D₁.bag_subset _).trans Finset.subset_union_left
    · exact (D₂.bag_subset _).trans Finset.subset_union_right
  exists_mem_bag := glue_exists_mem_bag D₁ D₂
  exists_adj_mem_bag := glue_exists_adj_mem_bag D₁ D₂ hnoedge
  top_unique := glue_top_unique D₁ D₂ hinter

private theorem SubRootedDecomp.glue_bag_zero {G : SimpleGraph V} {U₁ U₂ : Finset V} {n₁ n₂ : ℕ}
    (D₁ : SubRootedDecomp G U₁ n₁) (D₂ : SubRootedDecomp G U₂ n₂)
    (hinter : ∀ v, v ∈ U₁ → v ∈ U₂ → v ∈ D₁.bag 0 ∧ v ∈ D₂.bag 0)
    (hnoedge : ∀ u ∈ U₁, ∀ v ∈ U₂, G.Adj u v → u ∈ U₂ ∨ v ∈ U₁) :
    (D₁.glue D₂ hinter hnoedge).bag 0 = D₁.bag 0 := by
  simp [SubRootedDecomp.glue, glueBag]

private theorem SubRootedDecomp.glue_card_bag_le {G : SimpleGraph V} {U₁ U₂ : Finset V}
    {n₁ n₂ m : ℕ} (D₁ : SubRootedDecomp G U₁ n₁) (D₂ : SubRootedDecomp G U₂ n₂)
    (hinter : ∀ v, v ∈ U₁ → v ∈ U₂ → v ∈ D₁.bag 0 ∧ v ∈ D₂.bag 0)
    (hnoedge : ∀ u ∈ U₁, ∀ v ∈ U₂, G.Adj u v → u ∈ U₂ ∨ v ∈ U₁)
    (h1 : ∀ i, (D₁.bag i).card ≤ m) (h2 : ∀ i, (D₂.bag i).card ≤ m)
    (i : Fin (n₁ + n₂ + 2)) : ((D₁.glue D₂ hinter hnoedge).bag i).card ≤ m := by
  dsimp only [SubRootedDecomp.glue, glueBag]
  split_ifs with h
  · exact h1 _
  · exact h2 _

private def SubRootedDecomp.toRootedTreeDecomposition [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (D : SubRootedDecomp G Finset.univ n) : G.RootedTreeDecomposition n where
  parent := D.parent
  parent_zero := D.parent_zero
  parent_lt := D.parent_lt
  bag := D.bag
  exists_mem_bag v := D.exists_mem_bag v (Finset.mem_univ v)
  exists_adj_mem_bag u v huv := D.exists_adj_mem_bag u (Finset.mem_univ u) v (Finset.mem_univ v) huv
  top_unique := D.top_unique

open scoped Classical in
/-- Connected component of `v` in the induced subgraph `G.induce (U : Set V)`. -/
@[expose] noncomputable def induceComp (G : SimpleGraph V) (U : Finset V) (v : V) :
    Finset V :=
  if hv : v ∈ U then
    U.filter fun w => ∃ hw : w ∈ U, (G.induce (U : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩
  else ∅

/-- `w ∈ induceComp G U v` iff `w ∈ U` and `v` can reach `w` in `G[U]`. -/
theorem mem_induceComp {G : SimpleGraph V} {U : Finset V} {v w : V}
    (hv : v ∈ U) :
    w ∈ induceComp G U v ↔ ∃ hw : w ∈ U, (G.induce (U : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
  classical
  simp only [induceComp, hv, ↓reduceDIte, Finset.mem_filter]
  exact ⟨fun h => h.2, fun ⟨hw, hr⟩ => ⟨hw, hw, hr⟩⟩

private theorem induceComp_subset (G : SimpleGraph V) (U : Finset V) (v : V) :
    induceComp G U v ⊆ U := by
  classical
  dsimp only [induceComp]
  split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

private theorem self_mem_induceComp {G : SimpleGraph V} {U : Finset V} {v : V}
    (hv : v ∈ U) : v ∈ induceComp G U v :=
  (mem_induceComp hv).2 ⟨hv, Reachable.refl _⟩

private theorem induceComp_adj {G : SimpleGraph V} {U : Finset V} {v x y : V}
    (hv : v ∈ U) (hx : x ∈ induceComp G U v) (hy : y ∈ U) (hxy : G.Adj x y) :
    y ∈ induceComp G U v := by
  obtain ⟨hxU, hr⟩ := (mem_induceComp hv).1 hx
  exact (mem_induceComp hv).2 ⟨hy, hr.trans (Adj.reachable (G := G.induce (U : Set V)) hxy)⟩

private theorem induceComp_eq_or_disjoint {G : SimpleGraph V} {U : Finset V} {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) :
    induceComp G U u = induceComp G U v ∨ Disjoint (induceComp G U u) (induceComp G U v) := by
  by_cases h : (G.induce (U : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  · left
    ext w
    rw [mem_induceComp hu, mem_induceComp hv]
    exact ⟨fun ⟨hw, hr⟩ => ⟨hw, h.symm.trans hr⟩, fun ⟨hw, hr⟩ => ⟨hw, h.trans hr⟩⟩
  · right
    rw [Finset.disjoint_left]
    intro w hwu hwv
    obtain ⟨hwU, hru⟩ := (mem_induceComp hu).1 hwu
    obtain ⟨_, hrv⟩ := (mem_induceComp hv).1 hwv
    exact h (hru.trans hrv.symm)

private theorem induceComp_subset_of_subset {G : SimpleGraph V} {U₁ U₂ : Finset V}
    (hsub : U₁ ⊆ U₂) {v : V} (hv : v ∈ U₁) : induceComp G U₁ v ⊆ induceComp G U₂ v := by
  intro w hw
  obtain ⟨hw1, ⟨p⟩⟩ := (mem_induceComp hv).1 hw
  refine (mem_induceComp (hsub hv)).2 ⟨hsub hw1, ?_⟩
  let f : G.induce (U₁ : Set V) →g G.induce (U₂ : Set V) :=
    { toFun := fun x => ⟨x.val, hsub x.property⟩
      map_rel' := fun h => h }
  exact ⟨p.map f⟩

end SubRooted

section Inseparable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite vertex set `W` of size `3 * k + 1` is `k`-**inseparable** in `G` if every vertex
separator `S` of size at most `k` leaves a connected component of `G - S` meeting `W` in more than
`2 * k` vertices. -/
@[expose] def IsInseparable (G : SimpleGraph V) (k : ℕ) (W : Finset V) : Prop :=
  W.card = 3 * k + 1 ∧
    ∀ S : Finset V, S.card ≤ k →
      ∃ v ∈ (Finset.univ \ S), 2 * k < (induceComp G (Finset.univ \ S) v ∩ W).card

open scoped Classical in
/-- Boundary of a component `C = induceComp G (U \ B) v` inside `B = W' ∪ (S ∩ U)`: when `S`
separates `W'` (of size `3 * k + 1`) into pieces meeting `W'` in at most `2 * k` vertices, the
neighbors of `C` in `B` form a set `WC` of size at most `3 * k` with `(C ∪ WC).card < U.card`. -/
private theorem subRootedDecomp_comp_boundary {G : SimpleGraph V} {k : ℕ}
    {U W' S : Finset V} (hW'U : W' ⊆ U) (hW'card : W'.card = 3 * k + 1) (hScard : S.card ≤ k)
    (hSsep : ∀ v ∈ (Finset.univ \ S), (induceComp G (Finset.univ \ S) v ∩ W').card ≤ 2 * k)
    {v : V} (hvUB : v ∈ U \ (W' ∪ (S ∩ U))) :
    let B := W' ∪ (S ∩ U)
    let C := induceComp G (U \ B) v
    let WC := B.filter fun b => ∃ x ∈ C, G.Adj x b
    WC.card ≤ 3 * k ∧ C ∪ WC ⊆ U ∧ (C ∪ WC).card < U.card := by
  intro B C WC
  have hCU : C ⊆ U \ B := induceComp_subset G (U \ B) v
  have hBU : B ⊆ U := Finset.union_subset hW'U Finset.inter_subset_right
  have hvS : v ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun hvS' =>
    (Finset.mem_sdiff.1 hvUB).2
      (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hvS', (Finset.mem_sdiff.1 hvUB).1⟩))⟩
  have hCsubBig : C ⊆ induceComp G (Finset.univ \ S) v :=
    induceComp_subset_of_subset (fun x hx => Finset.mem_sdiff.2 ⟨Finset.mem_univ x, fun hxS =>
      (Finset.mem_sdiff.1 hx).2
        (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hxS, (Finset.mem_sdiff.1 hx).1⟩))⟩) hvUB
  have hWC_sub : WC ⊆ (induceComp G (Finset.univ \ S) v ∩ W') ∪ S := by
    intro b hb
    obtain ⟨hbB, x, hxC, hxb⟩ := Finset.mem_filter.1 hb
    by_cases hbS : b ∈ S
    · exact Finset.mem_union_right _ hbS
    · have hbW' : b ∈ W' := (Finset.mem_union.1 hbB).resolve_right fun h =>
        hbS (Finset.mem_inter.1 h).1
      have hbin := induceComp_adj hvS (hCsubBig hxC)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ b, hbS⟩) hxb
      exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hbin, hbW'⟩)
  have hWC_card : WC.card ≤ 3 * k := by
    finset_card [WC, induceComp G (Finset.univ \ S) v ∩ W', S, hSsep v hvS]
  exact ⟨hWC_card, by finset_card [C, WC, U, B], by finset_card [C, WC, W', U, S ∩ U]⟩

open scoped Classical in
omit [Fintype V] in
/-- Glue per-component rooted tree decompositions for a list `L` of connected components of
`G[U \ B]` onto a root bag `B`. -/
private theorem exists_subRootedDecomp_glue_comps {G : SimpleGraph V} {k : ℕ}
    {U B : Finset V} (hBcard : B.card ≤ 4 * k + 1)
    (hcomp_decomp : ∀ v ∈ U \ B,
      let C := induceComp G (U \ B) v
      let WC := B.filter fun b => ∃ x ∈ C, G.Adj x b
      ∃ (n : ℕ) (D : SubRootedDecomp G (C ∪ WC) n),
        WC ⊆ D.bag 0 ∧ ∀ i, (D.bag i).card ≤ 4 * k + 1) :
    ∀ (L : List (Finset V)), (∀ C ∈ L, C ∈ (U \ B).image (induceComp G (U \ B))) →
      ∃ (n : ℕ) (D : SubRootedDecomp G (B ∪ L.toFinset.biUnion id) n),
        D.bag 0 = B ∧ ∀ i, (D.bag i).card ≤ 4 * k + 1 := by
  classical
  intro L
  induction L with
  | nil =>
    intro _
    have heq0 : B = B ∪ ([] : List (Finset V)).toFinset.biUnion id := by simp
    exact ⟨0, (SubRootedDecomp.singleBag G B).cast heq0, rfl, fun _ => hBcard⟩
  | cons C rest ihL =>
    intro hL
    obtain ⟨v, hvUB, rfl⟩ := Finset.mem_image.1 (hL C List.mem_cons_self)
    let C := induceComp G (U \ B) v
    have hCU : C ⊆ U \ B := induceComp_subset G (U \ B) v
    let WC : Finset V := B.filter fun b => ∃ x ∈ C, G.Adj x b
    obtain ⟨nC, DC, hDCroot, hDCcard⟩ := hcomp_decomp v hvUB
    obtain ⟨nR, DR, hDRroot, hDRcard⟩ := ihL fun D hD => hL D (List.mem_cons_of_mem _ hD)
    let UR := B ∪ rest.toFinset.biUnion id
    have hL_eq : B ∪ (C :: rest).toFinset.biUnion id = B ∪ (C ∪ rest.toFinset.biUnion id) := by
      simp [Finset.biUnion_insert]
    by_cases hCinR : C ⊆ UR
    · have heq : UR = B ∪ (C :: rest).toFinset.biUnion id := by
        rw [hL_eq]
        ext x
        simp only [UR, Finset.mem_union]
        exact ⟨fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inr h2)),
          fun h => h.elim Or.inl
            (fun h2 => h2.elim (fun hc => Finset.mem_union.1 (hCinR hc)) Or.inr)⟩
      exact ⟨nR, DR.cast heq, hDRroot, hDRcard⟩
    · have hCdisj : Disjoint C (rest.toFinset.biUnion id) := by
        rw [Finset.disjoint_left]
        intro x hxC hxR
        obtain ⟨D, hDrest, hxD⟩ := Finset.mem_biUnion.1 hxR
        obtain ⟨u, huUB, rfl⟩ := Finset.mem_image.1
          (hL D (List.mem_cons_of_mem _ (List.mem_toFinset.1 hDrest)))
        rcases induceComp_eq_or_disjoint hvUB huUB with heq | hdisj
        · exact hCinR fun y hy => Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨_, hDrest, heq ▸ hy⟩)
        · exact Finset.disjoint_left.1 hdisj hxC hxD
      have hinter : ∀ x, x ∈ UR → x ∈ C ∪ WC → x ∈ DR.bag 0 ∧ x ∈ DC.bag 0 := by
        intro x hxR hxCWC
        rcases Finset.mem_union.1 hxCWC with hxC | hxWC
        · rcases Finset.mem_union.1 hxR with hxB | hxrest
          · exact absurd hxB (Finset.mem_sdiff.1 (hCU hxC)).2
          · exact absurd hxrest (Finset.disjoint_left.1 hCdisj hxC)
        · exact ⟨hDRroot.symm ▸ (Finset.mem_filter.1 hxWC).1, hDCroot hxWC⟩
      have hnoedge : ∀ a ∈ UR, ∀ b ∈ C ∪ WC, G.Adj a b → a ∈ C ∪ WC ∨ b ∈ UR := by
        intro a haR b hbCWC hab
        rcases Finset.mem_union.1 hbCWC with hbC | hbWC
        · rcases Finset.mem_union.1 haR with haB | harest
          · exact Or.inl (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨haB, b, hbC, hab.symm⟩))
          · obtain ⟨D, hDrest, haD⟩ := Finset.mem_biUnion.1 harest
            obtain ⟨u, huUB, rfl⟩ := Finset.mem_image.1
              (hL D (List.mem_cons_of_mem _ (List.mem_toFinset.1 hDrest)))
            have haC := induceComp_adj hvUB hbC (induceComp_subset G (U \ B) u haD) hab.symm
            exact absurd harest (Finset.disjoint_left.1 hCdisj haC)
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.1 hbWC).1)
      have heqU : UR ∪ (C ∪ WC) = B ∪ (C :: rest).toFinset.biUnion id := by
        rw [hL_eq]
        ext x
        simp only [UR, Finset.mem_union]
        exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inr h2)))
            (fun h2 => h2.elim (fun h3 => Or.inr (Or.inl h3))
              (fun h4 => Or.inl (Finset.mem_filter.1 h4).1)),
          fun h => h.elim (fun h1 => Or.inl (Or.inl h1))
            (fun h2 => h2.elim (fun h3 => Or.inr (Or.inl h3)) (fun h4 => Or.inl (Or.inr h4)))⟩
      exact ⟨nR + nC + 1, (DR.glue DC hinter hnoedge).cast heqU,
        (DR.glue_bag_zero DC hinter hnoedge).trans hDRroot,
        DR.glue_card_bag_le DC hinter hnoedge hDRcard hDCcard⟩

/-- Build a rooted tree decomposition of `G[U]` with bag size at most `4 * k + 1` and root bag
containing `W`, assuming no `(k, 3k + 1)`-inseparable set exists in `G`. -/
private theorem exists_subRootedDecomp_of_no_inseparable (G : SimpleGraph V) (k : ℕ)
    (hsep : ∀ W : Finset V, W.card = 3 * k + 1 →
      ∃ S : Finset V, S.card ≤ k ∧
        ∀ v ∈ (Finset.univ \ S), (induceComp G (Finset.univ \ S) v ∩ W).card ≤ 2 * k) :
    ∀ m : ℕ, ∀ (U W : Finset V), U.card ≤ m → W ⊆ U → W.card ≤ 3 * k + 1 →
      ∃ (n : ℕ) (D : SubRootedDecomp G U n),
        W ⊆ D.bag 0 ∧ ∀ i, (D.bag i).card ≤ 4 * k + 1 := by
  classical
  intro m
  induction m with
  | zero =>
    intro U W hU hWU _
    have hUe : U = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hU)
    subst hUe
    exact ⟨0, SubRootedDecomp.singleBag G ∅, hWU, fun _ => by simp [SubRootedDecomp.singleBag]⟩
  | succ m ih =>
    intro U W hU hWU hWcard
    by_cases hsmall : U.card ≤ 4 * k + 1
    · exact ⟨0, SubRootedDecomp.singleBag G U, hWU, fun _ => hsmall⟩
    · obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq (s := U \ W)
        (n := 3 * k + 1 - W.card) (by finset_card)
      let W' : Finset V := W ∪ T
      have hWW' : W ⊆ W' := Finset.subset_union_left
      have hW'U : W' ⊆ U := Finset.union_subset hWU (hTU.trans Finset.sdiff_subset)
      have hW'card : W'.card = 3 * k + 1 := by
        have hdisj : Disjoint W T := Finset.disjoint_sdiff.mono_right hTU
        dsimp only [W']
        finset_card
      obtain ⟨S, hScard, hSsep⟩ := hsep W' hW'card
      let B : Finset V := W' ∪ (S ∩ U)
      have hBU : B ⊆ U := Finset.union_subset hW'U Finset.inter_subset_right
      have hBcard : B.card ≤ 4 * k + 1 := by
        dsimp only [B]
        finset_card
      let comps : Finset (Finset V) := (U \ B).image (induceComp G (U \ B))
      obtain ⟨n, D, hDroot, hDcard⟩ := exists_subRootedDecomp_glue_comps hBcard
        (fun v hvUB => by
          obtain ⟨hWC_card, _, hltU⟩ :=
            subRootedDecomp_comp_boundary hW'U hW'card hScard hSsep hvUB
          dsimp only [B]
          exact ih _ _ (by omega) Finset.subset_union_right (by omega))
        comps.toList fun C hC => Finset.mem_toList.1 hC
      have hUeq : B ∪ comps.toList.toFinset.biUnion id = U := by
        ext x
        simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_toList,
          comps, Finset.mem_image, id_eq]
        constructor
        · rintro (hxB | ⟨_, ⟨v, _, rfl⟩, hxC⟩)
          · exact hBU hxB
          · exact (Finset.mem_sdiff.1 (induceComp_subset G (U \ B) v hxC)).1
        · intro hxU
          by_cases hxB : x ∈ B
          · exact Or.inl hxB
          · exact Or.inr ⟨induceComp G (U \ B) x, ⟨x, Finset.mem_sdiff.2 ⟨hxU, hxB⟩, rfl⟩,
              self_mem_induceComp (Finset.mem_sdiff.2 ⟨hxU, hxB⟩)⟩
      exact ⟨n, D.cast hUeq, (hWW'.trans Finset.subset_union_left).trans hDroot.symm.subset, hDcard⟩

/-- **Treewidth–inseparability duality**: every finite simple graph with `4 * k < G.treewidth`
contains a `(k, 3k + 1)`-inseparable vertex subset `W`. -/
theorem exists_isInseparable_of_lt_treewidth {G : SimpleGraph V} {k : ℕ}
    (hk : 4 * k < G.treewidth) : ∃ W : Finset V, G.IsInseparable k W := by
  by_contra hno
  push Not at hno
  have hsep : ∀ W : Finset V, W.card = 3 * k + 1 →
      ∃ S : Finset V, S.card ≤ k ∧
        ∀ v ∈ (Finset.univ \ S), (induceComp G (Finset.univ \ S) v ∩ W).card ≤ 2 * k := by
    intro W hW
    have h := hno W
    simp only [IsInseparable, hW, true_and, not_forall, not_exists, not_and] at h
    obtain ⟨S, hScard, hSall⟩ := h
    exact ⟨S, hScard, fun v hv => Nat.le_of_not_lt (hSall v hv)⟩
  obtain ⟨n, D, -, hcard⟩ := exists_subRootedDecomp_of_no_inseparable G k hsep
    (Fintype.card V) Finset.univ ∅ (by simp) (Finset.empty_subset _) (by simp)
  have htw : G.treewidth ≤ 4 * k := by
    rw [treewidth_le_iff_exists_rooted]
    refine ⟨n, D.toRootedTreeDecomposition, ?_⟩
    rw [RootedTreeDecomposition.width_le_iff]
    exact hcard
  omega

end Inseparable

open scoped Classical in
/-- **Weighted tree centroid**: on any finite tree `T` with nonnegative integer vertex weights `w`,
there exists a centroid vertex `c` such that every branch `hT.treeSide u c` at a neighbor `u` of `c`
has total weight at most half the total weight `∑ x, w x`. -/
theorem exists_weighted_tree_centroid {ι : Type*} [Fintype ι]
    {T : SimpleGraph ι} (hT : T.IsTree) (w : ι → ℕ) :
    ∃ c : ι, ∀ u : ι, T.Adj c u →
      2 * (∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide u c), w x) ≤ ∑ x : ι, w x := by
  classical
  let Φ (t : ι) : ℕ := ∑ x : ι, w x * (hT.pathTo x t).length
  obtain ⟨c, -, hmin⟩ := Finset.exists_min_image Finset.univ Φ
    (Finset.univ_nonempty_iff.2 hT.connected.nonempty)
  refine ⟨c, fun u hcu => ?_⟩
  have hstep : ∀ x : ι,
      w x * (hT.pathTo x u).length + (if x ∈ hT.treeSide u c then w x else 0) =
        w x * (hT.pathTo x c).length + (if x ∈ hT.treeSide u c then 0 else w x) := by
    intro x
    rcases (hT.adj_iff_parent x).mp hcu with ⟨hcx, hp⟩ | ⟨hux, hp⟩
    · have hlen := hT.length_pathTo_parent x hcx
      rw [hp] at hlen
      have hmem : x ∈ hT.treeSide u c := by rw [SimpleGraph.IsTree.mem_treeSide]; omega
      simp only [hmem, ↓reduceIte, add_zero]
      rw [← hlen, mul_add, mul_one]
    · have hlen := hT.length_pathTo_parent x hux
      rw [hp] at hlen
      have hnot : x ∉ hT.treeSide u c := by rw [SimpleGraph.IsTree.mem_treeSide]; omega
      simp only [hnot, ↓reduceIte, add_zero]
      rw [← hlen, mul_add, mul_one]
  have hsum := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hstep x
  simp only [Finset.sum_add_distrib] at hsum
  have h1 : (∑ x : ι, if x ∈ hT.treeSide u c then w x else 0) =
      ∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide u c), w x := by
    rw [Finset.sum_filter]
  have h2 : (∑ x : ι, if x ∈ hT.treeSide u c then 0 else w x) +
      (∑ x : ι, if x ∈ hT.treeSide u c then w x else 0) = ∑ x : ι, w x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> omega
  have hcu_le : Φ c ≤ Φ u := hmin u (Finset.mem_univ u)
  dsimp only [Φ] at hcu_le
  omega

end SimpleGraph
