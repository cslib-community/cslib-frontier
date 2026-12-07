/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeSide
public import CslibFrontier.Logics.Propositional.Tseitin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Treewidth inseparability, bridge blocks, and multigraph cycle-space rank

Graph-theoretic and `𝔽₂` cycle-space infrastructure supporting treewidth-parameterized Resolution
lower bounds for Tseitin formulas (`Cslib.Logic.PL.CNF.tseitinFormula`), following
[ItsyksonSmirnov2026] and standard treewidth–separator results from [RobertsonSeymour1986] and
[CyganEtAl2015]:

1. **Treewidth–inseparability duality (`SimpleGraph.exists_isInseparable_of_lt_treewidth`):**
   Every finite simple graph with `4 * k < G.treewidth` contains a vertex subset `W` of size
   `3 * k + 1` such that removing any set `S` of at most `k` vertices leaves a (unique) connected
   component of `G - S` meeting `W` in more than `2 * k` vertices. Proved elementarily by strong
   induction constructing a `RootedTreeDecomposition` of width `≤ 4 * k` from balanced separators.
2. **Bridge-cut treewidth bound (`Cslib.Multigraph.treewidth_le_max_of_bridgeCut`):**
   If a finite multigraph has a single-edge cut `{e}` splitting `V` into `S` and `Sᶜ`, then for
   `2 ≤ treewidth`, one side already achieves the full treewidth.
3. **Edge-deletion components, cycle-space rank, and exact solution counting:**
   For `F : Finset E`, `Multigraph.cycleRank ends F := #F + 1 - numComponents ends F` satisfies
   `2 ^ (cycleRank ends F) * #(cycleSpace ends F) = #(cycleSpace ends ∅)` on every connected
   multigraph (`Multigraph.two_pow_cycleRank_mul_card_cycleSpace`), giving exact coset counts for
   single-defect Tseitin assignments extending partial assignments on `F`.
4. **Bridgeless cycle-rank separator lemma (`Multigraph.lt_three_mul_cycleRank_of_bridgeless`):**
   On a connected bridgeless multigraph, any edge set `F` shattering a `(k, 3k + 1)`-inseparable
   set `W` satisfies `k < 3 * cycleRank ends F`, via spanning-tree weighted centroids on the
   component quotient graph.

### Source → Lean mapping

* **Canonical models:** `SimpleGraph.treewidth` / `SimpleGraph.RootedTreeDecomposition` for
  treewidth–inseparability duality (`SimpleGraph.IsInseparable`), and `Cslib.Multigraph`
  (`toSimpleGraph`, `incidence`, `edgeCut`) for edge-deletion components (`graphWithout`,
  `compOf`, `components`, `numComponents`), cycle-space rank (`cycleRank`, `cycleSpace`), and
  2-edge-connectivity (`IsBridgeless`).
* **Exact proved constants and degree dependence:** all results in this module are degree-free:
  `4 * k < G.treewidth → ∃ W, G.IsInseparable k W` (`#W = 3 * k + 1`, separator bound `≤ k`,
  heavy component `> 2 * k`), `treewidth_le_max_of_bridgeCut` (`max (max tw(G[S]) tw(G[Sᶜ])) 1`),
  `2 ^ (cycleRank ends F) * #(cycleSpace ends F) = #(cycleSpace ends ∅)`, and
  `k < 3 * cycleRank ends F` on connected bridgeless multigraphs.

## Main definitions

* `SimpleGraph.IsInseparable`: `(k, 3k + 1)`-inseparable vertex subset.
* `Cslib.Multigraph.graphWithout`, `Cslib.Multigraph.compOf`, `Cslib.Multigraph.components`,
  `Cslib.Multigraph.numComponents`, `Cslib.Multigraph.cycleRank`, `Cslib.Multigraph.cycleSpace`,
  `Cslib.Multigraph.IsBridgeless`.

## Main results

* `SimpleGraph.exists_isInseparable_of_lt_treewidth`
* `Cslib.Multigraph.treewidth_le_max_of_bridgeCut`
* `Cslib.Multigraph.two_pow_cycleRank_mul_card_cycleSpace`
* `Cslib.Multigraph.lt_three_mul_cycleRank_of_bridgeless`

## References

* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
* [N. Robertson, P. D. Seymour, *Graph Minors. II. Algorithmic Aspects of
  Tree-Width*][RobertsonSeymour1986]
* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

open Finset

/-! ### 1. Subgraph rooted tree decompositions and treewidth–inseparability duality -/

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

/-- Glue `D₂` (covering `U₂`) as a child of the root `0` of `D₁` (covering `U₁`), whenever all
shared vertices `U₁ ∩ U₂` lie in both root bags and no edge crosses between `U₁ \ U₂` and
`U₂ \ U₁`. -/
private def SubRootedDecomp.glue {G : SimpleGraph V} {U₁ U₂ : Finset V} {n₁ n₂ : ℕ}
    (D₁ : SubRootedDecomp G U₁ n₁) (D₂ : SubRootedDecomp G U₂ n₂)
    (hinter : ∀ v, v ∈ U₁ → v ∈ U₂ → v ∈ D₁.bag 0 ∧ v ∈ D₂.bag 0)
    (hnoedge : ∀ u ∈ U₁, ∀ v ∈ U₂, G.Adj u v → u ∈ U₂ ∨ v ∈ U₁) :
    SubRootedDecomp G (U₁ ∪ U₂) (n₁ + n₂ + 1) where
  parent := glueParent D₁.parent D₂.parent
  parent_zero := by
    apply Fin.ext
    simp only [glueParent, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact congrArg (Fin.val : Fin (n₁ + 1) → ℕ) D₁.parent_zero
  parent_lt i hi := by
    dsimp only [glueParent]
    split_ifs with h1 h2
    · exact Fin.lt_def.2 (Fin.lt_def.1 (D₁.parent_lt ⟨i.val, by omega⟩
        fun h => hi (Fin.ext (congrArg (Fin.val : Fin (n₁ + 1) → ℕ) h))))
    · exact Fin.lt_def.2 (by dsimp; omega)
    · have hne : (⟨i.val - (n₁ + 1), by omega⟩ : Fin (n₂ + 1)) ≠ 0 := by
        intro h; exact h2 (by have := congrArg (Fin.val : Fin (n₂ + 1) → ℕ) h; dsimp at this; omega)
      have hlt := Fin.lt_def.1 (D₂.parent_lt _ hne)
      exact Fin.lt_def.2 (by dsimp at hlt ⊢; omega)
  bag := glueBag D₁.bag D₂.bag
  bag_subset i := by
    dsimp only [glueBag]
    split_ifs with h1
    · exact (D₁.bag_subset _).trans Finset.subset_union_left
    · exact (D₂.bag_subset _).trans Finset.subset_union_right
  exists_mem_bag v hv := by
    rcases Finset.mem_union.1 hv with h1 | h2
    · obtain ⟨i, hi⟩ := D₁.exists_mem_bag v h1
      exact ⟨⟨i.val, by omega⟩, by simp [glueBag, Nat.le_of_lt_succ i.isLt, hi]⟩
    · obtain ⟨i, hi⟩ := D₂.exists_mem_bag v h2
      refine ⟨⟨n₁ + 1 + i.val, by omega⟩, ?_⟩
      have hnot : ¬ (n₁ + 1 + i.val ≤ n₁) := by omega
      simp only [glueBag, hnot, ↓reduceDIte]
      simpa [Nat.add_sub_cancel_left] using hi
  exists_adj_mem_bag u hu v hv huv := by
    rcases Finset.mem_union.1 hu with hu1 | hu2 <;> rcases Finset.mem_union.1 hv with hv1 | hv2
    · obtain ⟨i, hi1, hi2⟩ := D₁.exists_adj_mem_bag u hu1 v hv1 huv
      exact ⟨⟨i.val, by omega⟩, by simp [glueBag, Nat.le_of_lt_succ i.isLt, hi1, hi2]⟩
    · rcases hnoedge u hu1 v hv2 huv with hu2' | hv1'
      · obtain ⟨i, hi1, hi2⟩ := D₂.exists_adj_mem_bag u hu2' v hv2 huv
        refine ⟨⟨n₁ + 1 + i.val, by omega⟩, ?_⟩
        have hnot : ¬ (n₁ + 1 + i.val ≤ n₁) := by omega
        simp only [glueBag, hnot, ↓reduceDIte]
        simpa [Nat.add_sub_cancel_left] using ⟨hi1, hi2⟩
      · obtain ⟨i, hi1, hi2⟩ := D₁.exists_adj_mem_bag u hu1 v hv1' huv
        exact ⟨⟨i.val, by omega⟩, by simp [glueBag, Nat.le_of_lt_succ i.isLt, hi1, hi2]⟩
    · rcases hnoedge v hv1 u hu2 huv.symm with hv2' | hu1'
      · obtain ⟨i, hi1, hi2⟩ := D₂.exists_adj_mem_bag u hu2 v hv2' huv
        refine ⟨⟨n₁ + 1 + i.val, by omega⟩, ?_⟩
        have hnot : ¬ (n₁ + 1 + i.val ≤ n₁) := by omega
        simp only [glueBag, hnot, ↓reduceDIte]
        simpa [Nat.add_sub_cancel_left] using ⟨hi1, hi2⟩
      · obtain ⟨i, hi1, hi2⟩ := D₁.exists_adj_mem_bag u hu1' v hv1 huv
        exact ⟨⟨i.val, by omega⟩, by simp [glueBag, Nat.le_of_lt_succ i.isLt, hi1, hi2]⟩
    · obtain ⟨i, hi1, hi2⟩ := D₂.exists_adj_mem_bag u hu2 v hv2 huv
      refine ⟨⟨n₁ + 1 + i.val, by omega⟩, ?_⟩
      have hnot : ¬ (n₁ + 1 + i.val ≤ n₁) := by omega
      simp only [glueBag, hnot, ↓reduceDIte]
      simpa [Nat.add_sub_cancel_left] using ⟨hi1, hi2⟩
  top_unique v i j hi hit hj hjt := by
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
      have hv1 : v ∈ U₁ := D₁.bag_subset _ hi'
      have hv2 : v ∈ U₂ := D₂.bag_subset _ hj'
      obtain ⟨hb1, hb2⟩ := hinter v hv1 hv2
      have h0eq := D₂.top_unique v _ 0 hj' hjt' hb2 (Or.inl rfl)
      have hjeq : j.val = n₁ + 1 := by
        have := congrArg (Fin.val : Fin (n₂ + 1) → ℕ) h0eq; dsimp at this; omega
      exact absurd hb1 (hnot0 hjeq)
    · obtain ⟨hi', hit', hnot0⟩ := htop2 i hi1 hi hit
      obtain ⟨hj', -⟩ := htop1 j hj1 hj hjt
      have hv1 : v ∈ U₁ := D₁.bag_subset _ hj'
      have hv2 : v ∈ U₂ := D₂.bag_subset _ hi'
      obtain ⟨hb1, hb2⟩ := hinter v hv1 hv2
      have h0eq := D₂.top_unique v _ 0 hi' hit' hb2 (Or.inl rfl)
      have hieq : i.val = n₁ + 1 := by
        have := congrArg (Fin.val : Fin (n₂ + 1) → ℕ) h0eq; dsimp at this; omega
      exact absurd hb1 (hnot0 hieq)
    · obtain ⟨hi', hit', -⟩ := htop2 i hi1 hi hit
      obtain ⟨hj', hjt', -⟩ := htop2 j hj1 hj hjt
      have heq := congrArg (Fin.val : Fin (n₂ + 1) → ℕ) (D₂.top_unique v _ _ hi' hit' hj' hjt')
      dsimp at heq
      exact Fin.ext (by omega)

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

/-- Connected component of `v` in the induced subgraph `G.induce (U : Set V)`. -/
@[expose] noncomputable def induceComp (G : SimpleGraph V) (U : Finset V) (v : V) :
    Finset V := by
  classical
  exact if hv : v ∈ U then
    U.filter fun w => ∃ hw : w ∈ U, (G.induce (U : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩
  else ∅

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
    refine ⟨0, SubRootedDecomp.singleBag G ∅, hWU, fun _ => ?_⟩
    simp [SubRootedDecomp.singleBag]
  | succ m ih =>
    intro U W hU hWU hWcard
    by_cases hsmall : U.card ≤ 4 * k + 1
    · exact ⟨0, SubRootedDecomp.singleBag G U, hWU, fun _ => hsmall⟩
    · -- Enlarge `W` to `W' ⊆ U` of exact size `3 * k + 1`.
      have hexW' : ∃ W' : Finset V, W ⊆ W' ∧ W' ⊆ U ∧ W'.card = 3 * k + 1 := by
        obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq (s := U \ W)
          (n := 3 * k + 1 - W.card) (by
            rw [Finset.card_sdiff_of_subset hWU]; omega)
        refine ⟨W ∪ T, Finset.subset_union_left,
          Finset.union_subset hWU (hTU.trans Finset.sdiff_subset), ?_⟩
        rw [Finset.card_union_of_disjoint
          (Finset.disjoint_sdiff.mono_right hTU), hTcard]
        omega
      obtain ⟨W', hWW', hW'U, hW'card⟩ := hexW'
      obtain ⟨S, hScard, hSsep⟩ := hsep W' hW'card
      let B : Finset V := W' ∪ (S ∩ U)
      have hBU : B ⊆ U := Finset.union_subset hW'U Finset.inter_subset_right
      have hBcard : B.card ≤ 4 * k + 1 :=
        (Finset.card_union_le _ _).trans (by
          have : (S ∩ U).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
          omega)
      let comps : Finset (Finset V) := (U \ B).image (induceComp G (U \ B))
      have hmemFold : ∀ (L : List (Finset V)) (x : V),
          x ∈ L.foldr (· ∪ ·) ∅ → ∃ D ∈ L, x ∈ D := by
        intro L
        induction L with
        | nil => intro _ hx; simp at hx
        | cons D₀ tl ihL =>
          intro x hx
          rcases Finset.mem_union.1 hx with h1 | h2
          · exact ⟨D₀, List.mem_cons_self, h1⟩
          · obtain ⟨D, hD, hxD⟩ := ihL x h2
            exact ⟨D, List.mem_cons_of_mem _ hD, hxD⟩
      have hsubFold : ∀ (L : List (Finset V)) (D : Finset V),
          D ∈ L → D ⊆ L.foldr (· ∪ ·) ∅ := by
        intro L
        induction L with
        | nil => intro _ h; cases h
        | cons D₀ tl ihL =>
          intro D hD
          rcases List.mem_cons.1 hD with rfl | hD'
          · exact Finset.subset_union_left
          · exact (ihL D hD').trans Finset.subset_union_right
      have hglueList : ∀ (L : List (Finset V)),
          (∀ C ∈ L, C ∈ comps) →
          ∃ (n : ℕ) (D : SubRootedDecomp G (B ∪ L.foldr (· ∪ ·) ∅) n),
            D.bag 0 = B ∧ ∀ i, (D.bag i).card ≤ 4 * k + 1 := by
        intro L
        induction L with
        | nil =>
          intro _
          have heq0 : B = B ∪ ([] : List (Finset V)).foldr (· ∪ ·) ∅ := by simp
          exact ⟨0, (SubRootedDecomp.singleBag G B).cast heq0, rfl, fun _ => hBcard⟩
        | cons C rest ihL =>
          intro hL
          have hCmem : C ∈ comps := hL C List.mem_cons_self
          obtain ⟨v, hvUB, rfl⟩ := Finset.mem_image.1 hCmem
          let C := induceComp G (U \ B) v
          have hCU : C ⊆ U \ B := induceComp_subset G (U \ B) v
          let WC : Finset V := B.filter fun b => ∃ x ∈ C, G.Adj x b
          have hvS : v ∈ Finset.univ \ S := by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ v, fun hvS' => ?_⟩
            have hvU := (Finset.mem_sdiff.1 hvUB).1
            exact (Finset.mem_sdiff.1 hvUB).2
              (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hvS', hvU⟩))
          have hCsubBig : C ⊆ induceComp G (Finset.univ \ S) v :=
            induceComp_subset_of_subset (fun x hx => by
              rw [Finset.mem_sdiff] at hx ⊢
              exact ⟨Finset.mem_univ x, fun hxS =>
                hx.2 (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hxS, hx.1⟩))⟩) hvUB
          have hWC_sub : WC ⊆ (induceComp G (Finset.univ \ S) v ∩ W') ∪ S := by
            intro b hb
            obtain ⟨hbB, x, hxC, hxb⟩ := Finset.mem_filter.1 hb
            by_cases hbS : b ∈ S
            · exact Finset.mem_union_right _ hbS
            · have hbW' : b ∈ W' := by
                rcases Finset.mem_union.1 hbB with h1 | h2
                · exact h1
                · exact absurd (Finset.mem_inter.1 h2).1 hbS
              have hbUS : b ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ b, hbS⟩
              have hbin : b ∈ induceComp G (Finset.univ \ S) v :=
                induceComp_adj hvS (hCsubBig hxC) hbUS hxb
              exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hbin, hbW'⟩)
          have hWC_card : WC.card ≤ 3 * k := by
            have h1 := (Finset.card_le_card hWC_sub).trans (Finset.card_union_le _ _)
            have h2 := hSsep v hvS
            omega
          have hC_sub_U : C ∪ WC ⊆ U :=
            Finset.union_subset (hCU.trans Finset.sdiff_subset)
              ((Finset.filter_subset _ _).trans hBU)
          have hltU : (C ∪ WC).card < U.card := by
            have hnotSub : ¬ (W' ⊆ WC) := fun h => by
              have := Finset.card_le_card h
              omega
            obtain ⟨w₀, hw₀W', hw₀WC⟩ := Finset.not_subset.1 hnotSub
            have hw₀U : w₀ ∈ U := hW'U hw₀W'
            have hw₀not : w₀ ∉ C ∪ WC := by
              intro hmem
              rcases Finset.mem_union.1 hmem with h1 | h2
              · exact (Finset.mem_sdiff.1 (hCU h1)).2 (Finset.mem_union_left _ hw₀W')
              · exact hw₀WC h2
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
              ⟨hC_sub_U, fun heq => hw₀not (heq ▸ hw₀U)⟩)
          obtain ⟨nC, DC, hDCroot, hDCcard⟩ := ih (C ∪ WC) WC (by omega)
            Finset.subset_union_right (by omega)
          obtain ⟨nR, DR, hDRroot, hDRcard⟩ := ihL fun D hD => hL D (List.mem_cons_of_mem _ hD)
          let UR := B ∪ rest.foldr (· ∪ ·) ∅
          by_cases hCinR : C ⊆ UR
          · have heq : UR = B ∪ (C ∪ rest.foldr (· ∪ ·) ∅) := by
              ext x
              simp only [UR, Finset.mem_union]
              constructor
              · rintro (h | h)
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
              · rintro (h | h | h)
                · exact Or.inl h
                · exact Finset.mem_union.1 (hCinR h)
                · exact Or.inr h
            exact ⟨nR, DR.cast heq, hDRroot, hDRcard⟩
          · have hCdisj : Disjoint C (rest.foldr (· ∪ ·) ∅) := by
              rw [Finset.disjoint_left]
              intro x hxC hxR
              obtain ⟨D, hDrest, hxD⟩ := hmemFold rest x hxR
              obtain ⟨u, huUB, rfl⟩ := Finset.mem_image.1 (hL D (List.mem_cons_of_mem _ hDrest))
              rcases induceComp_eq_or_disjoint hvUB huUB with heq | hdisj
              · apply hCinR
                intro y hy
                exact Finset.mem_union_right _ (hsubFold rest _ hDrest (heq ▸ hy))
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
                · obtain ⟨D, hDrest, haD⟩ := hmemFold rest a harest
                  obtain ⟨u, huUB, rfl⟩ := Finset.mem_image.1 (hL D (List.mem_cons_of_mem _ hDrest))
                  have haUB : a ∈ U \ B := induceComp_subset G (U \ B) u haD
                  have haC : a ∈ C := induceComp_adj hvUB hbC haUB hab.symm
                  exact absurd harest (Finset.disjoint_left.1 hCdisj haC)
              · exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.1 hbWC).1)
            have heqU : UR ∪ (C ∪ WC) = B ∪ (C ∪ rest.foldr (· ∪ ·) ∅) := by
              ext x
              simp only [UR, Finset.mem_union]
              constructor
              · rintro ((h | h) | (h | h))
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
                · exact Or.inr (Or.inl h)
                · exact Or.inl (Finset.mem_filter.1 h).1
              · rintro (h | h | h)
                · exact Or.inl (Or.inl h)
                · exact Or.inr (Or.inl h)
                · exact Or.inl (Or.inr h)
            exact ⟨nR + nC + 1, (DR.glue DC hinter hnoedge).cast heqU,
              (DR.glue_bag_zero DC hinter hnoedge).trans hDRroot,
              DR.glue_card_bag_le DC hinter hnoedge hDRcard hDCcard⟩
      obtain ⟨n, D, hDroot, hDcard⟩ := hglueList comps.toList fun C hC => Finset.mem_toList.1 hC
      have hUeq : B ∪ comps.toList.foldr (· ∪ ·) ∅ = U := by
        ext x
        simp only [Finset.mem_union]
        constructor
        · rintro (hxB | hxL)
          · exact hBU hxB
          · obtain ⟨C, hCmem, hxC⟩ := hmemFold comps.toList x hxL
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hCmem)
            exact (Finset.mem_sdiff.1 (induceComp_subset G (U \ B) v hxC)).1
        · intro hxU
          by_cases hxB : x ∈ B
          · exact Or.inl hxB
          · right
            have hxUB : x ∈ U \ B := Finset.mem_sdiff.2 ⟨hxU, hxB⟩
            have hCmem : induceComp G (U \ B) x ∈ comps.toList :=
              Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxUB)
            exact hsubFold comps.toList _ hCmem (self_mem_induceComp hxUB)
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

end SimpleGraph

/-! ### 2. Multigraph edge deletion, cycle-space rank, and exact solution counting -/

namespace Cslib.Multigraph

section EdgeDeletion

variable {V E : Type*}

/-- The simple graph obtained from multigraph `ends` by deleting all edges in `F`. -/
@[expose] def graphWithout (ends : E → Sym2 V) (F : Finset E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∉ F, ends e = s(u, v)
  symm := ⟨fun _ _ ⟨hne, e, he, hab⟩ => ⟨hne.symm, e, he, hab.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem graphWithout_empty (ends : E → Sym2 V) :
    graphWithout ends ∅ = toSimpleGraph ends := by
  ext u v
  simp only [graphWithout, toSimpleGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_range,
    notMem_empty, not_false_eq_true, true_and]
  exact ⟨fun ⟨hne, e, he⟩ => ⟨⟨e, he⟩, hne⟩, fun ⟨⟨e, he⟩, hne⟩ => ⟨hne, e, he⟩⟩

theorem graphWithout_mono {ends : E → Sym2 V} {F₁ F₂ : Finset E} (h : F₁ ⊆ F₂) :
    graphWithout ends F₂ ≤ graphWithout ends F₁ :=
  fun _ _ ⟨hne, e, he, hab⟩ => ⟨hne, e, fun h1 => he (h h1), hab⟩

/-- Connected component of vertex `v` in `graphWithout ends F`. -/
@[expose] noncomputable def compOf [Fintype V] (ends : E → Sym2 V) (F : Finset E) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun w => (graphWithout ends F).Reachable v w

theorem mem_compOf [Fintype V] {ends : E → Sym2 V} {F : Finset E} {v w : V} :
    w ∈ compOf ends F v ↔ (graphWithout ends F).Reachable v w := by
  classical
  simp [compOf]

theorem self_mem_compOf [Fintype V] (ends : E → Sym2 V) (F : Finset E) (v : V) :
    v ∈ compOf ends F v :=
  mem_compOf.2 (SimpleGraph.Reachable.refl v)

theorem compOf_nonempty [Fintype V] (ends : E → Sym2 V) (F : Finset E) (v : V) :
    (compOf ends F v).Nonempty :=
  ⟨v, self_mem_compOf ends F v⟩

theorem compOf_eq_of_mem [Fintype V] {ends : E → Sym2 V} {F : Finset E} {v w : V}
    (h : w ∈ compOf ends F v) : compOf ends F w = compOf ends F v := by
  ext x
  rw [mem_compOf, mem_compOf]
  have hr := mem_compOf.1 h
  exact ⟨fun hx => hr.trans hx, fun hx => hr.symm.trans hx⟩

theorem compOf_eq_or_disjoint [Fintype V] (ends : E → Sym2 V) (F : Finset E) (u v : V) :
    compOf ends F u = compOf ends F v ∨ Disjoint (compOf ends F u) (compOf ends F v) := by
  by_cases h : (graphWithout ends F).Reachable u v
  · exact Or.inl (compOf_eq_of_mem (mem_compOf.2 h)).symm
  · right
    rw [Finset.disjoint_left]
    intro w hwu hwv
    exact h ((mem_compOf.1 hwu).trans (mem_compOf.1 hwv).symm)

theorem compOf_subset_of_subset [Fintype V] {ends : E → Sym2 V} {F₁ F₂ : Finset E}
    (h : F₁ ⊆ F₂) (v : V) :
    compOf ends F₂ v ⊆ compOf ends F₁ v := fun _ hw =>
  mem_compOf.2 ((mem_compOf.1 hw).mono (graphWithout_mono h))

theorem edgeCut_compOf_subset [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (F : Finset E) (v : V) :
    edgeCut ends (compOf ends F v) ⊆ F := by
  intro e he
  obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 he
  by_contra heF
  have hne : a ≠ b := fun h => mem_compl.1 hb (h ▸ ha)
  have hadj : (graphWithout ends F).Adj a b := ⟨hne, e, heF, hab⟩
  exact mem_compl.1 hb (mem_compOf.2 ((mem_compOf.1 ha).trans hadj.reachable))

/-- The finite set of connected components of `graphWithout ends F`. -/
@[expose] noncomputable def components [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) : Finset (Finset V) :=
  Finset.univ.image (compOf ends F)

/-- Number of connected components of `graphWithout ends F`. -/
@[expose] noncomputable def numComponents [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) : ℕ :=
  (components ends F).card

theorem numComponents_empty [Fintype V] [DecidableEq V] {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) :
    numComponents ends ∅ = 1 := by
  have huniv : ∀ v : V, compOf ends ∅ v = Finset.univ := fun v => by
    ext w
    simp only [mem_compOf, graphWithout_empty, Finset.mem_univ, iff_true]
    exact hG.preconnected v w
  obtain ⟨v₀⟩ := hG.nonempty
  have heq : components ends ∅ = {Finset.univ} := by
    ext U
    simp only [components, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨v, hv⟩ => hv ▸ huniv v, fun h => ⟨v₀, (huniv v₀).trans h.symm⟩⟩
  rw [numComponents, heq, Finset.card_singleton]

/-- **Cycle-space rank (co-rank in the cographic matroid)**: `#F + 1 - numComponents ends F`. -/
@[expose] noncomputable def cycleRank [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) : ℕ :=
  F.card + 1 - numComponents ends F

/-- The `𝔽₂` cycle space of `graphWithout ends F`: assignments vanishing on `F` with even parity
at every vertex. -/
@[expose] def cycleSpace [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (F : Finset E) : Finset (E → Bool) :=
  Finset.univ.filter fun τ =>
    (∀ e ∈ F, τ e = false) ∧ (∀ v : V, Cslib.parityOn (incidence ends v) τ = false)

section EdgeDeletionLemmas

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem mem_cycleSpace {ends : E → Sym2 V} {F : Finset E} {τ : E → Bool} :
    τ ∈ cycleSpace ends F ↔
      (∀ e ∈ F, τ e = false) ∧
        (∀ v : V, Cslib.parityOn (incidence ends v) τ = false) := by
  simp [cycleSpace]

theorem zero_mem_cycleSpace (ends : E → Sym2 V) (F : Finset E) :
    (fun _ => false) ∈ cycleSpace ends F := by
  rw [mem_cycleSpace]
  exact ⟨fun _ _ => rfl, fun v => by simp [Cslib.parityOn]⟩

theorem card_cycleSpace_pos (ends : E → Sym2 V) (F : Finset E) :
    0 < (cycleSpace ends F).card :=
  Finset.card_pos.2 ⟨fun _ => false, zero_mem_cycleSpace ends F⟩

private theorem parityOn_xor {ι : Type*} (s : Finset ι) (f g : ι → Bool) :
    Cslib.parityOn s (fun x => f x ^^ g x) = (Cslib.parityOn s f ^^ Cslib.parityOn s g) := by
  have h := map_add (Cslib.parityOnAddMonoidHom s) f g
  exact h

omit [DecidableEq E] in
/-- Parity of an edge cut equals the XOR of vertex parities inside `S`. -/
theorem parityOn_edgeCut_eq_parityOn_incidence (ends : E → Sym2 V) (S : Finset V) (σ : E → Bool) :
    Cslib.parityOn (edgeCut ends S) σ =
      Cslib.parityOn S (fun v => Cslib.parityOn (incidence ends v) σ) := by
  classical
  induction S using Finset.induction with
  | empty => simp [Cslib.parityOn]
  | @insert v S hv ih =>
    have hsd : insert v S = symmDiff {v} S := by
      ext x; by_cases hxv : x = v <;> simp [Finset.mem_symmDiff, hxv, hv]
    rw [hsd, edgeCut_symmDiff, edgeCut_singleton, ← hsd]
    rw [Cslib.parityOn_symmDiff, ih, Cslib.parityOn_insert hv]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Removing an edge `e ∉ F` from `graphWithout ends F` either leaves all components unchanged
(when `e`'s ends remain connected without `e`), or splits their component into two. -/
private theorem walk_without_edge_of_path {ends : E → Sym2 V} {F : Finset E}
    {e : E} {a b : V} (hab : ends e = s(a, b)) :
    ∀ {x y : V}, (graphWithout ends F).Walk x y →
      (graphWithout ends (insert e F)).Reachable x y ∨
      ((graphWithout ends (insert e F)).Reachable x a ∧
        (graphWithout ends (insert e F)).Reachable b y) ∨
      ((graphWithout ends (insert e F)).Reachable x b ∧
        (graphWithout ends (insert e F)).Reachable a y) := by
  intro x y p
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons u v w huv q ih =>
    obtain ⟨hne, e', he'F, he'ends⟩ := huv
    by_cases heq : e' = e
    · subst heq
      have hcases : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := Sym2.eq_iff.1 (he'ends.symm.trans hab)
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
        · exact Or.inl h2
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
    · have hadj : (graphWithout ends (insert e F)).Adj u v :=
        ⟨hne, e', by simp [heq, he'F], he'ends⟩
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hadj.reachable.trans h)
      · exact Or.inr (Or.inl ⟨hadj.reachable.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hadj.reachable.trans h1, h2⟩)

omit [Fintype V] [DecidableEq E] in
/-- A simple path in `graphWithout ends F` yields an edge-indicator vector whose parity is `true`
exactly at the two endpoints (when distinct) and `false` elsewhere. -/
private theorem exists_path_xor_indicator {ends : E → Sym2 V} {F : Finset E} {a b : V}
    (hr : (graphWithout ends F).Reachable a b) :
    ∃ τ : E → Bool, (∀ e ∈ F, τ e = false) ∧
      ∀ v : V, Cslib.parityOn (incidence ends v) τ =
        (decide (v = a) ^^ decide (v = b)) := by
  classical
  obtain ⟨p⟩ := hr
  induction p with
  | nil =>
    exact ⟨fun _ => false, fun _ _ => rfl, fun v => by simp [Cslib.parityOn]⟩
  | @cons u v w huv q ih =>
    obtain ⟨hne, e, heF, heends⟩ := huv
    obtain ⟨τ, hτF, hτp⟩ := ih
    refine ⟨Function.update τ e (!τ e), fun e' he' => ?_, fun x => ?_⟩
    · have hne' : e' ≠ e := fun h => heF (h ▸ he')
      rw [Function.update_of_ne hne']
      exact hτF e' he'
    · rw [Cslib.Logic.PL.Tseitin.parityOn_incidence_update_not, hτp x]
      simp only [mem_incidence_of_ends_eq heends]
      rcases eq_or_ne x u with rfl | hxu <;> rcases eq_or_ne x v with rfl | hxv <;>
        rcases eq_or_ne x w with rfl | hxw <;> simp_all

/-- Step law for `numComponents` and `cycleSpace` when inserting one edge `e ∉ F`:
either `e` is a non-bridge (`numComponents` unchanged, `#(cycleSpace)` halves),
or `e` is a bridge (`numComponents` increases by `1`, `#(cycleSpace)` unchanged). -/
theorem insert_edge_numComponents_and_cycleSpace {ends : E → Sym2 V}
    {F : Finset E} {e : E} (he : e ∉ F) :
    (numComponents ends (insert e F) = numComponents ends F ∧
      (cycleSpace ends F).card = 2 * (cycleSpace ends (insert e F)).card) ∨
    (numComponents ends (insert e F) = numComponents ends F + 1 ∧
      (cycleSpace ends F).card = (cycleSpace ends (insert e F)).card) := by
  classical
  obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
    Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
  by_cases hreach : (graphWithout ends (insert e F)).Reachable a b
  · -- Non-bridge case: `a` and `b` stay connected without `e`.
    left
    have hcomp_eq : ∀ v : V, compOf ends (insert e F) v = compOf ends F v := fun v => by
      ext w
      rw [mem_compOf, mem_compOf]
      refine ⟨fun h => h.mono (graphWithout_mono (Finset.subset_insert e F)), fun ⟨p⟩ => ?_⟩
      rcases walk_without_edge_of_path hab p with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h
      · exact (h1.trans hreach).trans h2
      · exact (h1.trans hreach.symm).trans h2
    have hnc : numComponents ends (insert e F) = numComponents ends F := by
      simp only [numComponents, components]
      congr 1; ext U; simp [hcomp_eq]
    refine ⟨hnc, ?_⟩
    -- Build `τ₀ ∈ cycleSpace ends F` with `τ₀ e = true`.
    obtain ⟨τp, hτpF, hτpp⟩ := exists_path_xor_indicator hreach
    let τ₀ : E → Bool := Function.update τp e true
    have hτp_e : τp e = false := hτpF e (Finset.mem_insert_self e F)
    have hτ₀_mem : τ₀ ∈ cycleSpace ends F := by
      rw [mem_cycleSpace]
      refine ⟨fun e' he' => ?_, fun v => ?_⟩
      · have hne : e' ≠ e := fun h => he (h ▸ he')
        dsimp only [τ₀]
        rw [Function.update_of_ne hne]
        exact hτpF e' (Finset.mem_insert_of_mem he')
      · have hupd : τ₀ = Function.update τp e (!τp e) := by simp [τ₀, hτp_e]
        rw [hupd, Cslib.Logic.PL.Tseitin.parityOn_incidence_update_not, hτpp v]
        simp only [mem_incidence_of_ends_eq hab]
        by_cases hne : a = b
        · subst hne; simp
        · rcases eq_or_ne v a with rfl | hva <;> rcases eq_or_ne v b with rfl | hvb <;> simp_all
    -- Partition `cycleSpace ends F` by `τ e = false` vs `τ e = true`, paired by XOR with `τ₀`.
    let S0 := (cycleSpace ends F).filter fun τ => τ e = false
    let S1 := (cycleSpace ends F).filter fun τ => τ e = true
    have hS0 : S0 = cycleSpace ends (insert e F) := by
      ext τ
      simp only [S0, Finset.mem_filter, mem_cycleSpace, Finset.mem_insert]
      exact ⟨fun ⟨⟨hF, hp⟩, he0⟩ => ⟨fun e' he' => he'.elim (· ▸ he0) (hF e'), hp⟩,
        fun ⟨hF, hp⟩ => ⟨⟨fun e' he' => hF e' (Or.inr he'), hp⟩, hF e (Or.inl rfl)⟩⟩
    have hcard_eq : S0.card = S1.card := by
      refine Finset.card_bij (fun τ _ e' => τ e' ^^ τ₀ e') ?_ ?_ ?_
      · intro τ hτ
        rw [Finset.mem_filter, mem_cycleSpace] at hτ ⊢
        refine ⟨⟨fun e' he' => by
            rw [hτ.1.1 e' he', (mem_cycleSpace.1 hτ₀_mem).1 e' he']; rfl, fun v => ?_⟩, ?_⟩
        · rw [parityOn_xor, hτ.1.2 v, (mem_cycleSpace.1 hτ₀_mem).2 v]; rfl
        · simp [hτ.2, τ₀]
      · intro τ₁ _ τ₂ _ h
        funext e'
        have he' := congrFun h e'
        cases h1 : τ₁ e' <;> cases h2 : τ₂ e' <;> cases h0 : τ₀ e' <;> simp_all
      · intro τ hτ
        rw [Finset.mem_filter, mem_cycleSpace] at hτ
        refine ⟨fun e' => τ e' ^^ τ₀ e', ?_, ?_⟩
        · rw [Finset.mem_filter, mem_cycleSpace]
          refine ⟨⟨fun e' he' => by
              rw [hτ.1.1 e' he', (mem_cycleSpace.1 hτ₀_mem).1 e' he']; rfl, fun v => ?_⟩, ?_⟩
          · rw [parityOn_xor, hτ.1.2 v, (mem_cycleSpace.1 hτ₀_mem).2 v]; rfl
          · simp [hτ.2, τ₀]
        · funext e'; dsimp only; cases τ e' <;> cases τ₀ e' <;> rfl
    have hsplit : (cycleSpace ends F).card = S0.card + S1.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun τ _ h0 h1 => by
        rw [h0] at h1; exact Bool.false_ne_true h1)]
      congr 1; ext τ; simp only [Finset.mem_union, Finset.mem_filter]
      cases τ e <;> simp
    rw [← hS0]
    omega
  · -- Bridge case: `a` and `b` become disconnected in `graphWithout ends (insert e F)`.
    right
    have hab_ne : a ≠ b := fun h => hreach (h ▸ SimpleGraph.Reachable.refl a)
    have hadj_ab : (graphWithout ends F).Adj a b := ⟨hab_ne, e, he, hab⟩
    let Ca := compOf ends (insert e F) a
    let Cb := compOf ends (insert e F) b
    let Cab := compOf ends F a
    have hCa_ne_Cb : Ca ≠ Cb := fun heq => by
      have : b ∈ Ca := heq ▸ self_mem_compOf ends (insert e F) b
      exact hreach (mem_compOf.1 this)
    have hCa_ne_Cab : Ca ≠ Cab := fun heq => by
      have : b ∈ Ca := heq ▸ mem_compOf.2 hadj_ab.reachable
      exact hreach (mem_compOf.1 this)
    have hCb_ne_Cab : Cb ≠ Cab := fun heq => by
      have : a ∈ Cb := heq ▸ self_mem_compOf ends F a
      exact hreach (mem_compOf.1 this).symm
    have hcomp_other : ∀ v : V, v ∉ Cab → compOf ends (insert e F) v = compOf ends F v := by
      intro v hv
      ext w
      rw [mem_compOf, mem_compOf]
      refine ⟨fun h => h.mono (graphWithout_mono (Finset.subset_insert e F)), fun ⟨p⟩ => ?_⟩
      rcases walk_without_edge_of_path hab p with h | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h
      · exact absurd (mem_compOf.2 (h1.mono (graphWithout_mono (Finset.subset_insert e F))).symm) hv
      · exact absurd (mem_compOf.2 (hadj_ab.reachable.trans
          (h1.mono (graphWithout_mono (Finset.subset_insert e F))).symm)) hv
    have hcomp_in : ∀ v ∈ Cab,
        compOf ends (insert e F) v = Ca ∨ compOf ends (insert e F) v = Cb := by
      intro v hv
      obtain ⟨p⟩ := mem_compOf.1 hv
      rcases walk_without_edge_of_path hab p with h | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inl (compOf_eq_of_mem (mem_compOf.2 h))
      · exact Or.inr (compOf_eq_of_mem (mem_compOf.2 h2))
      · exact Or.inl (compOf_eq_of_mem (mem_compOf.2 h2))
    have hcomps_eq :
        components ends (insert e F) = insert Ca (insert Cb ((components ends F).erase Cab)) := by
      ext U
      simp only [components, Finset.mem_insert, Finset.mem_erase, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, rfl⟩
        by_cases hv : v ∈ Cab
        · rcases hcomp_in v hv with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨?_, v, (hcomp_other v hv).symm⟩)
          intro heq
          exact hv (heq ▸ self_mem_compOf ends (insert e F) v)
      · rintro (rfl | rfl | ⟨hU, v, rfl⟩)
        · exact ⟨a, rfl⟩
        · exact ⟨b, rfl⟩
        · have hv : v ∉ Cab := fun hv => hU (compOf_eq_of_mem hv)
          exact ⟨v, hcomp_other v hv⟩
    have hCa_not : Ca ∉ (components ends F).erase Cab := by
      intro hmem
      obtain ⟨-, hmem'⟩ := Finset.mem_erase.1 hmem
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hmem'
      have ha : a ∈ compOf ends F v := hv ▸ self_mem_compOf ends (insert e F) a
      exact hCa_ne_Cab (hv.symm.trans (compOf_eq_of_mem ha).symm)
    have hCb_not : Cb ∉ (components ends F).erase Cab := by
      intro hmem
      obtain ⟨-, hmem'⟩ := Finset.mem_erase.1 hmem
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hmem'
      have hb : b ∈ compOf ends F v := hv ▸ self_mem_compOf ends (insert e F) b
      have ha : a ∈ compOf ends F v := mem_compOf.2 ((mem_compOf.1 hb).trans hadj_ab.symm.reachable)
      exact hCb_ne_Cab (hv.symm.trans (compOf_eq_of_mem ha).symm)
    have hCab_mem : Cab ∈ components ends F := Finset.mem_image_of_mem _ (Finset.mem_univ a)
    have hnc : numComponents ends (insert e F) = numComponents ends F + 1 := by
      rw [numComponents, hcomps_eq, Finset.card_insert_of_notMem (by simp [hCa_ne_Cb, hCa_not]),
        Finset.card_insert_of_notMem hCb_not, Finset.card_erase_of_mem hCab_mem, numComponents]
      have hpos : 0 < (components ends F).card := Finset.card_pos.2 ⟨Cab, hCab_mem⟩
      omega
    refine ⟨hnc, ?_⟩
    -- Every `τ ∈ cycleSpace ends F` vanishes on `e`, because `edgeCut ends Ca \ {e} ⊆ F`.
    have hcs_eq : cycleSpace ends F = cycleSpace ends (insert e F) := by
      ext τ
      rw [mem_cycleSpace, mem_cycleSpace]
      refine ⟨fun ⟨hF, hp⟩ => ⟨fun e' he' => ?_, hp⟩,
        fun ⟨hF, hp⟩ => ⟨fun e' he' => hF e' (Finset.mem_insert_of_mem he'), hp⟩⟩
      rcases Finset.mem_insert.1 he' with he'eq | he'F
      · rw [he'eq]
        have hcut0 : Cslib.parityOn (edgeCut ends Ca) τ = false := by
          rw [parityOn_edgeCut_eq_parityOn_incidence, Cslib.parityOn_eq_sum]
          exact Finset.sum_eq_zero fun v _ => hp v
        have he_in : e ∈ edgeCut ends Ca :=
          (mem_edgeCut_of_ends_eq hab).2 ⟨fun _ => fun hb => hreach (mem_compOf.1 hb),
            fun _ => self_mem_compOf ends (insert e F) a⟩
        have hsub : edgeCut ends Ca ⊆ insert e F := edgeCut_compOf_subset ends (insert e F) a
        rw [← Finset.insert_erase he_in,
          Cslib.parityOn_insert (Finset.notMem_erase e _)] at hcut0
        have herase : Cslib.parityOn ((edgeCut ends Ca).erase e) τ = false := by
          rw [Cslib.parityOn_eq_sum]
          refine Finset.sum_eq_zero fun e'' he'' => ?_
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 he''
          exact hF e'' ((Finset.mem_insert.1 (hsub hmem)).resolve_left hne)
        simpa [herase] using hcut0
      · exact hF e' he'F
    rw [hcs_eq]

omit [Fintype E] [DecidableEq E] in
/-- On any connected multigraph, `numComponents ends F ≤ F.card + 1`. -/
theorem numComponents_le_card_add_one [Finite E] {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (F : Finset E) :
    numComponents ends F ≤ F.card + 1 := by
  classical
  have : Fintype E := Fintype.ofFinite E
  induction F using Finset.induction with
  | empty => simp [numComponents_empty hG]
  | @insert e F he ih =>
    rw [Finset.card_insert_of_notMem he]
    rcases insert_edge_numComponents_and_cycleSpace (ends := ends) he with ⟨hnc, _⟩ | ⟨hnc, _⟩ <;>
      omega

/-- **Exact cycle-space cardinality identity**: on any connected multigraph,
`2 ^ (cycleRank ends F) * #(cycleSpace ends F) = #(cycleSpace ends ∅)`. -/
theorem two_pow_cycleRank_mul_card_cycleSpace {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (F : Finset E) :
    2 ^ (cycleRank ends F) * (cycleSpace ends F).card = (cycleSpace ends ∅).card := by
  classical
  induction F using Finset.induction with
  | empty => simp [cycleRank, numComponents_empty hG]
  | @insert e F he ih =>
    have hle := numComponents_le_card_add_one hG F
    rcases insert_edge_numComponents_and_cycleSpace (ends := ends) he with ⟨hnc, hcs⟩ | ⟨hnc, hcs⟩
    · have hrk : cycleRank ends (insert e F) = cycleRank ends F + 1 := by
        simp only [cycleRank, Finset.card_insert_of_notMem he, hnc]; omega
      rw [hrk, pow_succ, mul_assoc, ← hcs, ih]
    · have hrk : cycleRank ends (insert e F) = cycleRank ends F := by
        simp only [cycleRank, Finset.card_insert_of_notMem he, hnc]; omega
      rw [hrk, ← hcs, ih]

/-- Single-defect assignments: edge assignments satisfying all vertex constraints except `v₀`,
where `v₀`'s constraint is flipped (given odd total charge). -/
@[expose] def singleDefectSet (ends : E → Sym2 V) (χ : V → Bool) (v₀ : V) : Finset (E → Bool) :=
  Finset.univ.filter fun σ =>
    ∀ v : V, Cslib.parityOn (incidence ends v) σ = (decide (v = v₀) ^^ χ v)

/-- Single-defect assignments matching `α` on `F`. -/
@[expose] def singleDefectExt (ends : E → Sym2 V) (χ : V → Bool) (v₀ : V) (F : Finset E)
    (α : E → Bool) : Finset (E → Bool) :=
  (singleDefectSet ends χ v₀).filter fun σ => ∀ e ∈ F, σ e = α e

/-- Every nonempty `singleDefectExt` coset has exact cardinality `#(cycleSpace ends F)`. -/
theorem card_singleDefectExt_eq_of_nonempty {ends : E → Sym2 V} {χ : V → Bool} {v₀ : V}
    {F : Finset E} {α : E → Bool} (hne : (singleDefectExt ends χ v₀ F α).Nonempty) :
    (singleDefectExt ends χ v₀ F α).card = (cycleSpace ends F).card := by
  obtain ⟨σ₀, hσ₀⟩ := hne
  rw [singleDefectExt, Finset.mem_filter, singleDefectSet, Finset.mem_filter] at hσ₀
  symm
  refine Finset.card_bij (fun τ _ e => σ₀ e ^^ τ e) ?_ ?_ ?_
  · intro τ hτ
    rw [mem_cycleSpace] at hτ
    rw [singleDefectExt, Finset.mem_filter, singleDefectSet, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, fun v => ?_⟩,
      fun e he => by dsimp only; rw [hτ.1 e he, Bool.xor_false, hσ₀.2 e he]⟩
    rw [parityOn_xor, hσ₀.1.2 v, hτ.2 v, Bool.xor_false]
  · intro τ₁ _ τ₂ _ h
    funext e
    have he := congrFun h e
    cases h0 : σ₀ e <;> cases h1 : τ₁ e <;> cases h2 : τ₂ e <;> simp_all
  · intro σ hσ
    rw [singleDefectExt, Finset.mem_filter, singleDefectSet, Finset.mem_filter] at hσ
    refine ⟨fun e => σ₀ e ^^ σ e, mem_cycleSpace.2 ⟨fun e he => by
        rw [hσ₀.2 e he, hσ.2 e he, Bool.xor_self], fun v => ?_⟩, ?_⟩
    · rw [parityOn_xor, hσ₀.1.2 v, hσ.1.2 v, Bool.xor_self]
    · funext e; dsimp only; cases σ₀ e <;> cases σ e <;> rfl

/-- On a connected multigraph, `#(singleDefectExt) ≤ #(cycleSpace ends F)`. -/
theorem card_singleDefectExt_le (ends : E → Sym2 V) (χ : V → Bool) (v₀ : V) (F : Finset E)
    (α : E → Bool) : (singleDefectExt ends χ v₀ F α).card ≤ (cycleSpace ends F).card := by
  rcases (singleDefectExt ends χ v₀ F α).eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · exact (card_singleDefectExt_eq_of_nonempty hne).le

/-- On a connected multigraph with odd total charge, `#(singleDefectSet) = #(cycleSpace ends ∅)`. -/
theorem card_singleDefectSet_eq {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    {χ : V → Bool} (hodd : Cslib.parityOn Finset.univ χ = true) (v₀ : V) :
    (singleDefectSet ends χ v₀).card = (cycleSpace ends ∅).card := by
  obtain ⟨σ₀, hσ₀⟩ := Cslib.Logic.PL.Tseitin.exists_forall_parityOn_incidence_eq hG χ v₀
  have hmem : σ₀ ∈ singleDefectExt ends χ v₀ ∅ (fun _ => false) := by
    rw [singleDefectExt, Finset.mem_filter, singleDefectSet, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, fun v => ?_⟩, fun _ h => by simp at h⟩
    have hv := hσ₀ v
    rw [hodd, Bool.true_and] at hv
    exact hv
  have hEq : singleDefectSet ends χ v₀ = singleDefectExt ends χ v₀ ∅ (fun _ => false) := by
    ext σ; simp [singleDefectExt]
  rw [hEq]
  exact card_singleDefectExt_eq_of_nonempty ⟨σ₀, hmem⟩

/-- Residual parity charge of a vertex subset `U` under `α` on `edgeCut ends U`. -/
@[expose] def residualCharge (ends : E → Sym2 V) (χ : V → Bool) (U : Finset V) (α : E → Bool) :
    Bool :=
  Cslib.parityOn U χ ^^ Cslib.parityOn (edgeCut ends U) α

/-- A partial assignment `α` on `F` extends to `singleDefectSet ends χ v₀` whenever every component
of `graphWithout ends F` not containing `v₀` has `residualCharge = false` and the component of `v₀`
has `residualCharge = true`. -/
theorem singleDefectExt_nonempty_of_residualCharge {ends : E → Sym2 V} {χ : V → Bool} {v₀ : V}
    {F : Finset E} {α : E → Bool}
    (hodd : residualCharge ends χ (compOf ends F v₀) α = true)
    (heven : ∀ U ∈ components ends F, U ≠ compOf ends F v₀ →
      residualCharge ends χ U α = false) :
    (singleDefectExt ends χ v₀ F α).Nonempty := by
  classical
  -- On each component `U ∈ components ends F`, solve the internal parity equations over `E \ F`.
  have hcomp_sol : ∀ U ∈ components ends F,
      ∃ σU : E → Bool,
        (∀ e, (e ∈ F ∨ ¬ (∃ a ∈ U, ∃ b ∈ U, ends e = s(a, b))) → σU e = false) ∧
        ∀ v ∈ U,
          Cslib.parityOn (incidence ends v) (fun e => if e ∈ F then α e else σU e) =
            (decide (v = v₀) ^^ χ v) := by
    intro U hU
    obtain ⟨u₀, -, rfl⟩ := Finset.mem_image.1 hU
    -- Define the connected sub-multigraph on subtype `U` with internal edges `E_U`.
    let EU : Finset E := Finset.univ.filter fun e =>
      e ∉ F ∧ ∃ a ∈ compOf ends F u₀, ∃ b ∈ compOf ends F u₀, ends e = s(a, b)
    let endsU : {e // e ∈ EU} → Sym2 {v // v ∈ compOf ends F u₀} := fun ⟨e, he⟩ => by
      have hspec := (Finset.mem_filter.1 he).2.2
      exact s(⟨Classical.choose hspec, (Classical.choose_spec hspec).1⟩,
        ⟨Classical.choose (Classical.choose_spec hspec).2,
          (Classical.choose_spec (Classical.choose_spec hspec).2).1⟩)
    have hendsU_map : ∀ e : {e // e ∈ EU},
        (endsU e).map Subtype.val = ends e.val := fun ⟨e, he⟩ => by
      have hspec := (Finset.mem_filter.1 he).2.2
      dsimp only [endsU]
      exact (Classical.choose_spec (Classical.choose_spec hspec).2).2.symm
    have hconnU : (toSimpleGraph endsU).Connected := by
      have : Nonempty {v // v ∈ compOf ends F u₀} := ⟨⟨u₀, self_mem_compOf ends F u₀⟩⟩
      refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
      have hxy : (graphWithout ends F).Reachable x y :=
        (mem_compOf.1 hx).symm.trans (mem_compOf.1 hy)
      obtain ⟨p⟩ := hxy
      have hlift : ∀ {a b : V} (q : (graphWithout ends F).Walk a b)
          (ha : a ∈ compOf ends F u₀),
          (toSimpleGraph endsU).Reachable ⟨a, ha⟩
            ⟨b, mem_compOf.2 ((mem_compOf.1 ha).trans ⟨q⟩)⟩ := by
        intro a b q
        induction q with
        | nil => intro ha; exact SimpleGraph.Reachable.refl _
        | @cons r s t hrs q' ih =>
          intro hr
          have ⟨hne, e, heF, heends⟩ := hrs
          have hs : s ∈ compOf ends F u₀ :=
            mem_compOf.2 ((mem_compOf.1 hr).trans ⟨SimpleGraph.Walk.cons hrs .nil⟩)
          have heEU : e ∈ EU := Finset.mem_filter.2 ⟨Finset.mem_univ e, heF, r, hr, s, hs, heends⟩
          have hadj : (toSimpleGraph endsU).Adj ⟨r, hr⟩ ⟨s, hs⟩ := by
            rw [toSimpleGraph, SimpleGraph.fromEdgeSet_adj]
            refine ⟨⟨⟨e, heEU⟩, ?_⟩, fun h => hne (congrArg Subtype.val h)⟩
            have hm := hendsU_map ⟨e, heEU⟩
            rw [heends] at hm
            exact Sym2.map.injective Subtype.val_injective hm
          exact hadj.reachable.trans (ih hs)
      exact hlift p hx
    -- Target charges on `U` accounting for fixed boundary edges in `F`.
    let χU : {v // v ∈ compOf ends F u₀} → Bool := fun v =>
      χ v.val ^^ Cslib.parityOn (incidence ends v.val ∩ F) α
    let rootU : {v // v ∈ compOf ends F u₀} :=
      if h : v₀ ∈ compOf ends F u₀ then ⟨v₀, h⟩ else ⟨u₀, self_mem_compOf ends F u₀⟩
    obtain ⟨σSub, hσSub⟩ :=
      Cslib.Logic.PL.Tseitin.exists_forall_parityOn_incidence_eq hconnU χU rootU
    -- Total charge of `χU` equals `residualCharge ends χ (compOf ends F u₀) α`.
    have htot : Cslib.parityOn Finset.univ χU =
        residualCharge ends χ (compOf ends F u₀) α := by
      have h1 : Cslib.parityOn Finset.univ χU =
          (Cslib.parityOn (compOf ends F u₀) χ ^^
            Cslib.parityOn (compOf ends F u₀)
              (fun v => Cslib.parityOn (incidence ends v ∩ F) α)) := by
        dsimp only [χU]
        rw [parityOn_xor (s := Finset.univ)
          (f := fun v : {x // x ∈ compOf ends F u₀} => χ v.val)
          (g := fun v : {x // x ∈ compOf ends F u₀} => Cslib.parityOn (incidence ends v.val ∩ F) α)]
        congr 1
        · rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum]
          exact Finset.sum_coe_sort (compOf ends F u₀) χ
        · rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum]
          exact Finset.sum_coe_sort (compOf ends F u₀)
            (fun v => Cslib.parityOn (incidence ends v ∩ F) α)
      rw [h1, residualCharge]
      congr 1
      -- Show `parityOn (compOf ends F u₀) (parityOn (inc v ∩ F) α) = parityOn edgeCut α`.
      have hcut_inter : Cslib.parityOn (edgeCut ends (compOf ends F u₀)) α =
          Cslib.parityOn (edgeCut ends (compOf ends F u₀))
            (fun e => if e ∈ F then α e else false) :=
        Cslib.parityOn_congr fun e he => (ite_eq_left (edgeCut_compOf_subset ends F u₀ he)).symm
      rw [hcut_inter, parityOn_edgeCut_eq_parityOn_incidence]
      refine Cslib.parityOn_congr fun v _ => ?_
      simp only [Cslib.parityOn_eq_sum]
      change ∑ i ∈ incidence ends v ∩ F, α i =
        ∑ e ∈ incidence ends v, if e ∈ F then α e else (0 : Bool)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e; simp [Finset.mem_inter]
    -- Lift `σSub` to `E → Bool`, zero outside `EU`.
    let σU : E → Bool := fun e => if he : e ∈ EU then σSub ⟨e, he⟩ else false
    refine ⟨σU, fun e he => ?_, fun v hv => ?_⟩
    · have hnot : e ∉ EU := by
        intro hmem
        have hf := Finset.mem_filter.1 hmem
        exact he.elim hf.2.1 (fun h => h hf.2.2)
      simp [σU, hnot]
    · -- Split `incidence ends v` into `∩ F` and `\ F`.
      have hpart : incidence ends v = (incidence ends v ∩ F) ∪ (incidence ends v \ F) := by
        ext e; by_cases he : e ∈ F <;> simp
      have hdisj : Disjoint (incidence ends v ∩ F) (incidence ends v \ F) :=
        Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
      rw [hpart, Cslib.parityOn_union hdisj]
      have hFpart : Cslib.parityOn (incidence ends v ∩ F)
          (fun e => if e ∈ F then α e else σU e) =
          Cslib.parityOn (incidence ends v ∩ F) α :=
        Cslib.parityOn_congr fun e he => ite_eq_left (Finset.mem_inter.1 he).2
      have hmemEU : ∀ e ∈ incidence ends v \ F, e ∈ EU := by
        intro e he
        obtain ⟨hvinc, heF⟩ := Finset.mem_sdiff.1 he
        obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
          Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
        rw [mem_incidence_of_ends_eq hab] at hvinc
        have hne : a ≠ b := hvinc.2
        rcases hvinc.1 with rfl | rfl
        · have hb : b ∈ compOf ends F u₀ :=
            mem_compOf.2 ((mem_compOf.1 hv).trans
              (SimpleGraph.Adj.reachable (G := graphWithout ends F) ⟨hne, e, heF, hab⟩))
          exact Finset.mem_filter.2 ⟨Finset.mem_univ e, heF, v, hv, b, hb, hab⟩
        · have ha : a ∈ compOf ends F u₀ :=
            mem_compOf.2 ((mem_compOf.1 hv).trans
              (SimpleGraph.Adj.reachable (G := graphWithout ends F)
                ⟨hne.symm, e, heF, hab.trans Sym2.eq_swap⟩))
          exact Finset.mem_filter.2 ⟨Finset.mem_univ e, heF, a, ha, v, hv, hab⟩
      have hnotFpart : Cslib.parityOn (incidence ends v \ F)
          (fun e => if e ∈ F then α e else σU e) =
          Cslib.parityOn (incidence endsU ⟨v, hv⟩) σSub := by
        simp only [Cslib.parityOn_eq_sum]
        refine Finset.sum_bij (fun e he => ⟨e, hmemEU e he⟩) ?_ ?_ ?_ ?_
        · intro e he
          obtain ⟨hvinc, heF⟩ := Finset.mem_sdiff.1 he
          rw [mem_incidence] at hvinc ⊢
          have hm := hendsU_map ⟨e, hmemEU e he⟩
          refine ⟨?_, fun hdiag => hvinc.2 ?_⟩
          · rw [← hm, Sym2.mem_map] at hvinc
            obtain ⟨⟨w, hw⟩, hwin, hweq⟩ := hvinc.1
            have : (⟨w, hw⟩ : {x // x ∈ compOf ends F u₀}) = ⟨v, hv⟩ := Subtype.ext hweq
            exact this ▸ hwin
          · rw [← hm]
            exact hdiag.map
        · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
        · intro ⟨e, heEU⟩ heinc
          have heF : e ∉ F := (Finset.mem_filter.1 heEU).2.1
          have hvinc : e ∈ incidence ends v := by
            rw [mem_incidence] at heinc ⊢
            have hm := hendsU_map ⟨e, heEU⟩
            rw [← hm]
            refine ⟨Sym2.mem_map.2 ⟨⟨v, hv⟩, heinc.1, rfl⟩, fun hdiag => heinc.2 ?_⟩
            obtain ⟨x, y, hxy⟩ : ∃ x y, endsU ⟨e, heEU⟩ = s(x, y) :=
              Sym2.ind (motive := fun z => ∃ x y, z = s(x, y)) (fun x y => ⟨x, y, rfl⟩) _
            rw [hxy] at hdiag ⊢
            exact Sym2.mk_isDiag_iff.2 (Subtype.val_injective (Sym2.mk_isDiag_iff.1 hdiag))
          exact ⟨e, Finset.mem_sdiff.2 ⟨hvinc, heF⟩, rfl⟩
        · intro e he
          have heF : e ∉ F := (Finset.mem_sdiff.1 he).2
          rw [ite_eq_right heF]
          dsimp only [σU]
          rw [dite_eq_left]
      rw [hFpart, hnotFpart, hσSub ⟨v, hv⟩, htot]
      by_cases hv₀ : v₀ ∈ compOf ends F u₀
      · have hceq : compOf ends F u₀ = compOf ends F v₀ := (compOf_eq_of_mem hv₀).symm
        have htot_true : residualCharge ends χ (compOf ends F u₀) α = true := hceq ▸ hodd
        rw [htot_true]
        have hreq : decide ((⟨v, hv⟩ : {x // x ∈ compOf ends F u₀}) = rootU) = decide (v = v₀) := by
          simp [rootU, hv₀, Subtype.ext_iff]
        rw [hreq]
        dsimp only [χU]
        cases decide (v = v₀) <;> cases χ v <;>
          cases Cslib.parityOn (incidence ends v ∩ F) α <;> rfl
      · have hne : compOf ends F u₀ ≠ compOf ends F v₀ := fun heq =>
          hv₀ (heq ▸ self_mem_compOf ends F v₀)
        have hvv₀ : v ≠ v₀ := fun h => hv₀ (h ▸ hv)
        rw [heven _ hU hne]
        dsimp only [χU]
        simp only [hvv₀, decide_false, Bool.false_and, Bool.false_xor]
        cases χ v <;> cases Cslib.parityOn (incidence ends v ∩ F) α <;> rfl
  choose σComp hσComp_supp hσComp_eq using hcomp_sol
  -- Combine the per-component solutions with `α` on `F`.
  let σ : E → Bool := fun e =>
    if e ∈ F then α e
    else if h : ∃ a b, ends e = s(a, b) then
      σComp (compOf ends F (Classical.choose h)) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) e
    else false
  refine ⟨σ, ?_⟩
  rw [singleDefectExt, Finset.mem_filter, singleDefectSet, Finset.mem_filter]
  refine ⟨⟨Finset.mem_univ _, fun v => ?_⟩, fun e he => by simp [σ, he]⟩
  have hvU : compOf ends F v ∈ components ends F := Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hagree : ∀ e ∈ incidence ends v,
      σ e = (if e ∈ F then α e else σComp (compOf ends F v) hvU e) := by
    intro e he
    by_cases heF : e ∈ F
    · simp [σ, heF]
    · simp only [σ, heF, ↓reduceIte]
      have hex : ∃ a b, ends e = s(a, b) :=
        Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
      rw [dite_eq_left hex]
      let a := Classical.choose hex
      let b := Classical.choose (Classical.choose_spec hex)
      have hab : ends e = s(a, b) := Classical.choose_spec (Classical.choose_spec hex)
      rw [mem_incidence_of_ends_eq hab] at he
      have hcomp_eq : compOf ends F a = compOf ends F v := by
        rcases he.1 with rfl | rfl
        · rfl
        · exact compOf_eq_of_mem (mem_compOf.2
            (SimpleGraph.Adj.reachable (G := graphWithout ends F) ⟨he.2.symm, e, heF,
              hab.trans Sym2.eq_swap⟩))
      congr 1
  rw [Cslib.parityOn_congr hagree]
  exact hσComp_eq (compOf ends F v) hvU v (self_mem_compOf ends F v)

end EdgeDeletionLemmas

end EdgeDeletion

/-! ### 3. Bridgeless cycle-rank separator theorem and bridge-cut treewidth bound -/

section BridgelessCycleRank

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- A multigraph is **bridgeless** (2-edge-connected) if every nonempty proper vertex cut contains
at least two edges. -/
@[expose] def IsBridgeless (ends : E → Sym2 V) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (edgeCut ends S).card

open scoped Classical in
/-- Weighted tree centroid on any finite tree `T` with nonnegative integer vertex weights `w`:
there exists `u*` such that every branch `hT.treeSide v u*` at a neighbor `v` of `u*` has total
weight at most `(∑ x, w x) / 2`. -/
private theorem exists_weighted_tree_centroid {ι : Type*} [Fintype ι]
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

/-- **Bridgeless cycle-rank separator lemma**: on a connected bridgeless multigraph `ends`, if `W`
is `(k, 3k + 1)`-inseparable in `toSimpleGraph ends` and every connected component `U` of
`graphWithout ends F` satisfies `#(U ∩ W) ≤ 2 * k`, then `k < 3 * cycleRank ends F`. -/
theorem lt_three_mul_cycleRank_of_bridgeless {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (hbr : IsBridgeless ends) {k : ℕ} {W : Finset V}
    (hW : (toSimpleGraph ends).IsInseparable k W) {F : Finset E}
    (hshat : ∀ v : V, (compOf ends F v ∩ W).card ≤ 2 * k) :
    k < 3 * cycleRank ends F := by
  classical
  let 𝒞 := components ends F
  have h𝒞_card : 𝒞.card = numComponents ends F := rfl
  have h𝒞_ge2 : 2 ≤ 𝒞.card := by
    by_contra hlt
    obtain ⟨v₀⟩ := hG.nonempty
    have hmem : compOf ends F v₀ ∈ 𝒞 := Finset.mem_image_of_mem _ (Finset.mem_univ v₀)
    have hpos : 0 < 𝒞.card := Finset.card_pos.2 ⟨_, hmem⟩
    have h1 : 𝒞.card = 1 := by omega
    have hall : compOf ends F v₀ = Finset.univ := by
      ext w
      simp only [Finset.mem_univ, iff_true]
      have hw : compOf ends F w ∈ 𝒞 := Finset.mem_image_of_mem _ (Finset.mem_univ w)
      have heq := Finset.card_le_one_iff.1 (le_of_eq h1) hw hmem
      exact heq ▸ self_mem_compOf ends F w
    have hbig := hshat v₀
    rw [hall, Finset.univ_inter, hW.1] at hbig
    omega
  -- Every component `U ∈ 𝒞` is nonempty and proper, so `2 ≤ #(edgeCut ends U)`.
  have hdeg_ge2 : ∀ U ∈ 𝒞, 2 ≤ (edgeCut ends U).card := by
    intro U hU
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hU
    refine hbr _ (compOf_nonempty ends F v) fun huniv => ?_
    have hbig := hshat v
    rw [huniv, Finset.univ_inter, hW.1] at hbig
    omega
  -- Handshaking: `∑ U ∈ 𝒞, #(edgeCut ends U) ≤ 2 * #F`.
  have hhandshake : ∑ U ∈ 𝒞, (edgeCut ends U).card ≤ 2 * F.card := by
    have hsub : ∀ U ∈ 𝒞, edgeCut ends U ⊆ F := fun U hU => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hU; exact edgeCut_compOf_subset ends F v
    calc ∑ U ∈ 𝒞, (edgeCut ends U).card
        = ∑ U ∈ 𝒞, ∑ e ∈ F, if e ∈ edgeCut ends U then 1 else 0 := by
          refine Finset.sum_congr rfl fun U hU => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext e; simp only [Finset.mem_filter]
          exact ⟨fun he => ⟨hsub U hU he, he⟩, fun h => h.2⟩
      _ = ∑ e ∈ F, ∑ U ∈ 𝒞, if e ∈ edgeCut ends U then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _e ∈ F, 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
            Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hsub2 : 𝒞.filter (fun U => e ∈ edgeCut ends U) ⊆
              {compOf ends F a, compOf ends F b} := by
            intro U hU
            obtain ⟨hU𝒞, heU⟩ := Finset.mem_filter.1 hU
            obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hU𝒞
            rw [mem_edgeCut_of_ends_eq hab] at heU
            by_cases ha : a ∈ compOf ends F v
            · exact Finset.mem_insert.2 (Or.inl (compOf_eq_of_mem ha).symm)
            · have hb : b ∈ compOf ends F v := by tauto
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (compOf_eq_of_mem hb).symm)
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      _ = 2 * F.card := by simp [mul_comm]
  have hnc_le : 𝒞.card ≤ F.card := by
    have h2c : 2 * 𝒞.card ≤ ∑ U ∈ 𝒞, (edgeCut ends U).card := by
      simpa [mul_comm] using Finset.sum_le_sum hdeg_ge2
    omega
  have hrk_eq : cycleRank ends F = F.card + 1 - 𝒞.card := rfl
  -- Degree upper bound on every component `U ∈ 𝒞`: `#(edgeCut ends U) ≤ 2 * cycleRank ends F`.
  have hdeg_le : ∀ U ∈ 𝒞, (edgeCut ends U).card ≤ 2 * cycleRank ends F := by
    intro U hU
    have hrest : 2 * (𝒞.erase U).card ≤ ∑ U' ∈ 𝒞.erase U, (edgeCut ends U').card := by
      simpa [mul_comm] using Finset.sum_le_sum fun U' hU' =>
        hdeg_ge2 U' (Finset.mem_of_mem_erase hU')
    have hsplit := Finset.add_sum_erase 𝒞 (fun U' => (edgeCut ends U').card) hU
    rw [Finset.card_erase_of_mem hU] at hrest
    omega
  -- Quotient simple graph `Q` on `ι := {U // U ∈ 𝒞}`.
  let ι := {U : Finset V // U ∈ 𝒞}
  let Q : SimpleGraph ι :=
    { Adj := fun U₁ U₂ => U₁ ≠ U₂ ∧ ∃ e ∈ F, e ∈ edgeCut ends U₁.val ∧ e ∈ edgeCut ends U₂.val
      symm := ⟨fun _ _ ⟨hne, e, heF, h1, h2⟩ => ⟨hne.symm, e, heF, h2, h1⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hQ_conn : Q.Connected := by
    obtain ⟨v₀⟩ := hG.nonempty
    have : Nonempty ι :=
      ⟨⟨compOf ends F v₀, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩⟩
    refine SimpleGraph.Connected.mk fun ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩ => ?_
    obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.1 hU₁
    obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.1 hU₂
    obtain ⟨p⟩ := hG.preconnected v₁ v₂
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab q ih =>
      obtain ⟨⟨e, heends⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hab
      have hstep : Q.Reachable
          ⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
          ⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ := by
        by_cases hsame : compOf ends F a = compOf ends F b
        · have heq : (⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : ι) =
              ⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ := Subtype.ext hsame
          rw [heq]
        · have heF : e ∈ F := by
            by_contra heF'
            exact hsame (compOf_eq_of_mem (mem_compOf.2
              (SimpleGraph.Adj.reachable (G := graphWithout ends F) ⟨hne, e, heF', heends⟩))).symm
          have hdisj : Disjoint (compOf ends F a) (compOf ends F b) :=
            (compOf_eq_or_disjoint ends F a b).resolve_left hsame
          have hb_not : b ∉ compOf ends F a :=
            Finset.disjoint_right.1 hdisj (self_mem_compOf ends F b)
          have ha_not : a ∉ compOf ends F b :=
            Finset.disjoint_left.1 hdisj (self_mem_compOf ends F a)
          have hadj : Q.Adj
              ⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
              ⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ :=
            ⟨fun h => hsame (congrArg Subtype.val h), e, heF,
              (mem_edgeCut_of_ends_eq heends).2
                ⟨fun _ => hb_not, fun _ => self_mem_compOf ends F a⟩,
              (mem_edgeCut_of_ends_eq heends).2
                ⟨fun ha => absurd ha ha_not, fun hb => absurd (self_mem_compOf ends F b) hb⟩⟩
          exact hadj.reachable
      exact hstep.trans (ih (Finset.mem_image_of_mem _ (Finset.mem_univ b)) hU₂)
  -- Pick a spanning tree `T ≤ Q`.
  obtain ⟨T, -, hTQ, hT⟩ := hQ_conn.exists_isTree_le_of_le_of_isAcyclic (H := ⊥) bot_le
    SimpleGraph.isAcyclic_bot
  -- Assign one witnessing edge in `F` to each edge of `T`; at most `cycleRank ends F` edges of `F`
  -- remain outside this spanning-tree edge set.
  have htree_edge : ∀ p ∈ T.edgeFinset,
      ∃ e ∈ F, ∀ u v : ι, p = s(u, v) → e ∈ edgeCut ends u.val ∧ e ∈ edgeCut ends v.val := by
    intro p hp
    refine Sym2.ind (motive := fun z => z ∈ T.edgeFinset →
        ∃ e ∈ F, ∀ u v : ι, z = s(u, v) → e ∈ edgeCut ends u.val ∧ e ∈ edgeCut ends v.val)
      (fun u v huv => ?_) p hp
    have hadj : Q.Adj u v := hTQ (SimpleGraph.mem_edgeFinset.1 huv)
    obtain ⟨-, e, heF, hu, hv⟩ := hadj
    refine ⟨e, heF, fun u' v' heq => ?_⟩
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  choose treeEdgeOf htreeEdgeOf_mem htreeEdgeOf_cut using htree_edge
  let FT : Finset E := T.edgeFinset.attach.image fun p => treeEdgeOf p.val p.property
  have hFT_sub : FT ⊆ F := by
    intro e he
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
    exact htreeEdgeOf_mem p.val p.property
  have htreeEdge_inj :
      Function.Injective (fun p : {p // p ∈ T.edgeFinset} => treeEdgeOf p.val p.property) := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    dsimp only at heq
    obtain ⟨u₁, v₁, rfl⟩ : ∃ u₁ v₁, p₁ = s(u₁, v₁) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) p₁
    obtain ⟨u₂, v₂, rfl⟩ : ∃ u₂ v₂, p₂ = s(u₂, v₂) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) p₂
    have h1 := htreeEdgeOf_cut _ hp₁ u₁ v₁ rfl
    have h2 := htreeEdgeOf_cut _ hp₂ u₂ v₂ rfl
    rw [heq] at h1
    have hne1 : u₁ ≠ v₁ := (hTQ (SimpleGraph.mem_edgeFinset.1 hp₁)).1
    have hne2 : u₂ ≠ v₂ := (hTQ (SimpleGraph.mem_edgeFinset.1 hp₂)).1
    -- An edge `e` belongs to `edgeCut ends U` for at most the two components of its endpoints!
    obtain ⟨a, b, hab⟩ : ∃ a b, ends (treeEdgeOf s(u₂, v₂) hp₂) = s(a, b) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) _
    have hmem_pair : ∀ U : ι, treeEdgeOf s(u₂, v₂) hp₂ ∈ edgeCut ends U.val →
        U.val = compOf ends F a ∨ U.val = compOf ends F b := fun U hU => by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 U.property
      rw [← hx] at hU ⊢
      rw [mem_edgeCut_of_ends_eq hab] at hU
      by_cases ha : a ∈ compOf ends F x
      · exact Or.inl (compOf_eq_of_mem ha).symm
      · have hb : b ∈ compOf ends F x := by tauto
        exact Or.inr (compOf_eq_of_mem hb).symm
    have hset1 : ({u₁.val, v₁.val} : Finset (Finset V)) = {compOf ends F a, compOf ends F b} := by
      rcases hmem_pair u₁ h1.1 with hu | hu <;> rcases hmem_pair v₁ h1.2 with hv | hv
      · exact absurd (Subtype.ext (hu.trans hv.symm)) hne1
      · rw [hu, hv]
      · rw [hu, hv, Finset.pair_comm]
      · exact absurd (Subtype.ext (hu.trans hv.symm)) hne1
    have hset2 : ({u₂.val, v₂.val} : Finset (Finset V)) = {compOf ends F a, compOf ends F b} := by
      rcases hmem_pair u₂ h2.1 with hu | hu <;> rcases hmem_pair v₂ h2.2 with hv | hv
      · exact absurd (Subtype.ext (hu.trans hv.symm)) hne2
      · rw [hu, hv]
      · rw [hu, hv, Finset.pair_comm]
      · exact absurd (Subtype.ext (hu.trans hv.symm)) hne2
    have hpair : ({u₁.val, v₁.val} : Finset (Finset V)) = {u₂.val, v₂.val} := hset1.trans hset2.symm
    have hu1 : u₁.val = u₂.val ∨ u₁.val = v₂.val := by
      have : u₁.val ∈ ({u₂.val, v₂.val} : Finset (Finset V)) := hpair ▸ Finset.mem_insert_self _ _
      simpa using this
    have hv1 : v₁.val = u₂.val ∨ v₁.val = v₂.val := by
      have : v₁.val ∈ ({u₂.val, v₂.val} : Finset (Finset V)) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simpa using this
    apply Subtype.ext
    dsimp only
    rcases hu1 with h1' | h1' <;> rcases hv1 with h2' | h2'
    · exact absurd (Subtype.ext (h1'.trans h2'.symm)) hne1
    · rw [Subtype.ext h1', Subtype.ext h2']
    · rw [Subtype.ext h1', Subtype.ext h2', Sym2.eq_swap]
    · exact absurd (Subtype.ext (h1'.trans h2'.symm)) hne1
  have hFT_card : FT.card = 𝒞.card - 1 := by
    rw [Finset.card_image_of_injective _ htreeEdge_inj, Finset.card_attach]
    have htree_card := hT.card_edgeFinset
    have hι_card : Fintype.card ι = 𝒞.card := Fintype.card_coe 𝒞
    omega
  have hnonTree_card : (F \ FT).card ≤ cycleRank ends F := by
    rw [Finset.card_sdiff_of_subset hFT_sub, hFT_card, hrk_eq]
    omega
  -- Weight function on quotient vertices `ι`: `w U = #(U.1 ∩ W)`.
  let w : ι → ℕ := fun U => (U.val ∩ W).card
  have hdisj_𝒞 : (𝒞 : Set (Finset V)).PairwiseDisjoint id := by
    intro U₁ hU₁ U₂ hU₂ hne
    obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.1 hU₁
    obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.1 hU₂
    exact (compOf_eq_or_disjoint ends F v₁ v₂).resolve_left hne
  have hbiUnion_weight : ∀ A : Finset ι,
      ((A.biUnion Subtype.val) ∩ W).card = ∑ U ∈ A, w U := by
    intro A
    have hdist : (A.biUnion Subtype.val) ∩ W = A.biUnion (fun U => U.val ∩ W) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨U, hUA, hxU⟩, hxW⟩ => ⟨U, hUA, hxU, hxW⟩,
        fun ⟨U, hUA, hxU, hxW⟩ => ⟨⟨U, hUA, hxU⟩, hxW⟩⟩
    rw [hdist, Finset.card_biUnion]
    intro U₁ _ U₂ _ hne
    exact (hdisj_𝒞 U₁.property U₂.property (fun h => hne (Subtype.ext h))).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have htot_w : ∑ U : ι, w U = 3 * k + 1 := by
    rw [← hbiUnion_weight Finset.univ]
    have huniv : Finset.univ.biUnion (Subtype.val : ι → Finset V) = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨compOf ends F v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩,
        self_mem_compOf ends F v⟩
    rw [huniv, Finset.univ_inter, hW.1]
  have hw_le : ∀ U : ι, w U ≤ 2 * k := fun U => by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 U.property
    dsimp only [w]
    rw [← hv]
    exact hshat v
  -- Weighted centroid `c*` of the spanning tree `T`.
  obtain ⟨cStar, hcStar⟩ := exists_weighted_tree_centroid hT w
  -- Helper: any subset `A : Finset ι` with `k < ∑_{U ∈ A} w U ≤ 2 * k` forces
  -- `k < #(edgeCut ends (A.biUnion Subtype.val))`.
  have hcut_gt : ∀ A : Finset ι, k < ∑ U ∈ A, w U → ∑ U ∈ A, w U ≤ 2 * k →
      k < (edgeCut ends (A.biUnion Subtype.val)).card := by
    intro A hlo hhi
    let Uset := A.biUnion Subtype.val
    -- Pick one endpoint of each cut edge to build a vertex separator `S` of size `≤ #cut`.
    let pickEnd (e : E) : V :=
      Classical.choose
        (Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e))
    let S : Finset V := (edgeCut ends Uset).image pickEnd
    have hS_le : S.card ≤ (edgeCut ends Uset).card := Finset.card_image_le
    by_contra hnot
    push Not at hnot
    obtain ⟨v, hvS, hvbig⟩ := hW.2 S (hS_le.trans hnot)
    -- Every edge of `G - S` stays inside `Uset` or outside `Uset`, so `induceComp` cannot cross.
    have hstay : ∀ x ∈ SimpleGraph.induceComp (toSimpleGraph ends) (Finset.univ \ S) v,
        x ∈ Uset ↔ v ∈ Uset := by
      intro x hx
      obtain ⟨_, ⟨p⟩⟩ := (SimpleGraph.mem_induceComp hvS).1 hx
      suffices ∀ {y z : {u // u ∈ Finset.univ \ S}}
          (q : ((toSimpleGraph ends).induce ((Finset.univ \ S : Finset V) : Set V)).Walk y z),
          y.val ∈ Uset ↔ z.val ∈ Uset by exact (this p).symm
      intro y z q
      induction q with
      | nil => exact Iff.rfl
      | @cons r s t hrs q' ih =>
        obtain ⟨⟨e, heends⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hrs
        have hnotCut : e ∉ edgeCut ends Uset := fun hcut => by
          have hex : ∃ a b, ends e = s(a, b) :=
            Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
          have hpick_mem : pickEnd e ∈ S := Finset.mem_image_of_mem pickEnd hcut
          have hpick_end : pickEnd e ∈ ends e := by
            obtain ⟨b, hb⟩ := Classical.choose_spec hex
            rw [hb]; exact Sym2.mem_mk_left _ _
          rw [heends, Sym2.mem_iff] at hpick_end
          rcases hpick_end with h1 | h2
          · have h1' : pickEnd e = r.val := h1
            exact (Finset.mem_sdiff.1 r.property).2 (h1' ▸ hpick_mem)
          · have h2' : pickEnd e = s.val := h2
            exact (Finset.mem_sdiff.1 s.property).2 (h2' ▸ hpick_mem)
        have hiff : r.val ∈ Uset ↔ s.val ∈ Uset := by
          rw [mem_edgeCut_of_ends_eq heends] at hnotCut
          tauto
        exact hiff.trans ih
    by_cases hvU : v ∈ Uset
    · have hsub : SimpleGraph.induceComp (toSimpleGraph ends) (Finset.univ \ S) v ∩ W ⊆
          Uset ∩ W := fun x hx => Finset.mem_inter.2
        ⟨(hstay x (Finset.mem_inter.1 hx).1).2 hvU, (Finset.mem_inter.1 hx).2⟩
      have hle := (Finset.card_le_card hsub).trans_eq (hbiUnion_weight A)
      omega
    · have hsub : SimpleGraph.induceComp (toSimpleGraph ends) (Finset.univ \ S) v ∩ W ⊆
          W \ (Uset ∩ W) := fun x hx => Finset.mem_sdiff.2
        ⟨(Finset.mem_inter.1 hx).2, fun h =>
          hvU ((hstay x (Finset.mem_inter.1 hx).1).1 (Finset.mem_inter.1 h).1)⟩
      have hle : (SimpleGraph.induceComp (toSimpleGraph ends) (Finset.univ \ S) v ∩ W).card ≤
          W.card - (Uset ∩ W).card := by
        calc (SimpleGraph.induceComp (toSimpleGraph ends) (Finset.univ \ S) v ∩ W).card
            ≤ (W \ (Uset ∩ W)).card := Finset.card_le_card hsub
          _ = W.card - (Uset ∩ W).card := Finset.card_sdiff_of_subset Finset.inter_subset_right
      rw [hW.1, hbiUnion_weight A] at hle
      omega
  -- Helper: any edge `e ∈ edgeCut ends (A.biUnion Subtype.val)` lies in `F`.
  have hcut_sub_F : ∀ A : Finset ι, edgeCut ends (A.biUnion Subtype.val) ⊆ F := by
    intro A e he
    obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 he
    obtain ⟨U, hUA, haU⟩ := Finset.mem_biUnion.1 ha
    have hbnotU : b ∉ U.val := fun hbU =>
      Finset.mem_compl.1 hb (Finset.mem_biUnion.2 ⟨U, hUA, hbU⟩)
    exact (edgeCut_compOf_subset ends F a) (by
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 U.property
      have hUeq : U.val = compOf ends F a := hv ▸ (compOf_eq_of_mem (hv ▸ haU)).symm
      rw [← hUeq, mem_edgeCut_of_ends_eq hab]
      exact ⟨fun _ => hbnotU, fun _ => haU⟩)
  -- Case 1: centroid `cStar` itself has weight `> k`.
  by_cases hcbig : k < w cStar
  · have hgt := hcut_gt {cStar} (by simpa using hcbig) (by simpa using hw_le cStar)
    have hle : (edgeCut ends (({cStar} : Finset ι).biUnion Subtype.val)).card ≤
        2 * cycleRank ends F := by
      simpa using hdeg_le cStar.val cStar.property
    omega
  · -- Case 2: `w cStar ≤ k`. Partition `ι \ {cStar}` into branches `side u = treeSide u cStar`
    -- over neighbors `u` of `cStar` in `T`.
    let nbrs : Finset ι := Finset.univ.filter fun u => T.Adj cStar u
    let side (u : ι) : Finset ι := Finset.univ.filter fun x => x ∈ hT.treeSide u cStar
    have hside_card : ∀ u ∈ nbrs, 2 * ∑ x ∈ side u, w x ≤ 3 * k + 1 := fun u hu => by
      rw [← htot_w]
      exact hcStar u (Finset.mem_filter.1 hu).2
    -- Any union of branches `A = B.biUnion side` (for `B ⊆ nbrs`) has every cut edge in
    -- `edgeCut ends cStar.1 ∪ (F \ FT)`.
    have hbranch_cut : ∀ B : Finset ι, B ⊆ nbrs →
        edgeCut ends ((B.biUnion side).biUnion Subtype.val) ⊆
          edgeCut ends cStar.val ∪ (F \ FT) := by
      intro B hB e he
      have heF : e ∈ F := hcut_sub_F _ he
      by_cases heFT : e ∈ FT
      · refine Finset.mem_union.2 (Or.inl ?_)
        obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.1 heFT
        obtain ⟨u₁, u₂, hp_eq⟩ : ∃ u₁ u₂, p = s(u₁, u₂) :=
          Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) p
        have hadjT : T.Adj u₁ u₂ := SimpleGraph.mem_edgeFinset.1 (hp_eq ▸ hp)
        have hcut12 := htreeEdgeOf_cut p hp u₁ u₂ hp_eq
        -- Show `u₁ = cStar ∨ u₂ = cStar`: otherwise `u₁` and `u₂` lie on the SAME side of `cStar`!
        by_contra hnotC
        have hu1_ne : u₁ ≠ cStar := fun h => hnotC (h ▸ hcut12.1)
        have hu2_ne : u₂ ≠ cStar := fun h => hnotC (h ▸ hcut12.2)
        -- Both endpoints of `e` lie in `u₁.1` and `u₂.1`, and `e` crosses `B.biUnion side`.
        obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 he
        have he_cross : (u₁ ∈ B.biUnion side ↔ u₂ ∉ B.biUnion side) := by
          obtain ⟨Ua, hUa, haUa⟩ := Finset.mem_biUnion.1 ha
          have hcomp_a : Ua.val = compOf ends F a := by
            obtain ⟨x, -, hx⟩ := Finset.mem_image.1 Ua.property
            exact hx ▸ (compOf_eq_of_mem (hx ▸ haUa)).symm
          have hcomp_b_not : ∀ Ub ∈ B.biUnion side, b ∉ Ub.val := fun Ub hUb hbUb =>
            Finset.mem_compl.1 hb (Finset.mem_biUnion.2 ⟨Ub, hUb, hbUb⟩)
          -- The two components containing `a` and `b` are `{u₁, u₂}`.
          have hmem12 : ∀ U : ι, treeEdgeOf p hp ∈ edgeCut ends U.val →
              U = ⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ ∨
              U = ⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ := fun U hU => by
            obtain ⟨x, -, hx⟩ := Finset.mem_image.1 U.property
            have hU' := hU
            rw [← hx, mem_edgeCut_of_ends_eq hab] at hU'
            by_cases ha' : a ∈ compOf ends F x
            · exact Or.inl (Subtype.ext (hx ▸ (compOf_eq_of_mem ha').symm))
            · have hb' : b ∈ compOf ends F x := by
                by_contra hbnot; exact ha' (hU'.2 hbnot)
              exact Or.inr (Subtype.ext (hx ▸ (compOf_eq_of_mem hb').symm))
          have ha_in : (⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : ι) ∈
              B.biUnion side := by
            have hUa_eq : Ua = ⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ :=
              Subtype.ext hcomp_a
            exact hUa_eq ▸ hUa
          have hb_not : (⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ : ι) ∉
              B.biUnion side := fun hmem => hcomp_b_not _ hmem (self_mem_compOf ends F b)
          rcases hmem12 u₁ hcut12.1 with hu1 | hu1 <;> rcases hmem12 u₂ hcut12.2 with hu2 | hu2
          · exact absurd (hu1.trans hu2.symm) hadjT.ne
          · rw [hu1, hu2]; exact ⟨fun _ => hb_not, fun _ => ha_in⟩
          · rw [hu1, hu2]; exact ⟨fun h => absurd h hb_not, fun h => absurd ha_in h⟩
          · exact absurd (hu1.trans hu2.symm) hadjT.ne
        -- In tree `T`, an edge `T.Adj u₁ u₂` with `u₁ ≠ cStar` and `u₂ ≠ cStar` stays in the
        -- same `side u` for every `u ∈ nbrs`!
        have hsame_side : ∀ u ∈ nbrs, u₁ ∈ side u ↔ u₂ ∈ side u := fun u hu => by
          have hcu : T.Adj cStar u := (Finset.mem_filter.1 hu).2
          simp only [side, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h1
            by_contra h2
            have := hT.eq_of_mem_treeSide_of_adj_notMem hcu.symm h1 h2 hadjT
            exact hu2_ne this.2
          · intro h2
            by_contra h1
            have := hT.eq_of_mem_treeSide_of_adj_notMem hcu.symm h2 h1 hadjT.symm
            exact hu1_ne this.2
        have hsame_biUnion : u₁ ∈ B.biUnion side ↔ u₂ ∈ B.biUnion side := by
          simp only [Finset.mem_biUnion]
          exact exists_congr fun u => and_congr_right fun huB => hsame_side u (hB huB)
        by_cases hu1B : u₁ ∈ B.biUnion side
        · exact he_cross.1 hu1B (hsame_biUnion.1 hu1B)
        · exact hu1B (he_cross.2 (fun h => hu1B (hsame_biUnion.2 h)))
      · exact Finset.mem_union.2 (Or.inr (Finset.mem_sdiff.2 ⟨heF, heFT⟩))
    -- Choose `B ⊆ nbrs` with `k < ∑ x ∈ B.biUnion side, w x ≤ 2 * k`.
    have hexB : ∃ B : Finset ι, B ⊆ nbrs ∧
        k < ∑ x ∈ B.biUnion side, w x ∧ ∑ x ∈ B.biUnion side, w x ≤ 2 * k := by
      by_cases hex1 : ∃ u ∈ nbrs, k < ∑ x ∈ side u, w x
      · obtain ⟨u, hu, hgt⟩ := hex1
        have hle := hside_card u hu
        refine ⟨{u}, Finset.singleton_subset_iff.2 hu, by simpa using hgt, by
          have : ∑ x ∈ ({u} : Finset ι).biUnion side, w x = ∑ x ∈ side u, w x := by simp
          omega⟩
      · push Not at hex1
        -- Every branch has weight `≤ k`, while all branches together cover `ι \ {cStar}` of total
        -- weight `(3k + 1) - w cStar ≥ 2k + 1 > k`.
        have hpart : (nbrs.biUnion side) = Finset.univ.erase cStar := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
            nbrs, side, Finset.mem_filter, true_and]
          constructor
          · rintro ⟨u, hcu, hxu⟩ rfl
            rw [hT.treeSide_compl_of_adj hcu] at hxu
            exact hxu (hT.self_mem_treeSide_of_adj hcu)
          · intro hxne
            let u := hT.parent x cStar
            have hcu : T.Adj cStar u := hT.adj_parent x hxne.symm
            have hlen := hT.length_pathTo_parent x hxne.symm
            refine ⟨u, hcu, ?_⟩
            rw [SimpleGraph.IsTree.mem_treeSide]
            dsimp only [u]
            omega
        have hdisj_sides : (nbrs : Set ι).PairwiseDisjoint side := by
          intro u₁ hu₁ u₂ hu₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact Set.disjoint_left.1
            (hT.disjoint_treeSide_of_adj (Finset.mem_filter.1 hu₁).2
              (Finset.mem_filter.1 hu₂).2 hne)
            (Finset.mem_filter.1 hx1).2 (Finset.mem_filter.1 hx2).2
        have htot_nbrs : ∑ x ∈ nbrs.biUnion side, w x = 3 * k + 1 - w cStar := by
          rw [hpart]
          have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ cStar)
          omega
        -- Greedily find a prefix `B ⊆ nbrs` whose weight lies in `(k, 2 * k]`.
        have hprefix : ∀ (S : Finset ι), S ⊆ nbrs → k < ∑ x ∈ S.biUnion side, w x →
            ∃ B ⊆ S, k < ∑ x ∈ B.biUnion side, w x ∧ ∑ x ∈ B.biUnion side, w x ≤ 2 * k := by
          intro S
          induction S using Finset.induction with
          | empty => intro _ h; simp at h
          | @insert u S hu ihS =>
            intro hSub hgt
            have hu_nbr : u ∈ nbrs := hSub (Finset.mem_insert_self u S)
            have hS_nbr : S ⊆ nbrs := (Finset.subset_insert u S).trans hSub
            by_cases hSbig : k < ∑ x ∈ S.biUnion side, w x
            · obtain ⟨B, hBS, h1, h2⟩ := ihS hS_nbr hSbig
              exact ⟨B, hBS.trans (Finset.subset_insert u S), h1, h2⟩
            · push Not at hSbig
              have hdisj_u : Disjoint (side u) (S.biUnion side) := by
                rw [Finset.disjoint_biUnion_right]
                intro v hv
                exact hdisj_sides hu_nbr (hS_nbr hv) (fun heq => hu (heq ▸ hv))
              have hsum_ins : ∑ x ∈ (insert u S).biUnion side, w x =
                  (∑ x ∈ side u, w x) + (∑ x ∈ S.biUnion side, w x) := by
                rw [Finset.biUnion_insert, Finset.sum_union hdisj_u]
              refine ⟨insert u S, Finset.Subset.rfl, hgt, ?_⟩
              have hu_le := hex1 u hu_nbr
              omega
        obtain ⟨B, hB, h1, h2⟩ := hprefix nbrs Finset.Subset.rfl (by omega)
        exact ⟨B, hB, h1, h2⟩
    obtain ⟨B, hB, hlo, hhi⟩ := hexB
    have hgt := hcut_gt (B.biUnion side) hlo hhi
    have hle : (edgeCut ends ((B.biUnion side).biUnion Subtype.val)).card ≤
        3 * cycleRank ends F := by
      calc (edgeCut ends ((B.biUnion side).biUnion Subtype.val)).card
          ≤ (edgeCut ends cStar.val ∪ (F \ FT)).card := Finset.card_le_card (hbranch_cut B hB)
        _ ≤ (edgeCut ends cStar.val).card + (F \ FT).card := Finset.card_union_le _ _
        _ ≤ 2 * cycleRank ends F + cycleRank ends F :=
            Nat.add_le_add (hdeg_le cStar.val cStar.property) hnonTree_card
        _ = 3 * cycleRank ends F := by ring
    omega

/-- **Bridge-cut treewidth bound**: if a multigraph has a single-edge cut `edgeCut ends S = {e}`
splitting `V` into nonempty `S` and `Sᶜ`, then `treewidth (toSimpleGraph ends)` is bounded by
`max (max tw(G[S]) tw(G[Sᶜ])) 1`. -/
theorem treewidth_le_max_of_bridgeCut {ends : E → Sym2 V} {S : Finset V} {e : E}
    (hcut : edgeCut ends S = {e}) :
    (toSimpleGraph ends).treewidth ≤
      max (max ((toSimpleGraph ends).induce (S : Set V)).treewidth
               ((toSimpleGraph ends).induce (Sᶜ : Set V)).treewidth) 1 := by
  classical
  let G := toSimpleGraph ends
  obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
    Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
  have he_cut : e ∈ edgeCut ends S := hcut ▸ Finset.mem_singleton_self e
  rw [mem_edgeCut_of_ends_eq hab] at he_cut
  -- Ensure `a ∈ S` and `b ∈ Sᶜ` by swapping if necessary.
  suffices hmain : ∀ a₀ b₀ : V, ends e = s(a₀, b₀) → a₀ ∈ S → b₀ ∈ Sᶜ →
      G.treewidth ≤ max (max (G.induce (S : Set V)).treewidth
                             (G.induce (Sᶜ : Set V)).treewidth) 1 by
    by_cases ha : a ∈ S
    · exact hmain a b hab ha (Finset.mem_compl.2 (he_cut.1 ha))
    · have hb : b ∈ S := by tauto
      exact hmain b a (hab.trans Sym2.eq_swap) hb (Finset.mem_compl.2 ha)
  intro a₀ b₀ hab₀ ha₀ hb₀
  set w₁ := (G.induce (S : Set V)).treewidth
  set w₂ := (G.induce (Sᶜ : Set V)).treewidth
  set M := max (max w₁ w₂) 1
  -- Get rooted tree decompositions of `G[S]` and `G[Sᶜ]` via `exists_width_eq_treewidth`.
  obtain ⟨n₁, D₁, hD₁⟩ := SimpleGraph.treewidth_le_iff_exists_rooted.1 (le_rfl : w₁ ≤ w₁)
  obtain ⟨n₂, D₂, hD₂⟩ := SimpleGraph.treewidth_le_iff_exists_rooted.1 (le_rfl : w₂ ≤ w₂)
  -- Convert `D₁` and `D₂` into `TreeDecomposition`s and glue them via a `{a₀, b₀}` bridge node!
  let T₁ := D₁.toTreeDecomposition
  let T₂ := D₂.toTreeDecomposition
  obtain ⟨t₁, ht₁⟩ := T₁.exists_mem_bag ⟨a₀, ha₀⟩
  have hb₀' : b₀ ∈ (Sᶜ : Set V) := Finset.mem_compl.1 hb₀
  obtain ⟨t₂, ht₂⟩ := T₂.exists_mem_bag ⟨b₀, hb₀'⟩
  -- Connect `inl t₁` and `inr t₂` via an `Option` root carrying `{a₀, b₀}`.
  let ι := Option (Fin (n₁ + 1) ⊕ Fin (n₂ + 1))
  let T : SimpleGraph ι :=
    { Adj := fun x y => match x, y with
        | none, some (Sum.inl i) => i = t₁
        | some (Sum.inl i), none => i = t₁
        | none, some (Sum.inr j) => j = t₂
        | some (Sum.inr j), none => j = t₂
        | some (Sum.inl i₁), some (Sum.inl i₂) => T₁.tree.Adj i₁ i₂
        | some (Sum.inr j₁), some (Sum.inr j₂) => T₂.tree.Adj j₁ j₂
        | _, _ => False
      symm := ⟨fun x y h => by
        cases x with
        | none => cases y with | none => exact h | some s => cases s <;> exact h
        | some s =>
          cases s with
          | inl i =>
            cases y with
            | none => exact h
            | some s' => cases s' with | inl i' => exact h.symm | inr _ => exact h
          | inr j =>
            cases y with
            | none => exact h
            | some s' => cases s' with | inl _ => exact h | inr j' => exact h.symm⟩
      loopless := ⟨fun x h => by
        cases x with
        | none => exact h
        | some s =>
          cases s with
          | inl i => exact T₁.tree.loopless.irrefl i h
          | inr j => exact T₂.tree.loopless.irrefl j h⟩ }
  have hT_tree : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    have : Nonempty ι := ⟨none⟩
    refine ⟨SimpleGraph.Connected.mk fun x y => ?_, ?_⟩
    · have htoNone : ∀ z : ι, T.Reachable z none := fun z => by
        cases z with
        | none => exact SimpleGraph.Reachable.refl none
        | some s =>
          cases s with
          | inl i =>
            obtain ⟨p⟩ := T₁.isTree.connected.preconnected i t₁
            let f : T₁.tree →g T := ⟨fun k => some (Sum.inl k), fun h => h⟩
            exact (SimpleGraph.Reachable.map f ⟨p⟩).trans
              (SimpleGraph.Adj.reachable (G := T) (show T.Adj (some (Sum.inl t₁)) none from rfl))
          | inr j =>
            obtain ⟨p⟩ := T₂.isTree.connected.preconnected j t₂
            let f : T₂.tree →g T := ⟨fun k => some (Sum.inr k), fun h => h⟩
            exact (SimpleGraph.Reachable.map f ⟨p⟩).trans
              (SimpleGraph.Adj.reachable (G := T) (show T.Adj (some (Sum.inr t₂)) none from rfl))
      exact (htoNone x).trans (htoNone y).symm
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hcard_es : Fintype.card T.edgeSet = T.edgeFinset.card :=
        (Set.toFinset_card T.edgeSet).symm
      rw [hcard_es]
      let f1 : Sym2 (Fin (n₁ + 1)) → Sym2 ι := Sym2.map (fun i => some (Sum.inl i))
      let f2 : Sym2 (Fin (n₂ + 1)) → Sym2 ι := Sym2.map (fun j => some (Sum.inr j))
      have hf1 : Function.Injective f1 := Sym2.map.injective fun _ _ h =>
        Sum.inl.inj (Option.some.inj h)
      have hf2 : Function.Injective f2 := Sym2.map.injective fun _ _ h =>
        Sum.inr.inj (Option.some.inj h)
      let eL : Sym2 ι := s(none, some (Sum.inl t₁))
      let eR : Sym2 ι := s(none, some (Sum.inr t₂))
      have hmap_eq : ∀ {α : Type} (g : α → ι) (q : Sym2 α) (x y : ι),
          Sym2.map g q = s(x, y) →
          ∃ a b, q = s(a, b) ∧ (g a = x ∧ g b = y ∨ g a = y ∧ g b = x) := fun g q x y =>
        Sym2.ind (motive := fun z => Sym2.map g z = s(x, y) →
            ∃ a b, z = s(a, b) ∧ (g a = x ∧ g b = y ∨ g a = y ∧ g b = x))
          (fun a b h => ⟨a, b, rfl, Sym2.eq_iff.1 h⟩) q
      have hedge_eq : T.edgeFinset =
          insert eL (insert eR (T₁.tree.edgeFinset.image f1 ∪ T₂.tree.edgeFinset.image f2)) := by
        ext p
        refine Sym2.ind (fun x y => ?_) p
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
          Finset.mem_union, Finset.mem_image, f1, f2, eL, eR]
        cases x <;> cases y
        · constructor
          · intro h; exact False.elim h
          · rintro (h | h | ⟨q, -, hq⟩ | ⟨q, -, hq⟩)
            · rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
            · rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
            · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨h, _⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
            · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨h, _⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
        · rename_i s
          cases s with
          | inl i =>
            constructor
            · intro h; change i = t₁ at h; subst h; exact Or.inl rfl
            · rintro (h | h | ⟨q, -, hq⟩ | ⟨q, -, hq⟩)
              · rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h, _⟩
                · cases h; rfl
                · cases h
              · rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
              · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨_, h⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
              · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨_, h⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
          | inr j =>
            constructor
            · intro h; change j = t₂ at h; subst h; exact Or.inr (Or.inl rfl)
            · rintro (h | h | ⟨q, -, hq⟩ | ⟨q, -, hq⟩)
              · rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
              · rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h, _⟩
                · cases h; rfl
                · cases h
              · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨_, h⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
              · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨_, h⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
        · rename_i s
          cases s with
          | inl i =>
            constructor
            · intro h; change i = t₁ at h; subst h; exact Or.inl Sym2.eq_swap
            · rintro (h | h | ⟨q, -, hq⟩ | ⟨q, -, hq⟩)
              · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, _⟩
                · cases h
                · cases h; rfl
              · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
              · obtain ⟨a, b, -, ⟨_, h⟩ | ⟨h, _⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
              · obtain ⟨a, b, -, ⟨_, h⟩ | ⟨h, _⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
          | inr j =>
            constructor
            · intro h; change j = t₂ at h; subst h; exact Or.inr (Or.inl Sym2.eq_swap)
            · rintro (h | h | ⟨q, -, hq⟩ | ⟨q, -, hq⟩)
              · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
              · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, _⟩
                · cases h
                · cases h; rfl
              · obtain ⟨a, b, -, ⟨_, h⟩ | ⟨h, _⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
              · obtain ⟨a, b, -, ⟨_, h⟩ | ⟨h, _⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
        · rename_i s1 s2
          cases s1 <;> cases s2
          · rename_i i1 i2
            constructor
            · intro h; exact Or.inr (Or.inr (Or.inl ⟨s(i1, i2), h, rfl⟩))
            · rintro (h | h | ⟨q, hq, hqe⟩ | ⟨q, -, hqe⟩)
              · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
              · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
              · obtain ⟨a, b, rfl, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hmap_eq _ q _ _ hqe
                · cases ha; cases hb; exact hq
                · cases ha; cases hb; exact hq.symm
              · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨h, _⟩⟩ := hmap_eq _ q _ _ hqe <;> cases h
          · constructor
            · intro h; exact False.elim h
            · rintro (h | h | ⟨q, -, hqe⟩ | ⟨q, -, hqe⟩)
              · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
              · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
              · obtain ⟨a, b, -, ⟨_, h⟩ | ⟨h, _⟩⟩ := hmap_eq _ q _ _ hqe <;> cases h
              · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨_, h⟩⟩ := hmap_eq _ q _ _ hqe <;> cases h
          · constructor
            · intro h; exact False.elim h
            · rintro (h | h | ⟨q, -, hqe⟩ | ⟨q, -, hqe⟩)
              · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
              · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
              · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨_, h⟩⟩ := hmap_eq _ q _ _ hqe <;> cases h
              · obtain ⟨a, b, -, ⟨_, h⟩ | ⟨h, _⟩⟩ := hmap_eq _ q _ _ hqe <;> cases h
          · rename_i j1 j2
            constructor
            · intro h; exact Or.inr (Or.inr (Or.inr ⟨s(j1, j2), h, rfl⟩))
            · rintro (h | h | ⟨q, -, hqe⟩ | ⟨q, hq, hqe⟩)
              · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
              · rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
              · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨h, _⟩⟩ := hmap_eq _ q _ _ hqe <;> cases h
              · obtain ⟨a, b, rfl, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hmap_eq _ q _ _ hqe
                · cases ha; cases hb; exact hq
                · cases ha; cases hb; exact hq.symm
      have hdisj12 : Disjoint (T₁.tree.edgeFinset.image f1) (T₂.tree.edgeFinset.image f2) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        obtain ⟨q1, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨q2, -, hq⟩ := Finset.mem_image.1 h2
        obtain ⟨a, b, rfl⟩ : ∃ a b, q1 = s(a, b) :=
          Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) q1
        obtain ⟨c, d, -, ⟨h, _⟩ | ⟨h, _⟩⟩ := hmap_eq _ q2 _ _ hq <;> cases h
      have hnot_eR : eR ∉ T₁.tree.edgeFinset.image f1 ∪ T₂.tree.edgeFinset.image f2 := by
        simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
        refine ⟨fun q _ hq => ?_, fun q _ hq => ?_⟩ <;>
        · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨_, h⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
      have hnot_eL :
          eL ∉ insert eR (T₁.tree.edgeFinset.image f1 ∪ T₂.tree.edgeFinset.image f2) := by
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or, not_exists,
          not_and]
        refine ⟨fun h => ?_, fun q _ hq => ?_, fun q _ hq => ?_⟩
        · rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
        · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨_, h⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
        · obtain ⟨a, b, -, ⟨h, _⟩ | ⟨_, h⟩⟩ := hmap_eq _ q _ _ hq <;> cases h
      rw [hedge_eq, Finset.card_insert_of_notMem hnot_eL, Finset.card_insert_of_notMem hnot_eR,
        Finset.card_union_of_disjoint hdisj12, Finset.card_image_of_injective _ hf1,
        Finset.card_image_of_injective _ hf2]
      have hc1 := T₁.isTree.card_edgeFinset
      have hc2 := T₂.isTree.card_edgeFinset
      simp only [Fintype.card_fin] at hc1 hc2
      simp only [ι, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      omega
  -- Assemble the `G.TreeDecomposition ι`.
  let bagFn : ι → Finset V
    | none => {a₀, b₀}
    | some (Sum.inl i) => (T₁.bag i).map ⟨Subtype.val, Subtype.val_injective⟩
    | some (Sum.inr j) => (T₂.bag j).map ⟨Subtype.val, Subtype.val_injective⟩
  let TD : G.TreeDecomposition ι :=
    { tree := T
      isTree := hT_tree
      bag := bagFn
      exists_mem_bag := fun v => by
        by_cases hv : v ∈ S
        · obtain ⟨i, hi⟩ := T₁.exists_mem_bag ⟨v, hv⟩
          exact ⟨some (Sum.inl i), Finset.mem_map.2 ⟨⟨v, hv⟩, hi, rfl⟩⟩
        · have hv' : v ∈ (Sᶜ : Set V) := hv
          obtain ⟨j, hj⟩ := T₂.exists_mem_bag ⟨v, hv'⟩
          exact ⟨some (Sum.inr j), Finset.mem_map.2 ⟨⟨v, hv'⟩, hj, rfl⟩⟩
      exists_adj_mem_bag := fun u v huv => by
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · obtain ⟨i, hiu, hiv⟩ := T₁.exists_adj_mem_bag (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv
          exact ⟨some (Sum.inl i), Finset.mem_map.2 ⟨⟨u, hu⟩, hiu, rfl⟩,
            Finset.mem_map.2 ⟨⟨v, hv⟩, hiv, rfl⟩⟩
        · obtain ⟨⟨e', he'⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 huv
          have he'cut : e' ∈ edgeCut ends S :=
            (mem_edgeCut_of_ends_eq he').2 ⟨fun _ => hv, fun _ => hu⟩
          rw [hcut, Finset.mem_singleton] at he'cut
          subst he'cut
          rcases Sym2.eq_iff.1 (he'.symm.trans hab₀) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨none, by simp [bagFn], by simp [bagFn]⟩
          · exact absurd (Finset.mem_compl.1 hb₀) (not_not.2 hu)
        · obtain ⟨⟨e', he'⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 huv
          have he'cut : e' ∈ edgeCut ends S :=
            (mem_edgeCut_of_ends_eq he').2 ⟨fun h => absurd h hu, fun h => absurd hv h⟩
          rw [hcut, Finset.mem_singleton] at he'cut
          subst he'cut
          rcases Sym2.eq_iff.1 (he'.symm.trans hab₀) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd ha₀ hu
          · exact ⟨none, by simp [bagFn], by simp [bagFn]⟩
        · have hu' : u ∈ (Sᶜ : Set V) := hu
          have hv' : v ∈ (Sᶜ : Set V) := hv
          obtain ⟨j, hju, hjv⟩ := T₂.exists_adj_mem_bag (u := ⟨u, hu'⟩) (v := ⟨v, hv'⟩) huv
          exact ⟨some (Sum.inr j), Finset.mem_map.2 ⟨⟨u, hu'⟩, hju, rfl⟩,
            Finset.mem_map.2 ⟨⟨v, hv'⟩, hjv, rfl⟩⟩
      preconnected_bag := fun v => by
        by_cases hv : v ∈ S
        · have hnotR : ∀ j, v ∉ bagFn (some (Sum.inr j)) := fun j hmem => by
            obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_map.1 hmem
            exact hx hv
          have hlift1 : ∀ i₁ i₂ (hi₁ : v ∈ bagFn (some (Sum.inl i₁)))
              (hi₂ : v ∈ bagFn (some (Sum.inl i₂))),
              (T.induce {t | v ∈ bagFn t}).Reachable ⟨some (Sum.inl i₁), hi₁⟩
                ⟨some (Sum.inl i₂), hi₂⟩ := by
            intro i₁ i₂ hi₁ hi₂
            have h1 : (⟨v, hv⟩ : {x // x ∈ (S : Set V)}) ∈ T₁.bag i₁ := by
              obtain ⟨⟨x, hx⟩, hxi, hxv⟩ := Finset.mem_map.1 hi₁
              dsimp at hxv; subst hxv; exact hxi
            have h2 : (⟨v, hv⟩ : {x // x ∈ (S : Set V)}) ∈ T₁.bag i₂ := by
              obtain ⟨⟨x, hx⟩, hxi, hxv⟩ := Finset.mem_map.1 hi₂
              dsimp at hxv; subst hxv; exact hxi
            obtain ⟨p⟩ := T₁.preconnected_bag ⟨v, hv⟩ ⟨i₁, h1⟩ ⟨i₂, h2⟩
            let f : T₁.tree.induce {t | (⟨v, hv⟩ : {x // x ∈ (S : Set V)}) ∈ T₁.bag t} →g
                T.induce {t | v ∈ bagFn t} :=
              { toFun := fun x => ⟨some (Sum.inl x.val), Finset.mem_map.2 ⟨⟨v, hv⟩, x.property,
                  rfl⟩⟩
                map_rel' := fun h => h }
            exact ⟨p.map f⟩
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          have htoInl : ∀ (z : ι) (hz : v ∈ bagFn z),
              ∃ (i : Fin (n₁ + 1)) (hi : v ∈ bagFn (some (Sum.inl i))),
                (T.induce {t | v ∈ bagFn t}).Reachable ⟨z, hz⟩ ⟨some (Sum.inl i), hi⟩ := by
            intro z hz
            cases z with
            | none =>
              have hva : v = a₀ := by
                rcases Finset.mem_insert.1 hz with rfl | hvb
                · rfl
                · exact absurd (Finset.mem_singleton.1 hvb ▸ hv) (Finset.mem_compl.1 hb₀)
              subst hva
              have ht1' : v ∈ bagFn (some (Sum.inl t₁)) := Finset.mem_map.2 ⟨⟨v, hv⟩, ht₁, rfl⟩
              exact ⟨t₁, ht1', SimpleGraph.Adj.reachable (G := T.induce _) rfl⟩
            | some s =>
              cases s with
              | inl i => exact ⟨i, hz, SimpleGraph.Reachable.refl _⟩
              | inr j => exact absurd hz (hnotR j)
          obtain ⟨ix, hix, hrx⟩ := htoInl x hx
          obtain ⟨iy, hiy, hry⟩ := htoInl y hy
          exact (hrx.trans (hlift1 ix iy hix hiy)).trans hry.symm
        · have hv' : v ∈ (Sᶜ : Set V) := hv
          have hnotL : ∀ i, v ∉ bagFn (some (Sum.inl i)) := fun i hmem => by
            obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_map.1 hmem
            exact hv hx
          have hlift2 : ∀ j₁ j₂ (hj₁ : v ∈ bagFn (some (Sum.inr j₁)))
              (hj₂ : v ∈ bagFn (some (Sum.inr j₂))),
              (T.induce {t | v ∈ bagFn t}).Reachable ⟨some (Sum.inr j₁), hj₁⟩
                ⟨some (Sum.inr j₂), hj₂⟩ := by
            intro j₁ j₂ hj₁ hj₂
            have h1 : (⟨v, hv'⟩ : {x // x ∈ (Sᶜ : Set V)}) ∈ T₂.bag j₁ := by
              obtain ⟨⟨x, hx⟩, hxj, hxv⟩ := Finset.mem_map.1 hj₁
              dsimp at hxv; subst hxv; exact hxj
            have h2 : (⟨v, hv'⟩ : {x // x ∈ (Sᶜ : Set V)}) ∈ T₂.bag j₂ := by
              obtain ⟨⟨x, hx⟩, hxj, hxv⟩ := Finset.mem_map.1 hj₂
              dsimp at hxv; subst hxv; exact hxj
            obtain ⟨p⟩ := T₂.preconnected_bag ⟨v, hv'⟩ ⟨j₁, h1⟩ ⟨j₂, h2⟩
            let f : T₂.tree.induce {t | (⟨v, hv'⟩ : {x // x ∈ (Sᶜ : Set V)}) ∈ T₂.bag t} →g
                T.induce {t | v ∈ bagFn t} :=
              { toFun := fun x => ⟨some (Sum.inr x.val), Finset.mem_map.2 ⟨⟨v, hv'⟩, x.property,
                  rfl⟩⟩
                map_rel' := fun h => h }
            exact ⟨p.map f⟩
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          have htoInr : ∀ (z : ι) (hz : v ∈ bagFn z),
              ∃ (j : Fin (n₂ + 1)) (hj : v ∈ bagFn (some (Sum.inr j))),
                (T.induce {t | v ∈ bagFn t}).Reachable ⟨z, hz⟩ ⟨some (Sum.inr j), hj⟩ := by
            intro z hz
            cases z with
            | none =>
              have hvb : v = b₀ := by
                rcases Finset.mem_insert.1 hz with rfl | hvb
                · exact absurd ha₀ hv
                · exact Finset.mem_singleton.1 hvb
              subst hvb
              have ht2' : v ∈ bagFn (some (Sum.inr t₂)) := Finset.mem_map.2 ⟨⟨v, hv'⟩, ht₂, rfl⟩
              exact ⟨t₂, ht2', SimpleGraph.Adj.reachable (G := T.induce _) rfl⟩
            | some s =>
              cases s with
              | inl i => exact absurd hz (hnotL i)
              | inr j => exact ⟨j, hz, SimpleGraph.Reachable.refl _⟩
          obtain ⟨jx, hjx, hrx⟩ := htoInr x hx
          obtain ⟨jy, hjy, hry⟩ := htoInr y hy
          exact (hrx.trans (hlift2 jx jy hjx hjy)).trans hry.symm }
  refine (SimpleGraph.treewidth_le_width TD).trans ?_
  rw [SimpleGraph.TreeDecomposition.width_le_iff]
  intro t
  cases t with
  | none => exact Finset.card_le_two.trans (by omega)
  | some s =>
    cases s with
    | inl i =>
      change ((T₁.bag i).map ⟨Subtype.val, Subtype.val_injective⟩).card ≤ M + 1
      rw [Finset.card_map]
      have hcard : (T₁.bag i).card ≤ T₁.width + 1 := T₁.card_bag_le i
      have htw1 : T₁.width = D₁.width := D₁.width_toTreeDecomposition
      omega
    | inr j =>
      change ((T₂.bag j).map ⟨Subtype.val, Subtype.val_injective⟩).card ≤ M + 1
      rw [Finset.card_map]
      have hcard : (T₂.bag j).card ≤ T₂.width + 1 := T₂.card_bag_le j
      have htw2 : T₂.width = D₂.width := D₂.width_toTreeDecomposition
      omega

end BridgelessCycleRank

end Cslib.Multigraph
