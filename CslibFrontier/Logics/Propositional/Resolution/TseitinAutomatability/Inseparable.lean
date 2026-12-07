/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeSide
import CslibFrontier.Logics.Propositional.Tseitin
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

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
  `Cslib.Multigraph.subgraphEnds`, `Cslib.Multigraph.IsBridgeless`.

## Main results

* `SimpleGraph.exists_isInseparable_of_lt_treewidth`
* `Cslib.Multigraph.treewidth_le_max_of_bridgeCut`
* `Cslib.Multigraph.two_pow_cycleRank_mul_card_cycleSpace`
* `Cslib.Multigraph.lt_card_edgeCut_of_isInseparable`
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

open scoped Classical in
/-- Connected component of `v` in the induced subgraph `G.induce (U : Set V)`. -/
@[expose] noncomputable def induceComp (G : SimpleGraph V) (U : Finset V) (v : V) :
    Finset V :=
  if hv : v ∈ U then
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
    have h1 := (Finset.card_le_card hWC_sub).trans (Finset.card_union_le _ _)
    have h2 := hSsep v hvS
    omega
  have hC_sub_U : C ∪ WC ⊆ U :=
    Finset.union_subset (hCU.trans Finset.sdiff_subset) ((Finset.filter_subset _ _).trans hBU)
  have hltU : (C ∪ WC).card < U.card := by
    obtain ⟨w₀, hw₀W', hw₀WC⟩ := Finset.not_subset.1 fun (h : W' ⊆ WC) => by
      have := Finset.card_le_card h
      omega
    have hw₀not : w₀ ∉ C ∪ WC := fun hmem =>
      (Finset.mem_union.1 hmem).elim
        (fun h1 => (Finset.mem_sdiff.1 (hCU h1)).2 (Finset.mem_union_left _ hw₀W'))
        hw₀WC
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨hC_sub_U, fun heq => hw₀not (heq ▸ hW'U hw₀W')⟩)
  exact ⟨hWC_card, hC_sub_U, hltU⟩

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
    · -- Enlarge `W` to `W' ⊆ U` of exact size `3 * k + 1`.
      obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq (s := U \ W)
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

open scoped Classical in
/-- Connected component of vertex `v` in `graphWithout ends F`. -/
@[expose] noncomputable def compOf [Fintype V] (ends : E → Sym2 V) (F : Finset E) (v : V) :
    Finset V :=
  Finset.univ.filter fun w => (graphWithout ends F).Reachable v w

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
    · subst e'
      have hcross : ∀ {c d : V},
          (graphWithout ends (insert e F)).Reachable d w ∨
          ((graphWithout ends (insert e F)).Reachable d c ∧
            (graphWithout ends (insert e F)).Reachable d w) ∨
          ((graphWithout ends (insert e F)).Reachable d d ∧
            (graphWithout ends (insert e F)).Reachable c w) →
          (graphWithout ends (insert e F)).Reachable c w ∨
          ((graphWithout ends (insert e F)).Reachable c c ∧
            (graphWithout ends (insert e F)).Reachable d w) := by
        rintro c d (h | ⟨_, h2⟩ | ⟨_, h2⟩)
        · exact Or.inr ⟨SimpleGraph.Reachable.refl c, h⟩
        · exact Or.inr ⟨SimpleGraph.Reachable.refl c, h2⟩
        · exact Or.inl h2
      rcases Sym2.eq_iff.1 (he'ends.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hcross ih).elim Or.inl (fun h => Or.inr (Or.inl h))
      · rcases hcross (ih.imp_right Or.symm) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · have hadj : (graphWithout ends (insert e F)).Adj u v :=
        ⟨hne, e', by simp [heq, he'F], he'ends⟩
      exact ih.elim (fun h => Or.inl (hadj.reachable.trans h)) fun h =>
        h.elim (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨hadj.reachable.trans h1, h2⟩))
          (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨hadj.reachable.trans h1, h2⟩))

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

omit [DecidableEq V] [Fintype E] in
/-- Non-bridge edge insertion preserves every connected component of `graphWithout ends F`. -/
theorem compOf_insert_of_reachable {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (hab : ends e = s(a, b)) (hreach : (graphWithout ends (insert e F)).Reachable a b) (v : V) :
    compOf ends (insert e F) v = compOf ends F v := by
  ext w
  rw [mem_compOf, mem_compOf]
  refine ⟨fun h => h.mono (graphWithout_mono (Finset.subset_insert e F)), fun ⟨p⟩ => ?_⟩
  rcases walk_without_edge_of_path hab p with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h
  · exact (h1.trans hreach).trans h2
  · exact (h1.trans hreach.symm).trans h2

private theorem cycleSpace_update_of_path_xor {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (he : e ∉ F) (hab : ends e = s(a, b)) {τp : E → Bool}
    (hτpF : ∀ f ∈ insert e F, τp f = false)
    (hτpp : ∀ v : V, Cslib.parityOn (incidence ends v) τp = (decide (v = a) ^^ decide (v = b))) :
    Function.update τp e true ∈ cycleSpace ends F := by
  have hτp_e : τp e = false := hτpF e (Finset.mem_insert_self e F)
  rw [mem_cycleSpace]
  refine ⟨fun e' he' => ?_, fun v => ?_⟩
  · have hne : e' ≠ e := fun h => he (h ▸ he')
    rw [Function.update_of_ne hne]
    exact hτpF e' (Finset.mem_insert_of_mem he')
  · have hupd : Function.update τp e true = Function.update τp e (!τp e) := by simp [hτp_e]
    rw [hupd, Cslib.Logic.PL.Tseitin.parityOn_incidence_update_not, hτpp v]
    simp only [mem_incidence_of_ends_eq hab]
    by_cases hne : a = b
    · subst hne
      simp
    · rcases eq_or_ne v a with rfl | hva <;> rcases eq_or_ne v b with rfl | hvb <;> simp_all

/-- Non-bridge edge insertion leaves `numComponents` unchanged and halves `#(cycleSpace)`. -/
theorem insert_edge_of_reachable {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (he : e ∉ F) (hab : ends e = s(a, b))
    (hreach : (graphWithout ends (insert e F)).Reachable a b) :
    numComponents ends (insert e F) = numComponents ends F ∧
      (cycleSpace ends F).card = 2 * (cycleSpace ends (insert e F)).card := by
  classical
  have hcomp_eq := compOf_insert_of_reachable hab hreach
  have hnc : numComponents ends (insert e F) = numComponents ends F := by
    simp only [numComponents, components]
    congr 1
    ext U
    simp [hcomp_eq]
  refine ⟨hnc, ?_⟩
  obtain ⟨τp, hτpF, hτpp⟩ := exists_path_xor_indicator hreach
  let τ₀ : E → Bool := Function.update τp e true
  have hτ₀_mem : τ₀ ∈ cycleSpace ends F := cycleSpace_update_of_path_xor he hab hτpF hτpp
  let S0 := (cycleSpace ends F).filter fun τ => τ e = false
  let S1 := (cycleSpace ends F).filter fun τ => τ e = true
  have hS0 : S0 = cycleSpace ends (insert e F) := by
    ext τ
    simp only [S0, Finset.mem_filter, mem_cycleSpace, Finset.mem_insert]
    exact ⟨fun ⟨⟨hF, hp⟩, he0⟩ => ⟨fun e' he' => he'.elim (· ▸ he0) (hF e'), hp⟩,
      fun ⟨hF, hp⟩ => ⟨⟨fun e' he' => hF e' (Or.inr he'), hp⟩, hF e (Or.inl rfl)⟩⟩
  have hxor_mem : ∀ τ ∈ cycleSpace ends F, (fun e' => τ e' ^^ τ₀ e') ∈ cycleSpace ends F := by
    intro τ hτ
    rw [mem_cycleSpace] at hτ ⊢
    refine ⟨fun e' he' => ?_, fun v => ?_⟩
    · rw [hτ.1 e' he', (mem_cycleSpace.1 hτ₀_mem).1 e' he']
      rfl
    · rw [parityOn_xor, hτ.2 v, (mem_cycleSpace.1 hτ₀_mem).2 v]
      rfl
  have hcard_eq : S0.card = S1.card := by
    refine Finset.card_bij (fun τ _ e' => τ e' ^^ τ₀ e')
      (fun τ hτ => Finset.mem_filter.2 ⟨hxor_mem τ (Finset.mem_filter.1 hτ).1,
        by simp [(Finset.mem_filter.1 hτ).2, τ₀]⟩)
      (fun τ₁ _ τ₂ _ h => funext fun e' => by
        have he' := congrFun h e'
        cases h1 : τ₁ e' <;> cases h2 : τ₂ e' <;> cases h0 : τ₀ e' <;> simp_all)
      (fun τ hτ => ⟨fun e' => τ e' ^^ τ₀ e',
        Finset.mem_filter.2 ⟨hxor_mem τ (Finset.mem_filter.1 hτ).1,
          by simp [(Finset.mem_filter.1 hτ).2, τ₀]⟩,
        funext fun e' => by
          dsimp only
          cases τ e' <;> cases τ₀ e' <;> rfl⟩)
  have hsplit : (cycleSpace ends F).card = S0.card + S1.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun τ _ h0 h1 => by
      rw [h0] at h1
      exact Bool.false_ne_true h1)]
    congr 1
    ext τ
    simp only [Finset.mem_union, Finset.mem_filter]
    cases τ e <;> simp
  rw [← hS0]
  omega

omit [DecidableEq V] [Fintype E] in
/-- Removing a bridge edge `e` with endpoints `s(a, b)` does not alter the component of any vertex
outside `compOf ends F a`. -/
theorem compOf_insert_eq_of_not_mem_compOf {ends : E → Sym2 V} {F : Finset E} {e : E}
    {a b v : V} (hab : ends e = s(a, b)) (heF : e ∉ F) (hab_ne : a ≠ b)
    (hvNot : v ∉ compOf ends F a) :
    compOf ends (insert e F) v = compOf ends F v := by
  have hadj_ab : (graphWithout ends F).Adj a b := ⟨hab_ne, e, heF, hab⟩
  ext w
  rw [mem_compOf, mem_compOf]
  refine ⟨fun h => h.mono (graphWithout_mono (Finset.subset_insert e F)), fun ⟨p⟩ => ?_⟩
  rcases walk_without_edge_of_path hab p with h | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h
  · exact absurd (mem_compOf.2 (h1.mono (graphWithout_mono (Finset.subset_insert e F))).symm) hvNot
  · exact absurd (mem_compOf.2 (hadj_ab.reachable.trans
      (h1.mono (graphWithout_mono (Finset.subset_insert e F))).symm)) hvNot

omit [Fintype E] in
/-- Deleting a bridge `e` with endpoints `s(a, b)` partitions `compOf ends F a` into the two
disjoint components `compOf ends (insert e F) a` and `compOf ends (insert e F) b`. -/
theorem compOf_insert_union_of_not_reachable {ends : E → Sym2 V} {F : Finset E} {e : E}
    {a b : V} (hab : ends e = s(a, b)) (heF : e ∉ F)
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b) :
    compOf ends (insert e F) a ∪ compOf ends (insert e F) b = compOf ends F a ∧
      Disjoint (compOf ends (insert e F) a) (compOf ends (insert e F) b) := by
  have hab_ne : a ≠ b := fun h => hreach (h ▸ SimpleGraph.Reachable.refl a)
  have hadj_ab : (graphWithout ends F).Adj a b := ⟨hab_ne, e, heF, hab⟩
  have hdisj : Disjoint (compOf ends (insert e F) a) (compOf ends (insert e F) b) :=
    (compOf_eq_or_disjoint ends (insert e F) a b).resolve_left fun heq =>
      hreach (mem_compOf.1 (heq ▸ self_mem_compOf ends (insert e F) b))
  refine ⟨?_, hdisj⟩
  ext v
  simp only [Finset.mem_union]
  constructor
  · rintro (hva | hvb)
    · exact compOf_subset_of_subset (Finset.subset_insert e F) a hva
    · exact compOf_eq_of_mem (mem_compOf.2 hadj_ab.reachable) ▸
        compOf_subset_of_subset (Finset.subset_insert e F) b hvb
  · intro hv
    obtain ⟨p⟩ := mem_compOf.1 hv
    rcases walk_without_edge_of_path hab p with h | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inl (mem_compOf.2 h)
    · exact Or.inr (mem_compOf.2 h2)
    · exact Or.inl (mem_compOf.2 h2)

/-- Bridge edge insertion increments `numComponents` by `1` and leaves `#(cycleSpace)` unchanged. -/
theorem insert_edge_of_not_reachable {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (he : e ∉ F) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b) :
    numComponents ends (insert e F) = numComponents ends F + 1 ∧
      (cycleSpace ends F).card = (cycleSpace ends (insert e F)).card := by
  classical
  have hab_ne : a ≠ b := fun h => hreach (h ▸ SimpleGraph.Reachable.refl a)
  have hadj_ab : (graphWithout ends F).Adj a b := ⟨hab_ne, e, he, hab⟩
  let Ca := compOf ends (insert e F) a
  let Cb := compOf ends (insert e F) b
  let Cab := compOf ends F a
  obtain ⟨hunion, hdisj⟩ := compOf_insert_union_of_not_reachable hab he hreach
  have hCa_ne_Cb : Ca ≠ Cb := fun heq => by
    have hb : b ∈ Ca := heq ▸ self_mem_compOf ends (insert e F) b
    exact hreach (mem_compOf.1 hb)
  have hnot_erase : ∀ {c : V}, c ∈ Cab → (c = a ∨ c = b) →
      compOf ends (insert e F) c ∉ (components ends F).erase Cab := by
    intro c hc hcab hmem
    obtain ⟨-, hmem'⟩ := Finset.mem_erase.1 hmem
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hmem'
    have hcv : c ∈ compOf ends F v := hv ▸ self_mem_compOf ends (insert e F) c
    have hveq : compOf ends F v = Cab := (compOf_eq_of_mem hcv).symm.trans (compOf_eq_of_mem hc)
    have hceq : compOf ends (insert e F) c = Cab := hv.symm.trans hveq
    rcases hcab with rfl | rfl
    · exact hreach (mem_compOf.1 (hceq ▸ mem_compOf.2 hadj_ab.reachable))
    · exact hreach (mem_compOf.1 (hceq ▸ self_mem_compOf ends F a)).symm
  have hcomps_eq :
      components ends (insert e F) = insert Ca (insert Cb ((components ends F).erase Cab)) := by
    ext U
    simp only [components, Finset.mem_insert, Finset.mem_erase, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ Cab
      · have hv' : v ∈ Ca ∪ Cb := hunion.symm ▸ hv
        rcases Finset.mem_union.1 hv' with hva | hvb
        · exact Or.inl (compOf_eq_of_mem hva)
        · exact Or.inr (Or.inl (compOf_eq_of_mem hvb))
      · refine Or.inr (Or.inr ⟨fun heq => hv (heq ▸ self_mem_compOf ends (insert e F) v),
          v, (compOf_insert_eq_of_not_mem_compOf hab he hab_ne hv).symm⟩)
    · rintro (rfl | rfl | ⟨hU, v, rfl⟩)
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
      · exact ⟨v, compOf_insert_eq_of_not_mem_compOf hab he hab_ne
          fun hv => hU (compOf_eq_of_mem hv)⟩
  have hCa_not : Ca ∉ (components ends F).erase Cab :=
    hnot_erase (self_mem_compOf ends F a) (Or.inl rfl)
  have hCb_not : Cb ∉ (components ends F).erase Cab :=
    hnot_erase (mem_compOf.2 hadj_ab.reachable) (Or.inr rfl)
  have hCab_mem : Cab ∈ components ends F := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hnc : numComponents ends (insert e F) = numComponents ends F + 1 := by
    have hCa_not' : Ca ∉ insert Cb ((components ends F).erase Cab) := by
      simp [hCa_ne_Cb, hCa_not]
    finset_card [numComponents, hcomps_eq]
  refine ⟨hnc, congrArg Finset.card ?_⟩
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
      (mem_edgeCut_of_ends_eq hab).2 ⟨fun _ hb => hreach (mem_compOf.1 hb),
        fun _ => self_mem_compOf ends (insert e F) a⟩
    have hsub : edgeCut ends Ca ⊆ insert e F := edgeCut_compOf_subset ends (insert e F) a
    rw [← Finset.insert_erase he_in, Cslib.parityOn_insert (Finset.notMem_erase e _)] at hcut0
    have herase : Cslib.parityOn ((edgeCut ends Ca).erase e) τ = false := by
      rw [Cslib.parityOn_eq_sum]
      refine Finset.sum_eq_zero fun e'' he'' => ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 he''
      exact hF e'' ((Finset.mem_insert.1 (hsub hmem)).resolve_left hne)
    simpa [herase] using hcut0
  · exact hF e' he'F

/-- Step law for `numComponents` and `cycleSpace` when inserting one edge `e ∉ F`:
either `e` is a non-bridge (`numComponents` unchanged, `#(cycleSpace)` halves),
or `e` is a bridge (`numComponents` increases by `1`, `#(cycleSpace)` unchanged). -/
theorem insert_edge_numComponents_and_cycleSpace {ends : E → Sym2 V}
    {F : Finset E} {e : E} (he : e ∉ F) :
    (numComponents ends (insert e F) = numComponents ends F ∧
      (cycleSpace ends F).card = 2 * (cycleSpace ends (insert e F)).card) ∨
    (numComponents ends (insert e F) = numComponents ends F + 1 ∧
      (cycleSpace ends F).card = (cycleSpace ends (insert e F)).card) := by
  obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
    Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
  by_cases hreach : (graphWithout ends (insert e F)).Reachable a b
  · exact Or.inl (insert_edge_of_reachable he hab hreach)
  · exact Or.inr (insert_edge_of_not_reachable he hab hreach)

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

open scoped Classical in
/-- Induced sub-multigraph endpoints on a vertex subset `S` and internal edge subset `ES`. -/
@[expose] noncomputable def subgraphEnds {ends : E → Sym2 V} {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) :
    {e // e ∈ ES} → Sym2 {v // v ∈ S} := fun ⟨e, he⟩ =>
  let hex : ∃ a b, ends e = s(a, b) :=
    Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
  let a := Classical.choose hex
  let b := Classical.choose (Classical.choose_spec hex)
  let hab : ends e = s(a, b) := Classical.choose_spec (Classical.choose_spec hex)
  s(⟨a, hES e he a (hab ▸ Sym2.mem_mk_left a b)⟩,
    ⟨b, hES e he b (hab ▸ Sym2.mem_mk_right a b)⟩)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem subgraphEnds_map {ends : E → Sym2 V} {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) (e : {e // e ∈ ES}) :
    (subgraphEnds hES e).map Subtype.val = ends e.val := by
  classical
  rcases e with ⟨e, he⟩
  dsimp only [subgraphEnds]
  exact (Classical.choose_spec (Classical.choose_spec
    (Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)))).symm

omit [Fintype V] [DecidableEq E] in
theorem mem_incidence_subgraphEnds {ends : E → Sym2 V} {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) (v : {v // v ∈ S}) (e : {e // e ∈ ES}) :
    e ∈ incidence (subgraphEnds hES) v ↔ e.val ∈ incidence ends v.val := by
  rw [mem_incidence, mem_incidence]
  have hm := subgraphEnds_map hES e
  constructor
  · rintro ⟨hmem, hnd⟩
    refine ⟨by rw [← hm]; exact Sym2.mem_map.2 ⟨v, hmem, rfl⟩, fun hdiag => hnd ?_⟩
    obtain ⟨x, y, hxy⟩ : ∃ x y, subgraphEnds hES e = s(x, y) :=
      Sym2.ind (motive := fun z => ∃ x y, z = s(x, y)) (fun x y => ⟨x, y, rfl⟩) _
    rw [← hm, hxy] at hdiag
    rw [hxy, Sym2.mk_isDiag_iff]
    exact Subtype.val_injective (Sym2.mk_isDiag_iff.1 hdiag)
  · rintro ⟨hmem, hnd⟩
    refine ⟨?_, fun hdiag => hnd (by rw [← hm]; exact hdiag.map)⟩
    rw [← hm, Sym2.mem_map] at hmem
    obtain ⟨w, hw, hweq⟩ := hmem
    exact (Subtype.ext hweq) ▸ hw

open scoped Classical in
/-- The restricted multigraph on a connected component `compOf ends F u₀` with all internal
non-`F` edges is connected. -/
private theorem connected_subgraphEnds_compOf {ends : E → Sym2 V} (F : Finset E) (u₀ : V) :
    let U := compOf ends F u₀
    let EU : Finset E := Finset.univ.filter fun e => e ∉ F ∧ ∀ w : V, w ∈ ends e → w ∈ U
    let hEU : ∀ e ∈ EU, ∀ w : V, w ∈ ends e → w ∈ U := fun _ he => (Finset.mem_filter.1 he).2.2
    (toSimpleGraph (subgraphEnds hEU)).Connected := by
  intro U EU hEU
  let endsU := subgraphEnds hEU
  have : Nonempty {v // v ∈ U} := ⟨⟨u₀, self_mem_compOf ends F u₀⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
  obtain ⟨p⟩ := (mem_compOf.1 hx).symm.trans (mem_compOf.1 hy)
  have hlift : ∀ {a b : V} (q : (graphWithout ends F).Walk a b) (ha : a ∈ U),
      (toSimpleGraph endsU).Reachable ⟨a, ha⟩
        ⟨b, mem_compOf.2 ((mem_compOf.1 ha).trans ⟨q⟩)⟩ := by
    intro a b q
    induction q with
    | nil => intro ha; exact SimpleGraph.Reachable.refl _
    | @cons r s t hrs q' ih =>
      intro hr
      have ⟨hne, e, heF, heends⟩ := hrs
      have hs : s ∈ U := mem_compOf.2 ((mem_compOf.1 hr).trans ⟨SimpleGraph.Walk.cons hrs .nil⟩)
      have heEU : e ∈ EU := Finset.mem_filter.2 ⟨Finset.mem_univ e, heF, fun w hw => by
        rw [heends, Sym2.mem_iff] at hw
        exact hw.elim (· ▸ hr) (· ▸ hs)⟩
      have hadj : (toSimpleGraph endsU).Adj ⟨r, hr⟩ ⟨s, hs⟩ := by
        rw [toSimpleGraph, SimpleGraph.fromEdgeSet_adj]
        refine ⟨⟨⟨e, heEU⟩, Sym2.map.injective Subtype.val_injective
          ((subgraphEnds_map hEU ⟨e, heEU⟩).trans heends)⟩, fun h => hne (congrArg Subtype.val h)⟩
      exact hadj.reachable.trans (ih hs)
  exact hlift p hx

/-- Solve the Tseitin parity constraints inside a single connected component `compOf ends F u₀`
over internal edges outside `F`, given boundary assignment `α` on `F`. -/
private theorem exists_component_parity_solution {ends : E → Sym2 V} {χ : V → Bool} {v₀ : V}
    {F : Finset E} {α : E → Bool} {u₀ : V}
    (hcharge : residualCharge ends χ (compOf ends F u₀) α = decide (v₀ ∈ compOf ends F u₀)) :
    ∃ σU : E → Bool,
      ∀ v ∈ compOf ends F u₀,
        Cslib.parityOn (incidence ends v) (fun e => if e ∈ F then α e else σU e) =
          (decide (v = v₀) ^^ χ v) := by
  classical
  let U := compOf ends F u₀
  let EU : Finset E := Finset.univ.filter fun e => e ∉ F ∧ ∀ w : V, w ∈ ends e → w ∈ U
  have hEU : ∀ e ∈ EU, ∀ w : V, w ∈ ends e → w ∈ U := fun _ he => (Finset.mem_filter.1 he).2.2
  let endsU := subgraphEnds hEU
  have hconnU : (toSimpleGraph endsU).Connected := connected_subgraphEnds_compOf F u₀
  let χU : {v // v ∈ U} → Bool := fun v => χ v.val ^^ Cslib.parityOn (incidence ends v.val ∩ F) α
  let rootU : {v // v ∈ U} := if h : v₀ ∈ U then ⟨v₀, h⟩ else ⟨u₀, self_mem_compOf ends F u₀⟩
  obtain ⟨σSub, hσSub⟩ := Cslib.Logic.PL.Tseitin.exists_forall_parityOn_incidence_eq hconnU χU rootU
  have htot : Cslib.parityOn Finset.univ χU = residualCharge ends χ U α := by
    have h1 : Cslib.parityOn Finset.univ χU =
        (Cslib.parityOn U χ ^^
          Cslib.parityOn U (fun v => Cslib.parityOn (incidence ends v ∩ F) α)) := by
      dsimp only [χU]
      rw [parityOn_xor (s := Finset.univ) (f := fun v : {x // x ∈ U} => χ v.val)
        (g := fun v : {x // x ∈ U} => Cslib.parityOn (incidence ends v.val ∩ F) α)]
      congr 1
      · rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum]
        exact Finset.sum_coe_sort U χ
      · rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum]
        exact Finset.sum_coe_sort U (fun v => Cslib.parityOn (incidence ends v ∩ F) α)
    rw [h1, residualCharge]
    congr 1
    have hcut_inter : Cslib.parityOn (edgeCut ends U) α =
        Cslib.parityOn (edgeCut ends U) (fun e => if e ∈ F then α e else false) :=
      Cslib.parityOn_congr fun e he => (ite_eq_left (edgeCut_compOf_subset ends F u₀ he)).symm
    rw [hcut_inter, parityOn_edgeCut_eq_parityOn_incidence]
    refine Cslib.parityOn_congr fun v _ => ?_
    simp only [Cslib.parityOn_eq_sum]
    change ∑ i ∈ incidence ends v ∩ F, α i =
      ∑ e ∈ incidence ends v, if e ∈ F then α e else (0 : Bool)
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext e; simp [Finset.mem_inter]) fun _ _ => rfl
  let σU : E → Bool := fun e => if he : e ∈ EU then σSub ⟨e, he⟩ else false
  refine ⟨σU, fun v hv => ?_⟩
  have hpart : incidence ends v = (incidence ends v ∩ F) ∪ (incidence ends v \ F) := by
    ext e; by_cases he : e ∈ F <;> simp
  rw [hpart, Cslib.parityOn_union (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right)]
  have hFpart : Cslib.parityOn (incidence ends v ∩ F) (fun e => if e ∈ F then α e else σU e) =
      Cslib.parityOn (incidence ends v ∩ F) α :=
    Cslib.parityOn_congr fun e he => ite_eq_left (Finset.mem_inter.1 he).2
  have hmemEU : ∀ e ∈ incidence ends v \ F, e ∈ EU := by
    intro e he
    obtain ⟨hvinc, heF⟩ := Finset.mem_sdiff.1 he
    obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
    rw [mem_incidence_of_ends_eq hab] at hvinc
    refine Finset.mem_filter.2 ⟨Finset.mem_univ e, heF, fun w hw => ?_⟩
    rw [hab, Sym2.mem_iff] at hw
    rcases hvinc.1 with rfl | rfl <;> rcases hw with rfl | rfl
    · exact hv
    · exact mem_compOf.2 ((mem_compOf.1 hv).trans
        (SimpleGraph.Adj.reachable (G := graphWithout ends F) ⟨hvinc.2, e, heF, hab⟩))
    · exact mem_compOf.2 ((mem_compOf.1 hv).trans (SimpleGraph.Adj.reachable
        (G := graphWithout ends F) ⟨hvinc.2.symm, e, heF, hab.trans Sym2.eq_swap⟩))
    · exact hv
  have hnotFpart : Cslib.parityOn (incidence ends v \ F) (fun e => if e ∈ F then α e else σU e) =
      Cslib.parityOn (incidence endsU ⟨v, hv⟩) σSub := by
    simp only [Cslib.parityOn_eq_sum]
    refine Finset.sum_bij (fun e he => ⟨e, hmemEU e he⟩)
      (fun e he => (mem_incidence_subgraphEnds hEU ⟨v, hv⟩ _).2 (Finset.mem_sdiff.1 he).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨e, heEU⟩ heinc => ⟨e, Finset.mem_sdiff.2
        ⟨(mem_incidence_subgraphEnds hEU ⟨v, hv⟩ ⟨e, heEU⟩).1 heinc,
          (Finset.mem_filter.1 heEU).2.1⟩, rfl⟩)
      (fun e he => by
        rw [ite_eq_right (Finset.mem_sdiff.1 he).2]
        exact dite_eq_left (hmemEU e he))
  rw [hFpart, hnotFpart, hσSub ⟨v, hv⟩, htot, hcharge]
  by_cases hv₀ : v₀ ∈ U
  · have hreq : decide ((⟨v, hv⟩ : {x // x ∈ U}) = rootU) = decide (v = v₀) := by
      simp [rootU, hv₀, Subtype.ext_iff]
    rw [decide_eq_true hv₀, hreq]
    dsimp only [χU]
    cases decide (v = v₀) <;> cases χ v <;> cases Cslib.parityOn (incidence ends v ∩ F) α <;> rfl
  · have hvv₀ : v ≠ v₀ := fun h => hv₀ (h ▸ hv)
    have hdec : decide (v₀ ∈ compOf ends F u₀) = false := decide_eq_false hv₀
    simp only [hdec, hvv₀, decide_false, Bool.false_and, Bool.false_xor, χU]
    cases χ v <;> cases Cslib.parityOn (incidence ends v ∩ F) α <;> rfl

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
  have hcomp_sol : ∀ U ∈ components ends F,
      ∃ σU : E → Bool,
        ∀ v ∈ U, Cslib.parityOn (incidence ends v) (fun e => if e ∈ F then α e else σU e) =
          (decide (v = v₀) ^^ χ v) := by
    intro U hU
    obtain ⟨u₀, -, rfl⟩ := Finset.mem_image.1 hU
    refine exists_component_parity_solution ?_
    by_cases hv₀ : v₀ ∈ compOf ends F u₀
    · rw [decide_eq_true hv₀, (compOf_eq_of_mem hv₀).symm]
      exact hodd
    · rw [decide_eq_false hv₀]
      exact heven _ hU fun heq => hv₀ (heq ▸ self_mem_compOf ends F v₀)
  choose σComp hσComp_eq using hcomp_sol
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
      have hab : ends e = s(a, Classical.choose (Classical.choose_spec hex)) :=
        Classical.choose_spec (Classical.choose_spec hex)
      rw [mem_incidence_of_ends_eq hab] at he
      have hcomp_eq : compOf ends F a = compOf ends F v := by
        rcases he.1 with rfl | rfl
        · rfl
        · exact compOf_eq_of_mem (mem_compOf.2
            (SimpleGraph.Adj.reachable (G := graphWithout ends F)
              ⟨he.2.symm, e, heF, hab.trans Sym2.eq_swap⟩))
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

/-- Every nonempty bridgeless multigraph is connected. -/
theorem IsBridgeless.connected [Nonempty V] {ends : E → Sym2 V} (hbr : IsBridgeless ends) :
    (toSimpleGraph ends).Connected :=
  (connected_toSimpleGraph_iff ends).2
    ⟨inferInstance, fun S hne hneU => Finset.card_pos.1 (by have := hbr S hne hneU; omega)⟩

/-- **Inseparable edge-cut lower bound**: if `W` is `(k, 3k + 1)`-inseparable in
`toSimpleGraph ends` and a vertex subset `U` satisfies `k < #(U ∩ W) ≤ 2 * k`, then
`k < #(edgeCut ends U)`. -/
theorem lt_card_edgeCut_of_isInseparable {ends : E → Sym2 V} {k : ℕ} {W U : Finset V}
    (hW : (toSimpleGraph ends).IsInseparable k W)
    (hlo : k < (U ∩ W).card) (hhi : (U ∩ W).card ≤ 2 * k) :
    k < (edgeCut ends U).card := by
  classical
  let pickEnd (e : E) : V :=
    Classical.choose
      (Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e))
  let S : Finset V := (edgeCut ends U).image pickEnd
  by_contra hnot
  push Not at hnot
  obtain ⟨v, hvS, hvbig⟩ := hW.2 S (Finset.card_image_le.trans hnot)
  have hstay : ∀ x ∈ SimpleGraph.induceComp (toSimpleGraph ends) (Finset.univ \ S) v,
      x ∈ U ↔ v ∈ U := by
    intro x hx
    obtain ⟨_, ⟨p⟩⟩ := (SimpleGraph.mem_induceComp hvS).1 hx
    suffices ∀ {y z : {u // u ∈ Finset.univ \ S}}
        (q : ((toSimpleGraph ends).induce ((Finset.univ \ S : Finset V) : Set V)).Walk y z),
        y.val ∈ U ↔ z.val ∈ U from (this p).symm
    intro y z q
    induction q with
    | nil => exact Iff.rfl
    | @cons r s _ hrs _ ih =>
      obtain ⟨⟨e, heends⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hrs
      have hnotCut : e ∉ edgeCut ends U := fun hcut => by
        have hex : ∃ a b, ends e = s(a, b) :=
          Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
        have hpick_mem : pickEnd e ∈ S := Finset.mem_image_of_mem pickEnd hcut
        have hpick_end : pickEnd e ∈ ends e := by
          obtain ⟨_, hb⟩ := Classical.choose_spec hex
          rw [hb]
          exact Sym2.mem_mk_left _ _
        rw [heends, Sym2.mem_iff] at hpick_end
        rcases hpick_end with h1 | h2
        · have h1' : pickEnd e = r.val := h1
          exact (Finset.mem_sdiff.1 r.property).2 (h1' ▸ hpick_mem)
        · have h2' : pickEnd e = s.val := h2
          exact (Finset.mem_sdiff.1 s.property).2 (h2' ▸ hpick_mem)
      have hiff : r.val ∈ U ↔ s.val ∈ U := by
        rw [mem_edgeCut_of_ends_eq heends] at hnotCut
        tauto
      exact hiff.trans ih
  by_cases hvU : v ∈ U
  · have hsub : SimpleGraph.induceComp (toSimpleGraph ends) (Finset.univ \ S) v ∩ W ⊆ U ∩ W :=
      fun x hx => Finset.mem_inter.2
        ⟨(hstay x (Finset.mem_inter.1 hx).1).2 hvU, (Finset.mem_inter.1 hx).2⟩
    have := Finset.card_le_card hsub
    omega
  · have hsub : SimpleGraph.induceComp (toSimpleGraph ends) (Finset.univ \ S) v ∩ W ⊆
        W \ (U ∩ W) := fun x hx => Finset.mem_sdiff.2
      ⟨(Finset.mem_inter.1 hx).2, fun h =>
        hvU ((hstay x (Finset.mem_inter.1 hx).1).1 (Finset.mem_inter.1 h).1)⟩
    have := hW.1
    finset_card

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

/-- Component quotient simple graph on `{U // U ∈ components ends F}` induced by `F`. -/
private noncomputable def compQuotient (ends : E → Sym2 V) (F : Finset E) :
    SimpleGraph {U : Finset V // U ∈ components ends F} where
  Adj U₁ U₂ := U₁ ≠ U₂ ∧ ∃ e ∈ F, e ∈ edgeCut ends U₁.val ∧ e ∈ edgeCut ends U₂.val
  symm := ⟨fun _ _ ⟨hne, e, heF, h1, h2⟩ => ⟨hne.symm, e, heF, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The component quotient graph of a connected multigraph is connected. -/
private theorem compQuotient_connected {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    (F : Finset E) : (compQuotient ends F).Connected := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  have : Nonempty {U : Finset V // U ∈ components ends F} :=
    ⟨⟨compOf ends F v₀, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩ => ?_
  obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.1 hU₁
  obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.1 hU₂
  obtain ⟨p⟩ := hG.preconnected v₁ v₂
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b _ hab _ ih =>
    obtain ⟨⟨e, heends⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hab
    have hstep : (compQuotient ends F).Reachable
        ⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
        ⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ := by
      by_cases hsame : compOf ends F a = compOf ends F b
      · have heq : (⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ :
            {U : Finset V // U ∈ components ends F}) =
          ⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ := Subtype.ext hsame
        rw [heq]
      · have heF : e ∈ F := by
          by_contra heF'
          exact hsame (compOf_eq_of_mem (mem_compOf.2
            (SimpleGraph.Adj.reachable (G := graphWithout ends F) ⟨hne, e, heF', heends⟩))).symm
        have hdisj := (compOf_eq_or_disjoint ends F a b).resolve_left hsame
        exact SimpleGraph.Adj.reachable (G := compQuotient ends F)
          ⟨fun h => hsame (congrArg Subtype.val h), e, heF,
            (mem_edgeCut_of_ends_eq heends).2
              ⟨fun _ => Finset.disjoint_right.1 hdisj (self_mem_compOf ends F b),
                fun _ => self_mem_compOf ends F a⟩,
            (mem_edgeCut_of_ends_eq heends).2
              ⟨fun ha => absurd ha (Finset.disjoint_left.1 hdisj (self_mem_compOf ends F a)),
                fun hb => absurd (self_mem_compOf ends F b) hb⟩⟩
    exact hstep.trans (ih (Finset.mem_image_of_mem _ (Finset.mem_univ b)) hU₂)

/-- Handshaking degree bound on components of a bridgeless multigraph: when every component in
`components ends F` is proper, each component has cut degree at most `2 * cycleRank ends F`. -/
private theorem card_edgeCut_le_two_mul_cycleRank {ends : E → Sym2 V} (hbr : IsBridgeless ends)
    {F : Finset E} (hproper : ∀ v : V, compOf ends F v ≠ Finset.univ)
    {U : Finset V} (hU : U ∈ components ends F) :
    (edgeCut ends U).card ≤ 2 * cycleRank ends F := by
  classical
  let 𝒞 := components ends F
  have hdeg_ge2 : ∀ U' ∈ 𝒞, 2 ≤ (edgeCut ends U').card := by
    intro U' hU'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hU'
    exact hbr _ (compOf_nonempty ends F v) (hproper v)
  have hhandshake : ∑ U' ∈ 𝒞, (edgeCut ends U').card ≤ 2 * F.card := by
    have hsub : ∀ U' ∈ 𝒞, edgeCut ends U' ⊆ F := fun U' hU' => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hU'
      exact edgeCut_compOf_subset ends F v
    calc ∑ U' ∈ 𝒞, (edgeCut ends U').card
        = ∑ U' ∈ 𝒞, ∑ e ∈ F, if e ∈ edgeCut ends U' then 1 else 0 := by
          refine Finset.sum_congr rfl fun U' hU' => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          ext e
          simp only [Finset.mem_filter]
          exact ⟨fun he => ⟨hsub U' hU' he, he⟩, fun h => h.2⟩
      _ = ∑ e ∈ F, ∑ U' ∈ 𝒞, if e ∈ edgeCut ends U' then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _e ∈ F, 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
            Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hsub2 : 𝒞.filter (fun U' => e ∈ edgeCut ends U') ⊆
              {compOf ends F a, compOf ends F b} := by
            intro U' hU'
            obtain ⟨hU'𝒞, heU'⟩ := Finset.mem_filter.1 hU'
            obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hU'𝒞
            rw [mem_edgeCut_of_ends_eq hab] at heU'
            by_cases ha : a ∈ compOf ends F v
            · exact Finset.mem_insert.2 (Or.inl (compOf_eq_of_mem ha).symm)
            · exact Finset.mem_insert_of_mem
                (Finset.mem_singleton.2 (compOf_eq_of_mem (by tauto)).symm)
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      _ = 2 * F.card := by simp [mul_comm]
  have hnc_le : 𝒞.card ≤ F.card := by
    have h2c : 2 * 𝒞.card ≤ ∑ U' ∈ 𝒞, (edgeCut ends U').card := by
      simpa [mul_comm] using Finset.sum_le_sum hdeg_ge2
    omega
  have hrest : 2 * (𝒞.erase U).card ≤ ∑ U' ∈ 𝒞.erase U, (edgeCut ends U').card := by
    simpa [mul_comm] using Finset.sum_le_sum fun U' hU' => hdeg_ge2 U' (Finset.mem_of_mem_erase hU')
  have hsplit := Finset.add_sum_erase 𝒞 (fun U' => (edgeCut ends U').card) hU
  have hpos : 0 < 𝒞.card := Finset.card_pos.2 ⟨U, hU⟩
  have hcerase : (𝒞.erase U).card = 𝒞.card - 1 := Finset.card_erase_of_mem hU
  rw [hcerase] at hrest
  change (edgeCut ends U).card ≤ 2 * (F.card + 1 - 𝒞.card)
  omega

/-- Every edge in `edgeCut ends U.1` belongs to at most the two components of its endpoints. -/
private theorem eq_compOf_endpoints_of_mem_edgeCut {ends : E → Sym2 V} {F : Finset E}
    {e : E} {a b : V} (hab : ends e = s(a, b))
    {U : Finset V} (hU : U ∈ components ends F) (heU : e ∈ edgeCut ends U) :
    U = compOf ends F a ∨ U = compOf ends F b := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
  rw [mem_edgeCut_of_ends_eq hab] at heU
  by_cases ha : a ∈ compOf ends F x
  · exact Or.inl (compOf_eq_of_mem ha).symm
  · exact Or.inr (compOf_eq_of_mem (by tauto)).symm

open scoped Classical in
/-- Given a spanning tree `T ≤ compQuotient ends F`, there is a witness edge set `FT ⊆ F` whose
elements correspond injectively to `T.edgeFinset` (leaving at most `cycleRank ends F` edges in
`F \ FT`), with every `e ∈ FT` bridging the two components of some edge of `T`. -/
private theorem exists_spanning_tree_edgeSet {ends : E → Sym2 V} {F : Finset E}
    {T : SimpleGraph {U : Finset V // U ∈ components ends F}}
    (hTQ : T ≤ compQuotient ends F) (hT : T.IsTree) :
    ∃ FT : Finset E, FT ⊆ F ∧ (F \ FT).card ≤ cycleRank ends F ∧
      ∀ e ∈ FT, ∃ u₁ u₂, T.Adj u₁ u₂ ∧ e ∈ edgeCut ends u₁.val ∧ e ∈ edgeCut ends u₂.val := by
  let ι := {U : Finset V // U ∈ components ends F}
  have htree_edge : ∀ p ∈ T.edgeFinset,
      ∃ e ∈ F, ∀ u v : ι, p = s(u, v) → e ∈ edgeCut ends u.val ∧ e ∈ edgeCut ends v.val := by
    intro p hp
    refine Sym2.ind (motive := fun z => z ∈ T.edgeFinset →
        ∃ e ∈ F, ∀ u v : ι, z = s(u, v) → e ∈ edgeCut ends u.val ∧ e ∈ edgeCut ends v.val)
      (fun u v huv => ?_) p hp
    obtain ⟨-, e, heF, hu, hv⟩ := hTQ (SimpleGraph.mem_edgeFinset.1 huv)
    exact ⟨e, heF, fun _ _ heq =>
      (Sym2.eq_iff.1 heq).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ ⟨hu, hv⟩)
        (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ ⟨hv, hu⟩)⟩
  choose treeEdgeOf htreeEdgeOf_mem htreeEdgeOf_cut using htree_edge
  let FT : Finset E := T.edgeFinset.attach.image fun p => treeEdgeOf p.val p.property
  have hFT_sub : FT ⊆ F := fun e he => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
    exact htreeEdgeOf_mem p.val p.property
  have hpair_eq : ∀ {e : E} {a b : V} (hab : ends e = s(a, b)) {u v : ι},
      u ≠ v → e ∈ edgeCut ends u.val → e ∈ edgeCut ends v.val →
      ({u.val, v.val} : Finset (Finset V)) = {compOf ends F a, compOf ends F b} := by
    intro e a b hab u v hne hu hv
    rcases eq_compOf_endpoints_of_mem_edgeCut hab u.property hu with hu' | hu' <;>
      rcases eq_compOf_endpoints_of_mem_edgeCut hab v.property hv with hv' | hv'
    · exact absurd (Subtype.ext (hu'.trans hv'.symm)) hne
    · rw [hu', hv']
    · rw [hu', hv', Finset.pair_comm]
    · exact absurd (Subtype.ext (hu'.trans hv'.symm)) hne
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
    obtain ⟨a, b, hab⟩ : ∃ a b, ends (treeEdgeOf s(u₂, v₂) hp₂) = s(a, b) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) _
    have hne1 : u₁ ≠ v₁ := (hTQ (SimpleGraph.mem_edgeFinset.1 hp₁)).1
    have hne2 : u₂ ≠ v₂ := (hTQ (SimpleGraph.mem_edgeFinset.1 hp₂)).1
    have hpair : ({u₁.val, v₁.val} : Finset (Finset V)) = {u₂.val, v₂.val} :=
      (hpair_eq hab hne1 h1.1 h1.2).trans (hpair_eq hab hne2 h2.1 h2.2).symm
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
  have hFT_card : FT.card = (components ends F).card - 1 := by
    rw [Finset.card_image_of_injective _ htreeEdge_inj, Finset.card_attach]
    have htree_card := hT.card_edgeFinset
    have hι_card : Fintype.card ι = (components ends F).card := Fintype.card_coe _
    rw [hι_card] at htree_card
    omega
  refine ⟨FT, hFT_sub, ?_, fun e he => ?_⟩
  · rw [Finset.card_sdiff_of_subset hFT_sub, hFT_card, cycleRank, numComponents]
    omega
  · obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨u₁, u₂, rfl⟩ : ∃ u₁ u₂, p = s(u₁, u₂) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) p
    exact ⟨u₁, u₂, SimpleGraph.mem_edgeFinset.1 hp, htreeEdgeOf_cut _ hp u₁ u₂ rfl⟩

open scoped Classical in
/-- Any cut edge of a union of tree branches `B.biUnion (treeSide · cStar)` around `cStar` lies
either in `edgeCut ends cStar.1` or outside the spanning-tree witness set `FT`. -/
private theorem edgeCut_branch_union_subset {ends : E → Sym2 V} {F FT : Finset E}
    {T : SimpleGraph {U : Finset V // U ∈ components ends F}} (hT : T.IsTree)
    (hFT_adj : ∀ e ∈ FT, ∃ u₁ u₂, T.Adj u₁ u₂ ∧ e ∈ edgeCut ends u₁.val ∧ e ∈ edgeCut ends u₂.val)
    (cStar : {U : Finset V // U ∈ components ends F})
    {B : Finset {U : Finset V // U ∈ components ends F}}
    (hB : ∀ u ∈ B, T.Adj cStar u) :
    let side (u : {U : Finset V // U ∈ components ends F}) :=
      Finset.univ.filter fun x => x ∈ hT.treeSide u cStar
    edgeCut ends ((B.biUnion side).biUnion Subtype.val) ⊆ edgeCut ends cStar.val ∪ (F \ FT) := by
  intro side e he
  obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 he
  obtain ⟨Ua, hUa, haUa⟩ := Finset.mem_biUnion.1 ha
  have heF : e ∈ F := by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 Ua.property
    have hUeq : Ua.val = compOf ends F a := hv ▸ (compOf_eq_of_mem (hv ▸ haUa)).symm
    have hbnotU : b ∉ Ua.val := fun hbU =>
      Finset.mem_compl.1 hb (Finset.mem_biUnion.2 ⟨Ua, hUa, hbU⟩)
    exact edgeCut_compOf_subset ends F a
      (hUeq ▸ (mem_edgeCut_of_ends_eq hab).2 ⟨fun _ => hbnotU, fun _ => haUa⟩)
  by_cases heFT : e ∈ FT
  · refine Finset.mem_union.2 (Or.inl ?_)
    obtain ⟨u₁, u₂, hadjT, hcut1, hcut2⟩ := hFT_adj e heFT
    by_contra hnotC
    have hu1_ne : u₁ ≠ cStar := fun h => hnotC (h ▸ hcut1)
    have hu2_ne : u₂ ≠ cStar := fun h => hnotC (h ▸ hcut2)
    have hUa_eq : Ua = ⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ := by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 Ua.property
      exact Subtype.ext (hx ▸ (compOf_eq_of_mem (hx ▸ haUa)).symm)
    have ha_in : (⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ :
        {U // U ∈ components ends F}) ∈ B.biUnion side := hUa_eq ▸ hUa
    have hb_not : (⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ :
        {U // U ∈ components ends F}) ∉ B.biUnion side := fun hmem =>
      Finset.mem_compl.1 hb (Finset.mem_biUnion.2 ⟨_, hmem, self_mem_compOf ends F b⟩)
    have he_cross : u₁ ∈ B.biUnion side ↔ u₂ ∉ B.biUnion side := by
      rcases eq_compOf_endpoints_of_mem_edgeCut hab u₁.property hcut1 with hu1 | hu1 <;>
        rcases eq_compOf_endpoints_of_mem_edgeCut hab u₂.property hcut2 with hu2 | hu2
      · exact absurd (Subtype.ext (hu1.trans hu2.symm)) hadjT.ne
      · have h1 : u₁ = ⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ :=
          Subtype.ext hu1
        have h2 : u₂ = ⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ :=
          Subtype.ext hu2
        rw [h1, h2]
        exact ⟨fun _ => hb_not, fun _ => ha_in⟩
      · have h1 : u₁ = ⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ :=
          Subtype.ext hu1
        have h2 : u₂ = ⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ :=
          Subtype.ext hu2
        rw [h1, h2]
        exact ⟨fun h => absurd h hb_not, fun h => absurd ha_in h⟩
      · exact absurd (Subtype.ext (hu1.trans hu2.symm)) hadjT.ne
    have hsame_side : ∀ u ∈ B, u₁ ∈ side u ↔ u₂ ∈ side u := fun u hu => by
      simp only [side, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1 => by_contra fun h2 =>
          hu2_ne (hT.eq_of_mem_treeSide_of_adj_notMem (hB u hu).symm h1 h2 hadjT).2,
        fun h2 => by_contra fun h1 =>
          hu1_ne (hT.eq_of_mem_treeSide_of_adj_notMem (hB u hu).symm h2 h1 hadjT.symm).2⟩
    have hsame_biUnion : u₁ ∈ B.biUnion side ↔ u₂ ∈ B.biUnion side := by
      simp only [Finset.mem_biUnion]
      exact exists_congr fun u => and_congr_right (hsame_side u)
    tauto
  · exact Finset.mem_union.2 (Or.inr (Finset.mem_sdiff.2 ⟨heF, heFT⟩))

open scoped Classical in
/-- Around a weighted centroid `cStar` with `w cStar ≤ k` and total weight `3 * k + 1`, some subset
`B` of neighbors of `cStar` has branch union weight strictly between `k` and `2 * k`. -/
private theorem exists_balanced_branch_union {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : SimpleGraph ι} (hT : T.IsTree) {w : ι → ℕ} {k : ℕ} {cStar : ι}
    (htot : ∑ x : ι, w x = 3 * k + 1) (hc_le : w cStar ≤ k)
    (hcent : ∀ u : ι, T.Adj cStar u →
      2 * (∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide u cStar), w x) ≤ ∑ x : ι, w x) :
    let side (u : ι) := Finset.univ.filter fun x => x ∈ hT.treeSide u cStar
    ∃ B : Finset ι, (∀ u ∈ B, T.Adj cStar u) ∧
      k < ∑ x ∈ B.biUnion side, w x ∧ ∑ x ∈ B.biUnion side, w x ≤ 2 * k := by
  intro side
  let nbrs : Finset ι := Finset.univ.filter fun u => T.Adj cStar u
  by_cases hex1 : ∃ u ∈ nbrs, k < ∑ x ∈ side u, w x
  · obtain ⟨u, hu, hgt⟩ := hex1
    have hle := hcent u (Finset.mem_filter.1 hu).2
    rw [htot] at hle
    refine ⟨{u}, fun v hv => (Finset.mem_singleton.1 hv) ▸ (Finset.mem_filter.1 hu).2,
      by simpa using hgt, ?_⟩
    have hsum : ∑ x ∈ ({u} : Finset ι).biUnion side, w x = ∑ x ∈ side u, w x := by simp
    dsimp only [side] at hsum
    rw [hsum]
    omega
  · push Not at hex1
    have hpart : nbrs.biUnion side = Finset.univ.erase cStar := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, nbrs, side,
        Finset.mem_filter, true_and]
      refine ⟨fun ⟨u, hcu, hxu⟩ hxc =>
          (hT.treeSide_compl_of_adj hcu ▸ hxc ▸ hxu) (hT.self_mem_treeSide_of_adj hcu),
        fun hxne => ?_⟩
      have hlen := hT.length_pathTo_parent x hxne.symm
      exact ⟨hT.parent x cStar, hT.adj_parent x hxne.symm,
        by rw [SimpleGraph.IsTree.mem_treeSide]; omega⟩
    have hdisj : (nbrs : Set ι).PairwiseDisjoint side := fun u₁ hu₁ u₂ hu₂ hne => by
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.1
        (hT.disjoint_treeSide_of_adj (Finset.mem_filter.1 hu₁).2 (Finset.mem_filter.1 hu₂).2 hne)
        (Finset.mem_filter.1 hx1).2 (Finset.mem_filter.1 hx2).2
    have htot_nbrs : ∑ x ∈ nbrs.biUnion side, w x = 3 * k + 1 - w cStar := by
      rw [hpart]
      have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ cStar)
      omega
    have hprefix : ∀ S : Finset ι, S ⊆ nbrs → k < ∑ x ∈ S.biUnion side, w x →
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
            exact fun v hv => hdisj hu_nbr (hS_nbr hv) (fun heq => hu (heq ▸ hv))
          have hsum_ins : ∑ x ∈ (insert u S).biUnion side, w x =
              (∑ x ∈ side u, w x) + (∑ x ∈ S.biUnion side, w x) := by
            rw [Finset.biUnion_insert, Finset.sum_union hdisj_u]
          have hu_le := hex1 u hu_nbr
          exact ⟨insert u S, Finset.Subset.rfl, hgt, by omega⟩
    obtain ⟨B, hB, h1, h2⟩ := hprefix nbrs Finset.Subset.rfl (by omega)
    exact ⟨B, fun u hu => (Finset.mem_filter.1 (hB hu)).2, h1, h2⟩

/-- **Bridgeless cycle-rank separator lemma**: on a bridgeless multigraph `ends`, if `W`
is `(k, 3k + 1)`-inseparable in `toSimpleGraph ends` and every connected component `U` of
`graphWithout ends F` satisfies `#(U ∩ W) ≤ 2 * k`, then `k < 3 * cycleRank ends F`. -/
theorem lt_three_mul_cycleRank_of_bridgeless {ends : E → Sym2 V}
    (hbr : IsBridgeless ends) {k : ℕ} {W : Finset V}
    (hW : (toSimpleGraph ends).IsInseparable k W) {F : Finset E}
    (hshat : ∀ v : V, (compOf ends F v ∩ W).card ≤ 2 * k) :
    k < 3 * cycleRank ends F := by
  classical
  have : Nonempty V := by
    have hWcard := hW.1
    obtain ⟨v, _⟩ := Finset.card_pos.1 (by omega : 0 < W.card)
    exact ⟨v⟩
  have hG : (toSimpleGraph ends).Connected := hbr.connected
  have hproper : ∀ v : V, compOf ends F v ≠ Finset.univ := fun v huniv => by
    have hbig := hshat v
    rw [huniv, Finset.univ_inter, hW.1] at hbig
    omega
  obtain ⟨T, -, hTQ, hT⟩ :=
    (compQuotient_connected hG F).exists_isTree_le_of_le_of_isAcyclic (H := ⊥) bot_le
      SimpleGraph.isAcyclic_bot
  obtain ⟨FT, _, hnonTree_card, hFT_adj⟩ := exists_spanning_tree_edgeSet hTQ hT
  let ι := {U : Finset V // U ∈ components ends F}
  let w : ι → ℕ := fun U => (U.val ∩ W).card
  have hbiUnion_weight : ∀ A : Finset ι, ((A.biUnion Subtype.val) ∩ W).card = ∑ U ∈ A, w U := by
    intro A
    have hdist : (A.biUnion Subtype.val) ∩ W = A.biUnion (fun U => U.val ∩ W) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨U, hUA, hxU⟩, hxW⟩ => ⟨U, hUA, hxU, hxW⟩,
        fun ⟨U, hUA, hxU, hxW⟩ => ⟨⟨U, hUA, hxU⟩, hxW⟩⟩
    rw [hdist, Finset.card_biUnion]
    intro U₁ _ U₂ _ hne
    obtain ⟨v₁, -, hv₁⟩ := Finset.mem_image.1 U₁.property
    obtain ⟨v₂, -, hv₂⟩ := Finset.mem_image.1 U₂.property
    exact ((compOf_eq_or_disjoint ends F v₁ v₂).resolve_left fun h =>
      hne (Subtype.ext (hv₁.symm.trans (h.trans hv₂)))).mono
      (hv₁ ▸ Finset.inter_subset_left) (hv₂ ▸ Finset.inter_subset_left)
  have htot_w : ∑ U : ι, w U = 3 * k + 1 := by
    rw [← hbiUnion_weight Finset.univ]
    have huniv : Finset.univ.biUnion (Subtype.val : ι → Finset V) = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨compOf ends F v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩,
        self_mem_compOf ends F v⟩
    rw [huniv, Finset.univ_inter, hW.1]
  obtain ⟨cStar, hcStar⟩ := exists_weighted_tree_centroid hT w
  have hdeg_c := card_edgeCut_le_two_mul_cycleRank hbr hproper cStar.property
  by_cases hcbig : k < w cStar
  · obtain ⟨v, -, hv⟩ := Finset.mem_image.1 cStar.property
    have hgt := lt_card_edgeCut_of_isInseparable hW (U := cStar.val) hcbig (hv ▸ hshat v)
    omega
  · obtain ⟨B, hB, hlo, hhi⟩ := exists_balanced_branch_union hT htot_w (by omega) hcStar
    let A := B.biUnion fun u => Finset.univ.filter fun x => x ∈ hT.treeSide u cStar
    have hgt := lt_card_edgeCut_of_isInseparable hW (U := A.biUnion Subtype.val)
      (by rwa [hbiUnion_weight]) (by rwa [hbiUnion_weight])
    have hsub : edgeCut ends (A.biUnion Subtype.val) ⊆ edgeCut ends cStar.val ∪ F \ FT :=
      edgeCut_branch_union_subset hT hFT_adj cStar hB
    finset_card

omit [Fintype V] [DecidableEq V] in
/-- If every edge of `G` crossing between `S` and `Sᶜ` has endpoints `a₀ ∈ S` and `b₀ ∉ S`, then
`G.treewidth ≤ max (max (G.induce S).treewidth (G.induce Sᶜ).treewidth) 1`. -/
private theorem treewidth_le_max_of_single_bridge [Finite V] (G : SimpleGraph V) (S : Finset V)
    {a₀ b₀ : V} (ha₀ : a₀ ∈ S) (hb₀ : b₀ ∉ S)
    (hcross : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → u = a₀ ∧ v = b₀) :
    G.treewidth ≤
      max (max (G.induce (S : Set V)).treewidth (G.induce (Sᶜ : Set V)).treewidth) 1 := by
  classical
  have := Fintype.ofFinite V
  let sideSet : Bool → Set V := fun s => if s then (S : Set V) else (Sᶜ : Set V)
  let endPt : (s : Bool) → sideSet s := fun s =>
    if hs : s then ⟨a₀, by simpa [sideSet, hs] using ha₀⟩
    else ⟨b₀, by simpa [sideSet, hs] using hb₀⟩
  choose n D hDw using fun s => SimpleGraph.exists_width_eq_treewidth (G := G.induce (sideSet s))
  choose root hroot using fun s => (D s).exists_mem_bag (endPt s)
  let Idx := Option (Σ s : Bool, Fin (n s))
  let rk : Idx → ℕ := Option.elim' 0 fun ⟨s, t⟩ => ((D s).isTree.pathTo (root s) t).length + 1
  let p : Idx → Idx := Option.elim' none fun ⟨s, t⟩ =>
    if t = root s then none else some ⟨s, (D s).isTree.parent (root s) t⟩
  have hrk : ∀ x, x ≠ none → rk (p x) < rk x
    | none, hx => absurd rfl hx
    | some ⟨s, t⟩, _ => by
        by_cases ht : t = root s
        · simp [p, rk, ht]
        · have := (D s).isTree.length_pathTo_parent (root s) ht
          simp only [p, rk, Option.elim'_some, ht, ↓reduceIte]
          omega
  let bag : Idx → Finset V
    | none => {a₀, b₀}
    | some ⟨s, t⟩ => ((D s).bag t).map ⟨Subtype.val, Subtype.val_injective⟩
  have hside_mem (v : V) : v ∈ sideSet (decide (v ∈ S)) := by
    by_cases hv : v ∈ S <;> simp [sideSet, hv]
  let TD : G.TreeDecomposition Idx :=
    { tree := SimpleGraph.parentGraph p
      isTree := SimpleGraph.parentGraph_isTree_of_rank rfl hrk
      bag := bag
      exists_mem_bag := fun v =>
        let ⟨t, ht⟩ := (D _).exists_mem_bag ⟨v, hside_mem v⟩
        ⟨some ⟨_, t⟩, Finset.mem_map.2 ⟨⟨v, hside_mem v⟩, ht, rfl⟩⟩
      exists_adj_mem_bag := fun u v huv => by
        by_cases hsame : decide (u ∈ S) = decide (v ∈ S)
        · obtain ⟨t, htu, htv⟩ := (D (decide (u ∈ S))).exists_adj_mem_bag
            (u := ⟨u, hside_mem u⟩) (v := ⟨v, hsame ▸ hside_mem v⟩) huv
          exact ⟨some ⟨_, t⟩, Finset.mem_map.2 ⟨_, htu, rfl⟩, Finset.mem_map.2 ⟨_, htv, rfl⟩⟩
        · by_cases hu : u ∈ S
          · obtain ⟨rfl, rfl⟩ := hcross u hu v (fun hv => hsame (by simp [hu, hv])) huv
            exact ⟨none, by simp [bag], by simp [bag]⟩
          · obtain ⟨rfl, rfl⟩ :=
              hcross v (by_contra fun hv => hsame (by simp [hu, hv])) u hu huv.symm
            exact ⟨none, by simp [bag], by simp [bag]⟩
      preconnected_bag := fun v => by
        let sv := decide (v ∈ S)
        let w : sideSet sv := ⟨v, hside_mem v⟩
        have hto : ∀ (x : Idx) (hx : v ∈ bag x), ∃ (t : Fin (n sv)) (ht : w ∈ (D sv).bag t),
            ((SimpleGraph.parentGraph p).induce {y | v ∈ bag y}).Reachable
              ⟨x, hx⟩ ⟨some ⟨sv, t⟩, Finset.mem_map.2 ⟨w, ht, rfl⟩⟩ := by
          rintro (_ | ⟨s, t⟩) hx
          · have hrv : w ∈ (D sv).bag (root sv) :=
              (Subtype.ext (by rcases Finset.mem_insert.1 hx with rfl | hvb
                               · simp [w, sv, ha₀, endPt]
                               · simp [w, Finset.mem_singleton.1 hvb, sv, hb₀, endPt]) :
                w = endPt sv) ▸ hroot sv
            exact ⟨root sv, hrv, SimpleGraph.Adj.reachable <|
              (SimpleGraph.parentGraph_adj_of_rank rfl hrk).2
                (.inr ⟨Option.some_ne_none _, by simp [p]⟩)⟩
          · obtain ⟨⟨u, hu⟩, hut, hueq⟩ := Finset.mem_map.1 hx
            dsimp only [Function.Embedding.coeFn_mk] at hueq
            subst hueq
            have hseq : s = sv := by
              cases s
              · exact (decide_eq_false (by simpa [sideSet] using hu)).symm
              · exact (decide_eq_true (by simpa [sideSet] using hu)).symm
            subst s
            exact ⟨t, hut, SimpleGraph.Reachable.refl _⟩
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        obtain ⟨tx, htx, hrx⟩ := hto x hx
        obtain ⟨ty, hty, hry⟩ := hto y hy
        let hom : (D sv).tree.induce {u | w ∈ (D sv).bag u} →g
            (SimpleGraph.parentGraph p).induce {y | v ∈ bag y} :=
          ⟨fun u => ⟨some ⟨sv, u.val⟩, Finset.mem_map.2 ⟨w, u.property, rfl⟩⟩, fun {u₁ u₂} h =>
            (SimpleGraph.parentGraph_adj_of_rank rfl hrk).2 (by
              rcases ((D sv).isTree.adj_iff_parent (root sv)).1
                  (show (D sv).tree.Adj u₁.val u₂.val from h) with ⟨h1', h1eq⟩ | ⟨h2', h2eq⟩
              · exact .inl ⟨Option.some_ne_none _, by simp [p, h1', h1eq]⟩
              · exact .inr ⟨Option.some_ne_none _, by simp [p, h2', h2eq]⟩)⟩
        exact (hrx.trans (((D sv).preconnected_bag w ⟨tx, htx⟩ ⟨ty, hty⟩).map hom)).trans hry.symm }
  refine (SimpleGraph.treewidth_le_width TD).trans (TD.width_le_iff.2 fun x => ?_)
  rcases x with _ | ⟨s, t⟩
  · exact Finset.card_le_two.trans (by omega)
  · have hcard : ((D s).bag t).card ≤ (G.induce (sideSet s)).treewidth + 1 :=
      hDw s ▸ (D s).card_bag_le t
    cases s
    · change ((D false).bag t).card ≤ (G.induce (Sᶜ : Set V)).treewidth + 1 at hcard
      simpa [TD, bag] using hcard.trans (by omega)
    · change ((D true).bag t).card ≤ (G.induce (S : Set V)).treewidth + 1 at hcard
      simpa [TD, bag] using hcard.trans (by omega)

/-- **Bridge-cut treewidth bound**: if a multigraph has a single-edge cut `edgeCut ends S = {e}`
splitting `V` into nonempty `S` and `Sᶜ`, then `treewidth (toSimpleGraph ends)` is bounded by
`max (max tw(G[S]) tw(G[Sᶜ])) 1`. -/
theorem treewidth_le_max_of_bridgeCut {ends : E → Sym2 V} {S : Finset V} {e : E}
    (hcut : edgeCut ends S = {e}) :
    (toSimpleGraph ends).treewidth ≤
      max (max ((toSimpleGraph ends).induce (S : Set V)).treewidth
               ((toSimpleGraph ends).induce (Sᶜ : Set V)).treewidth) 1 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
    Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
  have he_cut := (mem_edgeCut_of_ends_eq hab).1 (hcut ▸ Finset.mem_singleton_self e)
  have hbridge : ∀ {a₀ b₀ : V}, ends e = s(a₀, b₀) → a₀ ∈ S → b₀ ∉ S →
      ∀ u ∈ S, ∀ v ∉ S, (toSimpleGraph ends).Adj u v → u = a₀ ∧ v = b₀ := by
    intro a₀ b₀ hab₀ ha₀ hb₀ u hu v hv huv
    obtain ⟨⟨e', he'⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 huv
    have he'cut : e' ∈ edgeCut ends S := (mem_edgeCut_of_ends_eq he').2 ⟨fun _ => hv, fun _ => hu⟩
    have heq : e' = e := Finset.mem_singleton.1 (hcut ▸ he'cut)
    subst heq
    rcases Sym2.eq_iff.1 (he'.symm.trans hab₀) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd hu hb₀
  by_cases ha : a ∈ S
  · exact treewidth_le_max_of_single_bridge (toSimpleGraph ends) S ha (he_cut.1 ha)
      (hbridge hab ha (he_cut.1 ha))
  · have hb : b ∈ S := by_contra fun hb => ha (he_cut.2 hb)
    exact treewidth_le_max_of_single_bridge (toSimpleGraph ends) S hb ha
      (hbridge (hab.trans Sym2.eq_swap) hb ha)

end BridgelessCycleRank

end Cslib.Multigraph
