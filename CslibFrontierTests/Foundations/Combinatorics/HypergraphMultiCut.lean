/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.HypergraphMultiCut
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option linter.privateModule false

/-!
# Concrete non-vacuity and cut-rank tests for `HypergraphMultiCut`

Concrete finite-`n` witnesses checking `kWayCutSize`, `kWaySplitCost`, `crossIncRank` over
`ZMod 2` and `ℚ`, `BagDecomposition`, exact `Hypergraph.treewidth`, balanced treewidth separators,
and dyadic `2^t`-way partitions.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.HypergraphMultiCut

open Finset SimpleGraph Cslib.HypergraphMultiCut

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Two-edge `3`-uniform path hypergraph `{0, 1, 2}`, `{1, 2, 3}` on `Fin 4`. -/
private def pathHypergraph : Hypergraph (Fin 4) (Fin 2) where
  edge := ![{0, 1, 2}, {1, 2, 3}]

private def pathPart3 : Fin 4 → Fin 3 := ![0, 1, 2, 2]

example : pathHypergraph.rank = 3 := by decide
example : pathHypergraph.degree 1 = 2 := by decide
example : pathHypergraph.degree 0 = 1 := by decide
example : kWayCutSize pathHypergraph pathPart3 = 2 := by decide
example : kWaySplitCost pathHypergraph pathPart3 = 3 := by decide
example : kWayCutSize pathHypergraph (twoWayCut ({0, 1} : Finset (Fin 4))) = 2 := by decide
example : kWaySplitCost pathHypergraph (twoWayCut ({0, 1} : Finset (Fin 4))) = 2 := by decide

/-- Explicit width-2 bag decomposition of `pathHypergraph` along the 2-node tree `0 - 1`. -/
private def pathBagDecomp : pathHypergraph.BagDecomposition (Fin 2) where
  tree := parentTree (![0, 0] : Fin 2 → Fin 2)
  isTree := parentTree_isTree (p := (![0, 0] : Fin 2 → Fin 2)) (by decide)
  bag := ![{0, 1, 2}, {1, 2, 3}]
  exists_mem_bag := by decide
  exists_edge_subset_bag := by decide
  preconnected_bag v := by
    have hadj : (parentTree (![0, 0] : Fin 2 → Fin 2)).Adj 1 0 :=
      parentTree_adj_self (p := (![0, 0] : Fin 2 → Fin 2)) (by decide) (by decide)
    fin_cases v <;> intro ⟨a, ha⟩ ⟨b, hb⟩ <;> fin_cases a <;> fin_cases b <;>
      first
      | exact SimpleGraph.Reachable.refl _
      | exact Adj.reachable hadj
      | exact Adj.reachable hadj.symm

example : pathBagDecomp.width = 2 := by decide

example : pathHypergraph.treewidth = 2 := by
  refine le_antisymm ?_ ?_
  · exact (Hypergraph.treewidth_le_width pathBagDecomp).trans (by decide)
  · have hr := pathHypergraph.rank_sub_one_le_treewidth
    have hrank : pathHypergraph.rank = 3 := by decide
    omega

/-- Three-edge hypergraph `{0, 1, 3}`, `{0, 2, 3}`, `{1, 2}` demonstrating `ZMod 2` rank `2 < 3`
vs `ℚ` rank `3` across the 3-way partition `![0, 1, 2, 0]`. -/
private def depHypergraph : Hypergraph (Fin 4) (Fin 3) where
  edge := ![{0, 1, 3}, {0, 2, 3}, {1, 2}]

private def depPart3 : Fin 4 → Fin 3 := ![0, 1, 2, 0]

example : kWayCutSize depHypergraph depPart3 = 3 := by decide

private theorem depHypergraph_crossIncRank_zmod2 :
    crossIncRank depHypergraph (ZMod 2) depPart3 = 2 := by
  classical
  have hall : {e : Fin 3 | Crosses depHypergraph depPart3 e} = Set.univ := by
    ext e; fin_cases e <;> simp [Crosses, depHypergraph, depPart3]
  have he : ∀ i : Fin 3, i ∈ {e | Crosses depHypergraph depPart3 e} := fun i => by
    rw [hall]; exact Set.mem_univ _
  let M := (depHypergraph.incidenceMatrix (ZMod 2)).submatrix
    ((↑) : ↥{e | Crosses depHypergraph depPart3 e} → Fin 3)
    ((↑) : ↥(Set.univ : Set (Fin 4)) → Fin 4)
  have hrow2 : M.row ⟨2, he 2⟩ = M.row ⟨0, he 0⟩ + M.row ⟨1, he 1⟩ := by
    funext ⟨v, _⟩
    fin_cases v <;> simp only [M, Matrix.row_apply, Matrix.submatrix_apply, Pi.add_apply] <;> decide
  have hle : crossIncRank depHypergraph (ZMod 2) depPart3 ≤ 2 := by
    rw [crossIncRank, Matrix.blockRank]
    let g : Fin 2 → (↥(Set.univ : Set (Fin 4)) → ZMod 2) := ![M.row ⟨0, he 0⟩, M.row ⟨1, he 1⟩]
    have hsub : Submodule.span (ZMod 2) (Set.range M.row) ≤
        Submodule.span (ZMod 2) (Set.range g) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact hrow2 ▸ Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.subset_span ⟨1, rfl⟩)
    exact (Submodule.finrank_mono hsub).trans <| by
      simpa only [Fintype.card_fin, Set.finrank] using finrank_range_le_card (R := ZMod 2) g
  have hge : 2 ≤ crossIncRank depHypergraph (ZMod 2) depPart3 := by
    rw [crossIncRank, Matrix.blockRank]
    let f : Fin 2 → Submodule.span (ZMod 2) (Set.range M.row) := fun i =>
      ⟨M.row ⟨i.castSucc, he i.castSucc⟩, Submodule.subset_span ⟨⟨i.castSucc, he i.castSucc⟩, rfl⟩⟩
    have hli : LinearIndependent (ZMod 2) f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have evalAt (k : Fin 4) : (∑ j : Fin 2, c j * (f j).val ⟨k, Set.mem_univ _⟩) = 0 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          ZeroMemClass.coe_zero, Pi.zero_apply, smul_eq_mul] using congrArg
          (fun x : Submodule.span (ZMod 2) (Set.range M.row) => x.val ⟨k, Set.mem_univ _⟩) hc
      have h0 : c 0 = 0 := by simpa [Fin.sum_univ_two, f, M, depHypergraph] using evalAt 1
      have h1 : c 1 = 0 := by simpa [Fin.sum_univ_two, f, M, depHypergraph] using evalAt 2
      fin_cases i <;> assumption
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

example : crossIncRank depHypergraph ℚ depPart3 = 3 := by
  classical
  have hle : crossIncRank depHypergraph ℚ depPart3 ≤ 3 :=
    (crossIncRank_le_kWayCutSize depHypergraph ℚ depPart3).trans_eq (by decide)
  have hge : 3 ≤ crossIncRank depHypergraph ℚ depPart3 := by
    have hall : {e : Fin 3 | Crosses depHypergraph depPart3 e} = Set.univ := by
      ext e; fin_cases e <;> simp [Crosses, depHypergraph, depPart3]
    rw [crossIncRank, Matrix.blockRank]
    let M := (depHypergraph.incidenceMatrix ℚ).submatrix
      ((↑) : ↥{e | Crosses depHypergraph depPart3 e} → Fin 3)
      ((↑) : ↥(Set.univ : Set (Fin 4)) → Fin 4)
    have he : ∀ i : Fin 3, i ∈ {e | Crosses depHypergraph depPart3 e} := fun i => by
      rw [hall]; exact Set.mem_univ _
    let f : Fin 3 → Submodule.span ℚ (Set.range M.row) := fun i =>
      ⟨M.row ⟨i, he i⟩, Submodule.subset_span ⟨⟨i, he i⟩, rfl⟩⟩
    have hli : LinearIndependent ℚ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have evalAt (k : Fin 4) :
          (∑ j : Fin 3, c j * (f j).val ⟨k, Set.mem_univ _⟩) = 0 := by
        have hk := congrArg
          (fun x : Submodule.span ℚ (Set.range M.row) => x.val ⟨k, Set.mem_univ _⟩) hc
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          ZeroMemClass.coe_zero, Pi.zero_apply, smul_eq_mul] using hk
      have h0 : c 0 + c 1 = 0 := by
        simpa [Fin.sum_univ_three, f, M, depHypergraph] using evalAt 0
      have h1 : c 0 + c 2 = 0 := by
        simpa [Fin.sum_univ_three, f, M, depHypergraph] using evalAt 1
      have h2 : c 1 + c 2 = 0 := by
        simpa [Fin.sum_univ_three, f, M, depHypergraph] using evalAt 2
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      have hc2 : c 2 = 0 := by linarith
      fin_cases i <;> assumption
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

/-- Ten-vertex `3`-uniform path hypergraph with exact treewidth `2`, exercising nontrivial
two-sided balanced separators (`S.card ≤ 3`, `A.Nonempty`, `B.Nonempty`). -/
private def path10Hypergraph : Hypergraph (Fin 10) (Fin 8) where
  edge i := {⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩, ⟨i.val + 2, by omega⟩}

private def path10Rooted : path10Hypergraph.primalGraph.RootedTreeDecomposition 7 where
  parent i := ⟨i.val - 1, by omega⟩
  parent_zero := rfl
  parent_lt i hi := Fin.lt_def.mpr (by
    have hi' : i.val ≠ 0 := Fin.val_ne_of_ne hi
    change i.val - 1 < i.val
    omega)
  bag := path10Hypergraph.edge
  exists_mem_bag v := ⟨⟨min v.val 7, by omega⟩, by
    simp only [path10Hypergraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega⟩
  exists_adj_mem_bag u v huv := by
    obtain ⟨_, e, hu, hv⟩ := huv
    exact ⟨e, hu, hv⟩
  top_unique v i j hi hti hj htj := by
    simp only [path10Hypergraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero] at hi hti hj htj
    rcases hti with hti | hti <;> rcases htj with htj | htj <;> exact Fin.ext (by omega)

private theorem path10Hypergraph_treewidth_le_two : path10Hypergraph.treewidth ≤ 2 := by
  let D : path10Hypergraph.BagDecomposition (Fin 8) :=
    Hypergraph.BagDecomposition.ofSimpleGraph path10Rooted.toTreeDecomposition
  have hD : D.width ≤ 2 := by
    simp only [D, Hypergraph.BagDecomposition.width_ofSimpleGraph,
      RootedTreeDecomposition.width_toTreeDecomposition, RootedTreeDecomposition.width_le_iff]
    intro t
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)))
  exact (Hypergraph.treewidth_le_width D).trans hD

example : path10Hypergraph.treewidth = 2 := by
  refine le_antisymm path10Hypergraph_treewidth_le_two ?_
  have hr := path10Hypergraph.rank_sub_one_le_treewidth
  have hrank : 3 ≤ path10Hypergraph.rank := by
    have h0 : (path10Hypergraph.edge 0).card = 3 := by decide
    exact h0 ▸ Finset.le_sup (f := fun e => (path10Hypergraph.edge e).card) (Finset.mem_univ 0)
  omega

/-- Nontrivial balanced separator on `path10Hypergraph` (`tw = 2`, `n = 10`): `S.card ≤ 3` and
`3 * |part| ≤ 20` force both `A` and `B` to be nonempty (`|A|, |B| ≤ 6 < 7 ≤ |V \ S|`). -/
example : ∃ (S A B : Finset (Fin 10)),
    S.card ≤ 3 ∧
    Disjoint A S ∧ Disjoint B S ∧ Disjoint A B ∧
    A ∪ B = Finset.univ \ S ∧
    3 * A.card ≤ 20 ∧ 3 * B.card ≤ 20 ∧
    A.Nonempty ∧ B.Nonempty ∧
    ∀ e : Fin 8, path10Hypergraph.edge e ⊆ A ∪ S ∨ path10Hypergraph.edge e ⊆ B ∪ S := by
  obtain ⟨S, A, B, hS, hAS, hBS, hAB, hun, hA, hB, hedge⟩ :=
    exists_balanced_treewidth_separator path10Hypergraph (fun _ => 1)
  have hcard_un : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
  have hcard_sdiff : (Finset.univ \ S : Finset (Fin 10)).card = 10 - S.card := by
    rw [Finset.card_sdiff]
    simp [Finset.card_univ]
  have hA' : 3 * A.card ≤ 20 := by simpa using hA
  have hB' : 3 * B.card ≤ 20 := by simpa using hB
  have htw : path10Hypergraph.treewidth ≤ 2 := path10Hypergraph_treewidth_le_two
  have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hun, hcard_sdiff] at hcard_un; omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by rw [hun, hcard_sdiff] at hcard_un; omega)
  exact ⟨S, A, B, by omega, hAS, hBS, hAB, hun, hA', hB', hAne, hBne, hedge⟩

/-- Six-vertex hypergraph `{0, 1, 3}`, `{0, 3, 4}`, `{1, 4}` over `ZMod 2` across balanced parts
`{0, 1, 2}` and `{3, 4, 5}` (size `3` each, so `min(|S|, |V \ S|) = 3 > 2`), proving a nontrivial
cut-rank ceiling `cutRank ≤ 2` via `crossIncRank = 2 < 3 = kWayCutSize`. -/
private def cut6Hypergraph : Hypergraph (Fin 6) (Fin 3) where
  edge := ![{0, 1, 3}, {0, 3, 4}, {1, 4}]

private def cut6Part2 : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]

example (c : Fin 2) : (Finset.univ.filter fun v => cut6Part2 v = c).card = 3 := by
  fin_cases c <;> decide

private theorem cut6Hypergraph_crossIncRank_zmod2 :
    crossIncRank cut6Hypergraph (ZMod 2) cut6Part2 = 2 := by
  classical
  have hall : {e : Fin 3 | Crosses cut6Hypergraph cut6Part2 e} = Set.univ := by
    ext e; fin_cases e <;> simp [Crosses, cut6Hypergraph, cut6Part2]
  have he : ∀ i : Fin 3, i ∈ {e | Crosses cut6Hypergraph cut6Part2 e} := fun i => by
    rw [hall]; exact Set.mem_univ _
  let M := (cut6Hypergraph.incidenceMatrix (ZMod 2)).submatrix
    ((↑) : ↥{e | Crosses cut6Hypergraph cut6Part2 e} → Fin 3)
    ((↑) : ↥(Set.univ : Set (Fin 6)) → Fin 6)
  have hrow2 : M.row ⟨2, he 2⟩ = M.row ⟨0, he 0⟩ + M.row ⟨1, he 1⟩ := by
    funext ⟨v, _⟩
    fin_cases v <;> simp only [M, Matrix.row_apply, Matrix.submatrix_apply, Pi.add_apply] <;> decide
  have hle : crossIncRank cut6Hypergraph (ZMod 2) cut6Part2 ≤ 2 := by
    rw [crossIncRank, Matrix.blockRank]
    let g : Fin 2 → (↥(Set.univ : Set (Fin 6)) → ZMod 2) := ![M.row ⟨0, he 0⟩, M.row ⟨1, he 1⟩]
    have hsub : Submodule.span (ZMod 2) (Set.range M.row) ≤
        Submodule.span (ZMod 2) (Set.range g) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact hrow2 ▸ Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.subset_span ⟨1, rfl⟩)
    exact (Submodule.finrank_mono hsub).trans <| by
      simpa only [Fintype.card_fin, Set.finrank] using finrank_range_le_card (R := ZMod 2) g
  have hge : 2 ≤ crossIncRank cut6Hypergraph (ZMod 2) cut6Part2 := by
    rw [crossIncRank, Matrix.blockRank]
    let f : Fin 2 → Submodule.span (ZMod 2) (Set.range M.row) := fun i =>
      ⟨M.row ⟨i.castSucc, he i.castSucc⟩, Submodule.subset_span ⟨⟨i.castSucc, he i.castSucc⟩, rfl⟩⟩
    have hli : LinearIndependent (ZMod 2) f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have evalAt (k : Fin 6) : (∑ j : Fin 2, c j * (f j).val ⟨k, Set.mem_univ _⟩) = 0 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          ZeroMemClass.coe_zero, Pi.zero_apply, smul_eq_mul] using congrArg
          (fun x : Submodule.span (ZMod 2) (Set.range M.row) => x.val ⟨k, Set.mem_univ _⟩) hc
      have h0 : c 0 = 0 := by simpa [Fin.sum_univ_two, f, M, cut6Hypergraph] using evalAt 1
      have h1 : c 1 = 0 := by simpa [Fin.sum_univ_two, f, M, cut6Hypergraph] using evalAt 4
      fin_cases i <;> assumption
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

example (c : Fin 2) :
    (cut6Hypergraph.cooccurrenceMatrix (ZMod 2)).cutRank {v | cut6Part2 v = c} ≤ 2 := by
  calc (cut6Hypergraph.cooccurrenceMatrix (ZMod 2)).cutRank {v | cut6Part2 v = c}
      ≤ partBoundaryIncRank cut6Hypergraph (ZMod 2) cut6Part2 c :=
        cooccurrenceMatrix_cutRank_le_partBoundaryIncRank cut6Hypergraph (ZMod 2) cut6Part2 c
    _ ≤ crossIncRank cut6Hypergraph (ZMod 2) cut6Part2 :=
        partBoundaryIncRank_le_crossIncRank cut6Hypergraph (ZMod 2) cut6Part2 c
    _ = 2 := cut6Hypergraph_crossIncRank_zmod2

/-- Ten-vertex three-branch star hypergraph with treewidth `1`, exercising nontrivial multi-side
`bagUnion_kWay_cutRank_le` where every part of `![0, 1, 0, 0, 1, 1, 1, 2, 2, 2]` has size `≥ 3`.
-/
private def star10Hypergraph : Hypergraph (Fin 10) (Fin 9) where
  edge := ![{0, 1}, {1, 2}, {2, 3}, {0, 4}, {4, 5}, {5, 6}, {0, 7}, {7, 8}, {8, 9}]

private def star10Rooted : star10Hypergraph.primalGraph.RootedTreeDecomposition 8 where
  parent := ![0, 0, 1, 0, 3, 4, 0, 6, 7]
  parent_zero := by decide
  parent_lt := by decide
  bag := ![{0, 1}, {1, 2}, {2, 3}, {0, 4}, {4, 5}, {5, 6}, {0, 7}, {7, 8}, {8, 9}]
  exists_mem_bag := by decide
  exists_adj_mem_bag u v huv := by
    obtain ⟨_, e, hu, hv⟩ := huv
    exact ⟨e, hu, hv⟩
  top_unique := by decide

private theorem star10Hypergraph_treewidth_le_one : star10Hypergraph.treewidth ≤ 1 := by
  let D : star10Hypergraph.BagDecomposition (Fin 9) :=
    Hypergraph.BagDecomposition.ofSimpleGraph star10Rooted.toTreeDecomposition
  have hD : D.width ≤ 1 := by
    simp only [D, Hypergraph.BagDecomposition.width_ofSimpleGraph,
      RootedTreeDecomposition.width_toTreeDecomposition, RootedTreeDecomposition.width_le_iff]
    decide
  exact (Hypergraph.treewidth_le_width D).trans hD

example : star10Hypergraph.treewidth = 1 := by
  refine le_antisymm star10Hypergraph_treewidth_le_one ?_
  have hr := star10Hypergraph.rank_sub_one_le_treewidth
  have hrank : star10Hypergraph.rank = 2 := by decide
  omega

/-- Nontrivial multi-side instantiation of `bagUnion_kWay_cutRank_le` on `star10Hypergraph` with
`Q = {0}` (`bag 0 = {0, 1}`): deleting bag `0` leaves three disconnected branches (`{2, 3}`,
`{4, 5, 6}`, `{7, 8, 9}`), and the 3-way partition `![0, 1, 0, 0, 1, 1, 1, 2, 2, 2]` has part sizes
`3, 4, 3` (`≥ 3`), making `kWayMatrixCutRankMax ≤ 2` genuinely nontrivial. -/
example :
    kWayMatrixCutRankMax (star10Hypergraph.cooccurrenceMatrix (ZMod 2))
      (![0, 1, 0, 0, 1, 1, 1, 2, 2, 2] : Fin 10 → Fin 3) ≤ 2 ∧
    ∀ c : Fin 3, 3 ≤ (Finset.univ.filter fun v : Fin 10 =>
      (![0, 1, 0, 0, 1, 1, 1, 2, 2, 2] : Fin 10 → Fin 3) v = c).card := by
  refine ⟨?_, by decide⟩
  let D : star10Hypergraph.BagDecomposition (Fin 9) :=
    Hypergraph.BagDecomposition.ofSimpleGraph star10Rooted.toTreeDecomposition
  let π : Fin 10 → Fin 3 := ![0, 1, 0, 0, 1, 1, 1, 2, 2, 2]
  let branch : Fin 9 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2, 2]
  have hadj_parent : ∀ a b : Fin 9, a ≠ 0 → b ≠ 0 →
      (parentTree (![0, 0, 1, 0, 3, 4, 0, 6, 7] : Fin 9 → Fin 9)).Adj a b →
        branch a = branch b := by
    intro a b ha hb hp
    have hlt : ∀ i : Fin 9, i ≠ 0 →
        (![0, 0, 1, 0, 3, 4, 0, 6, 7] : Fin 9 → Fin 9) i < i := by decide
    rw [parentTree_adj hlt] at hp
    fin_cases a <;> fin_cases b <;> simp at ha hb hp <;> decide
  have hadj_branch : ∀ a b : ↥(({0} : Finset (Fin 9)) : Set (Fin 9))ᶜ,
      (D.tree.induce (({0} : Finset (Fin 9)) : Set (Fin 9))ᶜ).Adj a b →
        branch a.val = branch b.val := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
    have hp : (parentTree (![0, 0, 1, 0, 3, 4, 0, 6, 7] : Fin 9 → Fin 9)).Adj a b := by
      dsimp only [D, Hypergraph.BagDecomposition.ofSimpleGraph] at hadj
      rw [RootedTreeDecomposition.toTreeDecomposition_tree] at hadj
      exact hadj
    exact hadj_parent a b (by simpa using ha) (by simpa using hb) hp
  have hreach_branch : ∀ {a b : ↥(({0} : Finset (Fin 9)) : Set (Fin 9))ᶜ},
      (D.tree.induce (({0} : Finset (Fin 9)) : Set (Fin 9))ᶜ).Reachable a b →
        branch a.val = branch b.val := by
    rintro a b ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_branch _ _ hadj).trans ih
  have hπ_branch : ∀ (u : Fin 10) (t : Fin 9),
      u ∉ ({0} : Finset (Fin 9)).biUnion D.bag → u ∈ D.bag t → π u = branch t := by
    simp only [D, Hypergraph.BagDecomposition.ofSimpleGraph,
      RootedTreeDecomposition.toTreeDecomposition_bag]
    decide
  have hconst :
      ∀ C : (D.tree.induce (({0} : Finset (Fin 9)) : Set (Fin 9))ᶜ).ConnectedComponent,
        ∀ u ∈ compVerts D {0} C, ∀ v ∈ compVerts D {0} C, π u = π v := by
    intro C u hu v hv
    obtain ⟨huB, ⟨tu, htu_ne⟩, htuC, hutu⟩ := (mem_compVerts_iff D {0} C).mp hu
    obtain ⟨hvB, ⟨tv, htv_ne⟩, htvC, hvtv⟩ := (mem_compVerts_iff D {0} C).mp hv
    have hreach :
        (D.tree.induce (({0} : Finset (Fin 9)) : Set (Fin 9))ᶜ).Reachable
          ⟨tu, htu_ne⟩ ⟨tv, htv_ne⟩ :=
      SimpleGraph.ConnectedComponent.exact (htuC.trans htvC.symm)
    exact (hπ_branch u tu huB hutu).trans
      ((hreach_branch hreach).trans (hπ_branch v tv hvB hvtv).symm)
  have hres := (bagUnion_kWay_cutRank_le D {0} π hconst).2
    (star10Hypergraph.cooccurrenceMatrix (ZMod 2))
    (star10Hypergraph.cooccurrenceMatrix_supportedOn (ZMod 2))
  have hD : D.width ≤ 1 := by
    simp only [D, Hypergraph.BagDecomposition.width_ofSimpleGraph,
      RootedTreeDecomposition.width_toTreeDecomposition, RootedTreeDecomposition.width_le_iff]
    decide
  exact hres.1.trans (hres.2.trans (by simpa using hD))

/-- Seven-vertex path hypergraph with treewidth `≤ 1`, exercising the nontrivial balanced
`tw = 1` separator (`S.card ≤ 2`, `A.Nonempty`, `B.Nonempty`) via `BagDecomposition.ofSimpleGraph`.
-/
private def path7Hypergraph : Hypergraph (Fin 7) (Fin 6) where
  edge := ![{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 6}]

private def path7Rooted : path7Hypergraph.primalGraph.RootedTreeDecomposition 5 where
  parent := ![0, 0, 1, 2, 3, 4]
  parent_zero := by decide
  parent_lt := by decide
  bag := ![{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 6}]
  exists_mem_bag := by decide
  exists_adj_mem_bag u v huv := by
    obtain ⟨_, e, hu, hv⟩ := huv
    exact ⟨e, hu, hv⟩
  top_unique := by decide

private theorem path7Hypergraph_treewidth_le_one : path7Hypergraph.treewidth ≤ 1 := by
  let D : path7Hypergraph.BagDecomposition (Fin 6) :=
    Hypergraph.BagDecomposition.ofSimpleGraph path7Rooted.toTreeDecomposition
  have hD : D.width ≤ 1 := by
    simp only [D, Hypergraph.BagDecomposition.width_ofSimpleGraph,
      RootedTreeDecomposition.width_toTreeDecomposition, RootedTreeDecomposition.width_le_iff]
    decide
  exact (Hypergraph.treewidth_le_width D).trans hD

example : path7Hypergraph.treewidth = 1 := by
  refine le_antisymm path7Hypergraph_treewidth_le_one ?_
  have hr := path7Hypergraph.rank_sub_one_le_treewidth
  have hrank : path7Hypergraph.rank = 2 := by decide
  omega

/-- Nontrivial balanced separator on `path7Hypergraph` (`tw = 1`, `n = 7`): `S.card ≤ 2` and
`3 * |part| ≤ 14` force both `A` and `B` to be nonempty (`|A|, |B| ≤ 4 < 5 ≤ |V \ S|`). -/
example : ∃ (S A B : Finset (Fin 7)),
    S.card ≤ 2 ∧ Disjoint A S ∧ Disjoint B S ∧ Disjoint A B ∧
    A ∪ B = Finset.univ \ S ∧ 3 * A.card ≤ 14 ∧ 3 * B.card ≤ 14 ∧
    A.Nonempty ∧ B.Nonempty ∧
    ∀ e : Fin 6, path7Hypergraph.edge e ⊆ A ∪ S ∨ path7Hypergraph.edge e ⊆ B ∪ S := by
  have htw : path7Hypergraph.treewidth ≤ 1 := path7Hypergraph_treewidth_le_one
  obtain ⟨S, A, B, hS, hAS, hBS, hAB, hun, hA, hB, hedge⟩ :=
    exists_balanced_treewidth_separator path7Hypergraph (fun _ => 1)
  have hcard_un : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
  have hcard_sdiff : (Finset.univ \ S : Finset (Fin 7)).card = 7 - S.card := by
    rw [Finset.card_sdiff]
    simp [Finset.card_univ]
  have hA' : 3 * A.card ≤ 14 := by simpa using hA
  have hB' : 3 * B.card ≤ 14 := by simpa using hB
  have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hun, hcard_sdiff] at hcard_un; omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by rw [hun, hcard_sdiff] at hcard_un; omega)
  exact ⟨S, A, B, by omega, hAS, hBS, hAB, hun, hA', hB', hAne, hBne, hedge⟩

/-- Eleven-vertex path hypergraph with exact treewidth `1`, certifying a nontrivial dyadic
`2^2`-way balanced partition (`B.card ≤ 6`, `(part π c \ B).card ≤ 4 < 5 ≤ |V \ B|`). -/
private def path11Hypergraph : Hypergraph (Fin 11) (Fin 10) where
  edge i := {⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩}

private def path11Rooted : path11Hypergraph.primalGraph.RootedTreeDecomposition 9 where
  parent i := ⟨i.val - 1, by omega⟩
  parent_zero := rfl
  parent_lt i hi := Fin.lt_def.mpr (by
    have hi' : i.val ≠ 0 := Fin.val_ne_of_ne hi
    change i.val - 1 < i.val
    omega)
  bag := path11Hypergraph.edge
  exists_mem_bag v := ⟨⟨min v.val 9, by omega⟩, by
    simp only [path11Hypergraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega⟩
  exists_adj_mem_bag u v huv := by
    obtain ⟨_, e, hu, hv⟩ := huv
    exact ⟨e, hu, hv⟩
  top_unique v i j hi hti hj htj := by
    simp only [path11Hypergraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero] at hi hti hj htj
    rcases hti with hti | hti <;> rcases htj with htj | htj <;> exact Fin.ext (by omega)

private theorem path11Hypergraph_treewidth_le_one : path11Hypergraph.treewidth ≤ 1 := by
  let D : path11Hypergraph.BagDecomposition (Fin 10) :=
    Hypergraph.BagDecomposition.ofSimpleGraph path11Rooted.toTreeDecomposition
  have hD : D.width ≤ 1 := by
    simp only [D, Hypergraph.BagDecomposition.width_ofSimpleGraph,
      RootedTreeDecomposition.width_toTreeDecomposition, RootedTreeDecomposition.width_le_iff]
    intro t
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)
  exact (Hypergraph.treewidth_le_width D).trans hD

example : path11Hypergraph.treewidth = 1 := by
  refine le_antisymm path11Hypergraph_treewidth_le_one ?_
  have hr := path11Hypergraph.rank_sub_one_le_treewidth
  have hrank : 2 ≤ path11Hypergraph.rank := by
    have h0 : (path11Hypergraph.edge 0).card = 2 := by decide
    exact h0 ▸ Finset.le_sup (f := fun e => (path11Hypergraph.edge e).card) (Finset.mem_univ 0)
  omega

example : ∃ (B : Finset (Fin 11)) (π : Fin 11 → Fin 4),
    B.card ≤ 6 ∧
    (∀ c : Fin 4, 9 * (part π c \ B).card ≤ 44) ∧
    (∃ c₁ c₂ : Fin 4, c₁ ≠ c₂ ∧ (part π c₁ \ B).Nonempty ∧ (part π c₂ \ B).Nonempty) ∧
    (∀ e : Fin 10, Crosses path11Hypergraph π e → ¬Disjoint (path11Hypergraph.edge e) B) ∧
    kWayMatrixCutRankMax (path11Hypergraph.cooccurrenceMatrix (ZMod 2)) π ≤ B.card := by
  have htw : path11Hypergraph.treewidth ≤ 1 := path11Hypergraph_treewidth_le_one
  obtain ⟨B, π, hB, hw, hcr, hM⟩ :=
    exists_dyadic_balanced_treewidth_partition path11Hypergraph (fun _ => 1) 2
  have hB' : B.card ≤ 6 := by omega
  have hw' : ∀ c : Fin 4, 9 * (part π c \ B).card ≤ 44 := fun c => by simpa using hw c
  have htwo : ∃ c₁ c₂ : Fin 4, c₁ ≠ c₂ ∧ (part π c₁ \ B).Nonempty ∧ (part π c₂ \ B).Nonempty := by
    have hcov : (Finset.univ \ B : Finset (Fin 11)) ⊆
        Finset.univ.biUnion (fun c : Fin 4 => part π c \ B) := fun v hv => by
      rw [Finset.mem_sdiff] at hv
      exact Finset.mem_biUnion.mpr
        ⟨π v, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨(mem_part π (π v) v).2 rfl, hv.2⟩⟩
    have hsum : 5 ≤ ∑ c : Fin 4, (part π c \ B).card := by
      have h5 : 5 ≤ (Finset.univ \ B : Finset (Fin 11)).card := by
        rw [Finset.card_sdiff]
        simp [Finset.card_univ]
        omega
      exact h5.trans ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)
    by_contra hnone
    push Not at hnone
    by_cases hex : ∃ c₁ : Fin 4, (part π c₁ \ B).Nonempty
    · obtain ⟨c₁, hc₁⟩ := hex
      have hzero : ∀ c₂ : Fin 4, c₂ ≠ c₁ → (part π c₂ \ B).card = 0 := fun c₂ hne => by
        rw [hnone c₁ c₂ hne.symm hc₁, Finset.card_empty]
      have hle4 : (∑ c : Fin 4, (part π c \ B).card) ≤ 4 := by
        rw [Finset.sum_eq_single c₁ (fun c₂ _ hne => hzero c₂ hne)
          (fun h => absurd (Finset.mem_univ c₁) h)]
        have := hw' c₁
        omega
      omega
    · push Not at hex
      have hzero : ∑ c : Fin 4, (part π c \ B).card = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [hex c, Finset.card_empty]
      omega
  exact ⟨B, π, hB', hw', htwo, hcr, hM (path11Hypergraph.cooccurrenceMatrix (ZMod 2))
    (path11Hypergraph.cooccurrenceMatrix_supportedOn (ZMod 2))⟩

end CslibFrontierTests.Foundations.Combinatorics.HypergraphMultiCut
