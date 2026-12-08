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

/-- Non-vacuity check for `exists_balanced_treewidth_separator` on `pathHypergraph`
(`S.card ≤ 3 < 4`). -/
example : ∃ (S A B : Finset (Fin 4)),
    S.card ≤ pathHypergraph.treewidth + 1 ∧
    Disjoint A S ∧ Disjoint B S ∧ Disjoint A B ∧
    A ∪ B = Finset.univ \ S ∧
    3 * A.card ≤ 2 * 4 ∧ 3 * B.card ≤ 2 * 4 ∧
    ∀ e : Fin 2, pathHypergraph.edge e ⊆ A ∪ S ∨ pathHypergraph.edge e ⊆ B ∪ S := by
  simpa using exists_balanced_treewidth_separator pathHypergraph (fun _ => 1)

/-- Cut-rank chain on `depHypergraph` over `ZMod 2`: co-occurrence cut-rank ≤ part-boundary
incidence rank ≤ crossing incidence rank = 2 < 3 = `kWayCutSize`. -/
example (c : Fin 3) :
    (depHypergraph.cooccurrenceMatrix (ZMod 2)).cutRank {v | depPart3 v = c} ≤ 2 := by
  calc (depHypergraph.cooccurrenceMatrix (ZMod 2)).cutRank {v | depPart3 v = c}
      ≤ partBoundaryIncRank depHypergraph (ZMod 2) depPart3 c :=
        cooccurrenceMatrix_cutRank_le_partBoundaryIncRank depHypergraph (ZMod 2) depPart3 c
    _ ≤ crossIncRank depHypergraph (ZMod 2) depPart3 :=
        partBoundaryIncRank_le_crossIncRank depHypergraph (ZMod 2) depPart3 c
    _ = 2 := depHypergraph_crossIncRank_zmod2

/-- Five-vertex path hypergraph `{0, 1}, {1, 2}, {2, 3}, {3, 4}` with exact treewidth `1`,
exercising strictly sub-universe balanced separators (`S.card ≤ 2 < 5`) and nontrivial multi-side
`bagUnion_kWay_cutRank_le`. -/
private def path5Hypergraph : Hypergraph (Fin 5) (Fin 4) where
  edge := ![{0, 1}, {1, 2}, {2, 3}, {3, 4}]

private def path5BagDecomp : path5Hypergraph.BagDecomposition (Fin 4) where
  tree := parentTree (![0, 0, 1, 2] : Fin 4 → Fin 4)
  isTree := parentTree_isTree (p := (![0, 0, 1, 2] : Fin 4 → Fin 4)) (by decide)
  bag := ![{0, 1}, {1, 2}, {2, 3}, {3, 4}]
  exists_mem_bag := by decide
  exists_edge_subset_bag := by decide
  preconnected_bag v := by
    have h10 : (parentTree (![0, 0, 1, 2] : Fin 4 → Fin 4)).Adj 1 0 :=
      parentTree_adj_self (p := (![0, 0, 1, 2] : Fin 4 → Fin 4)) (by decide) (by decide)
    have h21 : (parentTree (![0, 0, 1, 2] : Fin 4 → Fin 4)).Adj 2 1 :=
      parentTree_adj_self (p := (![0, 0, 1, 2] : Fin 4 → Fin 4)) (by decide) (by decide)
    have h32 : (parentTree (![0, 0, 1, 2] : Fin 4 → Fin 4)).Adj 3 2 :=
      parentTree_adj_self (p := (![0, 0, 1, 2] : Fin 4 → Fin 4)) (by decide) (by decide)
    intro ⟨a, ha⟩ ⟨b, hb⟩
    fin_cases v <;> fin_cases a <;> fin_cases b <;>
      first
      | exact SimpleGraph.Reachable.refl _
      | exact Adj.reachable h10
      | exact Adj.reachable h10.symm
      | exact Adj.reachable h21
      | exact Adj.reachable h21.symm
      | exact Adj.reachable h32
      | exact Adj.reachable h32.symm
      | exact absurd ha (by decide)
      | exact absurd hb (by decide)

example : path5Hypergraph.treewidth = 1 := by
  refine le_antisymm ?_ ?_
  · exact (Hypergraph.treewidth_le_width path5BagDecomp).trans (by decide)
  · have hr := path5Hypergraph.rank_sub_one_le_treewidth
    have hrank : path5Hypergraph.rank = 2 := by decide
    omega

example : ∃ (S A B : Finset (Fin 5)),
    S.card ≤ 2 ∧ Disjoint A S ∧ Disjoint B S ∧ Disjoint A B ∧
    A ∪ B = Finset.univ \ S ∧ 3 * A.card ≤ 10 ∧ 3 * B.card ≤ 10 ∧
    ∀ e : Fin 4, path5Hypergraph.edge e ⊆ A ∪ S ∨ path5Hypergraph.edge e ⊆ B ∪ S := by
  have htw : path5Hypergraph.treewidth ≤ 1 :=
    (Hypergraph.treewidth_le_width path5BagDecomp).trans (by decide)
  obtain ⟨S, A, B, hS, hAS, hBS, hAB, hun, hA, hB, hedge⟩ :=
    exists_balanced_treewidth_separator path5Hypergraph (fun _ => 1)
  refine ⟨S, A, B, by omega, hAS, hBS, hAB, hun, ?_, ?_, hedge⟩
  · simpa using hA
  · simpa using hB

/-- Nontrivial multi-side instantiation of `bagUnion_kWay_cutRank_le` on `path5BagDecomp` with
`Q = {1}` (`bag 1 = {1, 2}`): deleting bag `1` leaves two disconnected sides `{0}` and `{3, 4}`
(with two distinct vertices `3 ≠ 4` in one component), bounding `kWayMatrixCutRankMax ≤ 2 < 5`. -/
example :
    kWayMatrixCutRankMax (path5Hypergraph.cooccurrenceMatrix (ZMod 2))
      (![0, 0, 1, 2, 2] : Fin 5 → Fin 3) ≤ 2 := by
  let π : Fin 5 → Fin 3 := ![0, 0, 1, 2, 2]
  have hno_edge0 : ∀ y : ↥(({1} : Finset (Fin 4)) : Set (Fin 4))ᶜ,
      ¬(path5BagDecomp.tree.induce (({1} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
        ⟨0, by decide⟩ y := by
    rintro ⟨y, hy⟩ hadj
    have hp : (parentTree (![0, 0, 1, 2] : Fin 4 → Fin 4)).Adj 0 y := hadj
    have hlt : ∀ i : Fin 4, i ≠ 0 → (![0, 0, 1, 2] : Fin 4 → Fin 4) i < i := by decide
    rw [parentTree_adj hlt] at hp
    fin_cases y <;> simp at hy hp
  have hconst :
      ∀ C : (path5BagDecomp.tree.induce (({1} : Finset (Fin 4)) : Set (Fin 4))ᶜ).ConnectedComponent,
        ∀ u ∈ compVerts path5BagDecomp {1} C, ∀ v ∈ compVerts path5BagDecomp {1} C,
          π u = π v := by
    intro C u hu v hv
    obtain ⟨huB, ⟨tu, htu_ne⟩, htuC, hutu⟩ := (mem_compVerts_iff path5BagDecomp {1} C).mp hu
    obtain ⟨hvB, ⟨tv, htv_ne⟩, htvC, hvtv⟩ := (mem_compVerts_iff path5BagDecomp {1} C).mp hv
    have hreach :
        (path5BagDecomp.tree.induce (({1} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Reachable
          ⟨tu, htu_ne⟩ ⟨tv, htv_ne⟩ :=
      SimpleGraph.ConnectedComponent.exact (htuC.trans htvC.symm)
    have h0_iff : ∀ t : ↥(({1} : Finset (Fin 4)) : Set (Fin 4))ᶜ,
        (path5BagDecomp.tree.induce (({1} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Reachable
          ⟨0, by decide⟩ t → t.val = 0 := by
      rintro t ⟨p⟩
      cases p with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hno_edge0 _)
    fin_cases u <;> fin_cases v
    all_goals try rfl
    all_goals try (simp [path5BagDecomp] at huB; done)
    all_goals try (simp [path5BagDecomp] at hvB; done)
    all_goals
      first
      | (have h1 : tu = 0 := by fin_cases tu <;> simp [path5BagDecomp] at htu_ne hutu ⊢
         subst h1
         have h2 : tv = 0 := h0_iff ⟨tv, htv_ne⟩ hreach
         subst h2
         simp [path5BagDecomp] at hvtv)
      | (have h1 : tv = 0 := by fin_cases tv <;> simp [path5BagDecomp] at htv_ne hvtv ⊢
         subst h1
         have h2 : tu = 0 := h0_iff ⟨tu, htu_ne⟩ hreach.symm
         subst h2
         simp [path5BagDecomp] at hutu)
  have hres := (bagUnion_kWay_cutRank_le path5BagDecomp {1} π hconst).2
    (path5Hypergraph.cooccurrenceMatrix (ZMod 2))
    (path5Hypergraph.cooccurrenceMatrix_supportedOn (ZMod 2))
  exact hres.1.trans (hres.2.trans (by decide))

/-- Seven-vertex path hypergraph with exact treewidth `1`, certifying strictly sub-universe
dyadic `2^2`-way partition (`B.card ≤ 3 * (1 + 1) = 6 < 7`) via `BagDecomposition.ofSimpleGraph`.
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

example : ∃ (B : Finset (Fin 7)) (π : Fin 7 → Fin 4),
    B.card ≤ 6 ∧
    (∀ c : Fin 4, 9 * (part π c \ B).card ≤ 28) ∧
    (∀ e : Fin 6, Crosses path7Hypergraph π e → ¬Disjoint (path7Hypergraph.edge e) B) ∧
    kWayMatrixCutRankMax (path7Hypergraph.cooccurrenceMatrix (ZMod 2)) π ≤ B.card := by
  have htw : path7Hypergraph.treewidth ≤ 1 := path7Hypergraph_treewidth_le_one
  obtain ⟨B, π, hB, hw, hcr, hM⟩ :=
    exists_dyadic_balanced_treewidth_partition path7Hypergraph (fun _ => 1) 2
  refine ⟨B, π, by omega, ?_, hcr, hM (path7Hypergraph.cooccurrenceMatrix (ZMod 2))
    (path7Hypergraph.cooccurrenceMatrix_supportedOn (ZMod 2))⟩
  intro c
  simpa using hw c

end CslibFrontierTests.Foundations.Combinatorics.HypergraphMultiCut
