/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.HypergraphMultiCut
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option linter.privateModule false

/-!
# Concrete non-vacuity and cut-rank tests for `HypergraphMultiCut`

Concrete finite-`n` witnesses checking `kWayCutSize`, `kWaySplitCost`, `crossIncRank` over
`ZMod 2` and `ℚ`, `BagDecomposition`, exact `Hypergraph.treewidth`, nontrivial two-sided balanced
treewidth separators (`tw = 1` on `Fin 7` and `tw = 2` on `Fin 10`), nontrivial `k`-way cut-rank
bounds (`cutRank ≤ 2 < 3 ≤ min(|S|, |V \ S|)`), and nontrivial dyadic `2^2`-way partitions
(`tw = 1` on `Fin 25`), together with explicit refutations on complete hypergraphs and matrices.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.HypergraphMultiCut

open Finset SimpleGraph Cslib.HypergraphMultiCut

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Shared lower-bound helper for `Matrix.blockRank`: `k` rows in `S` whose restriction to `T`
admits no nontrivial `K`-linear relation force `k ≤ M.blockRank S T`. -/
private theorem blockRank_ge_of_rows {m n K : Type*} [Field K] [Finite n]
    (M : Matrix m n K) (S : Set m) (T : Set n) {k : ℕ}
    (r : Fin k → S)
    (hli : ∀ c : Fin k → K,
      (∀ j : T, ∑ i : Fin k, c i * M (r i).val j.val = 0) → ∀ i, c i = 0) :
    k ≤ M.blockRank S T := by
  rw [Matrix.blockRank]
  let f : Fin k → Submodule.span K (Set.range (M.submatrix ((↑) : S → m) ((↑) : T → n)).row) :=
    fun i => ⟨_, Submodule.subset_span ⟨r i, rfl⟩⟩
  have hf : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine hli c fun j => ?_
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply, smul_eq_mul, f, Matrix.row_apply,
      Matrix.submatrix_apply] using congrArg
      (fun x : Submodule.span K (Set.range (M.submatrix ((↑) : S → m) ((↑) : T → n)).row) =>
        x.val j) hc
  simpa only [Fintype.card_fin] using hf.fintype_card_le_finrank

/-- Cardinality accounting for a tripartition `A ∪ B = univ \ S` with `Disjoint A B`. -/
private theorem card_add_card_add_sep {V : Type*} [Fintype V] [DecidableEq V]
    {S A B : Finset V} (hAB : Disjoint A B) (hun : A ∪ B = Finset.univ \ S) :
    A.card + B.card + S.card = Fintype.card V := by
  have h1 : (Finset.univ \ S).card = A.card + B.card :=
    hun ▸ Finset.card_union_of_disjoint hAB
  have h2 : (Finset.univ \ S).card + S.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  omega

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

/-- Three-edge hypergraph on `Fin 9` across the balanced 3-way partition `depPart3` (parts
`{0, 1, 2}`, `{3, 4, 5}`, `{6, 7, 8}` of size `3` with complement size `6`): its three crossing
incidence vectors sum to `0` over `ZMod 2` (`crossIncRank = 2 < 3 = kWayCutSize`) and are linearly
independent over `ℚ` (`crossIncRank = 3`). Every part satisfies `min(|S|, |V \ S|) = 3 > 2`, so
`cutRank ≤ 2` does not follow from matrix dimension bounds. -/
private def depHypergraph : Hypergraph (Fin 9) (Fin 3) where
  edge := ![{0, 2, 3, 5, 6, 8}, {1, 2, 4, 5, 7, 8}, {0, 1, 3, 4, 6, 7}]

private def depPart3 : Fin 9 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2, 2]

example : kWayCutSize depHypergraph depPart3 = 3 := by decide

private theorem depHypergraph_all_cross (i : Fin 3) :
    i ∈ {e | Crosses depHypergraph depPart3 e} := by
  fin_cases i <;> simp [Crosses, depHypergraph, depPart3]

private theorem depHypergraph_crossIncRank_zmod2 :
    crossIncRank depHypergraph (ZMod 2) depPart3 = 2 := by
  classical
  have he := depHypergraph_all_cross
  let M := (depHypergraph.incidenceMatrix (ZMod 2)).submatrix
    ((↑) : ↥{e | Crosses depHypergraph depPart3 e} → Fin 3)
    ((↑) : ↥(Set.univ : Set (Fin 9)) → Fin 9)
  have hrow2 : M.row ⟨2, he 2⟩ = M.row ⟨0, he 0⟩ + M.row ⟨1, he 1⟩ := by
    funext ⟨v, _⟩
    fin_cases v <;> simp only [M, Matrix.row_apply, Matrix.submatrix_apply, Pi.add_apply] <;> decide
  have hle : crossIncRank depHypergraph (ZMod 2) depPart3 ≤ 2 := by
    rw [crossIncRank, Matrix.blockRank]
    let g : Fin 2 → (↥(Set.univ : Set (Fin 9)) → ZMod 2) := ![M.row ⟨0, he 0⟩, M.row ⟨1, he 1⟩]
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
  have hge : 2 ≤ crossIncRank depHypergraph (ZMod 2) depPart3 :=
    blockRank_ge_of_rows (depHypergraph.incidenceMatrix (ZMod 2))
      {e | Crosses depHypergraph depPart3 e} Set.univ
      (fun i : Fin 2 => ⟨i.castSucc, he i.castSucc⟩) fun c hc i => by
        have h0 : c 0 = 0 := by
          simpa [Fin.sum_univ_two, depHypergraph] using hc ⟨0, Set.mem_univ _⟩
        have h1 : c 1 = 0 := by
          simpa [Fin.sum_univ_two, depHypergraph] using hc ⟨1, Set.mem_univ _⟩
        fin_cases i <;> assumption
  omega

example : crossIncRank depHypergraph ℚ depPart3 = 3 := by
  classical
  have hle : crossIncRank depHypergraph ℚ depPart3 ≤ 3 :=
    (crossIncRank_le_kWayCutSize depHypergraph ℚ depPart3).trans_eq (by decide)
  have hge : 3 ≤ crossIncRank depHypergraph ℚ depPart3 :=
    blockRank_ge_of_rows (depHypergraph.incidenceMatrix ℚ)
      {e | Crosses depHypergraph depPart3 e} Set.univ
      (fun i : Fin 3 => ⟨i, depHypergraph_all_cross i⟩) fun c hc i => by
        have h0 : c 0 + c 2 = 0 := by
          simpa [Fin.sum_univ_three, depHypergraph] using hc ⟨0, Set.mem_univ _⟩
        have h1 : c 1 + c 2 = 0 := by
          simpa [Fin.sum_univ_three, depHypergraph] using hc ⟨1, Set.mem_univ _⟩
        have h2 : c 0 + c 1 = 0 := by
          simpa [Fin.sum_univ_three, depHypergraph] using hc ⟨2, Set.mem_univ _⟩
        have hc0 : c 0 = 0 := by linarith
        have hc1 : c 1 = 0 := by linarith
        have hc2 : c 2 = 0 := by linarith
        fin_cases i <;> assumption
  omega

/-- Cut-rank chain on `depHypergraph` over `ZMod 2`: every part `c : Fin 3` has `|S| = 3` and
`|V \ S| = 6`, so `cutRank ≤ 2 < 3 = min(|S|, |V \ S|)` genuinely tests the rank hierarchy rather
than matrix dimension bounds. -/
example (c : Fin 3) :
    3 ≤ (part depPart3 c).card ∧ 3 ≤ (Finset.univ \ part depPart3 c).card ∧
    (depHypergraph.cooccurrenceMatrix (ZMod 2)).cutRank {v | depPart3 v = c} ≤ 2 := by
  refine ⟨by fin_cases c <;> decide, by fin_cases c <;> decide, ?_⟩
  calc (depHypergraph.cooccurrenceMatrix (ZMod 2)).cutRank {v | depPart3 v = c}
      ≤ partBoundaryIncRank depHypergraph (ZMod 2) depPart3 c :=
        cooccurrenceMatrix_cutRank_le_partBoundaryIncRank depHypergraph (ZMod 2) depPart3 c
    _ ≤ crossIncRank depHypergraph (ZMod 2) depPart3 :=
        partBoundaryIncRank_le_crossIncRank depHypergraph (ZMod 2) depPart3 c
    _ = 2 := depHypergraph_crossIncRank_zmod2

/-- Refutation over `ZMod 2`: arbitrary `9 × 9` matrices do not satisfy
`M.cutRank {v | depPart3 v = 0} ≤ 2`. -/
example : ∃ M : Matrix (Fin 9) (Fin 9) (ZMod 2), ¬(M.cutRank {v | depPart3 v = 0} ≤ 2) := by
  let M : Matrix (Fin 9) (Fin 9) (ZMod 2) :=
    Matrix.of fun i j => if i.val + 3 = j.val then 1 else 0
  refine ⟨M, ?_⟩
  have hge : 3 ≤ M.cutRank {v | depPart3 v = 0} :=
    blockRank_ge_of_rows M {v | depPart3 v = 0} {v | depPart3 v = 0}ᶜ
      (fun i : Fin 3 => ⟨⟨i.val, by omega⟩, by fin_cases i <;> decide⟩) fun c hc i => by
        have h := hc ⟨⟨i.val + 3, by omega⟩, by fin_cases i <;> decide⟩
        fin_cases i <;> simpa [Fin.sum_univ_three, M] using h
  omega

/-- Ten-vertex `3`-uniform path hypergraph `{i, i + 1, i + 2}` with exact treewidth `2`, forcing
nontrivial two-sided `1/3`–`2/3` balanced separators (`n = 10 > 3 * (2 + 1)`). -/
private def path3Unif10 : Hypergraph (Fin 10) (Fin 8) where
  edge i := {⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩, ⟨i.val + 2, by omega⟩}

private def path3Unif10Rooted : path3Unif10.primalGraph.RootedTreeDecomposition 7 where
  parent i := ⟨i.val - 1, by omega⟩
  parent_zero := by ext; simp
  parent_lt i hi := by
    change i.val - 1 < i.val
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    omega
  bag := path3Unif10.edge
  exists_mem_bag v := by
    by_cases hv : v.val < 8
    · exact ⟨⟨v.val, hv⟩, by simp [path3Unif10, Fin.ext_iff]⟩
    · refine ⟨⟨7, by omega⟩, ?_⟩
      simp only [path3Unif10, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
  exists_adj_mem_bag u v huv := by
    obtain ⟨_, e, hu, hv⟩ := huv
    exact ⟨e, hu, hv⟩
  top_unique v i j hi hi_top hj hj_top := by
    have hmem : ∀ k : Fin 8, v ∈ path3Unif10.edge k ↔ k.val ≤ v.val ∧ v.val ≤ k.val + 2 := by
      intro k
      simp only [path3Unif10, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have htop : ∀ k : Fin 8, v ∈ path3Unif10.edge k →
        (k = 0 ∨ v ∉ path3Unif10.edge ⟨k.val - 1, by omega⟩) →
        (v.val ≤ 2 ∧ k.val = 0) ∨ (2 < v.val ∧ k.val + 2 = v.val) := by
      intro k hk hkt
      rw [hmem] at hk
      rcases hkt with rfl | hnot
      · left; exact ⟨hk.2, rfl⟩
      · rw [hmem] at hnot
        dsimp only at hnot
        have hk0 : k.val ≠ 0 := fun h0 => hnot (by simp only [h0, Nat.zero_sub]; omega)
        right; omega
    have h1 := htop i hi hi_top
    have h2 := htop j hj hj_top
    ext; omega

private theorem path3Unif10_treewidth : path3Unif10.treewidth = 2 := by
  refine le_antisymm ?_ ?_
  · let D : path3Unif10.BagDecomposition (Fin 8) :=
      Hypergraph.BagDecomposition.ofSimpleGraph path3Unif10Rooted.toTreeDecomposition
    have hD : D.width ≤ 2 := by
      rw [Hypergraph.BagDecomposition.width_ofSimpleGraph,
        RootedTreeDecomposition.width_toTreeDecomposition, RootedTreeDecomposition.width_le_iff]
      intro i
      change (path3Unif10.edge i).card ≤ 3
      calc (path3Unif10.edge i).card
          ≤ ({⟨i.val + 1, by omega⟩, ⟨i.val + 2, by omega⟩} : Finset (Fin 10)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({⟨i.val + 2, by omega⟩} : Finset (Fin 10)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    exact (Hypergraph.treewidth_le_width D).trans hD
  · have hr := path3Unif10.rank_sub_one_le_treewidth
    have hrank : 3 ≤ path3Unif10.rank := by
      have h0 : (path3Unif10.edge 0).card ≤ path3Unif10.rank :=
        Finset.le_sup (f := fun e => (path3Unif10.edge e).card) (Finset.mem_univ 0)
      have hc0 : (path3Unif10.edge 0).card = 3 := by decide
      omega
    omega

/-- Nontrivial two-sided balanced separator on `path3Unif10` (`tw = 2`, `n = 10`): `S.card ≤ 3`
and `3 * A.card ≤ 20, 3 * B.card ≤ 20` deductively force `A.Nonempty ∧ B.Nonempty`
(`10 - 3 - 6 = 1`), ruling out the trivial `B = ∅` witness available at `n ≤ 9`. -/
example : ∃ (S A B : Finset (Fin 10)),
    S.card ≤ 3 ∧ Disjoint A S ∧ Disjoint B S ∧ Disjoint A B ∧
    A ∪ B = Finset.univ \ S ∧ 3 * A.card ≤ 20 ∧ 3 * B.card ≤ 20 ∧
    A.Nonempty ∧ B.Nonempty ∧
    ∀ e : Fin 8, path3Unif10.edge e ⊆ A ∪ S ∨ path3Unif10.edge e ⊆ B ∪ S := by
  have htw : path3Unif10.treewidth = 2 := path3Unif10_treewidth
  obtain ⟨S, A, B, hS, hAS, hBS, hAB, hun, hA, hB, hedge⟩ :=
    exists_balanced_treewidth_separator path3Unif10 (fun _ => 1)
  have hA' : 3 * A.card ≤ 20 := by simpa using hA
  have hB' : 3 * B.card ≤ 20 := by simpa using hB
  have hcard := card_add_card_add_sep hAB hun
  simp only [Fintype.card_fin] at hcard
  exact ⟨S, A, B, by omega, hAS, hBS, hAB, hun, hA', hB',
    Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), hedge⟩

/-- `(n + 1)`-vertex path hypergraph with `n` binary edges `{i, i + 1}`. -/
private def path2Hypergraph (n : ℕ) : Hypergraph (Fin (n + 1)) (Fin n) where
  edge i := {i.castSucc, i.succ}

private def path2Rooted (n : ℕ) :
    (path2Hypergraph (n + 1)).primalGraph.RootedTreeDecomposition n where
  parent i := ⟨i.val - 1, by omega⟩
  parent_zero := by ext; simp
  parent_lt i hi := by
    change i.val - 1 < i.val
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    omega
  bag := (path2Hypergraph (n + 1)).edge
  exists_mem_bag v := by
    by_cases hv : v.val ≤ n
    · exact ⟨⟨v.val, by omega⟩, by simp [path2Hypergraph, Fin.ext_iff]⟩
    · refine ⟨⟨n, by omega⟩, ?_⟩
      simp only [path2Hypergraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_succ]
      right; omega
  exists_adj_mem_bag u v huv := by
    obtain ⟨_, e, hu, hv⟩ := huv
    exact ⟨e, hu, hv⟩
  top_unique v i j hi hi_top hj hj_top := by
    have hmem : ∀ k : Fin (n + 1),
        v ∈ (path2Hypergraph (n + 1)).edge k ↔ v.val = k.val ∨ v.val = k.val + 1 := by
      intro k
      simp only [path2Hypergraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ]
    have htop : ∀ k : Fin (n + 1), v ∈ (path2Hypergraph (n + 1)).edge k →
        (k = 0 ∨ v ∉ (path2Hypergraph (n + 1)).edge ⟨k.val - 1, by omega⟩) →
        (v.val = 0 ∧ k.val = 0) ∨ (0 < v.val ∧ k.val + 1 = v.val) := by
      intro k hk hkt
      rw [hmem] at hk
      rcases hkt with rfl | hnot
      · rcases hk with h0 | h1
        · exact Or.inl ⟨h0, rfl⟩
        · exact Or.inr ⟨by simp [h1], by simp [h1]⟩
      · rw [hmem] at hnot
        dsimp only at hnot
        have hk0 : k.val ≠ 0 := fun h0 => hnot (by simp only [h0, Nat.zero_sub] at hk ⊢; exact hk)
        simp only [not_or] at hnot
        omega
    have h1 := htop i hi hi_top
    have h2 := htop j hj hj_top
    ext; omega

private theorem path2Hypergraph_treewidth_eq_one (n : ℕ) :
    (path2Hypergraph (n + 1)).treewidth = 1 := by
  refine le_antisymm ?_ ?_
  · let D : (path2Hypergraph (n + 1)).BagDecomposition (Fin (n + 1)) :=
      Hypergraph.BagDecomposition.ofSimpleGraph (path2Rooted n).toTreeDecomposition
    have hD : D.width ≤ 1 := by
      rw [Hypergraph.BagDecomposition.width_ofSimpleGraph,
        RootedTreeDecomposition.width_toTreeDecomposition, RootedTreeDecomposition.width_le_iff]
      intro i
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact (Hypergraph.treewidth_le_width D).trans hD
  · have hr := (path2Hypergraph (n + 1)).rank_sub_one_le_treewidth
    have h0 : ((path2Hypergraph (n + 1)).edge 0).card ≤ (path2Hypergraph (n + 1)).rank :=
      Finset.le_sup (f := fun e => ((path2Hypergraph (n + 1)).edge e).card) (Finset.mem_univ 0)
    have hc0 : ((path2Hypergraph (n + 1)).edge 0).card = 2 := by
      rw [path2Hypergraph, Finset.card_pair]
      intro heq
      have := congrArg Fin.val heq
      simp at this
    omega

example : (path2Hypergraph 6).treewidth = 1 := path2Hypergraph_treewidth_eq_one 5

/-- Nontrivial two-sided balanced separator on the 7-vertex path (`tw = 1`): `S.card ≤ 2` and
`3 * A.card ≤ 14, 3 * B.card ≤ 14` deductively force `A.Nonempty ∧ B.Nonempty` (`7 - 2 - 4 = 1`),
ruling out the trivial `B = ∅` witness available at `n ≤ 6`. -/
example : ∃ (S A B : Finset (Fin 7)),
    S.card ≤ 2 ∧ Disjoint A S ∧ Disjoint B S ∧ Disjoint A B ∧
    A ∪ B = Finset.univ \ S ∧ 3 * A.card ≤ 14 ∧ 3 * B.card ≤ 14 ∧
    A.Nonempty ∧ B.Nonempty ∧
    ∀ e : Fin 6, (path2Hypergraph 6).edge e ⊆ A ∪ S ∨ (path2Hypergraph 6).edge e ⊆ B ∪ S := by
  have htw : (path2Hypergraph 6).treewidth = 1 := path2Hypergraph_treewidth_eq_one 5
  obtain ⟨S, A, B, hS, hAS, hBS, hAB, hun, hA, hB, hedge⟩ :=
    exists_balanced_treewidth_separator (path2Hypergraph 6) (fun _ => 1)
  have hA' : 3 * A.card ≤ 14 := by simpa using hA
  have hB' : 3 * B.card ≤ 14 := by simpa using hB
  have hcard := card_add_card_add_sep hAB hun
  simp only [Fintype.card_fin] at hcard
  exact ⟨S, A, B, by omega, hAS, hBS, hAB, hun, hA', hB',
    Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), hedge⟩

/-- Refutation at `n = 7, tw = 1`: no arbitrary hypergraph containing the full vertex set as an
edge admits a size-`≤ 2` balanced separator on `Fin 7`. -/
example : ¬∃ (S A B : Finset (Fin 7)),
    S.card ≤ 2 ∧ Disjoint A S ∧ Disjoint B S ∧ Disjoint A B ∧
    A ∪ B = Finset.univ \ S ∧ 3 * A.card ≤ 14 ∧ 3 * B.card ≤ 14 ∧
    ((Finset.univ : Finset (Fin 7)) ⊆ A ∪ S ∨ (Finset.univ : Finset (Fin 7)) ⊆ B ∪ S) := by
  rintro ⟨S, A, B, hS, hAS, hBS, hAB, hun, hA, hB, hcov⟩
  have hcard := card_add_card_add_sep hAB hun
  simp only [Fintype.card_fin] at hcard
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  rcases hcov with h | h
  · rcases Finset.mem_union.mp (h (Finset.mem_univ b)) with hbA | hbS
    · exact Finset.disjoint_left.mp hAB hbA hb
    · exact Finset.disjoint_left.mp hBS hb hbS
  · rcases Finset.mem_union.mp (h (Finset.mem_univ a)) with haB | haS
    · exact Finset.disjoint_left.mp hAB ha haB
    · exact Finset.disjoint_left.mp hAS ha haS

/-- Eleven-vertex three-branch tree hypergraph (`tw = 1`) around central edge `{0, 1}`, with
branches `{0, 2, 3, 4}`, `{0, 5, 6, 7}`, and `{1, 8, 9, 10}`. Deleting bag `0 = {0, 1}` leaves
three disconnected components `{2, 3, 4}`, `{5, 6, 7}`, `{8, 9, 10}` of size `3` each. -/
private def tripod11Hypergraph : Hypergraph (Fin 11) (Fin 10) where
  edge := ![{0, 1}, {0, 2}, {2, 3}, {3, 4}, {0, 5}, {5, 6}, {6, 7}, {1, 8}, {8, 9}, {9, 10}]

private def tripod11Rooted : tripod11Hypergraph.primalGraph.RootedTreeDecomposition 9 where
  parent := ![0, 0, 1, 2, 0, 4, 5, 0, 7, 8]
  parent_zero := by decide
  parent_lt := by decide
  bag := tripod11Hypergraph.edge
  exists_mem_bag := by decide
  exists_adj_mem_bag u v huv := by
    obtain ⟨_, e, hu, hv⟩ := huv
    exact ⟨e, hu, hv⟩
  top_unique := by decide

private def tripod11Part3 : Fin 11 → Fin 3 := ![0, 1, 0, 0, 0, 1, 1, 1, 2, 2, 2]

/-- Nontrivial three-side instantiation of `bagUnion_kWay_cutRank_le` on `tripod11Hypergraph` with
`Q = {0}` (`bag 0 = {0, 1}`): every part of `tripod11Part3` has size `≥ 3` and complement size
`≥ 7`, so `kWayMatrixCutRankMax ≤ 2 < 3 ≤ min(|S|, |V \ S|)` cannot hold for arbitrary matrices. -/
example :
    (∀ c : Fin 3, 3 ≤ (part tripod11Part3 c).card ∧
      3 ≤ (Finset.univ \ part tripod11Part3 c).card) ∧
    kWayMatrixCutRankMax (tripod11Hypergraph.cooccurrenceMatrix (ZMod 2)) tripod11Part3 ≤ 2 := by
  refine ⟨by decide, ?_⟩
  let D : tripod11Hypergraph.BagDecomposition (Fin 10) :=
    Hypergraph.BagDecomposition.ofSimpleGraph tripod11Rooted.toTreeDecomposition
  let branch : Fin 10 → Fin 3 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 2]
  have hstep_aux : ∀ x y : Fin 10, x ≠ 0 → y ≠ 0 →
      (x ≠ 0 ∧ tripod11Rooted.parent x = y ∨ y ≠ 0 ∧ tripod11Rooted.parent y = x) →
        branch x = branch y := by decide
  have hstep : ∀ x y : ↥(({0} : Finset (Fin 10)) : Set (Fin 10))ᶜ,
      (D.tree.induce (({0} : Finset (Fin 10)) : Set (Fin 10))ᶜ).Adj x y →
        branch x.val = branch y.val := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hadj
    have hp : (parentTree tripod11Rooted.parent).Adj x y := by
      simpa [D, Hypergraph.BagDecomposition.ofSimpleGraph] using hadj
    rw [parentTree_adj tripod11Rooted.parent_lt] at hp
    exact hstep_aux x y (by simpa using hx) (by simpa using hy) hp
  have hreach_eq : ∀ x y : ↥(({0} : Finset (Fin 10)) : Set (Fin 10))ᶜ,
      (D.tree.induce (({0} : Finset (Fin 10)) : Set (Fin 10))ᶜ).Reachable x y →
        branch x.val = branch y.val := by
    rintro x y ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
  have hbag_eq : ∀ t : Fin 10, t ≠ 0 → ∀ v ∈ tripod11Hypergraph.edge t,
      v ∉ tripod11Hypergraph.edge 0 → tripod11Part3 v = branch t := by
    decide
  have hbag : D.bag = tripod11Hypergraph.edge := by
    simp [D, Hypergraph.BagDecomposition.ofSimpleGraph, tripod11Rooted]
  have hconst :
      ∀ C : (D.tree.induce (({0} : Finset (Fin 10)) : Set (Fin 10))ᶜ).ConnectedComponent,
        ∀ u ∈ compVerts D {0} C, ∀ v ∈ compVerts D {0} C,
          tripod11Part3 u = tripod11Part3 v := by
    intro C u hu v hv
    obtain ⟨huB, ⟨tu, htu_ne⟩, htuC, hutu⟩ := (mem_compVerts_iff D {0} C).mp hu
    obtain ⟨hvB, ⟨tv, htv_ne⟩, htvC, hvtv⟩ := (mem_compVerts_iff D {0} C).mp hv
    rw [hbag] at huB hvB hutu hvtv
    have hu0 : u ∉ tripod11Hypergraph.edge 0 := by simpa using huB
    have hv0 : v ∉ tripod11Hypergraph.edge 0 := by simpa using hvB
    have htu_ne' : tu ≠ 0 := by simpa using htu_ne
    have htv_ne' : tv ≠ 0 := by simpa using htv_ne
    have hreach := SimpleGraph.ConnectedComponent.exact (htuC.trans htvC.symm)
    rw [hbag_eq tu htu_ne' u hutu hu0, hbag_eq tv htv_ne' v hvtv hv0]
    exact hreach_eq ⟨tu, htu_ne⟩ ⟨tv, htv_ne⟩ hreach
  have hres := (bagUnion_kWay_cutRank_le D {0} tripod11Part3 hconst).2
    (tripod11Hypergraph.cooccurrenceMatrix (ZMod 2))
    (tripod11Hypergraph.cooccurrenceMatrix_supportedOn (ZMod 2))
  have hcardB : (({0} : Finset (Fin 10)).biUnion D.bag).card ≤ 2 := by
    rw [hbag]
    decide
  exact hres.1.trans hcardB

/-- Refutation over `ZMod 2`: arbitrary `11 × 11` matrices do not satisfy
`kWayMatrixCutRankMax M tripod11Part3 ≤ 2`. -/
example : ∃ M : Matrix (Fin 11) (Fin 11) (ZMod 2), ¬(kWayMatrixCutRankMax M tripod11Part3 ≤ 2) := by
  let M : Matrix (Fin 11) (Fin 11) (ZMod 2) :=
    Matrix.of fun i j => if i.val + 5 = j.val then 1 else 0
  refine ⟨M, ?_⟩
  have hge : 3 ≤ M.cutRank {v | tripod11Part3 v = 0} :=
    blockRank_ge_of_rows M {v | tripod11Part3 v = 0} {v | tripod11Part3 v = 0}ᶜ
      (fun i : Fin 3 =>
        let v : Fin 11 := ![0, 2, 3] i
        ⟨v, by fin_cases i <;> decide⟩) fun c hc i => by
        let w : Fin 11 := ![5, 7, 8] i
        have h := hc ⟨w, by fin_cases i <;> decide⟩
        fin_cases i <;> simpa [Fin.sum_univ_three, M, w] using h
  have hle : M.cutRank {v | tripod11Part3 v = 0} ≤ kWayMatrixCutRankMax M tripod11Part3 :=
    Finset.le_sup (f := fun c : Fin 3 => M.cutRank {v | tripod11Part3 v = c}) (Finset.mem_univ 0)
  omega

/-- Dyadic `2^2`-way partition of the 25-vertex path (`tw = 1`, `t = 2`): `B.card ≤ 6` and
`9 * (part π c \ B).card ≤ 100` (so `(part π c \ B).card ≤ 11`) deductively force:
- two vertices outside `B` in different parts (`|V \ B| ≥ 19 > 11`, ruling out constant `π` and
  the complete graph `K_25`), and
- a part `c` with `min(|part π c|, |V \ part π c|) ≥ 7 > 6 ≥ B.card` (since `25 > 4 * 6` and
  `|part π c| ≤ 11 + 6 = 17`), so the cut-rank ceiling `≤ B.card` is strictly tighter than
  matrix dimension bounds. -/
example : ∃ (B : Finset (Fin 25)) (π : Fin 25 → Fin 4),
    B.card ≤ 6 ∧
    (∀ c : Fin 4, 9 * (part π c \ B).card ≤ 100) ∧
    (∃ u v : Fin 25, u ∉ B ∧ v ∉ B ∧ π u ≠ π v) ∧
    (∃ c : Fin 4, 7 ≤ (part π c).card ∧ 7 ≤ (Finset.univ \ part π c).card) ∧
    (∀ e : Fin 24, Crosses (path2Hypergraph 24) π e →
      ¬Disjoint ((path2Hypergraph 24).edge e) B) ∧
    kWayMatrixCutRankMax ((path2Hypergraph 24).cooccurrenceMatrix (ZMod 2)) π ≤ B.card := by
  have htw : (path2Hypergraph 24).treewidth = 1 := path2Hypergraph_treewidth_eq_one 23
  obtain ⟨B, π, hB, hw, hcr, hM⟩ :=
    exists_dyadic_balanced_treewidth_partition (path2Hypergraph 24) (fun _ => 1) 2
  have hB' : B.card ≤ 6 := by omega
  have hw' : ∀ c : Fin 4, 9 * (part π c \ B).card ≤ 100 := fun c => by simpa using hw c
  have hdiff : (Finset.univ \ B).card + B.card = 25 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B), Finset.card_univ,
      Fintype.card_fin]
  have hsplit : ∃ u v : Fin 25, u ∉ B ∧ v ∉ B ∧ π u ≠ π v := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ B).card)
    have huB : u ∉ B := (Finset.mem_sdiff.mp hu).2
    by_contra hconst
    push Not at hconst
    have hsub : Finset.univ \ B ⊆ part π (π u) \ B := fun v hv => by
      have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
      exact Finset.mem_sdiff.mpr ⟨(mem_part π (π u) v).mpr (hconst u v huB hvB).symm, hvB⟩
    have hle := Finset.card_le_card hsub
    have hwu := hw' (π u)
    omega
  have hbig : ∃ c : Fin 4, 7 ≤ (part π c).card ∧ 7 ≤ (Finset.univ \ part π c).card := by
    have hsum : ∑ c : Fin 4, (part π c).card = 25 := by
      simpa [part] using Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (Fin 25))) (t := (Finset.univ : Finset (Fin 4))) (g := π)
    have hex : ∃ c : Fin 4, 7 ≤ (part π c).card := by
      by_contra hle6
      push Not at hle6
      have hsum_le : ∑ c : Fin 4, (part π c).card ≤ ∑ _c : Fin 4, 6 :=
        Finset.sum_le_sum fun c _ => by have := hle6 c; omega
      simp at hsum_le
      omega
    obtain ⟨c, hc⟩ := hex
    have hsub : part π c ⊆ (part π c \ B) ∪ B := fun v hv => by
      by_cases hvB : v ∈ B
      · exact Finset.mem_union_right _ hvB
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)
    have hle_union : (part π c).card ≤ (part π c \ B).card + B.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcompl : (Finset.univ \ part π c).card + (part π c).card = 25 := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
    have hwc := hw' c
    exact ⟨c, hc, by omega⟩
  exact ⟨B, π, hB', hw', hsplit, hbig, hcr,
    hM ((path2Hypergraph 24).cooccurrenceMatrix (ZMod 2))
      ((path2Hypergraph 24).cooccurrenceMatrix_supportedOn (ZMod 2))⟩

/-- Refutation at `n = 25, tw = 1, t = 2`: the complete 2-uniform hypergraph on `Fin 25` admits
no dyadic separator `(B, π)` with `B.card ≤ 6` and `9 * (part π c \ B).card ≤ 100`. -/
example : ¬∃ (B : Finset (Fin 25)) (π : Fin 25 → Fin 4),
    B.card ≤ 6 ∧
    (∀ c : Fin 4, 9 * (part π c \ B).card ≤ 100) ∧
    (∀ u v : Fin 25, π u ≠ π v → ¬Disjoint ({u, v} : Finset (Fin 25)) B) := by
  rintro ⟨B, π, hB, hw, hcr⟩
  have hdiff : (Finset.univ \ B).card + B.card = 25 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B), Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ B).card)
  have huB : u ∉ B := (Finset.mem_sdiff.mp hu).2
  have hsub : Finset.univ \ B ⊆ part π (π u) \ B := fun v hv => by
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
    refine Finset.mem_sdiff.mpr ⟨(mem_part π (π u) v).mpr ?_, hvB⟩
    by_contra hne
    exact hcr u v (Ne.symm hne) (Finset.disjoint_left.mpr fun w hwuv => by
      rcases Finset.mem_insert.mp hwuv with rfl | hwv
      · exact huB
      · exact Finset.mem_singleton.mp hwv ▸ hvB)
  have hle := Finset.card_le_card hsub
  have hwu := hw (π u)
  omega

end CslibFrontierTests.Foundations.Combinatorics.HypergraphMultiCut
