/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreePartition.TreewidthBound
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds

/-!
# Tests for the maximum-degree / treewidth upper bound on tree-partition-width

Client tests for `CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreePartition.TreewidthBound`:

* empty-graph (`Fin 0`) and edgeless-graph (`Fin (n + 1)`) boundary witnesses checking exact
  evaluation of the `max 1 ...` branch (`treePartitionWidth = 0` and `treePartitionWidth = 1`);
* complete-graph `K_{n + 2}` witnesses exercising both `1 ≤ maxDegree` bilinear bounds (including
  the `K_2` tree boundary `treewidth = 1`);
* cycle-graph `C_{n + 3}` witness obtaining a uniform constant bound `treePartitionWidth ≤ 48`
  independent of `n`;
* direct tree-decomposition witness applying `treePartitionWidth_le_of_treeDecomposition` to
  `TreeDecomposition.singleBag` on `K_3`.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.TreePartition.TreewidthBound

open _root_.SimpleGraph

/-- Empty graph `Fin 0` satisfies the unrestricted `max 1 ...` bound with exact width `0`. -/
theorem emptyGraph_treePartitionWidth_bound :
    (⊥ : SimpleGraph (Fin 0)).treePartitionWidth = 0 ∧
      (⊥ : SimpleGraph (Fin 0)).treePartitionWidth ≤
        max 1 (8 * (⊥ : SimpleGraph (Fin 0)).maxDegree *
          ((⊥ : SimpleGraph (Fin 0)).treewidth + 1)) :=
  ⟨treePartitionWidth_eq_zero_iff.mpr inferInstance,
    treePartitionWidth_le_max_one_eight_mul_maxDegree_mul_treewidth_add_one _⟩

/-- Nonempty edgeless graphs achieve exact equality `treePartitionWidth = 1` with the `max 1 ...`
branch (`maxDegree = 0` simplifies the right-hand side to `1`). -/
theorem edgeless_treePartitionWidth_eq_one (n : ℕ) :
    (⊥ : SimpleGraph (Fin (n + 1))).treePartitionWidth = 1 :=
  le_antisymm
    (by
      simpa using treePartitionWidth_le_max_one_eight_mul_maxDegree_mul_treewidth_add_one
        (⊥ : SimpleGraph (Fin (n + 1))))
    treePartitionWidth_pos

/-- Complete graph `K_{n + 2}` has `maxDegree = n + 1 ≥ 1`; both bilinear upper bounds apply from
`1 ≤ maxDegree` alone (deriving `1 ≤ treewidth` internally, including the `K_2` tree case). -/
theorem completeGraph_treePartitionWidth_bounds (n : ℕ) :
    (⊤ : SimpleGraph (Fin (n + 2))).treePartitionWidth ≤
        8 * (⊤ : SimpleGraph (Fin (n + 2))).maxDegree *
          ((⊤ : SimpleGraph (Fin (n + 2))).treewidth + 1) ∧
      (⊤ : SimpleGraph (Fin (n + 2))).treePartitionWidth ≤
        16 * (⊤ : SimpleGraph (Fin (n + 2))).maxDegree *
          (⊤ : SimpleGraph (Fin (n + 2))).treewidth := by
  have hdeg : 1 ≤ (⊤ : SimpleGraph (Fin (n + 2))).maxDegree := by
    have h0 : (⊤ : SimpleGraph (Fin (n + 2))).degree 0 = n + 1 := by simp
    exact (by omega : 1 ≤ (⊤ : SimpleGraph (Fin (n + 2))).degree 0).trans (degree_le_maxDegree _ 0)
  exact ⟨treePartitionWidth_le_eight_mul_maxDegree_mul_treewidth_add_one _ hdeg,
    treePartitionWidth_le_sixteen_mul_maxDegree_mul_treewidth _ hdeg⟩

/-- Cycle graphs `C_{n + 3}` have `treewidth = 2` and `maxDegree ≤ 2`, giving a uniform constant
bound `treePartitionWidth ≤ 48` independent of `n`. -/
theorem cycleGraph_treePartitionWidth_le_48 (n : ℕ) :
    (cycleGraph (n + 3)).treePartitionWidth ≤ 48 := by
  classical
  have htw : (cycleGraph (n + 3)).treewidth = 2 := treewidth_cycleGraph n
  have hdeg : (cycleGraph (n + 3)).maxDegree ≤ 2 :=
    (cycleGraph (n + 3)).maxDegree_le_of_forall_degree_le 2 fun v => by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_le_card (t := {v + 1, v - 1}) fun w hw => ?_).trans
        Finset.card_le_two
      rcases cycleGraph_adj.mp ((mem_neighborFinset _ v w).mp hw) with h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by rw [← h, sub_sub_cancel]))
      · exact (eq_add_of_sub_eq' h).symm ▸ (add_comm 1 v ▸ Finset.mem_insert_self _ _)
  calc (cycleGraph (n + 3)).treePartitionWidth
      ≤ max 1 (8 * (cycleGraph (n + 3)).maxDegree * ((cycleGraph (n + 3)).treewidth + 1)) :=
        treePartitionWidth_le_max_one_eight_mul_maxDegree_mul_treewidth_add_one _
    _ ≤ max 1 (8 * 2 * (2 + 1)) := by
        rw [htw]
        exact max_le_max_left 1 (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left 8 hdeg))
    _ = 48 := by decide

/-- Direct witness for `treePartitionWidth_le_of_treeDecomposition` on `K_3` via a single-bag
tree decomposition (`width = 2`, degree bound `Δ = 2`, giving `treePartitionWidth ≤ 48`). -/
theorem completeThree_singleBag_bound :
    (⊤ : SimpleGraph (Fin 3)).treePartitionWidth ≤ 48 := by
  have h := treePartitionWidth_le_of_treeDecomposition
    (TreeDecomposition.singleBag (⊤ : SimpleGraph (Fin 3))) (Δ := 2)
    (fun v => by simp) (by decide)
  simpa [TreeDecomposition.width_singleBag] using h

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.TreePartition.TreewidthBound
