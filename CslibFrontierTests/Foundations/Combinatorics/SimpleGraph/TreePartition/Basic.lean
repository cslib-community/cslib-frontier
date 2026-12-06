/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreePartition.Basic

/-! # Tests for tree partitions and tree-partition-width -/

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.TreePartition.Basic

open _root_.SimpleGraph

-- Empty, infinite, star-tree, and complete-graph tree-partition-width checks.
example : (⊥ : SimpleGraph (Fin 0)).treePartitionWidth = 0 :=
  treePartitionWidth_eq_zero_iff.mpr inferInstance

example : (⊥ : SimpleGraph ℕ).etreePartitionWidth = ⊤ :=
  etreePartitionWidth_eq_top_iff.mpr inferInstance

example : (parentTree (n := 4) fun _ => 0).treePartitionWidth = 1 :=
  (parentTree_isTree fun _ hi => Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)).treePartitionWidth_eq_one

-- K_5 has tree-partition-width 3 and treewidth ≤ 5 = 2 * 3 - 1 (Seese's bound).
-- K_4 has tree-partition-width 2, attaining Seese's bound tw(K_4) = 3 = 2 * 2 - 1.
example : (⊤ : SimpleGraph (Fin 4)).treePartitionWidth = 2 := by
  rw [SimpleGraph.treePartitionWidth_top]
  decide

example : (⊤ : SimpleGraph (Fin 5)).treePartitionWidth = 3 := by
  rw [treePartitionWidth_top, Fintype.card_fin]

example : (⊤ : SimpleGraph (Fin 5)).treewidth ≤ 5 := by
  have h := (⊤ : SimpleGraph (Fin 5)).treewidth_le_two_mul_treePartitionWidth_sub_one
  rw [treePartitionWidth_top, Fintype.card_fin] at h
  exact h

-- K_3 is not acyclic, so its tree-partition-width is strictly greater than 1 (indeed 2).
example : ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic := by
  rw [← treePartitionWidth_le_one_iff, treePartitionWidth_top, Fintype.card_fin]
  decide

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.TreePartition.Basic
