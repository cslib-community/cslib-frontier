/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Algorithms.Lean.TreeDecomposition.FeedbackMorse.Algorithm

/-!
# Ordinary-Import Regression Tests for Feedback Morse DP

Exercises `dpTable_eq_rfmoOpt` on a valid `EdgeNiceTree` join node with a nonempty common bag
`{0, 1}`, a shared backward arc `(1, 0)` present in both children, and forgotten vertices `2` and
`3` outside the common bag.
-/

namespace CslibFrontierTests.Algorithms.Lean.TreeDecomposition.FeedbackMorse

open Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse

private abbrev sharedBag : Finset (Fin 4) := {0, 1}

private def leftChild : EdgeNiceTree (Fin 4) :=
  .forgetVertex 2 <|
    .introduceVertex 2 <|
      .introduceEdge 1 0 <|
        .introduceVertex 1 <|
          .introduceVertex 0 .leaf

private def rightChild : EdgeNiceTree (Fin 4) :=
  .forgetVertex 3 <|
    .introduceVertex 3 <|
      .introduceEdge 1 0 <|
        .introduceVertex 1 <|
          .introduceVertex 0 .leaf

private def sharedBackwardArcJoinTree : EdgeNiceTree (Fin 4) :=
  .join leftChild rightChild

private theorem leftChild_valid : leftChild.Valid := by
  simp only [leftChild, EdgeNiceTree.valid_forgetVertex_iff, EdgeNiceTree.valid_introduceVertex_iff,
    EdgeNiceTree.valid_introduceEdge_iff, EdgeNiceTree.valid_leaf,
    EdgeNiceTree.bag_introduceVertex, EdgeNiceTree.bag_introduceEdge, EdgeNiceTree.bag_leaf,
    EdgeNiceTree.subtreeVerts_introduceVertex, EdgeNiceTree.subtreeVerts_introduceEdge,
    EdgeNiceTree.subtreeVerts_leaf, EdgeNiceTree.processedGraph_introduceVertex,
    EdgeNiceTree.processedGraph_leaf]
  decide

private theorem rightChild_valid : rightChild.Valid := by
  simp only [rightChild, EdgeNiceTree.valid_forgetVertex_iff,
    EdgeNiceTree.valid_introduceVertex_iff, EdgeNiceTree.valid_introduceEdge_iff,
    EdgeNiceTree.valid_leaf, EdgeNiceTree.bag_introduceVertex, EdgeNiceTree.bag_introduceEdge,
    EdgeNiceTree.bag_leaf, EdgeNiceTree.subtreeVerts_introduceVertex,
    EdgeNiceTree.subtreeVerts_introduceEdge, EdgeNiceTree.subtreeVerts_leaf,
    EdgeNiceTree.processedGraph_introduceVertex, EdgeNiceTree.processedGraph_leaf]
  decide

private theorem sharedBackwardArcJoinTree_valid : sharedBackwardArcJoinTree.Valid := by
  rw [sharedBackwardArcJoinTree, EdgeNiceTree.valid_join_iff]
  refine ⟨?_, ?_, ?_, leftChild_valid, rightChild_valid⟩
  · decide
  · decide
  · intro u _ v _
    simp [leftChild, rightChild]

private theorem isVertexOrder_sharedBag :
    IsVertexOrder sharedBackwardArcJoinTree.bag ([0, 1] : List (Fin 4)) := by
  refine ⟨by decide, fun x => ?_⟩
  simp [sharedBackwardArcJoinTree, leftChild]
  omega

private theorem bagInternalMatched_shared :
    bagInternalMatched leftChild.processedGraph leftChild.bag ([0, 1] : List (Fin 4)) =
      sharedBag := by
  ext x
  unfold bagInternalMatched
  simp only [Finset.mem_filter, sharedBag, leftChild, EdgeNiceTree.bag_forgetVertex,
    EdgeNiceTree.bag_introduceVertex, EdgeNiceTree.bag_introduceEdge, EdgeNiceTree.bag_leaf,
    EdgeNiceTree.processedGraph_forgetVertex, EdgeNiceTree.processedGraph_introduceVertex,
    EdgeNiceTree.processedGraph_introduceEdge, EdgeNiceTree.processedGraph_leaf,
    bot_sup_eq, EdgeNiceTree.singleArc_adj]
  fin_cases x <;> simp

private theorem dpTable_leftChild (ω : Fin 4 → ℝ) :
    dpTable ω leftChild [0, 1] sharedBag = ((ω 2 : ℝ) : WithTop ℝ) := by
  have hchild : ∀ i ∈ Finset.range 3,
      min (dpTable ω (.introduceVertex 2 (.introduceEdge 1 0
            (.introduceVertex 1 (.introduceVertex 0 .leaf))))
            (([0, 1] : List (Fin 4)).insertIdx i 2) sharedBag + (ω 2 : WithTop ℝ))
          (dpTable ω (.introduceVertex 2 (.introduceEdge 1 0
            (.introduceVertex 1 (.introduceVertex 0 .leaf))))
            (([0, 1] : List (Fin 4)).insertIdx i 2) (insert 2 sharedBag)) =
        ((ω 2 : ℝ) : WithTop ℝ) := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [Finset.mem_range] at hi
      omega
    rcases hi' with rfl | rfl | rfl <;>
      simp [dpTable, dpIntroVertex, dpIntroEdge, dpLeaf, sharedBag]
  unfold leftChild
  rw [dpTable, dpForgetVertex]
  change (Finset.range 3).inf _ = _
  rw [Finset.inf_congr rfl hchild]
  exact le_antisymm (Finset.inf_le (show 0 ∈ Finset.range 3 by decide))
    (Finset.le_inf fun _ _ => le_rfl)

private theorem dpTable_rightChild (ω : Fin 4 → ℝ) :
    dpTable ω rightChild [0, 1] sharedBag = ((ω 3 : ℝ) : WithTop ℝ) := by
  have hchild : ∀ i ∈ Finset.range 3,
      min (dpTable ω (.introduceVertex 3 (.introduceEdge 1 0
            (.introduceVertex 1 (.introduceVertex 0 .leaf))))
            (([0, 1] : List (Fin 4)).insertIdx i 3) sharedBag + (ω 3 : WithTop ℝ))
          (dpTable ω (.introduceVertex 3 (.introduceEdge 1 0
            (.introduceVertex 1 (.introduceVertex 0 .leaf))))
            (([0, 1] : List (Fin 4)).insertIdx i 3) (insert 3 sharedBag)) =
        ((ω 3 : ℝ) : WithTop ℝ) := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [Finset.mem_range] at hi
      omega
    rcases hi' with rfl | rfl | rfl <;>
      simp [dpTable, dpIntroVertex, dpIntroEdge, dpLeaf, sharedBag]
  unfold rightChild
  rw [dpTable, dpForgetVertex]
  change (Finset.range 3).inf _ = _
  rw [Finset.inf_congr rfl hchild]
  exact le_antisymm (Finset.inf_le (show 0 ∈ Finset.range 3 by decide))
    (Finset.le_inf fun _ _ => le_rfl)

/-- At a join node with nonempty common bag `{0, 1}` and shared backward arc `(1, 0)`,
`dpTable_eq_rfmoOpt` charges only the forgotten vertices `2` and `3` outside the common bag. -/
theorem rfmoOpt_sharedBackwardArcJoinTree_eq (ω : Fin 4 → ℝ) :
    rfmoOpt sharedBackwardArcJoinTree.subtreeVerts sharedBackwardArcJoinTree.processedGraph ω
      sharedBackwardArcJoinTree.bag [0, 1] sharedBag = ((ω 2 + ω 3 : ℝ) : WithTop ℝ) := by
  have hU : sharedBag ⊆ sharedBackwardArcJoinTree.bag := by decide
  rw [← dpTable_eq_rfmoOpt ω sharedBackwardArcJoinTree_valid isVertexOrder_sharedBag hU]
  simp only [sharedBackwardArcJoinTree, dpTable, dpJoin, bagInternalMatched_shared,
    subset_rfl, ↓reduceIte, sdiff_self, Finset.bot_eq_empty, Finset.powerset_empty,
    Finset.inf_singleton, Finset.union_empty, dpTable_leftChild, dpTable_rightChild]
  norm_cast

/-- Omitting the shared backward arc's endpoints from the boundary mask yields `⊤`. -/
theorem rfmoOpt_sharedBackwardArcJoinTree_empty (ω : Fin 4 → ℝ) :
    rfmoOpt sharedBackwardArcJoinTree.subtreeVerts sharedBackwardArcJoinTree.processedGraph ω
      sharedBackwardArcJoinTree.bag [0, 1] ∅ = ⊤ := by
  rw [← dpTable_eq_rfmoOpt ω sharedBackwardArcJoinTree_valid isVertexOrder_sharedBag
    (Finset.empty_subset _)]
  simp only [sharedBackwardArcJoinTree, dpTable, dpJoin, bagInternalMatched_shared,
    sharedBag]
  have hne : ¬ ({0, 1} : Finset (Fin 4)) ⊆ ∅ := by decide
  simp [hne]

end CslibFrontierTests.Algorithms.Lean.TreeDecomposition.FeedbackMorse
