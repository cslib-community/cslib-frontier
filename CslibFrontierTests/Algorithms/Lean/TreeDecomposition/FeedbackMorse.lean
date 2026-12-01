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

private def child (v : Fin 4) : EdgeNiceTree (Fin 4) :=
  .forgetVertex v <|
    .introduceVertex v <|
      .introduceEdge 1 0 <|
        .introduceVertex 1 <|
          .introduceVertex 0 .leaf

private def sharedBackwardArcJoinTree : EdgeNiceTree (Fin 4) :=
  .join (child 2) (child 3)

private theorem child_valid {v : Fin 4} (hv : v ∉ sharedBag) : (child v).Valid := by
  have hv0 : v ≠ 0 := fun h => hv (by simp [sharedBag, h])
  have hv1 : v ≠ 1 := fun h => hv (by simp [sharedBag, h])
  simp only [child, EdgeNiceTree.valid_forgetVertex_iff, EdgeNiceTree.valid_introduceVertex_iff,
    EdgeNiceTree.valid_introduceEdge_iff, EdgeNiceTree.valid_leaf,
    EdgeNiceTree.bag_introduceVertex, EdgeNiceTree.bag_introduceEdge, EdgeNiceTree.bag_leaf,
    EdgeNiceTree.subtreeVerts_introduceVertex, EdgeNiceTree.subtreeVerts_introduceEdge,
    EdgeNiceTree.subtreeVerts_leaf, EdgeNiceTree.processedGraph_introduceVertex,
    EdgeNiceTree.processedGraph_leaf]
  simp [hv0, hv1]

private theorem sharedBackwardArcJoinTree_valid : sharedBackwardArcJoinTree.Valid := by
  rw [sharedBackwardArcJoinTree, EdgeNiceTree.valid_join_iff]
  refine ⟨?_, ?_, ?_, child_valid (by decide), child_valid (by decide)⟩
  · decide
  · decide
  · intro u _ v _
    simp [child]

private theorem isVertexOrder_sharedBag :
    IsVertexOrder sharedBackwardArcJoinTree.bag ([0, 1] : List (Fin 4)) := by
  refine ⟨by decide, fun x => ?_⟩
  simp [sharedBackwardArcJoinTree, child]
  omega

private theorem bagInternalMatched_shared :
    bagInternalMatched (child 2).processedGraph (child 2).bag ([0, 1] : List (Fin 4)) =
      sharedBag := by
  ext x
  unfold bagInternalMatched
  simp only [Finset.mem_filter, sharedBag, child, EdgeNiceTree.bag_forgetVertex,
    EdgeNiceTree.bag_introduceVertex, EdgeNiceTree.bag_introduceEdge, EdgeNiceTree.bag_leaf,
    EdgeNiceTree.processedGraph_forgetVertex, EdgeNiceTree.processedGraph_introduceVertex,
    EdgeNiceTree.processedGraph_introduceEdge, EdgeNiceTree.processedGraph_leaf,
    bot_sup_eq, EdgeNiceTree.singleArc_adj]
  fin_cases x <;> simp

private theorem dpTable_child {v : Fin 4} (hv : v ∉ sharedBag) (ω : Fin 4 → ℝ) :
    dpTable ω (child v) [0, 1] sharedBag = ((ω v : ℝ) : WithTop ℝ) := by
  have hv0 : v ≠ 0 := fun h => hv (by simp [sharedBag, h])
  have hv1 : v ≠ 1 := fun h => hv (by simp [sharedBag, h])
  have hchild : ∀ i ∈ Finset.range 3,
      min (dpTable ω (.introduceVertex v (.introduceEdge 1 0
            (.introduceVertex 1 (.introduceVertex 0 .leaf))))
            (([0, 1] : List (Fin 4)).insertIdx i v) sharedBag + (ω v : WithTop ℝ))
          (dpTable ω (.introduceVertex v (.introduceEdge 1 0
            (.introduceVertex 1 (.introduceVertex 0 .leaf))))
            (([0, 1] : List (Fin 4)).insertIdx i v) (insert v sharedBag)) =
        ((ω v : ℝ) : WithTop ℝ) := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [Finset.mem_range] at hi
      omega
    rcases hi' with rfl | rfl | rfl <;>
      simp [dpTable, dpIntroVertex, dpIntroEdge, dpLeaf, sharedBag, hv0, hv1, hv0.symm, hv1.symm]
  unfold child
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
    Finset.inf_singleton, Finset.union_empty,
    dpTable_child (show (2 : Fin 4) ∉ sharedBag by decide),
    dpTable_child (show (3 : Fin 4) ∉ sharedBag by decide)]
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
