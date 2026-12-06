/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Computability.Streaming.MisraGries.Merge

/-!
# Mergeable Misra–Gries clients

These examples exercise weighted cancellation, the zero-counter boundary, different merge-tree
shapes, and merging sequential summaries that were built with different counter budgets.
-/

public section

namespace CslibFrontierTests.MisraGriesMerge

open Cslib.Streaming Cslib.Streaming.MisraGries

-- Weights 3, 2, and 1 require two cancellation rounds to fit in a single counter.
example : compress 1 ({0, 0, 0, 1, 1, 2} : Multiset ℕ) = {0} := by
  decide

example : compress 0 ({0, 0, 1} : Multiset ℕ) = 0 := by
  decide

example : compress 2 (0 : Multiset ℕ) = 0 := by
  decide

-- Below the capacity, repeated weights are retained exactly.
example : compress 2 ({0, 0, 0, 1, 1} : Multiset ℕ) = {0, 0, 0, 1, 1} := by
  decide

-- Merge outputs need not be associative: the theorem preserves the error guarantee.
example :
    merge 1 (merge 1 ({0} : Multiset ℕ) {1}) {2} ≠
      merge 1 {0} (merge 1 {1} {2}) := by
  decide

/-- Nine weighted items distributed across three batches; item zero occurs five times. -/
private def weightedBatches : FreeMagma (Multiset ℕ) :=
  .mul (.mul (.of {0, 0, 1}) (.of {0, 0, 2})) (.of {3, 3, 0})

-- The heavy-hitter theorem applies after compression at the leaves and both internal merges.
example : 0 ∈ mergeTree 1 weightedBatches :=
  mem_mergeTree_of_card_lt_mul_count (by decide)

example : mergeTree 1 weightedBatches = {0} := by
  decide

-- Existing sequential summaries can be merged directly, with a smaller output budget.
example (s₁ s₂ : List ℕ) :
    IsSummary 2 (merge 2 ((misraGries 4).state s₁) ((misraGries 3).state s₂))
      ((s₁ : Multiset ℕ) + (s₂ : Multiset ℕ)) :=
  (isSummary_state (k := 4) s₁).merge (isSummary_state (k := 3) s₂) (by decide) (by decide)

end CslibFrontierTests.MisraGriesMerge
