/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Order/Disjoint.lean`)

public import CslibFrontier.Init
public import Mathlib.Order.Disjoint

/-!
# Duplicate-freeness of pairwise disjoint lists

A list of pairwise disjoint elements of a partial order with bottom element `⊥` has no duplicates
when `⊥` does not appear in the list.

## Main results

* `List.Pairwise.nodup_of_notMem_bot`: a pairwise disjoint list not containing `⊥` is
  duplicate-free.
-/

public section

namespace List

/-- A list of pairwise disjoint elements not containing `⊥` has no duplicates. -/
theorem Pairwise.nodup_of_notMem_bot {α : Type*} [PartialOrder α] [OrderBot α]
    {l : List α} (hdisj : l.Pairwise _root_.Disjoint) (hbot : ⊥ ∉ l) : l.Nodup :=
  hdisj.imp_of_mem fun ha _ hd => hd.ne fun h => hbot (h ▸ ha)

end List
