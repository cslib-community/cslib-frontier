/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Pebbling.ReversiblePath
import CslibFrontier.Computability.Pebbling.ReversiblePathReachable

/-!
# Concrete boundary and reachability tests for reversible path pebbling

Tests Bennett's strategy, black-vs-reversible step separation, exact reversible and persistent
pebbling thresholds, and Li–Tromp–Vitányi reachable/unreachable configuration boundaries.
-/

namespace CslibFrontierTests.ReversiblePebbling

open Cslib Cslib.Pebbling

example : bennettMoves 0 1 = [.place 0, .place 1, .remove 0] := rfl
example : bennettMoves 0 2 =
    [.place 0, .place 1, .remove 0, .place 2, .place 3, .remove 2, .place 0, .remove 1,
      .remove 0] := rfl

-- Removing a pebble whose predecessor is unpebbled is a black step but not a reversible step.
example : BlackStep pathDigraph {1} (.remove 1) ∅ ∧ ¬ RevStep pathDigraph {1} (.remove 1) ∅ :=
  ⟨by simpa using BlackStep.remove (G := pathDigraph) (C := {1}) (v := 1), fun h => by
    have := h.forall_adj_of_mem_iff (x := 1) (by simp) 0 (by simp)
    simp at this⟩

-- Threshold boundaries for reversible and persistent reversible pebbling.
example : ReversiblePebblable pathDigraph 3 6 ∧ ¬ ReversiblePebblable pathDigraph 3 7 ∧
    PersistentReversiblePebblable pathDigraph 3 3 ∧
    ¬ PersistentReversiblePebblable pathDigraph 3 4 ∧
    ¬ PersistentReversiblePebblable pathDigraph 2 3 := by
  simp only [reversiblePebblable_pathDigraph_iff, persistentReversiblePebblable_pathDigraph_iff]
  decide

-- Reachable vs unreachable configurations under the Li–Tromp–Vitányi greedy test.
example :
    (∃ ms, (reversiblePebbleGame pathDigraph 3).MTr ∅ ms {3, 5, 6}) ∧
    (¬ ∃ ms, (reversiblePebbleGame pathDigraph 3).MTr ∅ ms {3, 6}) ∧
    (¬ ∃ ms, (reversiblePebbleGame pathDigraph 2).MTr ∅ ms {0, 2}) ∧
    (∃ ms, (reversiblePebbleGame pathDigraph 2).MTr ∅ ms {1, 2}) ∧
    (¬ ∃ ms, (reversiblePebbleGame pathDigraph 3).MTr ∅ ms {0, 4}) ∧
    (∃ ms, (reversiblePebbleGame pathDigraph 3).MTr ∅ ms {3, 4}) ∧
    (∃ ms, (reversiblePebbleGame pathDigraph 4).MTr ∅ ms {7, 11, 13, 14}) ∧
    (¬ ∃ ms, (reversiblePebbleGame pathDigraph 4).MTr ∅ ms {7, 11, 13, 15}) ∧
    (¬ ∃ ms, (reversiblePebbleGame pathDigraph 3).MTr ∅ ms {0, 1, 2, 3}) := by
  simp only [exists_reversiblePebbleGame_pathDigraph_mTr_iff]
  decide

example : pathGreedySolvable 3 3 {3, 5, 6} = true ∧
    pathGreedySolvable 3 2 {3, 6} = false := by decide

-- Concrete `IsPathRemovalNumbering` instance on `{3, 5, 6}` with three pebbles.
example : IsPathRemovalNumbering 3 {3, 5, 6}
    (fun x => if x = 6 then 0 else if x = 5 then 1 else 2) where
  injOn := by decide
  le := by decide
  lt := by decide
  near := by decide

end CslibFrontierTests.ReversiblePebbling
