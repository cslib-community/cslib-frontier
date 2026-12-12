/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses

/-!
# Tests for `BigO.RadixSort` and `Complexity.StreamPasses`

Concrete `decide` and boundary checks for bit-vector radix sort, mask enumeration, even/odd
deinterleaving, `pairAdjacent`, streaming count emission, and batched gather.
-/

namespace CslibFrontierTests.RadixSort

open Cslib Turing.MultiTapeTM

example : evalBits 3 [true, false, true] = 5 := by decide

example :
    radixSortLSB 2 [([true, false], "b"), ([false, false], "a"), ([true, false], "b2")] =
      [([false, false], "a"), ([true, false], "b"), ([true, false], "b2")] := by
  decide

example :
    allMasks 2 = [[false, false], [true, false], [false, true], [true, true]] := by
  decide

example : streamEvens ([] : List ℕ) = [] ∧ streamEvens [7] = [7] ∧
    streamEvens [1, 2, 3, 4] = [1, 3] ∧ streamEvens [10, 11, 12, 13, 14] = [10, 12, 14] := by
  decide

example : odds [10, 11, 12, 13, 14] = [11, 13] := by decide

example : pairAdjacent (· + ·) ([] : List ℕ) = [] ∧ pairAdjacent (· + ·) [7] = [] ∧
    pairAdjacent (· + ·) [1, 2, 3, 4] = [3, 7] ∧ pairAdjacent (· + ·) [1, 2, 3, 4, 5] = [3, 7] := by
  decide

example :
    countEmitted 0 [([false], false), ([false], false), ([false], true), ([true], true)] =
      [2, 0] := by
  decide

example :
    gatherByKey 2 99 [(2, 20), (0, 10)] [2, 1, 2, 3] = [20, 99, 20, 99] := by
  rw [gatherByKey_eq 2 99 [(2, 20), (0, 10)] [2, 1, 2, 3] (by decide) (by decide) (by decide)]
  decide

example :
    gatherByIndex 2 99 [10, 20, 30] [2, 3, 0, 2] = [30, 99, 10, 30] := by
  rw [gatherByIndex_eq 2 99 [10, 20, 30] [2, 3, 0, 2] (by decide) (by decide)]
  decide

-- Definitional `@[expose]` reduction and unconditional structural/length laws outside
-- `gatherByKey_eq` hypotheses (duplicate keys, oversized queries, and empty tables).
example :
    gatherByKey 1 99 [(0, 10), (0, 20)] [5, 0] = [99, 20] ∧
    gatherByIndex 1 99 [10, 20, 30] [5, 2] = [99, 30] := by
  decide

example :
    (gatherByKey 1 99 [(0, 10), (0, 20)] [5, 0, 7]).length = 3 ∧
    (gatherByIndex 1 99 [10, 20, 30] [5, 2, 9]).length = 3 ∧
    gatherByKey 0 99 [(5, 1)] [] = [] ∧
    gatherByIndex 0 99 [1, 2, 3] [] = [] ∧
    gatherByKey 0 99 [] [5, 10] = [99, 99] ∧
    gatherByIndex 0 99 [] [5, 10] = [99, 99] :=
  ⟨length_gatherByKey _ _ _ _, length_gatherByIndex _ _ _ _,
    gatherByKey_nil _ _ _, gatherByIndex_nil _ _ _,
    gatherByKey_nil_data _ _ _, gatherByIndex_nil_table _ _ _⟩

end CslibFrontierTests.RadixSort
