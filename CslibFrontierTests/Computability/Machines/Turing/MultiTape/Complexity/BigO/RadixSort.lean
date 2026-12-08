/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort

/-!
# Tests for `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort`

Module-boundary checks for bit-vector radix sort, mask enumeration, even/odd deinterleaving,
streaming count emission, and batched gather.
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

example : streamEvens [10, 11, 12, 13, 14] = [10, 12, 14] := by decide

example : odds [10, 11, 12, 13, 14] = [11, 13] := by decide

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

example :
    ∃ d, ComputableInO allMasks encNat (encList encBits)
      (fun n => 2 ^ n * (n + 1) ^ d) (fun n => 2 ^ n * (n + 1) ^ d) :=
  computableInO_allMasks

end CslibFrontierTests.RadixSort
