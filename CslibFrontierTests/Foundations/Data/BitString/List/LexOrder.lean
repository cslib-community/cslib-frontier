/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of CslibFrontier.Foundations.Data.BitString.List.LexOrder)

public import CslibFrontier.Foundations.Data.BitString.List.LexOrder

/-! # Unit tests for `Cslib.BitString.LexOrder` -/

namespace CslibFrontierTests.BitString.List.LexOrder

open Cslib.BitString Cslib.BitString.LexOrder

-- 1. Concatenation and leading-bit identities on concrete words.
example : binaryValue ([true, false] ++ [true, true]) = 2 * 2 ^ 2 + 3 := by
  rw [binaryValue_append]
  decide

example : binaryValue (true :: [false, true]) = 1 * 2 ^ 2 + 1 := by
  rw [binaryValue_cons]
  decide

-- 2. Trailing `true` bits reach the top of the prefix block; all-`false` words decode to `0`.
example : binaryValue ([true, false] ++ List.replicate 3 true) + 1 = 3 * 2 ^ 3 := by
  rw [binaryValue_append_replicate_true]
  decide

example : binaryValue (List.replicate 4 false) = 0 := by
  rw [binaryValue_replicate_false]

-- 3. Fixed-width re-encoding preserves leading `false` bits.
example : binaryWord 4 (binaryValue [false, true, false, true]) = [false, true, false, true] :=
  binaryWord_binaryValue [false, true, false, true]

-- 4. Equal-length strict and non-strict numeric order agree with lexicographic order.
example : [false, true, true] < [true, false, false] :=
  (binaryValue_lt_iff_lt (x := [false, true, true]) (y := [true, false, false]) rfl).mp (by decide)

example : ¬ ([true, false, false] < [false, true, true]) := fun h =>
  absurd ((binaryValue_lt_iff_lt (x := [true, false, false]) (y := [false, true, true]) rfl).mpr h)
    (by decide)

example : [false, true] ≤ [false, true] ∧ [false, true] ≤ [true, false] :=
  ⟨(binaryValue_le_iff_le (x := [false, true]) (y := [false, true]) rfl).mp (by decide),
    (binaryValue_le_iff_le (x := [false, true]) (y := [true, false]) rfl).mp (by decide)⟩

example : ¬ ([true, false] ≤ [false, true]) := fun h =>
  absurd ((binaryValue_le_iff_le (x := [true, false]) (y := [false, true]) rfl).mpr h) (by decide)

-- 5. Prefix membership matches the dyadic value interval.
example : [true, false] <+: [true, false, true] :=
  (isPrefix_iff_binaryValue (by decide)).mpr (by decide)

example : ¬ ([true, true] <+: [true, false, true]) := fun h =>
  absurd ((isPrefix_iff_binaryValue (by decide)).mp h) (by decide)

-- 6. Fixed-width predecessor preserves length, decrements nonzero values, and clamps zero.
example : predWord [true, false, false] = [false, true, true] := by
  decide

example : predWord [false, false, false] = [false, false, false] := by
  decide

example : (predWord [true, false, false]).length = 3 :=
  length_predWord [true, false, false]

example : binaryValue (predWord [true, false, false]) = 3 := by
  simp only [binaryValue_predWord]
  decide

example : binaryValue (predWord [false, false, false]) = 0 := by
  simp only [binaryValue_predWord]
  decide

end CslibFrontierTests.BitString.List.LexOrder
