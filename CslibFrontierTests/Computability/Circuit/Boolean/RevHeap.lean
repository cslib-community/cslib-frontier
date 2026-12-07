/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.RevHeap

/-!
# Tests for reverse-heap indexing (`revHeapNode`)

Concrete evaluations and boundary checks for `revHeapNode` and its indexing lemmas on small
complete binary trees.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.RevHeap

open Cslib.Circuits.Boolean.UniformTC

-- Concrete node indices for a 3-level tree (`2 ^ 3 = 8` leaves, indices `0..14`).
example : revHeapNode 3 0 0 = 0 := rfl
example : revHeapNode 3 0 7 = 7 := rfl
example : revHeapNode 3 1 0 = 8 := rfl
example : revHeapNode 3 1 3 = 11 := rfl
example : revHeapNode 3 2 0 = 12 := rfl
example : revHeapNode 3 2 1 = 13 := rfl
example : revHeapNode 3 3 0 = 14 := rfl

-- Boundary at `r = 0` (single leaf at index `0`).
example : revHeapNode 0 0 0 = 0 := by
  simpa only [Nat.pow_zero] using revHeapNode_top_eq 0

-- Concrete checks of the bound, top, lower-bound, and child-index lemmas.
example (q : ℕ) : revHeapNode 4 0 q = q := revHeapNode_zero 4 q
example : revHeapNode 3 1 2 + 1 = revHeapNode 3 1 3 := revHeapNode_add_one 3 1 2
example : revHeapNode 3 2 1 < 2 * 2 ^ 3 - 1 := revHeapNode_lt (by decide) (by decide)
example : revHeapNode 3 3 0 = 2 ^ 3 + (2 ^ 3 - 2) := revHeapNode_top (by decide)
example : 2 ^ 3 ≤ revHeapNode 3 2 1 := revHeapNode_succ_ge (r := 3) (lvl := 1) (by decide)
example : revHeapNode 3 2 1 - 2 ^ 3 < 2 ^ 3 - 1 :=
  revHeapNode_succ_sub_lt (by decide) (by decide) (by decide)
example : 2 * (revHeapNode 3 2 1 - 2 ^ 3) = revHeapNode 3 1 (2 * 1) :=
  two_mul_revHeapNode_succ_sub (r := 3) (lvl := 1) (by decide)

-- Right-child index recurrence derived from `two_mul_revHeapNode_succ_sub` and
-- `revHeapNode_add_one`.
example (r lvl q : ℕ) (hlvl : lvl + 1 ≤ r) :
    2 * (revHeapNode r (lvl + 1) q - 2 ^ r) + 1 = revHeapNode r lvl (2 * q + 1) := by
  rw [two_mul_revHeapNode_succ_sub hlvl, revHeapNode_add_one]

end CslibFrontierTests.Computability.Circuit.Boolean.RevHeap
