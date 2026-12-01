/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.GarsiaWachs
meta import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.GarsiaWachs

/-!
# Tests for Optimal Alphabetic Binary Trees and Pure-List Garsia–Wachs

Executable `#guard` boundary, separation, and non-trivial multi-skip witnesses exercising:

1. Boundary inputs: empty list, single leaf, two leaves, zero weights, duplicate symbols, and the
   tie-breaking boundary `[2, 2, 1, 1]` where `≥` reinsertion is essential for Phase 2.
2. Strict separation from unconstrained Huffman coding on `[1, 2, 1]` (alphabetic cost `7`)
   alongside the symmetric tie `[2, 1, 2]` (cost `8`).
3. Non-trivial five-leaf Garsia–Wachs witnesses (`[8, 7, 1, 2, 6]` where reinsertion skips multiple
   elements, and `[5, 2, 1, 4, 6]` where Phase 1 permutes leaves out of alphabetic order before
   Phase 2 restores `[0, 1, 2, 3, 4]`).
4. Negative witness for `buildFromDepths` on a non-realizable depth list.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.AlphabeticTrees

open Cslib.Algorithms.Lean.Huffman

/-! ## 1. Boundary inputs: 0 leaves, 1 leaf, 2 leaves, zero weights, duplicates, tie-breaking -/

#guard garsiaWachs (id : ℕ → ℕ) [] == none

#guard buildFromDepths ([] : List (ℕ × ℕ)) == none

#guard garsiaWachs (id : ℕ → ℕ) [42] == some (.leaf 42)

#guard garsiaWachs (id : ℕ → ℕ) [3, 5] == some (.branch (.leaf 3) (.leaf 5))

#guard (CodeTree.branch (.leaf (3 : ℕ)) (.leaf 5)).weightedPathLength id == 8

-- Zero-weight leaves: `[0, 0, 5]` has optimal alphabetic cost `5`.
#guard
  garsiaWachs (id : ℕ → ℕ) [0, 0, 5] ==
    some (.branch (.branch (.leaf 0) (.leaf 0)) (.leaf 5))

-- Duplicate symbols in `xs`: `['a', 'b', 'a']` preserves duplicate leaves in order.
private meta def wDup : Char → ℕ
  | 'a' => 1
  | 'b' => 2
  | _ => 0

#guard
  garsiaWachs wDup ['a', 'b', 'a'] ==
    some (.branch (.branch (.leaf 'a') (.leaf 'b')) (.leaf 'a'))

-- Tie-breaking witness `[2, 2, 1, 1]`: `≥` reinsertion yields realizable depths `[2, 2, 2, 2]`
-- and optimal cost `12` (whereas strict `>` reinsertion yields non-realizable `[2, 1, 3, 3]`).
#guard
  gwDepths (id : ℕ → ℕ) [2, 2, 1, 1] == some [(2, 2), (2, 2), (1, 2), (1, 2)]

#guard
  garsiaWachs (id : ℕ → ℕ) [2, 2, 1, 1] ==
    some (.branch (.branch (.leaf 2) (.leaf 2)) (.branch (.leaf 1) (.leaf 1)))

#guard buildFromDepths [(2, 2), (2, 1), (1, 3), (1, 3)] == none

/-! ## 2. Strict Huffman separation (`[1, 2, 1]`) and symmetric tie (`[2, 1, 2]`) -/

private meta def wSep : ℕ → ℕ := fun i => [1, 2, 1].getD i 0

#guard
  garsiaWachs wSep (List.range 3) ==
    some (.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2))

#guard
  (CodeTree.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)).weightedPathLength wSep == 7

private meta def wTie : ℕ → ℕ := fun i => [2, 1, 2].getD i 0

-- Unlike `[1, 2, 1]`, weights `[2, 1, 2]` achieve cost `8` for both alphabetic and Huffman trees.
#guard
  garsiaWachs wTie (List.range 3) ==
    some (.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2))

#guard
  (CodeTree.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)).weightedPathLength wTie == 8

/-! ## 3. Non-trivial 5-leaf Garsia–Wachs witnesses -/

private meta def wMultiSkip : ℕ → ℕ := fun i => [8, 7, 1, 2, 6].getD i 0

private meta def tMultiSkip : CodeTree ℕ :=
  .branch (.branch (.leaf 0) (.leaf 1))
    (.branch (.branch (.leaf 2) (.leaf 3)) (.leaf 4))

-- On `[8, 7, 1, 2, 6]`, reinsertion skips multiple elements (`9` skips both `7` and `8` to the
-- front), yielding depths `[2, 2, 3, 3, 2]` and optimal alphabetic cost `51`.
#guard
  gwDepths wMultiSkip (List.range 5) ==
    some [(0, 2), (1, 2), (2, 3), (3, 3), (4, 2)]

#guard garsiaWachs wMultiSkip (List.range 5) == some tMultiSkip

#guard tMultiSkip.weightedPathLength wMultiSkip == 51

private meta def wReorder : ℕ → ℕ := fun i => [5, 2, 1, 4, 6].getD i 0

private meta def tReorder : CodeTree ℕ :=
  .branch (.branch (.leaf 0) (.branch (.leaf 1) (.leaf 2)))
    (.branch (.leaf 3) (.leaf 4))

-- On `[5, 2, 1, 4, 6]`, Phase 1 builds a tree whose leaves are genuinely out of alphabetic order
-- (`[0, 1, 2, 3, 4]` is permuted), while Phase 2 reconstructs `tReorder` with exact leaves
-- `[0, 1, 2, 3, 4]`, depths `[2, 3, 3, 2, 2]`, and optimal cost `39`.
#guard
  (gwPhase1 ((List.range 5).mapIdx fun i a =>
    (⟨.leaf i, wReorder a⟩ : WeightedTree ℕ ℕ))).map CodeTree.leaves != some (List.range 5)

#guard
  gwDepths wReorder (List.range 5) ==
    some [(0, 2), (1, 3), (2, 3), (3, 2), (4, 2)]

#guard garsiaWachs wReorder (List.range 5) == some tReorder

#guard tReorder.weightedPathLength wReorder == 39

end CslibFrontierTests.AlphabeticTrees
