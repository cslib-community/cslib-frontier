/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.GarsiaWachs

/-!
# Tests for Optimal Alphabetic Binary Trees and the Garsia–Wachs Algorithm

Kernel-checked boundary, separation, and non-trivial multi-skip witnesses (using no
`native_decide`) exercising:

1. Boundary inputs: empty list, single leaf, two leaves, zero weights, duplicate symbols, and the
   tie-breaking boundary `[2, 2, 1, 1]` where `≥` reinsertion is essential for Phase 2.
2. Strict separation from unconstrained Huffman coding on `[1, 2, 1]` (cost `6 < 7`) alongside the
   symmetric tie `[2, 1, 2]` (cost `8` for both).
3. Non-trivial five-leaf Garsia–Wachs witnesses (`[8, 7, 1, 2, 6]` where reinsertion skips multiple
   elements, and `[5, 2, 1, 4, 6]` where Phase 1 permutes leaves out of alphabetic order before
   Phase 2 restores `[0, 1, 2, 3, 4]`), checking exact agreement with `OptimalBST.optCost`,
   Phase 2 linear step count `2 * n - 1`, and Phase 1 merge/comparison bounds.
4. Negative witness for `buildFromDepths` on a non-realizable depth list.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AlphabeticTrees

open Cslib.Algorithms.Lean.Huffman
open Cslib.Algorithms.Lean.OptimalBST

/-! ## 1. Boundary inputs: 0 leaves, 1 leaf, 2 leaves, zero weights, duplicates, tie-breaking -/

example : garsiaWachs (id : ℕ → ℕ) [] = none := rfl

example : buildFromDepths ([] : List (ℕ × ℕ)) = none := rfl

example : garsiaWachs (id : ℕ → ℕ) [42] = some (.leaf 42) := rfl

example : buildStackSteps [(42, 0)] = 1 := rfl

example : gwPhase1Merges ([⟨.leaf 0, (42 : ℕ)⟩] : List (WeightedTree ℕ ℕ)) = 0 :=
  gwPhase1Merges_eq (List.cons_ne_nil _ _)

example : garsiaWachs (id : ℕ → ℕ) [3, 5] = some (.branch (.leaf 3) (.leaf 5)) := rfl

example : (CodeTree.branch (.leaf (3 : ℕ)) (.leaf 5)).weightedPathLength id = 8 := by decide

example : buildStackSteps [(3, 1), (5, 1)] = 3 := rfl

example :
    gwPhase1Merges ([⟨.leaf 0, (3 : ℕ)⟩, ⟨.leaf 1, 5⟩] : List (WeightedTree ℕ ℕ)) = 1 :=
  gwPhase1Merges_eq (List.cons_ne_nil _ _)

example :
    gwPhase1Comparisons ([⟨.leaf 0, (3 : ℕ)⟩, ⟨.leaf 1, 5⟩] : List (WeightedTree ℕ ℕ)) ≤ 0 :=
  gwPhase1Comparisons_le _

/-- Zero-weight leaves: `[0, 0, 5]` has optimal alphabetic cost `5`. -/
example :
    garsiaWachs (id : ℕ → ℕ) [0, 0, 5] =
      some (.branch (.branch (.leaf 0) (.leaf 0)) (.leaf 5)) := rfl

example :
    IsAlphabeticOptimal (id : ℕ → ℕ) [0, 0, 5]
      (.branch (.branch (.leaf 0) (.leaf 0)) (.leaf 5)) :=
  isAlphabeticOptimal_garsiaWachs rfl (fun _ _ => Nat.zero_le _)

/-- Duplicate symbols in `xs`: `['a', 'b', 'a']` preserves duplicate leaves in order. -/
private def wDup : Char → ℕ
  | 'a' => 1
  | 'b' => 2
  | _ => 0

example :
    garsiaWachs wDup ['a', 'b', 'a'] =
      some (.branch (.branch (.leaf 'a') (.leaf 'b')) (.leaf 'a')) := rfl

example :
    IsAlphabeticOptimal wDup ['a', 'b', 'a']
      (.branch (.branch (.leaf 'a') (.leaf 'b')) (.leaf 'a')) :=
  isAlphabeticOptimal_garsiaWachs rfl (fun _ _ => Nat.zero_le _)

/-- Tie-breaking witness `[2, 2, 1, 1]`: `≥` reinsertion yields realizable depths `[2, 2, 2, 2]`
and optimal cost `12` (whereas strict `>` reinsertion would produce the non-realizable depth list
`[2, 1, 3, 3]`). -/
example :
    gwDepths (id : ℕ → ℕ) [2, 2, 1, 1] = some [(2, 2), (2, 2), (1, 2), (1, 2)] := rfl

example :
    garsiaWachs (id : ℕ → ℕ) [2, 2, 1, 1] =
      some (.branch (.branch (.leaf 2) (.leaf 2)) (.branch (.leaf 1) (.leaf 1))) := rfl

example : buildFromDepths [(2, 2), (2, 1), (1, 3), (1, 3)] = none := rfl

/-! ## 2. Strict Huffman separation (`[1, 2, 1]`) and symmetric tie (`[2, 1, 2]`) -/

private def wSep : ℕ → ℕ := fun i => [1, 2, 1].getD i 0

example :
    garsiaWachs wSep (List.range 3) =
      some (.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)) := rfl

example :
    (CodeTree.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)).weightedPathLength wSep = 7 := by
  decide

/-- Optimal unconstrained Huffman tree on `[1, 2, 1]` has strictly smaller cost (`≤ 6`) than every
alphabetic tree (`≥ 7`). -/
example :
    let w : Fin 3 → ℕ := ![1, 2, 1]
    ∃ tH : CodeTree (Fin 3),
      huffman w [0, 1, 2] = some tH ∧
      tH.weightedPathLength w ≤ 6 ∧
      ∀ tA : CodeTree (Fin 3), tA.leaves = [0, 1, 2] →
        tH.weightedPathLength w < tA.weightedPathLength w :=
  exists_huffman_strictly_lt_alphabetic

private def wTie : ℕ → ℕ := fun i => [2, 1, 2].getD i 0

/-- Unlike `[1, 2, 1]`, weights `[2, 1, 2]` do not separate Huffman from alphabetic coding: both
achieve exact cost `8`. -/
example :
    garsiaWachs wTie (List.range 3) =
      some (.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)) ∧
    (CodeTree.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)).weightedPathLength wTie = 8 :=
  ⟨rfl, by decide⟩

example : optCost (knuthWeight (fun _ => 0) wTie) 0 2 = 8 := by
  have h := weightedPathLength_garsiaWachs_eq_optCost wTie 2 (fun _ _ => Nat.zero_le _)
  obtain ⟨t, hgw, hcost⟩ := h
  have ht : t = .branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2) := by
    have h1 : garsiaWachs wTie (List.range 3) =
        some (.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)) := rfl
    rw [h1, Option.some.injEq] at hgw
    exact hgw.symm
  rw [← hcost, ht]
  decide

/-! ## 3. Non-trivial 5-leaf Garsia–Wachs witnesses and `OptimalBST.optCost` agreement -/

private def wMultiSkip : ℕ → ℕ := fun i => [8, 7, 1, 2, 6].getD i 0

private def tMultiSkip : CodeTree ℕ :=
  .branch (.branch (.leaf 0) (.leaf 1))
    (.branch (.branch (.leaf 2) (.leaf 3)) (.leaf 4))

/-- On `[8, 7, 1, 2, 6]`, reinsertion skips multiple elements (`9` skips both `7` and `8` to the
front), yielding depths `[2, 2, 3, 3, 2]` and optimal alphabetic cost `51`. -/
example :
    gwDepths wMultiSkip (List.range 5) =
      some [(0, 2), (1, 2), (2, 3), (3, 3), (4, 2)] := rfl

example : garsiaWachs wMultiSkip (List.range 5) = some tMultiSkip := rfl

example : tMultiSkip.weightedPathLength wMultiSkip = 51 := by decide

example : buildStackSteps [(0, 2), (1, 2), (2, 3), (3, 3), (4, 2)] = 9 := rfl

example : IsAlphabeticOptimal wMultiSkip (List.range 5) tMultiSkip :=
  isAlphabeticOptimal_garsiaWachs rfl (fun _ _ => Nat.zero_le _)

example : optCost (knuthWeight (fun _ => 0) wMultiSkip) 0 4 = 51 := by
  obtain ⟨t, hgw, hcost⟩ :=
    weightedPathLength_garsiaWachs_eq_optCost wMultiSkip 4 (fun _ _ => Nat.zero_le _)
  have ht : t = tMultiSkip := by
    have h1 : garsiaWachs wMultiSkip (List.range 5) = some tMultiSkip := rfl
    rw [h1, Option.some.injEq] at hgw
    exact hgw.symm
  rw [← hcost, ht]
  decide

/-- Phase 1 exact merge count (`4`) and comparison bound (`≤ 12`) on `[8, 7, 1, 2, 6]`. -/
example :
    let F := (List.range 5).mapIdx fun i a => (⟨.leaf i, wMultiSkip a⟩ : WeightedTree ℕ ℕ)
    gwPhase1Merges F = 4 ∧ gwPhase1Comparisons F ≤ 12 :=
  ⟨gwPhase1Merges_eq (by decide), gwPhase1Comparisons_le _⟩

private def wReorder : ℕ → ℕ := fun i => [5, 2, 1, 4, 6].getD i 0

private def tReorder : CodeTree ℕ :=
  .branch (.branch (.leaf 0) (.branch (.leaf 1) (.leaf 2)))
    (.branch (.leaf 3) (.leaf 4))

/-- On `[5, 2, 1, 4, 6]`, Phase 1 builds a tree whose leaves are genuinely out of alphabetic order
(`[0, 1, 2, 3, 4]` is permuted), while Phase 2 reconstructs the alphabetic tree `tReorder` with
exact leaves `[0, 1, 2, 3, 4]`, depths `[2, 3, 3, 2, 2]`, and optimal cost `39`. -/
example :
    (gwPhase1 ((List.range 5).mapIdx fun i a =>
      (⟨.leaf i, wReorder a⟩ : WeightedTree ℕ ℕ))).map CodeTree.leaves ≠ some (List.range 5) := by
  decide

example :
    gwDepths wReorder (List.range 5) =
      some [(0, 2), (1, 3), (2, 3), (3, 2), (4, 2)] := rfl

example : garsiaWachs wReorder (List.range 5) = some tReorder := rfl

example : tReorder.weightedPathLength wReorder = 39 := by decide

example : optCost (knuthWeight (fun _ => 0) wReorder) 0 4 = 39 := by
  obtain ⟨t, hgw, hcost⟩ :=
    weightedPathLength_garsiaWachs_eq_optCost wReorder 4 (fun _ _ => Nat.zero_le _)
  have ht : t = tReorder := by
    have h1 : garsiaWachs wReorder (List.range 5) = some tReorder := rfl
    rw [h1, Option.some.injEq] at hgw
    exact hgw.symm
  rw [← hcost, ht]
  decide

end CslibFrontierTests.AlphabeticTrees
