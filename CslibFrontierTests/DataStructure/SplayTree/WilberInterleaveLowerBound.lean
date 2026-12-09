/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.DataStructure.SplayTree.WilberInterleaveLowerBound

/-!
# Regression Witnesses and Axiom Guards for `WilberInterleaveLowerBound`

Concrete binder-free witnesses exercising the public API of
`CslibFrontier.DataStructure.SplayTree.WilberInterleaveLowerBound`:
1. Exact kernel evaluation of `bitReverseNat`, `bitRevSeq`, `dyadicRefBST`, `interleaveBound`,
   `staticBSTCost`, and `regionAlternations` on small instances (`k = 1, 2, 3`).
2. Explicit multi-step rotation trace witnessing `IsValidDynBSTStep` and `IsValidDynBSTExec`
   and instantiating `interleaveBound_le_two_mul_dynBSTCost`.
3. Concrete instantiations of `bitRevSeq_exact_interleave_and_optStatic` and
   `dynBST_bitRev_lower_bound_and_range_linear` (including the strict separation `127 < 130` at
   `k = 6`).
4. Strictly zero-`Real` / zero-`Complex` guards (`assert_not_exists Real`,
   `assert_not_exists Complex`) and `#print axioms` guards on every exported `public theorem`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.DataStructure.SplayTree.WilberInterleaveLowerBound

open Cslib.DataStructure.SearchTree (elements Ordered)
open Cslib.DataStructure.SplayTree

-- Concrete evaluations of bit-reversal and dyadic reference tree quantities.
example : bitRevSeq 3 = [0, 4, 2, 6, 1, 5, 3, 7] := by decide

example : regionAlternations ({0, 1} : Finset ℕ) ({2, 3} : Finset ℕ) [0, 2, 1, 3] = 3 := by
  decide

example :
    interleaveBound (dyadicRefBST 0 1) (bitRevSeq 1) = 1 ∧
    interleaveBound (dyadicRefBST 0 2) (bitRevSeq 2) = 4 ∧
    interleaveBound (dyadicRefBST 0 3) (bitRevSeq 3) = 13 := by
  decide

example :
    staticBSTCost (dyadicRefBST 0 3) (bitRevSeq 3) = 21 ∧
    staticBSTCost (dyadicRefBST 0 3) (List.range 8) = 21 := by
  decide

-- Non-vacuous explicit rotation execution exercising `interleaveBound_le_two_mul_dynBSTCost`.
example :
    let P : BinaryTree ℕ := .node 1 (.node 0 .nil .nil) .nil
    let t₀ : BinaryTree ℕ := .node 1 (.node 0 .nil .nil) .nil
    let t₁ : BinaryTree ℕ := .node 0 .nil (.node 1 .nil .nil)
    let U₁ : Finset ℕ := {0, 1}
    let U₂ : Finset ℕ := {0, 1}
    IsValidDynBSTStep t₀ t₁ U₁ 0 ∧
    IsValidDynBSTStep t₁ t₀ U₂ 1 ∧
    IsValidDynBSTExec t₀ [0, 1] [U₁, U₂] ∧
    interleaveBound P [0, 1] ≤ 2 * ([U₁, U₂].map Finset.card).sum ∧
    interleaveBound P [0, 1] ≤ staticBSTCost P [0, 1] := by
  let P : BinaryTree ℕ := .node 1 (.node 0 .nil .nil) .nil
  let t₀ : BinaryTree ℕ := .node 1 (.node 0 .nil .nil) .nil
  let t₁ : BinaryTree ℕ := .node 0 .nil (.node 1 .nil .nil)
  let U₁ : Finset ℕ := {0, 1}
  let U₂ : Finset ℕ := {0, 1}
  have hord₀ : Ordered t₀ := by
    refine ⟨⟨trivial, trivial, ?_, ?_⟩, trivial, ?_, ?_⟩ <;> decide
  have hord₁ : Ordered t₁ := by
    refine ⟨trivial, ⟨trivial, trivial, ?_, ?_⟩, ?_, ?_⟩ <;> decide
  have helEq : elements t₁ = elements t₀ := by decide
  have hrc₀ : IsRootClosed U₁ t₀ := by
    refine ⟨fun _ => ⟨⟨fun _ => ⟨trivial, trivial⟩, ?_⟩, trivial⟩, ?_⟩ <;> decide
  have hrc₁ : IsRootClosed U₁ t₁ := by
    refine ⟨fun _ => ⟨trivial, ⟨fun _ => ⟨trivial, trivial⟩, ?_⟩⟩, ?_⟩ <;> decide
  have hstep₁ : IsValidDynBSTStep t₀ t₁ U₁ 0 :=
    ⟨hord₀, hord₁, helEq, by decide, by decide, hrc₀, hrc₁, by decide⟩
  have hstep₂ : IsValidDynBSTStep t₁ t₀ U₂ 1 :=
    ⟨hord₁, hord₀, helEq.symm, by decide, by decide, hrc₁, hrc₀, by decide⟩
  have hexec : IsValidDynBSTExec t₀ [0, 1] [U₁, U₂] :=
    IsValidDynBSTExec.cons hstep₁ (IsValidDynBSTExec.cons hstep₂ (IsValidDynBSTExec.nil hord₀))
  have hlb := interleaveBound_le_two_mul_dynBSTCost (P := P) hord₀ rfl hexec
  exact ⟨hstep₁, hstep₂, hexec, hlb.1, hlb.2⟩

-- Concrete instantiation of `bitRevSeq_exact_interleave_and_optStatic` at `k = 3`.
example :
    Ordered (dyadicRefBST 0 3) ∧
    elements (dyadicRefBST 0 3) = Finset.range 8 ∧
    interleaveBound (dyadicRefBST 0 3) (bitRevSeq 3) = 13 ∧
    optStaticBSTCost (Finset.range 8) (bitRevSeq 3) = 21 ∧
    optStaticBSTCost (Finset.range 8) (List.range 8) = 21 := by
  have h := bitRevSeq_exact_interleave_and_optStatic (k := 3) (by decide)
  exact h

-- Concrete instantiation of `dynBST_bitRev_lower_bound_and_range_linear` at `k = 3` and `k = 6`
-- (witnessing strict separation `127 < 130` at `k = 6`).
example :
    (∀ (t₀ : BinaryTree ℕ) (Us : List (Finset ℕ)),
      elements t₀ = Finset.range 8 → IsValidDynBSTExec t₀ (bitRevSeq 3) Us →
      6 ≤ (Us.map Finset.card).sum) ∧
    (∃ (t₀ : BinaryTree ℕ) (Us : List (Finset ℕ)),
      elements t₀ = Finset.range 8 ∧ IsValidDynBSTExec t₀ (List.range 8) Us ∧
      (Us.map Finset.card).sum = 15) := by
  exact dynBST_bitRev_lower_bound_and_range_linear (k := 3) (by decide)

example :
    (∀ (t₀ : BinaryTree ℕ) (Us : List (Finset ℕ)),
      elements t₀ = Finset.range 64 → IsValidDynBSTExec t₀ (bitRevSeq 6) Us →
      130 ≤ (Us.map Finset.card).sum) ∧
    (∃ (t₀ : BinaryTree ℕ) (Us : List (Finset ℕ)),
      elements t₀ = Finset.range 64 ∧ IsValidDynBSTExec t₀ (List.range 64) Us ∧
      (Us.map Finset.card).sum = 127) := by
  exact dynBST_bitRev_lower_bound_and_range_linear (k := 6) (by decide)

/--
info: 'Cslib.DataStructure.SplayTree.interleaveBound_le_two_mul_dynBSTCost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.DataStructure.SplayTree.interleaveBound_le_two_mul_dynBSTCost

/--
info: 'Cslib.DataStructure.SplayTree.bitRevSeq_exact_interleave_and_optStatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.DataStructure.SplayTree.bitRevSeq_exact_interleave_and_optStatic

/--
info: 'Cslib.DataStructure.SplayTree.dynBST_bitRev_lower_bound_and_range_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.DataStructure.SplayTree.dynBST_bitRev_lower_bound_and_range_linear

end CslibFrontierTests.DataStructure.SplayTree.WilberInterleaveLowerBound
