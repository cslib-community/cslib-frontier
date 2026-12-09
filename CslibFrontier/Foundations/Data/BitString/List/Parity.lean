/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# XOR parity of Boolean lists and sorted finite sets

Operations and identities for computing the XOR parity of a `List Bool` via `List.foldr`, relating
it to the Boolean-ring sum (`List.sum`), `Cslib.parityOn` on `List.ofFn`, and left-folding XOR over
`Finset.sort`.

## Main definitions

* `Cslib.BitString.WordParity.bitListParity`: XOR parity of a `List Bool` by right-folding
  `Bool.xor` from `false`.

## Main results

* `Cslib.BitString.WordParity.bitListParity_nil`, `Cslib.BitString.WordParity.bitListParity_cons`:
  simplification lemmas for empty and cons Boolean lists.
* `Cslib.BitString.WordParity.bitListParity_eq_sum`: `bitListParity` equals the Boolean-ring list
  sum.
* `Cslib.BitString.WordParity.bitListParity_ofFn`: `bitListParity (List.ofFn x)` agrees with
  `Cslib.parityOn Finset.univ x`.
* `Cslib.BitString.WordParity.foldl_xor_finsetSort_eq_sum`: left-folding XOR over the ascending
  sorted list `T.sort (· ≤ ·)` computes the Boolean-ring sum `∑ y ∈ T, g y`.
-/

public section

namespace Cslib.BitString.WordParity

/-- The XOR parity of a list of Booleans, computed by right-folding `Bool.xor` from `false`. -/
@[expose] def bitListParity (word : List Bool) : Bool :=
  word.foldr Bool.xor false

/-- The parity of the empty Boolean list is `false`. -/
@[simp] theorem bitListParity_nil : bitListParity [] = false :=
  rfl

/-- Prepending a bit `b` XORs it with the parity of the tail. -/
@[simp] theorem bitListParity_cons (b : Bool) (word : List Bool) :
    bitListParity (b :: word) = (b ^^ bitListParity word) :=
  rfl

/-- In the Boolean ring `Bool`, the list parity equals the list sum. -/
theorem bitListParity_eq_sum (word : List Bool) : bitListParity word = word.sum := by
  induction word with
  | nil => rfl
  | cons b word ih =>
    rw [bitListParity_cons, List.sum_cons, ih, Bool.add_eq_xor]

/-- The list parity of `List.ofFn x` equals the total parity `parityOn Finset.univ x`. -/
theorem bitListParity_ofFn {n : ℕ} (x : Fin n → Bool) :
    bitListParity (List.ofFn x) = parityOn Finset.univ x := by
  induction n with
  | zero =>
    simp [parityOn_eq_sum, Bool.zero_eq_false]
  | succ n ih =>
    rw [List.ofFn_succ, bitListParity_cons, ih, parityOn_eq_sum, parityOn_eq_sum,
      Fin.sum_univ_succ, Bool.add_eq_xor]

private theorem foldl_xor_eq_xor_sum (g : ℕ → Bool) (l : List ℕ) (init : Bool) :
    l.foldl (fun acc y => acc ^^ g y) init = (init ^^ (l.map g).sum) := by
  induction l generalizing init with
  | nil =>
    simp [Bool.zero_eq_false]
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Bool.add_eq_xor, Bool.xor_assoc]

/-- Left-folding XOR of `g` from `false` over `T.sort (· ≤ ·)` equals the Boolean-ring sum
`∑ y ∈ T, g y`. -/
theorem foldl_xor_finsetSort_eq_sum (g : ℕ → Bool) (T : Finset ℕ) :
    (T.sort (· ≤ ·)).foldl (fun acc y => acc ^^ g y) false = ∑ y ∈ T, g y := by
  rw [foldl_xor_eq_xor_sum, Bool.false_xor, ← Multiset.sum_coe, ← Multiset.map_coe,
    Finset.sort_eq]
  rfl

end Cslib.BitString.WordParity
