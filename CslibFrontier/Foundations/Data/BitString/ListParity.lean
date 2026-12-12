/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# Parity of Boolean lists

Executable exclusive-or folding agrees with addition in the Boolean ring and with the existing
finite-tuple `Cslib.parityOn`. The empty word has parity zero. These bridges let list-based
programs reuse the finite-coordinate parity API without changing the mathematical relation.
`foldl_xor_sort_eq_sum` does the same for an exclusive-or fold over the sorted elements of a
finite set of names, and `foldl_xor_range` does the same over `List.range n`.
-/

public section

namespace Cslib.BitString

/-- Exclusive or of every bit, with zero for the empty word. -/
@[expose] def wordParity (word : List Bool) : Bool := word.foldr Bool.xor false

@[simp] theorem wordParity_nil : wordParity [] = false := rfl

@[simp] theorem wordParity_cons (b : Bool) (word : List Bool) :
    wordParity (b :: word) = (b ^^ wordParity word) := rfl

/-- List parity is the sum in the existing Boolean ring. -/
theorem wordParity_eq_sum (word : List Bool) : wordParity word = word.sum := by
  induction word with
  | nil => rfl
  | cons b word ih => simp only [wordParity_cons, List.sum_cons, ih, Bool.add_eq_xor]

/-- Folding a finite tuple computes its existing finite-set parity. -/
theorem wordParity_ofFn {n : ℕ} (x : Fin n → Bool) :
    wordParity (List.ofFn x) = parityOn Finset.univ x := by
  induction n with
  | zero => simp [parityOn]
  | succ n ih =>
    rw [List.ofFn_succ, wordParity_cons, ih]
    simp only [parityOn_eq_sum, Fin.sum_univ_succ, Bool.add_eq_xor]

/-- The exclusive or of `g` over the sorted elements of `T` is the sum of `g` over `T`. -/
theorem foldl_xor_sort_eq_sum (g : ℕ → Bool) (T : Finset ℕ) :
    (T.sort (· ≤ ·)).foldl (fun acc y => acc ^^ g y) false = ∑ y ∈ T, g y := by
  change (T.sort (· ≤ ·)).foldl (fun acc y => acc + g y) 0 = ∑ y ∈ T, g y
  rw [← List.foldl_map, ← List.sum_eq_foldl, ← List.sum_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]

/-- `xor`-folding `g` over `0, …, n - 1` from `b` is `b` plus the sum of `g`. -/
theorem foldl_xor_range (g : ℕ → Bool) (b : Bool) (n : ℕ) :
    (List.range n).foldl (fun acc i => acc ^^ g i) b = b + ∑ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Fin.sum_univ_castSucc, List.foldl_cons,
      List.foldl_nil, ← Bool.add_eq_xor, add_assoc]
    rfl

end Cslib.BitString
