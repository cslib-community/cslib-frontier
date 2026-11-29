/-
Copyright (c) 2026 Xuyang Peng, Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuyang Peng, Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Enumeration

/-!
# All Boolean lists of a given length, by structural recursion

`allLists n` lists the `2 ^ n` Boolean lists of length `n`: `allLists (n + 1)` puts `false` and
then `true` in front of each list of `allLists n`. It is the enumeration
`Cslib.BitString.enumList` (`allLists_eq_enumList`), in the same order, written by structural
recursion on lists so that `decide +kernel` evaluates it without going through `Fin` functions.
Kernel-checked enumerations over the boundary of a diagram
(`Cslib.Complexity.NCL.Diagram.Holds.of_check`) and over the corners of a parameter box
(`Cslib.LinearAlgebra.PolytopeLyapunovCert.checkBox`) use it.

## Main definitions

* `Cslib.BitString.allLists`: the Boolean lists of length `n`.

## Main results

* `Cslib.BitString.mem_allLists`: `allLists n` contains exactly the lists of length `n`.
* `Cslib.BitString.allLists_eq_enumList`, `Cslib.BitString.length_allLists`: it is
  `enumList n`, with `2 ^ n` entries.
-/

public section

namespace Cslib.BitString

/-- The Boolean lists of length `n`: `allLists (n + 1)` puts `false` and then `true` in front of
each list of `allLists n`. -/
@[expose] def allLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allLists n).flatMap fun l => [false :: l, true :: l]

/-- `allLists n` lists exactly the Boolean lists of length `n`. -/
@[simp] theorem mem_allLists {n : ℕ} {l : List Bool} : l ∈ allLists n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [allLists, List.length_eq_zero_iff]
  | succ n ih =>
    cases l with
    | nil => simp [allLists]
    | cons b l => cases b <;> simp [allLists, ih]

/-- `allLists` is the enumeration `enumList`, in the same order. -/
theorem allLists_eq_enumList (n : ℕ) : allLists n = enumList n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [allLists, ih, enumList_succ]

/-- There are `2 ^ n` Boolean lists of length `n`. -/
@[simp] theorem length_allLists (n : ℕ) : (allLists n).length = 2 ^ n := by
  rw [allLists_eq_enumList, length_enumList]

end Cslib.BitString
