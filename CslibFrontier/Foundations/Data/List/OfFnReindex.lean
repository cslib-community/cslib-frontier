/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.OfFn

/-!
# Reindexing `List.ofFn` under reversal and index erasure

Rewrites `(List.ofFn f).reverse` and `(List.ofFn f).eraseIdx j.val` back into `List.ofFn` by
composing `f` with `Fin.rev` and `Fin.succAbove`, respectively.

## Main results

* `List.reverse_ofFn_rev`: `(List.ofFn f).reverse = List.ofFn (fun i => f i.rev)`.
* `List.eraseIdx_ofFn_succAbove`:
  `(List.ofFn f).eraseIdx j.val = List.ofFn (fun i => f (j.succAbove i))`.
-/

public section

namespace List

/-- Reversing `List.ofFn f` reindexes `f` by `Fin.rev`. -/
theorem reverse_ofFn_rev {α : Type*} {n : ℕ} (f : Fin n → α) :
    (ofFn f).reverse = ofFn (fun i => f i.rev) := by
  refine ext_getElem (by simp) fun i _ _ => ?_
  simp only [getElem_reverse, List.getElem_ofFn, length_ofFn]
  exact congrArg f (Fin.ext (by simp only [Fin.val_rev]; omega))

/-- Erasing index `j.val` from `List.ofFn f` reindexes `f` by `j.succAbove`. -/
theorem eraseIdx_ofFn_succAbove {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (j : Fin (n + 1)) :
    (ofFn f).eraseIdx j.val = ofFn (fun i => f (j.succAbove i)) := by
  refine ext_getElem (by rw [length_eraseIdx_of_lt (by simp), length_ofFn,
    length_ofFn, Nat.add_sub_cancel]) fun i _ hi => ?_
  rw [length_ofFn] at hi
  simp only [getElem_eraseIdx, List.getElem_ofFn]
  split_ifs with h
  · exact congrArg f (Fin.succAbove_of_castSucc_lt j ⟨i, hi⟩ h).symm
  · exact congrArg f (Fin.succAbove_of_le_castSucc j ⟨i, hi⟩ (Nat.le_of_not_lt h)).symm

end List
