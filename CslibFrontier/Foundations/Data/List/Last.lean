/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.ModifyLast
import Init.Data.List.Lemmas

/-!
# Defaulted last-element lookup

The default is unused for a nonempty list. This indexed form follows from the core last-element
lookup API. The default of an append is threaded through its left part, which is how the endpoint
of a concatenated walk is computed.

`List.modifyLast f l` applies `f` to the last entry of `l` and leaves the others alone. This file
records the two facts that index-wise arguments about it need: the length is unchanged, and the
entry at position `i` is `f l[i]` when `i` is the last position and `l[i]` otherwise. Both follow
from Mathlib's `List.modifyLast_concat`.

## Main results

* `List.getLastD_eq_getElem`.
* `List.getLastD_append`.
* `List.length_modifyLast`: `(l.modifyLast f).length = l.length`.
* `List.getElem_modifyLast`: the entry at `i` is `f l[i]` if `i + 1 = l.length`, else `l[i]`.
-/

public section

namespace List

/-- A nonempty list's defaulted last lookup is its final indexed element. -/
theorem getLastD_eq_getElem {α : Type*} (xs : List α) (d : α) (hne : xs ≠ []) :
    xs.getLastD d = xs[xs.length - 1]'(by cases xs <;> simp_all) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  exact List.getLast_eq_getElem hne

/-- The defaulted last element of an append: the right part's, with the left part's as default. -/
theorem getLastD_append {α : Type*} (l₁ l₂ : List α) (d : α) :
    (l₁ ++ l₂).getLastD d = l₂.getLastD (l₁.getLastD d) := by
  induction l₁ generalizing d with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, List.getLastD_cons, ih]

end List

namespace List

variable {α : Type*}

@[simp]
theorem length_modifyLast (f : α → α) (l : List α) : (l.modifyLast f).length = l.length := by
  rcases eq_nil_or_concat l with rfl | ⟨init, a, rfl⟩
  · rfl
  · simp [concat_eq_append, modifyLast_concat]

/-- `List.modifyLast f` changes only the last entry, where it applies `f`. -/
theorem getElem_modifyLast (f : α → α) (l : List α) {i : ℕ} (hi : i < (l.modifyLast f).length) :
    (l.modifyLast f)[i] =
      if i + 1 = l.length then f (l[i]'(by simpa using hi)) else l[i]'(by simpa using hi) := by
  rcases eq_nil_or_concat l with rfl | ⟨init, a, rfl⟩
  · simp at hi
  · simp only [concat_eq_append, modifyLast_concat, length_append, length_singleton,
      Nat.add_right_cancel_iff]
    by_cases h : i < init.length
    · simp [getElem_append_left h, show i ≠ init.length by omega]
    · have hi' : i = init.length := by simp at hi; omega
      subst hi'
      simp

end List
