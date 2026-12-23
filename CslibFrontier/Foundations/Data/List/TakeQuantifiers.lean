/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Data/List/TakeDrop.lean)

public import CslibFrontier.Init
public import Mathlib.Data.List.Basic

/-!
# Quantifying over words through a prefix

A predicate that looks only at the first `n` entries of a word of length `m ≥ n` holds for some
(every) such word exactly when it holds for some (every) word of length `n`: a short word is the
prefix of its padding (`List.exists_length_eq_take_iff`, `List.forall_length_eq_take_iff`).
Complexity-class arguments use this to pad certificate blocks to longer, uniform or easily computed
lengths and let the verifier cut them back. A Boolean check over a list can also be split into
independent checks on the prefix and the remaining entries (`List.all_eq_true_of_take_drop`).

## Main results

* `List.take_append_cons_drop`: split a list around an entry `l[j]? = some x`.
* `List.exists_length_eq_take_iff`, `List.forall_length_eq_take_iff`: quantifying over words of
  length `m` through their length-`n` prefix quantifies over words of length `n`.
* `List.take_length_succ_beq`: reading a prefix one element longer than `u` decides equality with
  `u`.
* `Cslib.ForMathlib.List.getElem?_of_forall_getElem?_add_cons`,
  `Cslib.ForMathlib.List.forall_getElem?_add_of_cons_append_left`,
  `Cslib.ForMathlib.List.forall_getElem?_add_of_cons_append_right`: if `t :: (l₁ ++ l₂)` occurs in a
  list from position `pos` on, then `t` sits at `pos`, `l₁` occurs from `pos + 1` on and `l₂` from
  `pos + 1 + l₁.length` on.
-/

public section

namespace List

/-- A Boolean check succeeds on the whole list if it succeeds on both sides of a cut. -/
theorem all_eq_true_of_take_drop {α : Type*} {xs : List α} {p : α → Bool} (n : ℕ)
    (head : (xs.take n).all p = true) (tail : (xs.drop n).all p = true) : xs.all p = true := by
  rw [← take_append_drop n xs, all_append, head, tail, Bool.true_and]

variable {α : Type*} [Nonempty α] {n m : ℕ} {P : List α → Prop}

/-- Some word of length `m ≥ n` has a length-`n` prefix satisfying `P` exactly when some word of
length `n` satisfies `P`. -/
theorem exists_length_eq_take_iff (h : n ≤ m) :
    (∃ w : List α, w.length = m ∧ P (w.take n)) ↔ ∃ w : List α, w.length = n ∧ P w := by
  refine ⟨fun ⟨w, hw, hP⟩ => ⟨w.take n, by rw [length_take, hw, Nat.min_eq_left h], hP⟩,
    fun ⟨w, hw, hP⟩ => ⟨w ++ replicate (m - n) (Classical.arbitrary α), ?_, ?_⟩⟩
  · rw [length_append, length_replicate, hw, Nat.add_sub_cancel' h]
  · rwa [take_left' hw]

/-- Every word of length `m ≥ n` has a length-`n` prefix satisfying `P` exactly when every word of
length `n` satisfies `P`. -/
theorem forall_length_eq_take_iff (h : n ≤ m) :
    (∀ w : List α, w.length = m → P (w.take n)) ↔ ∀ w : List α, w.length = n → P w := by
  refine ⟨fun hP w hw => ?_,
    fun hP w hw => hP _ (by rw [length_take, hw, Nat.min_eq_left h])⟩
  have := hP (w ++ replicate (m - n) (Classical.arbitrary α))
    (by rw [length_append, length_replicate, hw, Nat.add_sub_cancel' h])
  rwa [take_left' hw] at this

/-- Reading a prefix one element longer than `u` decides equality with `u`. -/
theorem take_length_succ_beq {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α] (u v : List α) :
    (v.take (u.length + 1) == u) = decide (v = u) := by
  by_cases h : v = u
  · subst h
    simp [take_of_length_le (Nat.le_succ _)]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro htake
    have hlen := congrArg length htake
    rw [length_take] at hlen
    exact h (by rwa [take_of_length_le (by omega)] at htake)

/-- Split a list around the element at index `j` when `l[j]? = some x`. -/
theorem take_append_cons_drop {α : Type*} {l : List α} {j : ℕ} {x : α} (h : l[j]? = some x) :
    l.take j ++ x :: l.drop (j + 1) = l := by
  obtain ⟨hj, rfl⟩ := getElem?_eq_some_iff.mp h
  rw [← drop_eq_getElem_cons hj, take_append_drop]

end List

namespace Cslib.ForMathlib.List

variable {α : Type*} {toks rest l₁ l₂ : List α} {t : α} {pos : ℕ}

/-- If `t :: rest` occurs in `toks` from position `pos` on (that is, `t :: rest <+: toks.drop pos`),
the entry of `toks` at `pos` is `t`. Only the first entry of the occurrence is read; the hypothesis
is stated for the whole occurrence so that it matches the other two lemmas. -/
theorem getElem?_of_forall_getElem?_add_cons
    (h : ∀ k < (t :: rest).length, toks[pos + k]? = (t :: rest)[k]?) : toks[pos]? = some t := by
  simpa using h 0 (by simp)

/-- If `t :: (l₁ ++ l₂)` occurs in `toks` from position `pos` on (that is,
`t :: (l₁ ++ l₂) <+: toks.drop pos`), then `l₁` occurs in `toks` from `pos + 1` on. -/
theorem forall_getElem?_add_of_cons_append_left
    (h : ∀ k < (t :: (l₁ ++ l₂)).length, toks[pos + k]? = (t :: (l₁ ++ l₂))[k]?) :
    ∀ k < l₁.length, toks[(pos + 1) + k]? = l₁[k]? := by
  intro k hk
  have h1 := h (k + 1) (by simp; omega)
  rw [show pos + (k + 1) = (pos + 1) + k by omega] at h1
  rw [h1, List.getElem?_cons_succ, List.getElem?_append_left hk]

/-- If `t :: (l₁ ++ l₂)` occurs in `toks` from position `pos` on (that is,
`t :: (l₁ ++ l₂) <+: toks.drop pos`), then `l₂` occurs in `toks` from `pos + 1 + l₁.length` on. -/
theorem forall_getElem?_add_of_cons_append_right
    (h : ∀ k < (t :: (l₁ ++ l₂)).length, toks[pos + k]? = (t :: (l₁ ++ l₂))[k]?) :
    ∀ k < l₂.length, toks[(pos + 1 + l₁.length) + k]? = l₂[k]? := by
  intro k hk
  have h1 := h (1 + l₁.length + k) (by simp; omega)
  rw [show pos + (1 + l₁.length + k) = (pos + 1 + l₁.length) + k by omega] at h1
  rw [h1, show 1 + l₁.length + k = (l₁.length + k) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

end Cslib.ForMathlib.List
