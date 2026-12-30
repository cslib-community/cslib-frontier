/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate

/-!
# Sums, filters, and cardinalities over a single-coordinate update

Complements `CslibFrontier.Foundations.Data.Finset.ApplyUpdate` (which rewrites sums and products
over `Function.update` in terms of `s.erase i`) with total-sum delta identities and `Finset.filter`
/ `Finset.card` laws for coordinate-wise functions of `Function.update f i b`.

## Main results

* `Finset.sum_apply_update_add_of_mem`: additive-monoid total-sum identity
  `(∑ j ∈ s, g j (Function.update f i b j)) + g i (f i) = (∑ j ∈ s, g j (f j)) + g i b`.
* `Finset.sum_apply_update_eq_add_sub_of_mem`: additive-group total-sum delta
  `∑ j ∈ s, g j (Function.update f i b j) = (∑ j ∈ s, g j (f j)) + (g i b - g i (f i))`.
* `Cslib.ForMathlib.Finset.sum_update_succ`, `Cslib.ForMathlib.Finset.sum_update_pred`:
  natural-number total-sum shift by `1` when incrementing any or decrementing a positive coordinate
  `i ∈ s`.
* `Finset.filter_apply_update_of_pos`, `Finset.filter_apply_update_of_neg`,
  `Finset.filter_apply_update_of_iff`: rewriting `s.filter fun j => P j (Function.update f i b j)`
  when `P i b` holds, fails, or agrees with `P i (f i)`.
* `Finset.card_filter_apply_update_of_neg_of_pos`: cardinality drop by `1` when a filtered
  coordinate turns from true to false.
-/

public section

namespace Finset

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι]

/-! ### Total sums over a single-coordinate update -/

/-- Additive-monoid total-sum identity for updating one coordinate `i ∈ s`: adding back the old
`i`-th term equals the original sum plus the new `i`-th term. -/
theorem sum_apply_update_add_of_mem {M : Type*} [AddCommMonoid M] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (g : ∀ j, α j → M) (f : ∀ j, α j) (b : α i) :
    (∑ j ∈ s, g j (Function.update f i b j)) + g i (f i) = (∑ j ∈ s, g j (f j)) + g i b := by
  rw [sum_apply_update_of_mem hi g, ← add_sum_erase _ (fun j => g j (f j)) hi]
  ac_rfl

/-- Updating one coordinate `i ∈ s` shifts a sum in an additive group by `g i b - g i (f i)`. -/
theorem sum_apply_update_eq_add_sub_of_mem {M : Type*} [AddCommGroup M] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (g : ∀ j, α j → M) (f : ∀ j, α j) (b : α i) :
    ∑ j ∈ s, g j (Function.update f i b j) = (∑ j ∈ s, g j (f j)) + (g i b - g i (f i)) := by
  rw [sum_apply_update_of_mem hi g, sum_erase_eq_sub hi, add_comm, sub_add_eq_add_sub,
    add_sub_assoc]

/-! ### Filtering and cardinality over a single-coordinate update -/

/-- Updating `i ∈ s` to a value satisfying `P i` inserts `i` into the filtered `Finset`. -/
theorem filter_apply_update_of_pos {s : Finset ι} {i : ι} (hi : i ∈ s) (P : ∀ j, α j → Prop)
    (f : ∀ j, α j) (b : α i)
    [DecidablePred fun j => P j (Function.update f i b j)] [DecidablePred fun j => P j (f j)]
    (hb : P i b) :
    s.filter (fun j => P j (Function.update f i b j)) = insert i (s.filter fun j => P j (f j)) := by
  ext j
  simp only [mem_filter, mem_insert]
  rcases eq_or_ne j i with rfl | hji
  · simp [hi, hb]
  · simp [hji]

/-- Updating coordinate `i` to a value failing `P i` erases `i` from the filtered `Finset`. -/
theorem filter_apply_update_of_neg (s : Finset ι) {i : ι} (P : ∀ j, α j → Prop)
    (f : ∀ j, α j) (b : α i)
    [DecidablePred fun j => P j (Function.update f i b j)] [DecidablePred fun j => P j (f j)]
    (hb : ¬ P i b) :
    s.filter (fun j => P j (Function.update f i b j)) = (s.filter fun j => P j (f j)).erase i := by
  ext j
  simp only [mem_filter, mem_erase]
  rcases eq_or_ne j i with rfl | hji
  · simp [hb]
  · simp [hji]

/-- Updating coordinate `i` without changing the truth value of `P i` leaves the filtered `Finset`
unchanged. -/
theorem filter_apply_update_of_iff (s : Finset ι) {i : ι} (P : ∀ j, α j → Prop)
    (f : ∀ j, α j) (b : α i)
    [DecidablePred fun j => P j (Function.update f i b j)] [DecidablePred fun j => P j (f j)]
    (h : P i b ↔ P i (f i)) :
    s.filter (fun j => P j (Function.update f i b j)) = s.filter fun j => P j (f j) := by
  ext j
  simp only [mem_filter]
  rcases eq_or_ne j i with rfl | hji
  · simp [h]
  · simp [hji]

/-- Turning a coordinate `i ∈ s` from satisfying `P i` to failing `P i` decreases the filtered
cardinality by `1`. -/
theorem card_filter_apply_update_of_neg_of_pos {s : Finset ι} {i : ι} (hi : i ∈ s)
    (P : ∀ j, α j → Prop) (f : ∀ j, α j) (b : α i)
    [DecidablePred fun j => P j (Function.update f i b j)] [DecidablePred fun j => P j (f j)]
    (hb : ¬ P i b) (hf : P i (f i)) :
    (s.filter fun j => P j (Function.update f i b j)).card + 1 =
      (s.filter fun j => P j (f j)).card := by
  rw [filter_apply_update_of_neg s P f b hb]
  exact card_erase_add_one (mem_filter.mpr ⟨hi, hf⟩)

end Finset

namespace Cslib.ForMathlib.Finset

/-- Incrementing one coordinate `i ∈ s` increases the sum of `f` over `s` by `1`. -/
theorem sum_update_succ {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (f : ι → ℕ) :
    ∑ j ∈ s, Function.update f i (f i + 1) j = (∑ j ∈ s, f j) + 1 := by
  have h := Finset.sum_apply_update_add_of_mem hi (fun _ (x : ℕ) => x) f (f i + 1)
  omega

/-- Decrementing a positive coordinate `i ∈ s` decreases the sum of `f` over `s` by `1`. -/
theorem sum_update_pred {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (f : ι → ℕ) (hpos : 1 ≤ f i) :
    ∑ j ∈ s, Function.update f i (f i - 1) j = (∑ j ∈ s, f j) - 1 := by
  have h := Finset.sum_apply_update_add_of_mem hi (fun _ (x : ℕ) => x) f (f i - 1)
  omega

end Cslib.ForMathlib.Finset
