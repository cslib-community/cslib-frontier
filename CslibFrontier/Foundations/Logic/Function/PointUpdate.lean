/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib `Mathlib/Logic/Function/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Logic.Function.Basic

/-!
# Pointwise evaluation and equality kernel for `Function.update`

Characterization of the equality kernel of a single-point identification `Function.update id b a`,
and non-target evaluation of a nested two-argument update
`Function.update f a (Function.update (f a) b val)`.

## Main results

* `Function.update_id_eq_update_id_iff`: two elements have equal images under
  `Function.update id b a` iff they are already equal or form the identified pair `{a, b}`.
* `Function.update_nested_apply_of_ne`: updating a curried two-argument function at `(a, b)` leaves
  every other coordinate pair `(x, y)` unchanged.
-/

public section

namespace Function

/-- Two elements have the same image under the point identification `Function.update id b a` if and
only if they are already equal or are `{a, b}` in either order. -/
theorem update_id_eq_update_id_iff {α : Sort*} [DecidableEq α] (b a x y : α) :
    update id b a x = update id b a y ↔
      x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_cases hx : x = b <;> by_cases hy : y = b <;> simp [hx, hy]
  simpa [Ne.symm hy] using eq_comm

/-- Updating a curried two-argument function `f` at the single pair `(a, b)` leaves its value
unchanged at every coordinate pair `(x, y)` with `¬(x = a ∧ y = b)`. -/
theorem update_nested_apply_of_ne {α β γ : Sort*} [DecidableEq α] [DecidableEq β]
    {f : α → β → γ} {a x : α} {b y : β} {val : γ} (h : ¬(x = a ∧ y = b)) :
    update f a (update (f a) b val) x y = f x y := by
  by_cases hxa : x = a
  · subst hxa
    rw [update_self, update_of_ne fun hyb => h ⟨rfl, hyb⟩]
  · rw [update_of_ne hxa]

end Function
