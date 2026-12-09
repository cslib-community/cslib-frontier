/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Logic.Function.PointUpdate

/-! Concrete checks for `CslibFrontier.Foundations.Logic.Function.PointUpdate`. -/

namespace CslibFrontierTests.PointUpdate

-- `Function.update_id_eq_update_id_iff` with distinct `b ≠ a` (`b = 3`, `a = 1`).
example : Function.update id (3 : ℕ) 1 1 = Function.update id (3 : ℕ) 1 3 :=
  (Function.update_id_eq_update_id_iff 3 1 1 3).mpr (by decide)

example : Function.update id (3 : ℕ) 1 3 = Function.update id (3 : ℕ) 1 1 :=
  (Function.update_id_eq_update_id_iff 3 1 3 1).mpr (by decide)

example : Function.update id (3 : ℕ) 1 5 = Function.update id (3 : ℕ) 1 5 :=
  (Function.update_id_eq_update_id_iff 3 1 5 5).mpr (by decide)

example : Function.update id (3 : ℕ) 1 3 = Function.update id (3 : ℕ) 1 3 :=
  (Function.update_id_eq_update_id_iff 3 1 3 3).mpr (by decide)

example : ¬(Function.update id (3 : ℕ) 1 2 = Function.update id (3 : ℕ) 1 4) := by
  rw [Function.update_id_eq_update_id_iff]
  decide

example : ¬(Function.update id (3 : ℕ) 1 1 = Function.update id (3 : ℕ) 1 4) := by
  rw [Function.update_id_eq_update_id_iff]
  decide

example : ¬(Function.update id (3 : ℕ) 1 3 = Function.update id (3 : ℕ) 1 4) := by
  rw [Function.update_id_eq_update_id_iff]
  decide

-- Forward direction recovers the identified partner when `x ≠ 3`.
example (x : ℕ) (h : Function.update id (3 : ℕ) 1 x = Function.update id (3 : ℕ) 1 3)
    (hx : x ≠ 3) : x = 1 := by
  rw [Function.update_id_eq_update_id_iff] at h
  rcases h with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact (hx rfl).elim
  · rfl
  · exact (hx rfl).elim

-- `Function.update_id_eq_update_id_iff` with equal `b = a` (`b = a = 2`).
example : Function.update id (2 : ℕ) 2 2 = Function.update id (2 : ℕ) 2 2 :=
  (Function.update_id_eq_update_id_iff 2 2 2 2).mpr (by decide)

example : ¬(Function.update id (2 : ℕ) 2 2 = Function.update id (2 : ℕ) 2 5) := by
  rw [Function.update_id_eq_update_id_iff]
  decide

example : ¬(Function.update id (2 : ℕ) 2 1 = Function.update id (2 : ℕ) 2 4) := by
  rw [Function.update_id_eq_update_id_iff]
  decide

-- `Function.update_nested_apply_of_ne` on a concrete 2D table `f i j = 10 * i + j`,
-- updated at `(2, 3)` to `99`.
private def grid (i j : ℕ) : ℕ := 10 * i + j

-- `x ≠ a, y = b`: `(4, 3)` preserves `grid 4 3 = 43`.
example : Function.update grid 2 (Function.update (grid 2) 3 99) 4 3 = 43 := by
  rw [Function.update_nested_apply_of_ne (by decide)]
  rfl

-- `x = a, y ≠ b`: `(2, 5)` preserves `grid 2 5 = 25`.
example : Function.update grid 2 (Function.update (grid 2) 3 99) 2 5 = 25 := by
  rw [Function.update_nested_apply_of_ne (by decide)]
  rfl

-- `x ≠ a, y ≠ b`: `(1, 7)` preserves `grid 1 7 = 17`.
example : Function.update grid 2 (Function.update (grid 2) 3 99) 1 7 = 17 := by
  rw [Function.update_nested_apply_of_ne (by decide)]
  rfl

-- Updated target entry `(a, b) = (2, 3)` evaluates to `val = 99`.
example : Function.update grid 2 (Function.update (grid 2) 3 99) 2 3 = 99 := by
  rw [Function.update_self, Function.update_self]

-- Heterogeneous index types `Bool → Fin 3 → ℕ`.
private def flagTable (b : Bool) (j : Fin 3) : ℕ :=
  if b then j.val + 10 else j.val

example :
    Function.update flagTable true (Function.update (flagTable true) 1 77) false 1 = 1 := by
  rw [Function.update_nested_apply_of_ne (by decide)]
  rfl

example :
    Function.update flagTable true (Function.update (flagTable true) 1 77) true 2 = 12 := by
  rw [Function.update_nested_apply_of_ne (by decide)]
  rfl

example :
    Function.update flagTable true (Function.update (flagTable true) 1 77) true 1 = 77 := by
  rw [Function.update_self, Function.update_self]

end CslibFrontierTests.PointUpdate
