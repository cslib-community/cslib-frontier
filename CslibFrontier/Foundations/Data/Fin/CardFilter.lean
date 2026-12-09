/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Fintype/Fin.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Fin

/-!
# Counting the indices of `Fin n` above a threshold

Mathlib's `Fin.card_filter_val_lt` counts the indices of `Fin n` below a threshold `m` as
`min n m`; `Fin.card_filter_val_lt_of_le` simplifies this to `m` when `m ≤ n`.
`Fin.card_filter_le_val` is the complementary count, `n - m`, in truncated subtraction, so it
needs no hypothesis relating `m` and `n`.
-/

public section

namespace Fin

open Finset

/-- The indices of `Fin n` at or above `m` number `n - m`. -/
theorem card_filter_le_val {n : ℕ} (m : ℕ) : #{i : Fin n | m ≤ (i : ℕ)} = n - m := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => (i : ℕ) < m
  simp only [not_lt, card_filter_val_lt, card_univ, Fintype.card_fin] at h
  omega

/-- The indices of `Fin n` strictly below `m ≤ n` number `m`. -/
theorem card_filter_val_lt_of_le {n m : ℕ} (hmn : m ≤ n) :
    #{i : Fin n | (i : ℕ) < m} = m := by
  rw [card_filter_val_lt, min_eq_right hmn]

/-- The indices of `Fin n` in the half-open interval `[a, a + b)` with `a + b ≤ n` number `b`. -/
theorem card_filter_le_val_lt {n a b : ℕ} (h : a + b ≤ n) :
    #{i : Fin n | a ≤ (i : ℕ) ∧ (i : ℕ) < a + b} = b := by
  have hsplit := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n)).filter fun i : Fin n => (i : ℕ) < a + b)
    (fun i : Fin n => (i : ℕ) < a)
  have hlt : ((univ : Finset (Fin n)).filter fun i : Fin n => (i : ℕ) < a + b).filter
      (fun i : Fin n => (i : ℕ) < a) =
      (univ : Finset (Fin n)).filter fun i : Fin n => (i : ℕ) < a := by
    ext i
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    omega
  have hge : ((univ : Finset (Fin n)).filter fun i : Fin n => (i : ℕ) < a + b).filter
      (fun i : Fin n => ¬ (i : ℕ) < a) =
      (univ : Finset (Fin n)).filter fun i : Fin n => a ≤ (i : ℕ) ∧ (i : ℕ) < a + b := by
    ext i
    simp only [mem_filter, mem_univ, true_and, not_lt, and_comm]
  rw [hlt, hge, card_filter_val_lt_of_le (by omega), card_filter_val_lt_of_le h] at hsplit
  omega

end Fin
