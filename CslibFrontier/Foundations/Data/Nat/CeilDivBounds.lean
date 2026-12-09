/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Div

/-!
# Ceiling division bounds for natural numbers

Right-multiplied Galois characterization, two-sided enclosure bounds, and the real-quotient
natural ceiling identity for natural ceiling division `a ⌈/⌉ b` when `0 < b`.

## Main results

* `Nat.ceilDiv_le_iff_le_mul_right`: `a ⌈/⌉ b ≤ k ↔ a ≤ k * b` for `0 < b`.
* `Nat.le_ceilDiv_mul_right`: `a ≤ a ⌈/⌉ b * b` for `0 < b`.
* `Nat.ceilDiv_mul_lt_add`: `a ⌈/⌉ b * b < a + b` for `0 < b`.
* `Nat.natCeil_div_eq_ceilDiv`: `⌈(a : ℝ) / (b : ℝ)⌉₊ = a ⌈/⌉ b` for `0 < b`.
-/

public section

namespace Nat

/-- For `0 < b`, `a ⌈/⌉ b ≤ k` if and only if `a ≤ k * b`. -/
theorem ceilDiv_le_iff_le_mul_right {a b k : ℕ} (hb : 0 < b) :
    a ⌈/⌉ b ≤ k ↔ a ≤ k * b := by
  rw [ceilDiv_le_iff_le_mul hb, Nat.mul_comm]

/-- For `0 < b`, `a` is at most `a ⌈/⌉ b * b`. -/
theorem le_ceilDiv_mul_right {a b : ℕ} (hb : 0 < b) :
    a ≤ a ⌈/⌉ b * b :=
  (ceilDiv_le_iff_le_mul_right hb).mp le_rfl

/-- For `0 < b`, `a ⌈/⌉ b * b` is strictly less than `a + b`. -/
theorem ceilDiv_mul_lt_add {a b : ℕ} (hb : 0 < b) :
    a ⌈/⌉ b * b < a + b := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  have hle := Nat.div_mul_le_self (a + b - 1) b
  omega

/-- For `0 < b`, the natural ceiling of `(a : ℝ) / (b : ℝ)` equals `a ⌈/⌉ b`. -/
theorem natCeil_div_eq_ceilDiv (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ⌈(a : ℝ) / (b : ℝ)⌉₊ = a ⌈/⌉ b :=
  eq_of_forall_ge_iff fun k => by
    rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hb), ← Nat.cast_mul, Nat.cast_le,
      ceilDiv_le_iff_le_mul_right hb]

end Nat
