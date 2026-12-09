module
-- upstream: local-only (tests)

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Data.Nat.CeilDivBounds

/-! Concrete checks for `CslibFrontier.Foundations.Data.Nat.CeilDivBounds`. -/

namespace CslibFrontierTests.CeilDivBounds

-- `Nat.ceilDiv_le_iff_le_mul_right`: exact multiples, non-multiples, zero, and divisor `1`.
example : 0 ⌈/⌉ 4 ≤ 0 := (Nat.ceilDiv_le_iff_le_mul_right (by decide)).mpr (by decide)

example : 6 ⌈/⌉ 3 ≤ 2 := (Nat.ceilDiv_le_iff_le_mul_right (by decide)).mpr (by decide)

example : ¬ 7 ⌈/⌉ 3 ≤ 2 := by
  rw [Nat.ceilDiv_le_iff_le_mul_right (by decide)]
  decide

example : 7 ⌈/⌉ 3 ≤ 3 := (Nat.ceilDiv_le_iff_le_mul_right (by decide)).mpr (by decide)

example : 5 ⌈/⌉ 1 ≤ 5 ∧ ¬ 5 ⌈/⌉ 1 ≤ 4 := by
  constructor
  · exact (Nat.ceilDiv_le_iff_le_mul_right (by decide)).mpr (by decide)
  · rw [Nat.ceilDiv_le_iff_le_mul_right (by decide)]
    decide

-- `Nat.le_ceilDiv_mul_right` and `Nat.ceilDiv_mul_lt_add`: concrete enclosure & named binders.
example : 0 ≤ 0 ⌈/⌉ 5 * 5 ∧ 0 ⌈/⌉ 5 * 5 < 0 + 5 :=
  ⟨Nat.le_ceilDiv_mul_right (a := 0) (b := 5) (by decide),
    Nat.ceilDiv_mul_lt_add (a := 0) (b := 5) (by decide)⟩

example : 6 ≤ 6 ⌈/⌉ 3 * 3 ∧ 6 ⌈/⌉ 3 * 3 < 6 + 3 :=
  ⟨Nat.le_ceilDiv_mul_right (a := 6) (b := 3) (by decide),
    Nat.ceilDiv_mul_lt_add (a := 6) (b := 3) (by decide)⟩

example : 7 ≤ 7 ⌈/⌉ 3 * 3 ∧ 7 ⌈/⌉ 3 * 3 < 7 + 3 :=
  ⟨Nat.le_ceilDiv_mul_right (a := 7) (b := 3) (by decide),
    Nat.ceilDiv_mul_lt_add (a := 7) (b := 3) (by decide)⟩

example : 5 ≤ 5 ⌈/⌉ 1 * 1 ∧ 5 ⌈/⌉ 1 * 1 < 5 + 1 :=
  ⟨Nat.le_ceilDiv_mul_right (a := 5) (b := 1) (by decide),
    Nat.ceilDiv_mul_lt_add (a := 5) (b := 1) (by decide)⟩

-- Together the two bounds determine `7 ⌈/⌉ 3 = 3` uniquely.
example : 7 ⌈/⌉ 3 = 3 := by
  have h1 := Nat.le_ceilDiv_mul_right (a := 7) (b := 3) (by decide)
  have h2 := Nat.ceilDiv_mul_lt_add (a := 7) (b := 3) (by decide)
  omega

-- `Nat.natCeil_div_eq_ceilDiv`: concrete real-quotient natural ceilings.
example : ⌈(0 : ℝ) / (3 : ℝ)⌉₊ = 0 := by
  have h := Nat.natCeil_div_eq_ceilDiv 0 (b := 3) (by decide)
  rw [Nat.ceilDiv_eq_add_pred_div] at h
  exact_mod_cast h

example : ⌈(6 : ℝ) / (3 : ℝ)⌉₊ = 2 := by
  have h := Nat.natCeil_div_eq_ceilDiv 6 (b := 3) (by decide)
  rw [Nat.ceilDiv_eq_add_pred_div] at h
  exact_mod_cast h

example : ⌈(7 : ℝ) / (3 : ℝ)⌉₊ = 3 := by
  have h := Nat.natCeil_div_eq_ceilDiv 7 (b := 3) (by decide)
  rw [Nat.ceilDiv_eq_add_pred_div] at h
  exact_mod_cast h

example : ⌈(1 : ℝ) / (5 : ℝ)⌉₊ = 1 := by
  have h := Nat.natCeil_div_eq_ceilDiv 1 (b := 5) (by decide)
  rw [Nat.ceilDiv_eq_add_pred_div] at h
  exact_mod_cast h

example : ⌈(5 : ℝ) / (1 : ℝ)⌉₊ = 5 := by
  have h := Nat.natCeil_div_eq_ceilDiv 5 (b := 1) (by decide)
  rw [Nat.ceilDiv_eq_add_pred_div] at h
  exact_mod_cast h

end CslibFrontierTests.CeilDivBounds
