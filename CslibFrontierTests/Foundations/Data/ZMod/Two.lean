/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Data.ZMod.Two

/-!
# Tests for `ZMod 2` case analysis

Concrete and structural checks for `ZMod.eq_zero_or_one`, `ZMod.eq_one_of_ne_zero`,
`ZMod.ne_zero_iff_eq_one`, and `ZMod.ne_one_iff_eq_zero`.
-/

public section

namespace CslibFrontierTests.ZModTwo

-- Concrete checks for `ZMod.eq_zero_or_one`.
example : (2 : ZMod 2) = 0 ∨ (2 : ZMod 2) = 1 := ZMod.eq_zero_or_one 2
example : (3 : ZMod 2) = 0 ∨ (3 : ZMod 2) = 1 := ZMod.eq_zero_or_one 3

-- `ZMod.eq_zero_or_one` proves idempotence of squaring in `ZMod 2`.
example (a : ZMod 2) : a ^ 2 = a := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> decide

-- `ZMod.eq_one_of_ne_zero` identifies any nonzero residue modulo 2.
example : (3 : ZMod 2) = 1 := ZMod.eq_one_of_ne_zero (by decide)

example {a b : ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) : a * b = 1 := by
  rw [ZMod.eq_one_of_ne_zero ha, ZMod.eq_one_of_ne_zero hb, one_mul]

-- Both directions of `ZMod.ne_zero_iff_eq_one`.
example : (5 : ZMod 2) = 1 := ZMod.ne_zero_iff_eq_one.mp (by decide)
example : (1 : ZMod 2) ≠ 0 := ZMod.ne_zero_iff_eq_one.mpr rfl

example {a : ZMod 2} (h : a ≠ 0) : a + 1 = 0 := by
  rw [ZMod.ne_zero_iff_eq_one.mp h]
  decide

-- Both directions of `ZMod.ne_one_iff_eq_zero`.
example : (4 : ZMod 2) = 0 := ZMod.ne_one_iff_eq_zero.mp (by decide)
example : (0 : ZMod 2) ≠ 1 := ZMod.ne_one_iff_eq_zero.mpr rfl

example {a : ZMod 2} (h : a ≠ 1) : a + a = 0 := by
  rw [ZMod.ne_one_iff_eq_zero.mp h, add_zero]

end CslibFrontierTests.ZModTwo
