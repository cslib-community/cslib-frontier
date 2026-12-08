/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Data.Nat.Log2

/-! Tests for elementary `Nat.log2` inequalities in `CslibFrontier.Foundations.Data.Nat.Log2`. -/

public section

namespace CslibFrontierTests.Log2

open Nat

-- Concrete evaluations at zero, unit, and power-of-two boundaries.
example : Nat.log2 0 = 0 ∧ Nat.log2 1 = 0 ∧ Nat.log2 7 = 2 ∧ Nat.log2 8 = 3 := by
  decide

-- Monotonicity on concrete values.
example : Nat.log2 13 ≤ Nat.log2 25 :=
  Nat.log2_mono_le (by decide)

-- Subadditivity on zero and positive inputs (where `+ 1` can be tight, e.g. `3 + 5 = 8`).
example :
    Nat.log2 (0 + 0) ≤ Nat.log2 0 + Nat.log2 0 + 1 ∧
      Nat.log2 (3 + 5) ≤ Nat.log2 3 + Nat.log2 5 + 1 :=
  ⟨Nat.log2_add_le_sum 0 0, Nat.log2_add_le_sum 3 5⟩

-- Doubling bound at zero and an odd input.
example : Nat.log2 (2 * 0) ≤ Nat.log2 0 + 1 ∧ Nat.log2 (2 * 7) ≤ Nat.log2 7 + 1 :=
  ⟨Nat.log2_two_mul_le 0, Nat.log2_two_mul_le 7⟩

-- Squaring bound at `k = 1` and `k = 6`.
example :
    Nat.log2 1 ≤ 2 * Nat.log2 1 + 1 ∧
      Nat.log2 30 ≤ 2 * Nat.log2 6 + 1 :=
  ⟨Nat.log2_le_two_mul_log2_add_one (by decide : 1 ≤ 1) (by decide : 1 ≤ 1 ^ 2),
    Nat.log2_le_two_mul_log2_add_one (by decide : 1 ≤ 6) (by decide : 30 ≤ 6 ^ 2)⟩

-- Exponential bound at non-zero parameters and at boundary zeros.
example :
    Nat.log2 (100 + 2) ≤ Nat.log2 (5 + 2) + (3 + 2).size + 2 * 2 + 2 ∧
      Nat.log2 (0 + 2) ≤ Nat.log2 (0 + 2) + (0 + 2).size + 0 * 3 + 2 :=
  ⟨Nat.log2_add_two_of_exp_bound (by decide : 100 ≤ (5 + 2) * (3 * 2 ^ (2 * 2))),
    Nat.log2_add_two_of_exp_bound (by decide : 0 ≤ (0 + 2) * (0 * 2 ^ (0 * 3)))⟩

end CslibFrontierTests.Log2
