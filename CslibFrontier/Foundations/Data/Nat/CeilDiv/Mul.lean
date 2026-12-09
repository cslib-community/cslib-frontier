/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div

/-!
# Iterated ceiling division

Associativity of natural ceiling division under multiplication of divisors:
`(a ⌈/⌉ b) ⌈/⌉ c = a ⌈/⌉ (b * c)` (`Nat.ceilDiv_ceilDiv`).
-/

public section

namespace Nat

/-- Dividing by `b` and then by `c` with ceiling division equals ceiling division by `b * c`. -/
theorem ceilDiv_ceilDiv {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    (a ⌈/⌉ b) ⌈/⌉ c = a ⌈/⌉ (b * c) :=
  eq_of_forall_ge_iff fun k => by
    rw [ceilDiv_le_iff_le_mul hc, ceilDiv_le_iff_le_mul hb,
      ceilDiv_le_iff_le_mul (Nat.mul_pos hb hc), mul_assoc]

end Nat
