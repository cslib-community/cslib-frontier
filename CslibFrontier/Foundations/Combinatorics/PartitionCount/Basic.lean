/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Basic Monotonicity of Integer Partition Counts

Elementary combinatorics leaf proving monotonicity of integer partition numbers
`Fintype.card (Nat.Partition a) ≤ Fintype.card (Nat.Partition b)` for `a ≤ b` without importing
real analysis or special functions.

## Main results

* `Cslib.card_partition_mono`: `Fintype.card (Nat.Partition a) ≤ Fintype.card (Nat.Partition b)`
  whenever `a ≤ b`.
-/

public section

namespace Cslib

/-- Partition numbers are monotone: `p(a) ≤ p(b)` for `a ≤ b` (pad with `b - a` ones). -/
theorem card_partition_mono {a b : ℕ} (hab : a ≤ b) :
    Fintype.card (Nat.Partition a) ≤ Fintype.card (Nat.Partition b) := by
  let pad : Nat.Partition a → Nat.Partition b := fun p =>
    { parts := p.parts + Multiset.replicate (b - a) 1
      parts_pos := fun {x} hx => by
        rcases Multiset.mem_add.mp hx with h | h
        · exact p.parts_pos h
        · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
      parts_sum := by simp [p.parts_sum, hab] }
  exact Fintype.card_le_of_injective pad fun p1 p2 h =>
    Nat.Partition.ext (add_right_cancel (congrArg Nat.Partition.parts h))

end Cslib
