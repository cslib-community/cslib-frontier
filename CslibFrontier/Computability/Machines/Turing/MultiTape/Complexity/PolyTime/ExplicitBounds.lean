/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds

/-!
# Explicit polynomial time and space bounds

This module extracts uniform `ComputableInTimeAndSpace` bounds of the form
`c * ((encIn a).length + 1) ^ d` from `ComputableInPolyTime` witnesses, together with small
natural-number envelope inequalities for combining polynomial step schedules.
-/

public section

namespace Turing.MultiTapeTM

open Cslib

/-- Unwrap a `ComputableInPolyTime` witness into a uniform `ComputableInTimeAndSpace` witness
with explicit polynomial constants `(c, d)` in `((encIn a).length + 1)`. -/
theorem computableInPolyTime_exists_timeAndSpace {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (h : ComputableInPolyTime f encIn encOut) :
    ∃ c d : ℕ, ComputableInTimeAndSpace f encIn encOut
      (fun a => c * ((encIn a).length + 1) ^ d)
      (fun a => c * ((encIn a).length + 1) ^ d) := by
  obtain ⟨t, s, ht, hs, hcomp⟩ := h.exists_bounds
  obtain ⟨ct, dt, hct⟩ := polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hs
  refine ⟨max ct cs, max dt ds, hcomp.mono ?_ ?_⟩
  · intro a
    calc
      t ((encIn a).length) ≤ ct * ((encIn a).length + 1) ^ dt := hct _
      _ ≤ max ct cs * ((encIn a).length + 1) ^ max dt ds :=
        Nat.mul_le_mul (le_max_left _ _)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  · intro a
    calc
      s ((encIn a).length) ≤ cs * ((encIn a).length + 1) ^ ds := hcs _
      _ ≤ max ct cs * ((encIn a).length + 1) ^ max dt ds :=
        Nat.mul_le_mul (le_max_right _ _)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))

end Turing.MultiTapeTM

namespace Cslib

/-- Lift a scaled power bound `x ≤ K * B ^ e` into a homogeneous degree-`D` bound
`c * x ^ d ≤ c * K ^ d * B ^ D` whenever `1 ≤ B` and `e * d ≤ D`. -/
theorem mul_pow_le_scale {B e D d x K c : ℕ} (hB : 1 ≤ B) (heD : e * d ≤ D)
    (hx : x ≤ K * B ^ e) : c * x ^ d ≤ c * K ^ d * B ^ D := by
  calc c * x ^ d ≤ c * (K * B ^ e) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hx d)
    _ = c * K ^ d * B ^ (e * d) := by rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc]
    _ ≤ c * K ^ d * B ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB heD)

/-- Lift a linear bound `x ≤ K * B` into a homogeneous degree-`D` bound
`c * x ^ d ≤ c * K ^ d * B ^ D` whenever `1 ≤ B` and `d ≤ D`. -/
theorem mul_pow_le_lin {B D d x K c : ℕ} (hB : 1 ≤ B) (hd : d ≤ D)
    (hx : x ≤ K * B) : c * x ^ d ≤ c * K ^ d * B ^ D :=
  mul_pow_le_scale (e := 1) hB (by simpa using hd) (by simpa using hx)

end Cslib
