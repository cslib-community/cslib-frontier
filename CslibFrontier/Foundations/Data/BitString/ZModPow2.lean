/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Binary
public import Mathlib.Data.ZMod.Basic

/-!
# Equivalence between `k`-bit strings and `ZMod (2 ^ k)`

Identifies `BitString k` (LSB-first bit vectors, via `Cslib.BitString.equivFin`) with the ring
`ZMod (2 ^ k)` (`Cslib.BitString.equivZModPow2`), together with binary digit expansion and bit
extraction formulas (`equivZModPow2_eq_sum`, `equivZModPow2_symm_apply`).

## Main definitions

* `Cslib.BitString.equivZModPow2`: LSB-first equivalence `BitString k ≃ ZMod (2 ^ k)`.

## Main results

* `Cslib.BitString.equivZModPow2_eq_sum`: weighted binary sum formula
  `∑ j : Fin k, if bits j then (2 ^ j.val : ZMod (2 ^ k)) else 0`.
* `Cslib.BitString.equivZModPow2_symm_apply`: bit `j` of `(equivZModPow2 k).symm x` is
  `x.val.testBit j.val`.
-/

@[expose] public section

namespace Cslib.BitString

/-- LSB-first equivalence between `k`-bit strings (`BitString k`, via `BitString.equivFin`) and
`ZMod (2 ^ k)`. -/
def equivZModPow2 (k : ℕ) : BitString k ≃ ZMod (2 ^ k) where
  toFun bits := ((equivFin k bits).val : ZMod (2 ^ k))
  invFun x := (equivFin k).symm ⟨x.val, x.val_lt⟩
  left_inv bits := by
    simp only [ZMod.val_natCast_of_lt (equivFin k bits).isLt, Fin.eta, Equiv.symm_apply_apply]
  right_inv x := by
    simp only [Equiv.apply_symm_apply, ZMod.natCast_zmod_val]

/-- `equivZModPow2 k bits` equals the weighted binary sum `∑ j, if bits j then 2^j else 0`. -/
theorem equivZModPow2_eq_sum (k : ℕ) (bits : BitString k) :
    equivZModPow2 k bits = ∑ j : Fin k, if bits j then (2 ^ j.val : ZMod (2 ^ k)) else 0 := by
  simp only [equivZModPow2, Equiv.coe_fn_mk, val_equivFin_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases bits j <;> simp

/-- Bit `j` of `(equivZModPow2 k).symm x` is `x.val.testBit j.val`. -/
@[simp] theorem equivZModPow2_symm_apply (k : ℕ) (x : ZMod (2 ^ k)) (j : Fin k) :
    (equivZModPow2 k).symm x j = x.val.testBit j.val :=
  equivFin_symm_apply ⟨x.val, x.val_lt⟩ j

end Cslib.BitString
