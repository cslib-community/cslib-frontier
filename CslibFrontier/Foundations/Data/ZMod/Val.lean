/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Data/ZMod/Basic.lean)

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic

/-!
# Canonical natural-number representatives in `ZMod`

Identities for `ZMod.val`, `ZMod.finEquiv`, residue subtraction, and `ZMod.unitOfCoprime`.

## Main results

* `ZMod.finEquiv_val`: `(ZMod.finEquiv m i).val = i.val`.
* `ZMod.finEquiv_apply_eq_natCast`: `ZMod.finEquiv m i = (i.val : ZMod m)`.
* `ZMod.finEquiv_symm_val`: `((ZMod.finEquiv m).symm z).val = z.val`.
* `ZMod.val_sub_eq_add_sub_mod`: `(u - v).val = (u.val + m - v.val) % m`.
* `ZMod.unitOfCoprime_coe_val`: `ZMod.unitOfCoprime (u : ZMod m).val h = u`.
-/

public section

namespace ZMod

/-- For positive `m`, the canonical representative of `ZMod.finEquiv m i` is `i.val`. -/
theorem finEquiv_val {m : ℕ} [NeZero m] (i : Fin m) : (ZMod.finEquiv m i).val = i.val := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rfl

/-- For positive `m`, `ZMod.finEquiv m i` equals the natural-number cast of `i.val`. -/
theorem finEquiv_apply_eq_natCast {m : ℕ} [NeZero m] (i : Fin m) :
    ZMod.finEquiv m i = (i.val : ZMod m) := by
  rw [← ZMod.natCast_zmod_val (ZMod.finEquiv m i), finEquiv_val]

/-- For positive `m`, the inverse of `ZMod.finEquiv m` preserves canonical representatives. -/
theorem finEquiv_symm_val {m : ℕ} [NeZero m] (z : ZMod m) :
    ((ZMod.finEquiv m).symm z).val = z.val := by
  rw [← finEquiv_val, RingEquiv.apply_symm_apply]

/-- For positive `m`, the canonical representative of `u - v` is `(u.val + m - v.val) % m`. -/
theorem val_sub_eq_add_sub_mod {m : ℕ} [NeZero m] (u v : ZMod m) :
    (u - v).val = (u.val + m - v.val) % m := by
  have hv : v.val ≤ u.val + m := (ZMod.val_lt v).le.trans (Nat.le_add_left m u.val)
  rw [← ZMod.val_natCast (n := m), Nat.cast_sub hv, Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- For positive `m`, rebuilding a unit from its canonical representative recovers the unit. -/
theorem unitOfCoprime_coe_val {m : ℕ} [NeZero m] (u : (ZMod m)ˣ)
    (h : Nat.Coprime (u : ZMod m).val m := ZMod.val_coe_unit_coprime u) :
    ZMod.unitOfCoprime (u : ZMod m).val h = u :=
  Units.ext <| by rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

end ZMod
