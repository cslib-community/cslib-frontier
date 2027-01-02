/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/ZMod/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic

/-!
# Casting `ZMod.val` across equal moduli

Helper lemmas for transporting `ZMod.val` across a propositional modulus equality `p = q` without
introducing dependent casts.

## Main results

* `Cslib.ForMathlib.ZMod.natCast_val_of_eq`: `((n : ZMod p).val : ZMod q) = (n : ZMod q)` whenever
  `p = q` (including `p = q = 0`).
* `Cslib.ForMathlib.ZMod.val_inj_of_eq`: `x = y` whenever `(x.val : ZMod q) = (y.val : ZMod q)`,
  `p = q`, and `[NeZero p]`.
-/

public section

namespace Cslib.ForMathlib.ZMod

/-- Casting `((n : ZMod p).val : ZMod q)` along an equality `p = q` reduces to `(n : ZMod q)`
(including `p = q = 0`, where `ZMod 0 = ℤ`). -/
theorem natCast_val_of_eq {p q : ℕ} (h : p = q) (n : ℕ) :
    ((n : ZMod p).val : ZMod q) = (n : ZMod q) := by
  subst h
  cases p with
  | zero => exact congrArg (Nat.cast : ℕ → ℤ) (Int.natAbs_natCast n)
  | succ _ => exact ZMod.natCast_zmod_val _

/-- Injectivity of `fun x : ZMod p => (x.val : ZMod q)` along `p = q` for `p ≠ 0`. -/
theorem val_inj_of_eq {p q : ℕ} [NeZero p] (h : p = q) {x y : ZMod p}
    (hxy : (x.val : ZMod q) = (y.val : ZMod q)) : x = y := by
  subst h
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hxy

private example :
    ((12 : ZMod 0).val : ZMod 0) = (12 : ZMod 0) ∧
      ((12 : ZMod 5).val : ZMod (2 + 3)) = (12 : ZMod (2 + 3)) :=
  ⟨natCast_val_of_eq rfl 12, natCast_val_of_eq (by decide) 12⟩

private example {x y : ZMod 5} (h : (x.val : ZMod (2 + 3)) = (y.val : ZMod (2 + 3))) : x = y :=
  val_inj_of_eq (by decide) h

end Cslib.ForMathlib.ZMod
