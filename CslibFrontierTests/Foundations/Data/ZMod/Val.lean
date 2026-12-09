/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Data.ZMod.Val

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Foundations.Data.ZMod.Val`

Concrete checks on moduli `1`, `5`, `6`, `7`, and `12` covering `ZMod.finEquiv_val`,
`ZMod.finEquiv_apply_eq_natCast`, `ZMod.finEquiv_symm_val`, `ZMod.val_sub_eq_add_sub_mod`
(wrap-around, non-wrap, and equal residues), and `ZMod.unitOfCoprime_coe_val` on identity and
non-identity units.
-/

namespace CslibFrontierTests.Foundations.Data.ZMod.Val

-- `ZMod.finEquiv_val` on `m = 1`, primes `5`/`7`, and composites `6`/`12`.
example :
    (ZMod.finEquiv 1 ⟨0, by decide⟩).val = 0 ∧
      (ZMod.finEquiv 5 ⟨3, by decide⟩).val = 3 ∧
      (ZMod.finEquiv 6 ⟨4, by decide⟩).val = 4 ∧
      (ZMod.finEquiv 7 ⟨6, by decide⟩).val = 6 ∧
      (ZMod.finEquiv 12 ⟨11, by decide⟩).val = 11 := by
  simp only [ZMod.finEquiv_val]
  decide

-- `ZMod.finEquiv_apply_eq_natCast` on `m = 1`, primes `5`/`7`, and composites `6`/`12`.
example :
    ZMod.finEquiv 1 ⟨0, by decide⟩ = (0 : ZMod 1) ∧
      ZMod.finEquiv 5 ⟨4, by decide⟩ = (4 : ZMod 5) ∧
      ZMod.finEquiv 6 ⟨5, by decide⟩ = (5 : ZMod 6) ∧
      ZMod.finEquiv 7 ⟨2, by decide⟩ = (2 : ZMod 7) ∧
      ZMod.finEquiv 12 ⟨7, by decide⟩ = (7 : ZMod 12) := by
  simp only [ZMod.finEquiv_apply_eq_natCast]
  decide

-- `ZMod.finEquiv_symm_val` on `m = 1`, primes `5`/`7`, and composites `6`/`12`.
example :
    ((ZMod.finEquiv 1).symm (0 : ZMod 1)).val = 0 ∧
      ((ZMod.finEquiv 5).symm (3 : ZMod 5)).val = 3 ∧
      ((ZMod.finEquiv 6).symm (5 : ZMod 6)).val = 5 ∧
      ((ZMod.finEquiv 7).symm (10 : ZMod 7)).val = 3 ∧
      ((ZMod.finEquiv 12).symm (-1 : ZMod 12)).val = 11 := by
  simp only [ZMod.finEquiv_symm_val]
  decide

-- `ZMod.val_sub_eq_add_sub_mod`: wrap-around (`u.val < v.val`).
example :
    ((1 : ZMod 5) - (4 : ZMod 5)).val = 2 ∧
      ((2 : ZMod 7) - (6 : ZMod 7)).val = 3 ∧
      ((3 : ZMod 12) - (10 : ZMod 12)).val = 5 := by
  simp only [ZMod.val_sub_eq_add_sub_mod]
  decide

-- `ZMod.val_sub_eq_add_sub_mod`: non-wrap (`v.val ≤ u.val`).
example :
    ((5 : ZMod 7) - (2 : ZMod 7)).val = 3 ∧
      ((5 : ZMod 6) - (1 : ZMod 6)).val = 4 ∧
      ((11 : ZMod 12) - (4 : ZMod 12)).val = 7 := by
  simp only [ZMod.val_sub_eq_add_sub_mod]
  decide

-- `ZMod.val_sub_eq_add_sub_mod`: equal residues (`u = v`) and modulus `1`.
example :
    ((0 : ZMod 1) - (0 : ZMod 1)).val = 0 ∧
      ((4 : ZMod 7) - (4 : ZMod 7)).val = 0 ∧
      ((9 : ZMod 12) - (9 : ZMod 12)).val = 0 := by
  simp only [ZMod.val_sub_eq_add_sub_mod]
  decide

-- `ZMod.unitOfCoprime_coe_val`: modulus `1` and non-identity units (default and explicit proofs).
example :
    let u₁ : (ZMod 1)ˣ := 1
    let u₅ : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by decide)
    let u₆ : (ZMod 6)ˣ := ZMod.unitOfCoprime 5 (by decide)
    let u₇ : (ZMod 7)ˣ := ZMod.unitOfCoprime 4 (by decide)
    let u₁₂ : (ZMod 12)ˣ := ZMod.unitOfCoprime 7 (by decide)
    u₅ ≠ 1 ∧ u₆ ≠ 1 ∧ u₇ ≠ 1 ∧ u₁₂ ≠ 1 ∧
      ZMod.unitOfCoprime (u₁ : ZMod 1).val (ZMod.val_coe_unit_coprime u₁) = u₁ ∧
      ZMod.unitOfCoprime (u₅ : ZMod 5).val (ZMod.val_coe_unit_coprime u₅) = u₅ ∧
      ZMod.unitOfCoprime (u₆ : ZMod 6).val (ZMod.val_coe_unit_coprime u₆) = u₆ ∧
      ZMod.unitOfCoprime (u₇ : ZMod 7).val (by decide) = u₇ ∧
      ZMod.unitOfCoprime (u₁₂ : ZMod 12).val (by decide) = u₁₂ := by
  refine ⟨by decide, by decide, by decide, by decide,
    ZMod.unitOfCoprime_coe_val _,
    ZMod.unitOfCoprime_coe_val _,
    ZMod.unitOfCoprime_coe_val _,
    ZMod.unitOfCoprime_coe_val _ _,
    ZMod.unitOfCoprime_coe_val _ _⟩

end CslibFrontierTests.Foundations.Data.ZMod.Val
