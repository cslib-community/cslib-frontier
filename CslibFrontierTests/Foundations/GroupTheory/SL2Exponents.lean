/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.GroupTheory.SL2Basic
import CslibFrontier.Foundations.GroupTheory.SL2Exponents
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Non-Vacuity Tests for `SL2Exponents`

Checks concrete exponents and exponent-drop witnesses at `q = 2, 3, 5`, the sharp `k = 2`
dihedral boundary, and the `p = 2, a = 1, H = Unit` product exponent-drop boundary case.
-/

namespace CslibFrontierTests.Foundations.GroupTheory.SL2Exponents

open Cslib.GroupTheory.SL2Exponents

example :
    let _h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _f3 : Fintype (GaloisField 3 1) := Fintype.ofFinite (GaloisField 3 1)
    let _f5 : Fintype (GaloisField 5 1) := Fintype.ofFinite (GaloisField 5 1)
    Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 3 1)) = 12 ∧
    Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 3 1)) = 6 ∧
    Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 5 1)) = 60 ∧
    Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 5 1)) = 30 := by
  let _h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _f3 : Fintype (GaloisField 3 1) := Fintype.ofFinite (GaloisField 3 1)
  let _f5 : Fintype (GaloisField 5 1) := Fintype.ofFinite (GaloisField 5 1)
  have hrc3 : ringChar (GaloisField 3 1) = 3 := ringChar.eq (GaloisField 3 1) 3
  have hrc5 : ringChar (GaloisField 5 1) = 5 := ringChar.eq (GaloisField 5 1) 5
  have hcard3 : Fintype.card (GaloisField 3 1) = 3 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 1 (by decide : 1 ≠ 0), pow_one]
  have hcard5 : Fintype.card (GaloisField 5 1) = 5 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 1 (by decide : 1 ≠ 0), pow_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exponent_sl2_odd (by rw [hrc3]; decide), hrc3, hcard3]
    decide
  · rw [exponent_psl2_odd (by rw [hrc3]; decide), hrc3, hcard3]
    decide
  · rw [exponent_sl2_odd (by rw [hrc5]; decide), hrc5, hcard5]
    decide
  · rw [exponent_psl2_odd (by rw [hrc5]; decide), hrc5, hcard5]
    decide

example :
    let _h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 ∧
      Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
  let _h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let SL2 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)
  have hcard : Fintype.card SL2 = 6 := by
    rw [← Nat.card_eq_fintype_card, Cslib.GroupTheory.card_sl2 (ZMod 2), ZMod.card]
    decide
  have hdvd6 : Monoid.exponent SL2 ∣ 6 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun g => hcard ▸ pow_card_eq_one (x := g)
  let u : SL2 := ⟨!![1, 1; 0, 1], by
    rw [Matrix.det_fin_two_of]
    rfl⟩
  let c : SL2 := ⟨!![0, 1; 1, 1], by
    rw [Matrix.det_fin_two_of]
    rfl⟩
  have hu_ord : orderOf u = 2 :=
    orderOf_eq_prime
      (Subtype.ext (by
        rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
        decide))
      (fun h => (by decide : (1 : ZMod 2) ≠ 0) (congrFun (congrFun (congrArg Subtype.val h) 0) 1))
  have hc_ord : orderOf c = 3 :=
    orderOf_eq_prime
      (Subtype.ext (by
        rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
        decide))
      (fun h => (by decide : (0 : ZMod 2) ≠ 1) (congrFun (congrFun (congrArg Subtype.val h) 0) 0))
  have hu2 : 2 ∣ Monoid.exponent SL2 :=
    dvd_trans (dvd_of_eq hu_ord.symm) (Monoid.order_dvd_exponent u)
  have hc3 : 3 ∣ Monoid.exponent SL2 :=
    dvd_trans (dvd_of_eq hc_ord.symm) (Monoid.order_dvd_exponent c)
  have h6dvd : 6 ∣ Monoid.exponent SL2 :=
    (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hu2 hc3
  have hexpSL : Monoid.exponent SL2 = 6 := Nat.dvd_antisymm hdvd6 h6dvd
  have hrc2 : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  exact ⟨hexpSL, (exponent_sl2_eq_psl2_of_char_two hrc2).symm.trans hexpSL⟩

example :
    let G := DihedralGroup (2 ^ (2 - 1))
    let Z := Subgroup.center G
    Monoid.exponent G = 2 ∧
      padicValNat 2 (Monoid.exponent G) = 1 ∧
      padicValNat 2 (Monoid.exponent (G ⧸ Z)) < 1 := by
  have hdrop := dihedral_two_exponent_drop (k := 2) (by decide)
  have hexp : Monoid.exponent (DihedralGroup (2 ^ (2 - 1))) = 2 := by
    rw [DihedralGroup.exponent]
    decide
  exact ⟨hexp, hdrop.left, hdrop.right⟩

example :
    let G := Multiplicative (ZMod (2 ^ 1)) × Unit
    let Z : Subgroup G := (⊤ : Subgroup (Multiplicative (ZMod (2 ^ 1)))).prod ⊥
    Z ≤ Subgroup.center G ∧
      padicValNat 2 (Monoid.exponent G) = 1 ∧
      padicValNat 2 (Monoid.exponent (G ⧸ Z)) < 1 :=
  prod_zmod_exponent_drop Nat.prime_two (by
    have hexp : Monoid.exponent Unit = 1 := Monoid.exp_eq_one_of_subsingleton
    rw [hexp, Nat.padicValNat_def, multiplicity_one_right]
    decide)

end CslibFrontierTests.Foundations.GroupTheory.SL2Exponents
