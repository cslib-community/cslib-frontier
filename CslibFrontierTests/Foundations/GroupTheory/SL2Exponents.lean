/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.GroupTheory.SL2Exponents
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Non-Vacuity Tests for `SL2Exponents`

Checks concrete exponents and exponent-drop witnesses at `q = 2, 3, 5`, `PSL₂(𝔽₅) ≃* A₅`, and
the `p = 2, a = 1, H = Unit` product exponent-drop boundary case.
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
  · rw [exponent_sl2_odd (by rw [hrc3]; decide), hrc3, hcard3]; decide
  · rw [exponent_psl2_odd (by rw [hrc3]; decide), hrc3, hcard3]; decide
  · rw [exponent_sl2_odd (by rw [hrc5]; decide), hrc5, hcard5]; decide
  · rw [exponent_psl2_odd (by rw [hrc5]; decide), hrc5, hcard5]; decide

example :
    let _h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Monoid.exponent (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 1)) =
      Monoid.exponent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 1)) :=
  let _h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exponent_sl2_eq_psl2_of_char_two (ringChar.eq (GaloisField 2 1) 2)

example :
    Nonempty
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5) ≃* alternatingGroup (Fin 5)) :=
  psl2_zmod5_mulEquiv_alternating5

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
