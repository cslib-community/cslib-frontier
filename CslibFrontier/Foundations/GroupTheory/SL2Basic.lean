/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Ring

/-!
# Basic Group-Theoretic Facts for `SL₂(F)`

Shared elementary group-theoretic facts for `Matrix.SpecialLinearGroup (Fin 2) F` with zero
`Real` or `Complex` dependencies (`assert_not_exists Real`, `assert_not_exists Complex`):

* Exact finite-field cardinality `|SL₂(F)| = q (q² - 1)` (`card_sl2`), built on Mathlib's
  `Matrix.card_SL_field`.
* Exact central-involution non-triviality (`sl2_neg_one_ne_one_iff`) and center characterization
  (`mem_center_sl2_iff`).

Consumed by `CslibFrontier.Foundations.GroupTheory.HallSubgroupsAndPSL2Dichotomy` and
`CslibFrontier.Foundations.GroupTheory.GowersQuasirandomGroupsAndSL2`.

## Main results

* `Cslib.GroupTheory.card_sl2`: `Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = q * (q ^ 2 - 1)`
  for every finite field `F` of size `q = Fintype.card F`.
* `Cslib.GroupTheory.sl2_neg_one_ne_one_iff`: `(-1 : SL₂(F)) ≠ 1 ↔ (2 : F) ≠ 0` over any
  commutative ring `F`.
* `Cslib.GroupTheory.mem_center_sl2_iff`: exact identification `Z(SL₂(F)) = {1, -1}` over any
  integral domain `F`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.GroupTheory

/-- Exact cardinality of `SL₂(F)` over any finite field `F`: `|SL₂(F)| = q (q² - 1)`. -/
theorem card_sl2 (F : Type*) [Field F] [Fintype F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  rw [Matrix.card_SL_field (𝔽 := F) 2, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one]
  set q := Fintype.card F
  have hsub : q ^ 2 - q = (q - 1) * q := by
    rw [Nat.sub_mul, one_mul, sq]
  rw [hsub, show (q ^ 2 - 1) * ((q - 1) * q) = (q - 1) * (q * (q ^ 2 - 1)) by ring]
  exact Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt Fintype.one_lt_card)

/-- `(-1 : SL₂(F)) ≠ 1` if and only if `(2 : F) ≠ 0`. -/
theorem sl2_neg_one_ne_one_iff (F : Type*) [CommRing F] :
    (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ≠ 1 ↔ (2 : F) ≠ 0 := by
  constructor
  · intro hne h2
    apply hne
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
    have hneg1 : (-1 : F) = 1 := by
      calc
        (-1 : F) = -1 + 2 := by rw [h2, add_zero]
        _ = 1 := by ring
    ext i j
    simp only [Matrix.neg_apply, Matrix.one_apply]
    split_ifs
    · exact hneg1
    · exact neg_zero
  · intro h2 heq
    apply h2
    have h00 := congrFun (congrFun (congrArg Subtype.val heq) 0) 0
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.neg_apply, Matrix.one_apply_eq] at h00
    exact (one_add_one_eq_two (R := F)).symm.trans (add_eq_zero_iff_neg_eq.mpr h00)

/-- Exact element characterization of `Z(SL₂(F))`: `g ∈ Z(SL₂(F)) ↔ g = 1 ∨ g = -1`. -/
theorem mem_center_sl2_iff {F : Type*} [CommRing F] [IsDomain F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ↔ g = 1 ∨ g = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨r, hr2, hsc⟩
    rcases sq_eq_one_iff.mp hr2 with rfl | rfl
    · left
      exact Subtype.ext (by rw [← hsc, map_one]; rfl)
    · right
      exact Subtype.ext (by rw [← hsc, map_neg, map_one]; rfl)
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow 2, by rw [map_one]; rfl⟩
    · exact ⟨-1, by ring, by rw [map_neg, map_one]; rfl⟩

end Cslib.GroupTheory
