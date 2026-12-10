/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Ring

/-!
# Basic Group-Theoretic Facts for `SL₂(F)`

Shared elementary group-theoretic facts for `Matrix.SpecialLinearGroup (Fin 2) F` with zero
`Real` or `Complex` dependencies (`assert_not_exists Real`, `assert_not_exists Complex`):

* Exact finite-field cardinality `|SL₂(F)| = q (q² - 1)` (`card_sl2`), built on Mathlib's
  `Matrix.card_SL_field`.
* Determinant-one Cayley–Hamilton identity `A² = tr(A) • A - I` (`sl2_cayley_hamilton`).
* Exact center and unique-involution characterizations (`sl2_neg_one_ne_one_iff`,
  `orderOf_sl2_neg_one`, `mem_center_sl2_iff`, `eq_one_or_neg_one_of_sq_eq_one`,
  `orderOf_eq_two_iff_eq_neg_one`).

Consumed by `CslibFrontier.Foundations.GroupTheory.HallSubgroupsAndPSL2Dichotomy`,
`CslibFrontier.Foundations.GroupTheory.GowersQuasirandomGroupsAndSL2`,
`CslibFrontier.Foundations.GroupTheory.SL2Exponents`, and
`CslibFrontier.Foundations.RepresentationTheory.SL2CentralInvolution`.

## Main results

* `Cslib.GroupTheory.card_sl2`: `Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = q * (q ^ 2 - 1)`
  for every finite field `F` of size `q = Fintype.card F`.
* `Cslib.GroupTheory.sl2_cayley_hamilton`: `A.val ^ 2 = A.val.trace • A.val - 1` for every
  `A ∈ SL₂(F)` over a commutative ring `F`.
* `Cslib.GroupTheory.mem_center_sl2_iff`: exact identification `Z(SL₂(F)) = {1, -1}` over any
  integral domain `F`.
* `Cslib.GroupTheory.eq_one_or_neg_one_of_sq_eq_one` and
  `Cslib.GroupTheory.orderOf_eq_two_iff_eq_neg_one`: `-1` is the unique involution in `SL₂(F)`
  over any integral domain `F` with `(2 : F) ≠ 0`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.GroupTheory

open scoped Matrix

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

/-- Determinant-one Cayley–Hamilton identity for `2 × 2` matrices in `SL₂(F)`:
`A.val ^ 2 = A.val.trace • A.val - 1`. -/
theorem sl2_cayley_hamilton {F : Type*} [CommRing F]
    (A : Matrix.SpecialLinearGroup (Fin 2) F) :
    A.val ^ 2 = A.val.trace • A.val - 1 := by
  nontriviality F
  set M : Matrix (Fin 2) (Fin 2) F := A.val
  have hch := Matrix.aeval_self_charpoly M
  simp only [Matrix.charpoly_fin_two, map_add, map_sub, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, Polynomial.aeval_mul] at hch
  rw [show M.det = 1 from A.property, map_one, ← Algebra.smul_def] at hch
  exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp (by rw [← hch]; abel))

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

/-- Whenever `(2 : F) ≠ 0`, `(-1 : SL₂(F))` has exact multiplicative order `2`. -/
theorem orderOf_sl2_neg_one (F : Type*) [CommRing F] (h2 : (2 : F) ≠ 0) :
    orderOf (-1 : Matrix.SpecialLinearGroup (Fin 2) F) = 2 := by
  refine orderOf_eq_prime ?_ ((sl2_neg_one_ne_one_iff F).mpr h2)
  rw [neg_sq, one_pow]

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

/-- **Unique involution theorem for `SL₂(F)` (`(2 : F) ≠ 0`):** over any integral domain `F` with
`(2 : F) ≠ 0`, every element `g ∈ SL₂(F)` with `g ^ 2 = 1` is central (`g = 1 ∨ g = -1`). -/
theorem eq_one_or_neg_one_of_sq_eq_one {F : Type*} [CommRing F] [IsDomain F] (h2 : (2 : F) ≠ 0)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    g ^ 2 = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg2
    have hAA : g.val ^ 2 = (1 : Matrix (Fin 2) (Fin 2) F) := by
      have hval := congrArg Subtype.val hg2
      simpa only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one] using hval
    have hch := sl2_cayley_hamilton g
    rw [hAA] at hch
    set t : F := g.val.trace
    have hsmul : t • g.val = (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [two_smul]
      exact (eq_sub_iff_add_eq.mp hch).symm
    have hentry : ∀ i j, t * g.val i j = if i = j then 2 else 0 := fun i j => by
      have h := congrFun (congrFun hsmul i) j
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
      exact h
    have h00 : t * g.val 0 0 = 2 := by simpa only [↓reduceIte] using hentry 0 0
    have h11 : t * g.val 1 1 = 2 := by simpa only [↓reduceIte] using hentry 1 1
    have ht0 : t ≠ 0 := by
      intro ht
      rw [ht, zero_mul] at h00
      exact h2 h00.symm
    have h01 : g.val 0 1 = 0 :=
      (mul_eq_zero.mp (by
        simpa only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] using hentry 0 1)).resolve_left ht0
    have h10 : g.val 1 0 = 0 :=
      (mul_eq_zero.mp (by
        simpa only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] using hentry 1 0)).resolve_left ht0
    have hdiag : g.val 0 0 = g.val 1 1 := mul_left_cancel₀ ht0 (h00.trans h11.symm)
    have hdet : g.val 0 0 ^ 2 = 1 := by
      have h := g.property
      rw [Matrix.det_fin_two, ← hdiag, h01, h10, mul_zero, sub_zero, ← sq] at h
      exact h
    rcases sq_eq_one_iff.mp hdet with h1 | hm1
    · left
      ext i j
      match i, j with
      | 0, 0 => exact h1
      | 0, 1 => exact h01
      | 1, 0 => exact h10
      | 1, 1 => exact hdiag.symm.trans h1
    · right
      ext i j
      match i, j with
      | 0, 0 => exact hm1
      | 0, 1 =>
        simp only [h01, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
          Matrix.neg_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), neg_zero]
      | 1, 0 =>
        simp only [h10, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
          Matrix.neg_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero]
      | 1, 1 =>
        simp only [← hdiag, hm1, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply, Matrix.one_apply_eq]
  · rintro (rfl | rfl)
    · exact one_pow 2
    · rw [neg_sq, one_pow]

/-- When `(2 : F) ≠ 0`, `(-1 : SL₂(F))` is the unique element of order `2` in `SL₂(F)`. -/
theorem orderOf_eq_two_iff_eq_neg_one {F : Type*} [CommRing F] [IsDomain F] (h2 : (2 : F) ≠ 0)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    orderOf g = 2 ↔ g = -1 := by
  constructor
  · intro ho
    have hsq : g ^ 2 = 1 := by simpa only [ho] using pow_orderOf_eq_one g
    rcases (eq_one_or_neg_one_of_sq_eq_one h2 g).mp hsq with rfl | rfl
    · simp only [orderOf_one] at ho
      omega
    · rfl
  · rintro rfl
    exact orderOf_sl2_neg_one F h2

end Cslib.GroupTheory
