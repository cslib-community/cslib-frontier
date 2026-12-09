/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.GowersQuasirandomGroupsAndSL2
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Subrepresentation

import CslibFrontier.Foundations.GroupTheory.HallSubgroupsAndPSL2Dichotomy
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cardinality of `SL₂(𝔽_p)` and Subgroup / Representation Properties of `{-I, +I}`

This module establishes the finite-field order divisibility of `SL₂(F)` and the subgroup and
representation-theoretic properties of its central involution subgroup `Z(SL₂(F)) = {-I, +I}`,
providing the clean algebraic foundation for `SL₂(𝔽_p)` Gowers flattening and central-twist CFI
constructions with zero `Real` or `Complex` dependencies (`assert_not_exists Real` and
`assert_not_exists Complex`).

## Main definitions

* `Cslib.RepresentationTheory.SL2CentralInvolution.negOneSL`: the scalar involution `-I₂` in
  `Matrix.SpecialLinearGroup (Fin 2) F`.
* `Cslib.RepresentationTheory.SL2CentralInvolution.centralEvenPart` and
  `Cslib.RepresentationTheory.SL2CentralInvolution.centralOddPart`: the `Z`-even and `Z`-odd
  (central-twist) projection operators on `G → K` for any central involution `z` when `(2 : K) ≠ 0`.
* `Cslib.RepresentationTheory.SL2CentralInvolution.evenSubrep` and
  `Cslib.RepresentationTheory.SL2CentralInvolution.oddSubrep`: the `(+1)`- and `(-1)`-eigenspace
  subrepresentations of `negOneSL F` for any `K`-representation of `SL₂(F)`.

## Main results

1. **Order of `SL₂(𝔽_p)` and odd-characteristic divisibility:**
   * `Cslib.RepresentationTheory.SL2CentralInvolution.card_sl2_zmod`:
     `Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1)` for prime `p`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.twentyFour_dvd_card_sl2_of_ringChar_ne_two`:
     `24 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F)` for every finite field `F` of odd
     characteristic (`ringChar F ≠ 2`).
2. **Central involution `{-I, +I}` and unique-involution subgroup properties:**
   * `Cslib.RepresentationTheory.SL2CentralInvolution.orderOf_negOneSL`: `orderOf (negOneSL F) = 2`
     whenever `(2 : F) ≠ 0`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.mem_center_sl2_iff_eq_one_or_negOneSL` and
     `Cslib.RepresentationTheory.SL2CentralInvolution.center_sl2_eq_zpowers_negOneSL`: exact
     identification `Z(SL₂(F)) = {1, -I} = ⟨-I⟩`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.eq_one_or_negOneSL_of_sq_eq_one`: `-I` is the
     unique involution in `SL₂(F)` whenever `(2 : F) ≠ 0` (`g ^ 2 = 1 ↔ g = 1 ∨ g = -I`).
   * `Cslib.RepresentationTheory.SL2CentralInvolution.disjoint_center_iff_not_two_dvd_card` and
     `Cslib.RepresentationTheory.SL2CentralInvolution.eq_top_of_sup_center_eq_top`: every even-order
     subgroup contains `-I`, and `Z(SL₂(F))` admits no proper supplement (hence no subgroup
     complement) over every finite field `F`.
3. **Normal-subgroup trichotomy and representation parity decomposition:**
   * `Cslib.RepresentationTheory.SL2CentralInvolution.normal_subgroup_sl2_trichotomy`: for every
     finite field `F` with `4 ≤ Fintype.card F`, every normal subgroup of `SL₂(F)` is `⊥`,
     `Z(SL₂(F))`, or `⊤`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.injective_iff_apply_negOneSL_ne_one`: for
     `4 ≤ Fintype.card F` and `ringChar F ≠ 2`, a homomorphism `φ : SL₂(F) →* H` is injective
     if and only if `φ (-I) ≠ 1`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.isCompl_evenSubrep_oddSubrep` and
     `isIrreducible_injective_iff_negOneSL_eq_neg_id`: direct-sum decomposition `V = V₊ ⊕ V₋` of
     any `K`-representation (`(2 : K) ≠ 0`), and equivalence between faithfulness and
     `ρ (-I) = -id` for irreducible representations.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.RepresentationTheory.SL2CentralInvolution

open scoped BigOperators Matrix

/-! ### 1. Cardinality `p(p² - 1)` of `SL₂(𝔽_p)` and odd-characteristic divisibility -/

/-- Exact cardinality of `SL₂(𝔽_p)` for any prime `p`: `|SL₂(𝔽_p)| = p * (p ^ 2 - 1)`. -/
theorem card_sl2_zmod (p : ℕ) [Fact p.Prime] :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) := by
  rw [Cslib.GroupTheory.card_sl2_fin_two (ZMod p), ZMod.card]

private theorem ringChar_prime_of_finite_field (F : Type*) [Field F] [Finite F] :
    (ringChar F).Prime := by
  have hcp : CharP F (ringChar F) := ringChar.charP F
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · exact hp
  · exfalso
    rw [h0] at hcp
    have : CharZero F := CharP.charP_to_charZero F
    exact (Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective).not_finite inferInstance

private theorem odd_card_of_ringChar_ne_two (F : Type*) [Field F] [Finite F]
    (h2 : ringChar F ≠ 2) : Odd (Nat.card F) := by
  let : Fintype F := Fintype.ofFinite F
  have hp : (ringChar F).Prime := ringChar_prime_of_finite_field F
  have hp_odd : Odd (ringChar F) := hp.odd_of_ne_two h2
  obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
  rw [Nat.card_eq_fintype_card, hcard]
  exact hp_odd.pow

/-- For every finite field `F`, `3 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F)`. -/
theorem three_dvd_card_sl2 (F : Type*) [Field F] [Finite F] :
    3 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) := by
  let : Fintype F := Fintype.ofFinite F
  let : DecidableEq F := Classical.decEq F
  rw [Nat.card_eq_fintype_card, Cslib.GroupTheory.card_sl2_fin_two F]
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hq1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
  have hq2 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [hq1, Nat.one_le_of_lt hq]
    ring
  have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _
  · rw [hq2]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by omega) _) _
  · rw [hq2]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by omega) _) _

/-- For every finite field `F` of odd characteristic (`ringChar F ≠ 2`),
`8 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F)`. -/
theorem eight_dvd_card_sl2_of_ringChar_ne_two (F : Type*) [Field F] [Finite F]
    (h2 : ringChar F ≠ 2) :
    8 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) := by
  let : Fintype F := Fintype.ofFinite F
  let : DecidableEq F := Classical.decEq F
  rw [Nat.card_eq_fintype_card, Cslib.GroupTheory.card_sl2_fin_two F]
  have hodd := odd_card_of_ringChar_ne_two F h2
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨k, hk⟩ := hodd
  have hsq : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by
    have h1 : 1 ≤ (2 * k + 1) ^ 2 := Nat.one_le_pow 2 (2 * k + 1) (by omega)
    zify [h1]
    ring
  rw [hk, hsq]
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
  refine dvd_mul_of_dvd_right ⟨m, ?_⟩ _
  rw [hm]
  ring

/-- For every finite field `F` of odd characteristic (`ringChar F ≠ 2`),
`24 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F)`. -/
theorem twentyFour_dvd_card_sl2_of_ringChar_ne_two (F : Type*) [Field F] [Finite F]
    (h2 : ringChar F ≠ 2) :
    24 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) := by
  have hcop : Nat.Coprime 3 8 := by decide
  exact (show 3 * 8 = 24 by decide) ▸
    hcop.mul_dvd_of_dvd_of_dvd (three_dvd_card_sl2 F) (eight_dvd_card_sl2_of_ringChar_ne_two F h2)

/-! ### 2. The central involution `-I₂` and unique-involution subgroup properties -/

/-- The scalar involution `-I₂` in `Matrix.SpecialLinearGroup (Fin 2) F`. -/
@[expose] def negOneSL (F : Type*) [CommRing F] : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨-1, by
    rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_one]
    ring⟩

/-- The underlying matrix of `negOneSL F` is `-1`. -/
@[simp]
theorem negOneSL_val (F : Type*) [CommRing F] :
    (negOneSL F).val = (-1 : Matrix (Fin 2) (Fin 2) F) := rfl

/-- The scalar involution `-I₂` satisfies `(-I₂) * (-I₂) = 1`. -/
@[simp]
theorem negOneSL_mul_self (F : Type*) [CommRing F] : negOneSL F * negOneSL F = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, negOneSL_val, neg_mul_neg, mul_one]
  rfl

/-- The scalar involution `-I₂` squares to `1`. -/
@[simp]
theorem negOneSL_sq (F : Type*) [CommRing F] : negOneSL F ^ 2 = 1 := by
  rw [sq, negOneSL_mul_self]

/-- The scalar involution `-I₂` is its own inverse. -/
@[simp]
theorem negOneSL_inv (F : Type*) [CommRing F] : (negOneSL F)⁻¹ = negOneSL F :=
  inv_eq_of_mul_eq_one_left (negOneSL_mul_self F)

/-- `-I₂ ≠ 1` in `SL₂(F)` if and only if `(2 : F) ≠ 0`. -/
theorem negOneSL_ne_one_iff (F : Type*) [CommRing F] :
    negOneSL F ≠ 1 ↔ (2 : F) ≠ 0 := by
  constructor
  · intro hne h2
    apply hne
    apply Subtype.ext
    rw [negOneSL_val, Matrix.SpecialLinearGroup.coe_one]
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
    simp only [negOneSL_val, Matrix.neg_apply, Matrix.one_apply_eq,
      Matrix.SpecialLinearGroup.coe_one] at h00
    have hadd : (1 : F) + 1 = 0 := add_eq_zero_iff_neg_eq.mpr h00
    calc
      (2 : F) = 1 + 1 := one_add_one_eq_two.symm
      _ = 0 := hadd

/-- Whenever `(2 : F) ≠ 0`, `negOneSL F` has exact multiplicative order `2`. -/
theorem orderOf_negOneSL (F : Type*) [CommRing F] (h2 : (2 : F) ≠ 0) :
    orderOf (negOneSL F) = 2 := by
  refine orderOf_eq_prime (negOneSL_sq F) ?_
  exact (negOneSL_ne_one_iff F).mpr h2

/-- `-I₂` belongs to the center `Z(SL₂(F))` over any commutative ring `F`. -/
theorem negOneSL_mem_center (F : Type*) [CommRing F] :
    negOneSL F ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  change g.val * (negOneSL F).val = (negOneSL F).val * g.val
  rw [negOneSL_val, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]

/-- Exact element characterization of `Z(SL₂(F))`: `g ∈ Z(SL₂(F)) ↔ g = 1 ∨ g = -I₂`. -/
theorem mem_center_sl2_iff_eq_one_or_negOneSL (F : Type*) [Field F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ↔ g = 1 ∨ g = negOneSL F := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨r, hr2, hsc⟩
    rcases sq_eq_one_iff.mp hr2 with rfl | rfl
    · left
      apply Subtype.ext
      rw [← hsc, map_one]
      rfl
    · right
      apply Subtype.ext
      rw [← hsc, map_neg, map_one, negOneSL_val]
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow 2, by rw [map_one]; rfl⟩
    · exact ⟨-1, by ring, by rw [map_neg, map_one, negOneSL_val]⟩

/-- The center `Z(SL₂(F))` equals the cyclic subgroup `Subgroup.zpowers (negOneSL F)`. -/
theorem center_sl2_eq_zpowers_negOneSL (F : Type*) [Field F] :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = Subgroup.zpowers (negOneSL F) := by
  ext g
  rw [mem_center_sl2_iff_eq_one_or_negOneSL, Subgroup.mem_zpowers_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left
      rw [zpow_mul, zpow_ofNat, negOneSL_sq, one_zpow]
    · right
      rw [zpow_add, zpow_mul, zpow_ofNat, negOneSL_sq, one_zpow, one_mul, zpow_one]

private theorem mat2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem cayley_hamilton_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * A - (A 0 0 + A 1 1) • A + (A 0 0 * A 1 1 - A 0 1 * A 1 0) • (1 : Matrix (Fin 2) (Fin 2) R) =
      0 := by
  apply mat2_ext <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Fin.sum_univ_two, smul_eq_mul, Matrix.zero_apply] <;>
    ring

/-- **Unique involution theorem for `SL₂(F)` (`(2 : F) ≠ 0`):** every element `g ∈ SL₂(F)` with
`g ^ 2 = 1` is central (`g = 1 ∨ g = -I₂`). -/
theorem eq_one_or_negOneSL_of_sq_eq_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    g ^ 2 = 1 ↔ g = 1 ∨ g = negOneSL F := by
  constructor
  · intro hg2
    have hAA : g.val * g.val = (1 : Matrix (Fin 2) (Fin 2) F) := by
      have := congrArg Subtype.val hg2
      simpa only [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
        using this
    have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.property
    have hch := cayley_hamilton_two g.val
    rw [hAA, hdet, one_smul] at hch
    set t : F := g.val 0 0 + g.val 1 1
    have hsmul : t • g.val = (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      have hsub : (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) - t • g.val = 0 := by
        rw [two_smul]
        calc
          (1 : Matrix (Fin 2) (Fin 2) F) + 1 - t • g.val = 1 - t • g.val + 1 := by abel
          _ = 0 := hch
      exact (sub_eq_zero.mp hsub).symm
    have h00 := congrFun (congrFun hsmul 0) 0
    have h01 := congrFun (congrFun hsmul 0) 1
    have h10 := congrFun (congrFun hsmul 1) 0
    have h11 := congrFun (congrFun hsmul 1) 1
    simp only [Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      smul_eq_mul, mul_one, mul_zero] at h00 h01 h10 h11
    have ht0 : t ≠ 0 := fun ht => by rw [ht, zero_mul] at h00; exact h2 h00.symm
    have hb0 : g.val 0 1 = 0 := (mul_eq_zero.mp h01).resolve_left ht0
    have hc0 : g.val 1 0 = 0 := (mul_eq_zero.mp h10).resolve_left ht0
    have had : g.val 0 0 = g.val 1 1 := mul_left_cancel₀ ht0 (h00.trans h11.symm)
    rw [hb0, hc0, mul_zero, sub_zero, ← had, ← sq] at hdet
    rcases sq_eq_one_iff.mp hdet with ha1 | ham1
    · left
      apply Subtype.ext
      apply mat2_ext ha1 hb0 hc0 (had.symm.trans ha1)
    · right
      apply Subtype.ext
      apply mat2_ext <;>
        simp only [negOneSL_val, Matrix.neg_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero]
      · exact ham1
      · exact hb0
      · exact hc0
      · exact had.symm.trans ham1
  · rintro (rfl | rfl)
    · exact one_pow 2
    · exact negOneSL_sq F

/-- When `(2 : F) ≠ 0`, `-I₂` is the unique element of order `2` in `SL₂(F)`. -/
theorem orderOf_eq_two_iff_eq_negOneSL {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    orderOf g = 2 ↔ g = negOneSL F := by
  constructor
  · intro ho
    have hsq : g ^ 2 = 1 := by
      simpa only [ho] using pow_orderOf_eq_one g
    rcases (eq_one_or_negOneSL_of_sq_eq_one h2 g).mp hsq with rfl | rfl
    · simp only [orderOf_one] at ho
      omega
    · rfl
  · rintro rfl
    exact orderOf_negOneSL F h2

private theorem two_ne_zero_of_ringChar_ne_two (F : Type*) [Field F] [Finite F]
    (h2 : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro hzero
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using hzero)
  exact h2 ((Nat.prime_dvd_prime_iff_eq (ringChar_prime_of_finite_field F) Nat.prime_two).mp hdvd)

/-- Every finite subgroup of `SL₂(F)` of even order contains `-I₂` (trivially when `(2 : F) = 0`,
where `-I₂ = 1`, and via Cauchy's theorem and unique-involution rigidity when `(2 : F) ≠ 0`). -/
theorem negOneSL_mem_of_even_card {F : Type*} [Field F]
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) [Finite H]
    (heven : 2 ∣ Nat.card H) : negOneSL F ∈ H := by
  by_cases h2 : (2 : F) = 0
  · have h1 : negOneSL F = 1 := by
      by_contra hne
      exact (negOneSL_ne_one_iff F).mp hne h2
    exact h1 ▸ H.one_mem
  · let : Fintype H := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card] at heven
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 heven
    have hcoe : orderOf (x : Matrix.SpecialLinearGroup (Fin 2) F) = 2 := by
      rw [Subgroup.orderOf_coe]
      exact hx
    have hx_eq : (x : Matrix.SpecialLinearGroup (Fin 2) F) = negOneSL F :=
      (orderOf_eq_two_iff_eq_negOneSL h2 _).mp hcoe
    exact hx_eq ▸ x.property

/-- A finite subgroup `H ≤ SL₂(F)` (`(2 : F) ≠ 0`) meets `Z(SL₂(F)) = {-I, +I}` trivially
if and only if `|H|` is odd (`¬ 2 ∣ Nat.card H`). -/
theorem disjoint_center_iff_not_two_dvd_card {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) [Finite H] :
    H ⊓ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊥ ↔ ¬ 2 ∣ Nat.card H := by
  constructor
  · intro hdisj hdvd
    have hmem : negOneSL F ∈ H ⊓ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :=
      ⟨negOneSL_mem_of_even_card H hdvd, negOneSL_mem_center F⟩
    rw [hdisj, Subgroup.mem_bot] at hmem
    exact ((negOneSL_ne_one_iff F).mpr h2) hmem
  · intro hodd
    rw [eq_bot_iff]
    intro g ⟨hgH, hgZ⟩
    rcases (mem_center_sl2_iff_eq_one_or_negOneSL F g).mp hgZ with rfl | rfl
    · exact Subgroup.mem_bot.mpr rfl
    · exfalso
      apply hodd
      have hord : orderOf (⟨negOneSL F, hgH⟩ : H) = 2 := by
        rw [← Subgroup.orderOf_coe]
        exact orderOf_negOneSL F h2
      have hdvd : orderOf (⟨negOneSL F, hgH⟩ : H) ∣ Nat.card H :=
        orderOf_dvd_natCard (⟨negOneSL F, hgH⟩ : H)
      rwa [hord] at hdvd

private theorem center_sl2_eq_bot_of_ringChar_eq_two {F : Type*} [Field F]
    (h2 : ringChar F = 2) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊥ := by
  have h20 : (2 : F) = 0 := by
    simpa only [Nat.cast_ofNat] using (ringChar.spec F 2).mpr (h2 ▸ dvd_rfl)
  have h1 : negOneSL F = 1 := by
    by_contra hne
    exact (negOneSL_ne_one_iff F).mp hne h20
  rw [eq_bot_iff]
  intro g hg
  rcases (mem_center_sl2_iff_eq_one_or_negOneSL F g).mp hg with rfl | rfl
  · exact Subgroup.mem_bot.mpr rfl
  · exact Subgroup.mem_bot.mpr h1

/-- **Non-splitting of `Z(SL₂(F))`:** over every finite field `F`, `Z(SL₂(F))` admits no proper
supplement (`H ⊔ Z = ⊤ → H = ⊤`, hence `Z ≤ Φ(SL₂(F))` and `Z` has no subgroup complement;
in characteristic `2`, `Z = ⊥` trivially, while in odd characteristic `Z = {±I}` is a nontrivial
non-split central extension). -/
theorem eq_top_of_sup_center_eq_top {F : Type*} [Field F] [Finite F]
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F))
    (hsup : H ⊔ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤) :
    H = ⊤ := by
  by_cases h2 : ringChar F = 2
  · rwa [center_sl2_eq_bot_of_ringChar_eq_two h2, sup_bot_eq] at hsup
  · let : Fintype F := Fintype.ofFinite F
    let Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)
    let π := QuotientGroup.mk' Z
    have hmap : H.map π = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hg : g ∈ H ⊔ Z := hsup.symm ▸ Subgroup.mem_top g
      obtain ⟨h, hh, z, hz, hhz⟩ := Subgroup.mem_sup_of_normal_right.mp hg
      refine ⟨h, hh, ?_⟩
      change π h = π g
      have hz1 : π z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
      conv_rhs => rw [← hhz, map_mul, hz1, mul_one]
    have hdvd_psl : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ∣ Nat.card H := by
      have hcard_top :
          Nat.card (H.map π) = Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
        rw [hmap]
        exact Nat.card_congr
          (Subgroup.topEquiv (G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)).toEquiv
      rw [← hcard_top]
      exact Subgroup.card_map_dvd H π
    have hc := Cslib.GroupTheory.HallAndPSL2.card_center_sl2_and_psl2 F
    have hcard_Z : Nat.card Z = 2 := by
      simpa only [Z, h2, ↓reduceIte] using hc.left
    have hmul : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) * Nat.card Z =
        Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) := by
      have hidx := Subgroup.index_mul_card Z
      rw [Subgroup.index_eq_card] at hidx
      exact hidx
    have h8 := eight_dvd_card_sl2_of_ringChar_ne_two F h2
    have h2_psl : 2 ∣ Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
      rw [← hmul, hcard_Z] at h8
      rcases h8 with ⟨k, hk⟩
      refine ⟨2 * k, ?_⟩
      omega
    have hneg_mem : negOneSL F ∈ H := negOneSL_mem_of_even_card H (h2_psl.trans hdvd_psl)
    have hZ_le : Z ≤ H := by
      intro g hg
      rcases (mem_center_sl2_iff_eq_one_or_negOneSL F g).mp hg with rfl | rfl
      · exact H.one_mem
      · exact hneg_mem
    rw [← hsup]
    exact (sup_eq_left.mpr hZ_le).symm

/-! ### 3. Normal-subgroup trichotomy and faithfulness via `-I₂` -/

private theorem commutator_le_of_sup_center_eq_top {G : Type*} [Group G]
    {N : Subgroup G} (hsup : N ⊔ Subgroup.center G = ⊤) : commutator G ≤ N := by
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro g _ h _
  have hg : g ∈ N ⊔ Subgroup.center G := hsup.symm ▸ Subgroup.mem_top g
  have hh : h ∈ N ⊔ Subgroup.center G := hsup.symm ▸ Subgroup.mem_top h
  obtain ⟨n₁, hn₁, z₁, hz₁, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
  obtain ⟨n₂, hn₂, z₂, hz₂, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hh
  have hc1 : ∀ x, x * z₁ = z₁ * x := Subgroup.mem_center_iff.mp hz₁
  have hc2 : ∀ x, x * z₂ = z₂ * x := Subgroup.mem_center_iff.mp hz₂
  have hc2i : ∀ x, x * z₂⁻¹ = z₂⁻¹ * x :=
    Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem hz₂)
  rw [commutatorElement_def]
  simp only [mul_inv_rev]
  have heq : (n₁ * z₁) * (n₂ * z₂) * (z₁⁻¹ * n₁⁻¹) * (z₂⁻¹ * n₂⁻¹) =
      n₁ * n₂ * n₁⁻¹ * n₂⁻¹ := by
    calc
      (n₁ * z₁) * (n₂ * z₂) * (z₁⁻¹ * n₁⁻¹) * (z₂⁻¹ * n₂⁻¹)
        = (n₁ * (z₁ * n₂)) * z₂ * z₁⁻¹ * n₁⁻¹ * (z₂⁻¹ * n₂⁻¹) := by
          simp only [mul_assoc]
      _ = (n₁ * (n₂ * z₁)) * z₂ * z₁⁻¹ * n₁⁻¹ * (z₂⁻¹ * n₂⁻¹) := by
          rw [hc1 n₂]
      _ = n₁ * n₂ * (z₁ * (z₁⁻¹ * z₂)) * n₁⁻¹ * (z₂⁻¹ * n₂⁻¹) := by
          simp only [mul_assoc, hc2 z₁⁻¹]
      _ = n₁ * n₂ * z₂ * n₁⁻¹ * (z₂⁻¹ * n₂⁻¹) := by
          rw [← mul_assoc z₁ z₁⁻¹ z₂, mul_inv_cancel, one_mul]
      _ = n₁ * n₂ * (z₂ * (z₂⁻¹ * n₁⁻¹)) * n₂⁻¹ := by
          simp only [mul_assoc]
          rw [← mul_assoc n₁⁻¹ z₂⁻¹ n₂⁻¹, hc2i n₁⁻¹, mul_assoc]
      _ = n₁ * n₂ * n₁⁻¹ * n₂⁻¹ := by
          simp only [mul_assoc]
          rw [← mul_assoc z₂ z₂⁻¹ (n₁⁻¹ * n₂⁻¹), mul_inv_cancel, one_mul]
  rw [heq]
  exact N.mul_mem (N.mul_mem (N.mul_mem hn₁ hn₂) (N.inv_mem hn₁)) (N.inv_mem hn₂)

/-- **Normal-subgroup trichotomy for `SL₂(F)` (`4 ≤ |F|`):** over any finite field `F` with
`4 ≤ Fintype.card F`, every normal subgroup of `SL₂(F)` is `⊥`, `Z(SL₂(F))`, or `⊤`. -/
theorem normal_subgroup_sl2_trichotomy {F : Type*} [Field F] [Fintype F]
    (h4 : 4 ≤ Fintype.card F) (N : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F))
    [N.Normal] :
    N = ⊥ ∨ N = Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ∨ N = ⊤ := by
  let Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)
  let π := QuotientGroup.mk' Z
  obtain ⟨hsimple_iff, _, _, hperf_iff, _⟩ :=
    Cslib.GroupTheory.HallAndPSL2.psl2_and_sl2_finite_field_dichotomy F
  have hsimple : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    hsimple_iff.mpr h4
  have hperf : commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤ :=
    hperf_iff.mpr h4
  have hnorm_map : (N.map π).Normal := Subgroup.Normal.map ‹N.Normal› π QuotientGroup.mk_surjective
  rcases hsimple.eq_bot_or_eq_top_of_normal (N.map π) with hbot | htop
  · have hle_Z : N ≤ Z := by
      intro n hn
      have h1 : π n = 1 := by
        have hmem : π n ∈ (⊥ : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) :=
          hbot ▸ Subgroup.mem_map_of_mem π hn
        exact Subgroup.mem_bot.mp hmem
      exact (QuotientGroup.eq_one_iff n).mp h1
    by_cases hNbot : N = ⊥
    · exact Or.inl hNbot
    · right; left
      obtain ⟨g, hgN, hgne⟩ : ∃ g ∈ N, g ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hNbot (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx))
      rcases (mem_center_sl2_iff_eq_one_or_negOneSL F g).mp (hle_Z hgN) with rfl | rfl
      · exact absurd rfl hgne
      · refine le_antisymm hle_Z fun x hx => ?_
        rcases (mem_center_sl2_iff_eq_one_or_negOneSL F x).mp hx with rfl | rfl
        · exact N.one_mem
        · exact hgN
  · right; right
    have hsup : N ⊔ Z = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have hg_map : π g ∈ N.map π := htop.symm ▸ Subgroup.mem_top (π g)
      obtain ⟨n, hnN, hne⟩ := hg_map
      have hdiv : n⁻¹ * g ∈ Z := by
        rw [← QuotientGroup.eq_one_iff]
        change π (n⁻¹ * g) = 1
        rw [map_mul, map_inv, hne, inv_mul_cancel]
      have hmul : n * (n⁻¹ * g) = g := mul_inv_cancel_left n g
      exact hmul ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left hnN) (Subgroup.mem_sup_right hdiv)
    exact top_unique (hperf ▸ commutator_le_of_sup_center_eq_top hsup)

/-- For any finite field `F` with `4 ≤ Fintype.card F` and `ringChar F ≠ 2`, a monoid
homomorphism `φ : SL₂(F) →* H` is injective if and only if `φ (-I₂) ≠ 1`. -/
theorem injective_iff_apply_negOneSL_ne_one {F H : Type*} [Field F] [Fintype F] [Monoid H]
    (h4 : 4 ≤ Fintype.card F) (h2 : ringChar F ≠ 2)
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* H) :
    Function.Injective φ ↔ φ (negOneSL F) ≠ 1 := by
  have hne1 : negOneSL F ≠ 1 := (negOneSL_ne_one_iff F).mpr (two_ne_zero_of_ringChar_ne_two F h2)
  constructor
  · intro hinj h1
    exact hne1 (hinj (h1.trans (map_one φ).symm))
  · intro hne
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases normal_subgroup_sl2_trichotomy h4 φ.ker with hbot | hZ | htop
    · exact hbot
    · exfalso
      have hmem : negOneSL F ∈ φ.ker := hZ ▸ negOneSL_mem_center F
      exact hne (MonoidHom.mem_ker.mp hmem)
    · exfalso
      have hmem : negOneSL F ∈ φ.ker := htop ▸ Subgroup.mem_top _
      exact hne (MonoidHom.mem_ker.mp hmem)

/-! ### 4. Central-twist (`Z`-even / `Z`-odd) decomposition in representation theory -/

/-- The `z`-even projection `(f(g) + f(z * g)) / 2` on `G → K`. -/
@[expose] def centralEvenPart {G K : Type*} [Group G] [Field K]
    (z : G) (f : G → K) : G → K :=
  fun g => (2 : K)⁻¹ * (f g + f (z * g))

/-- The `z`-odd (central-twist) projection `(f(g) - f(z * g)) / 2` on `G → K`. -/
@[expose] def centralOddPart {G K : Type*} [Group G] [Field K]
    (z : G) (f : G → K) : G → K :=
  fun g => (2 : K)⁻¹ * (f g - f (z * g))

/-- Pointwise decomposition `f = centralEvenPart z f + centralOddPart z f` whenever
`(2 : K) ≠ 0`. -/
theorem centralEvenPart_add_centralOddPart {G K : Type*} [Group G] [Field K]
    (h2 : (2 : K) ≠ 0) (z : G) (f : G → K) :
    centralEvenPart z f + centralOddPart z f = f := by
  ext g
  simp only [Pi.add_apply, centralEvenPart, centralOddPart]
  rw [← mul_add, add_add_sub_cancel, ← two_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- The `z`-even part is invariant under left translation by an involution `z` (`z ^ 2 = 1`). -/
theorem centralEvenPart_mul_left {G K : Type*} [Group G] [Field K]
    {z : G} (hz : z ^ 2 = 1) (f : G → K) (g : G) :
    centralEvenPart z f (z * g) = centralEvenPart z f g := by
  simp only [centralEvenPart, ← mul_assoc, ← sq, hz, one_mul, add_comm]

/-- The `z`-odd part negates under left translation by an involution `z` (`z ^ 2 = 1`). -/
theorem centralOddPart_mul_left {G K : Type*} [Group G] [Field K]
    {z : G} (hz : z ^ 2 = 1) (f : G → K) (g : G) :
    centralOddPart z f (z * g) = -centralOddPart z f g := by
  simp only [centralOddPart, ← mul_assoc, ← sq, hz, one_mul]
  ring

/-- Every `z`-odd projection `centralOddPart z f` has zero sum over `G`. -/
theorem sum_centralOddPart_eq_zero {G K : Type*} [Group G] [Fintype G] [Field K]
    (z : G) (f : G → K) : ∑ g : G, centralOddPart z f g = 0 := by
  simp only [centralOddPart, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hshift : ∑ g : G, f (z * g) = ∑ g : G, f g :=
    Fintype.sum_equiv (Equiv.mulLeft z) _ _ fun _ => rfl
  rw [hshift, sub_self, mul_zero]

/-- Every `z`-odd projection `centralOddPart z f` lies in `Cslib.GroupTheory.groupAugSpace K G`. -/
theorem centralOddPart_mem_groupAugSpace {G K : Type*} [Group G] [Fintype G] [Field K]
    (z : G) (f : G → K) :
    centralOddPart z f ∈ Cslib.GroupTheory.groupAugSpace K G :=
  sum_centralOddPart_eq_zero z f

/-- `z`-even and `z`-odd projections are orthogonal under `∑ g, f₁⁺(g) * f₂⁻(g)`. -/
theorem centralEvenPart_orthog_centralOddPart {G K : Type*} [Group G] [Fintype G] [Field K]
    (h2 : (2 : K) ≠ 0) {z : G} (hz : z ^ 2 = 1) (f₁ f₂ : G → K) :
    ∑ g : G, centralEvenPart z f₁ g * centralOddPart z f₂ g = 0 := by
  set S : K := ∑ g : G, centralEvenPart z f₁ g * centralOddPart z f₂ g
  have hneg : S = -S := by
    calc
      S = ∑ g : G, centralEvenPart z f₁ (z * g) * centralOddPart z f₂ (z * g) :=
        (Fintype.sum_equiv (Equiv.mulLeft z) _ _ fun _ => rfl).symm
      _ = ∑ g : G, centralEvenPart z f₁ g * (-centralOddPart z f₂ g) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [centralEvenPart_mul_left hz, centralOddPart_mul_left hz]
      _ = -S := by simp only [mul_neg, Finset.sum_neg_distrib, S]
  have h2S : (2 : K) * S = 0 := by
    calc
      (2 : K) * S = S + S := two_mul S
      _ = S + -S := congrArg (S + ·) hneg
      _ = 0 := add_neg_cancel S
  exact (mul_eq_zero.mp h2S).resolve_left h2

private theorem apply_negOneSL_comm {F K V : Type*} [CommRing F] [CommRing K]
    [AddCommGroup V] [Module K V]
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) (v : V) :
    ρ (negOneSL F) (ρ g v) = ρ g (ρ (negOneSL F) v) := by
  have hcomm : negOneSL F * g = g * negOneSL F :=
    (Subgroup.mem_center_iff.mp (negOneSL_mem_center F) g).symm
  have h1 : ρ (negOneSL F) (ρ g v) = ρ (negOneSL F * g) v := by rw [map_mul]; rfl
  have h2 : ρ (g * negOneSL F) v = ρ g (ρ (negOneSL F) v) := by rw [map_mul]; rfl
  rw [h1, hcomm, h2]

/-- The `Z`-even (`+1`-eigenspace of `negOneSL F`) subrepresentation of `ρ`. -/
@[expose] def evenSubrep {F K V : Type*} [CommRing F] [CommRing K]
    [AddCommGroup V] [Module K V]
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) :
    Subrepresentation ρ where
  toSubmodule :=
    { carrier := {v : V | ρ (negOneSL F) v = v}
      add_mem' := fun {u v} hu hv => by
        change ρ (negOneSL F) (u + v) = u + v
        rw [map_add, hu, hv]
      zero_mem' := map_zero _
      smul_mem' := fun c v hv => by
        change ρ (negOneSL F) (c • v) = c • v
        rw [map_smul, hv] }
  apply_mem_toSubmodule := fun g v hv => by
    change ρ (negOneSL F) (ρ g v) = ρ g v
    rw [apply_negOneSL_comm ρ g v, hv]

/-- The `Z`-odd (`-1`-eigenspace of `negOneSL F`) subrepresentation of `ρ`. -/
@[expose] def oddSubrep {F K V : Type*} [CommRing F] [CommRing K]
    [AddCommGroup V] [Module K V]
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) :
    Subrepresentation ρ where
  toSubmodule :=
    { carrier := {v : V | ρ (negOneSL F) v = -v}
      add_mem' := fun {u v} hu hv => by
        change ρ (negOneSL F) (u + v) = -(u + v)
        rw [map_add, hu, hv, neg_add]
      zero_mem' := by change ρ (negOneSL F) 0 = -0; rw [map_zero, neg_zero]
      smul_mem' := fun c v hv => by
        change ρ (negOneSL F) (c • v) = -(c • v)
        rw [map_smul, hv, smul_neg] }
  apply_mem_toSubmodule := fun g v hv => by
    change ρ (negOneSL F) (ρ g v) = -(ρ g v)
    rw [apply_negOneSL_comm ρ g v, hv, map_neg]

/-- Every `K`-representation of `SL₂(F)` (`(2 : K) ≠ 0`) splits as a direct sum of its
`Z`-even and `Z`-odd subrepresentations (`IsCompl (evenSubrep ρ) (oddSubrep ρ)`). -/
theorem isCompl_evenSubrep_oddSubrep {F K V : Type*} [CommRing F] [Field K]
    [AddCommGroup V] [Module K V] (h2 : (2 : K) ≠ 0)
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) :
    IsCompl (evenSubrep ρ) (oddSubrep ρ) := by
  have hsq : ∀ v : V, ρ (negOneSL F) (ρ (negOneSL F) v) = v := fun v => by
    have h := LinearMap.congr_fun (congrArg ρ (negOneSL_mul_self F)) v
    simpa only [map_mul, mul_apply_eq_comp, map_one, Module.End.one_eq_id,
      LinearMap.comp_apply, LinearMap.id_apply] using h
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro v ⟨hv_even, hv_odd⟩
    have hv_even' : ρ (negOneSL F) v = v := hv_even
    have hv_odd' : ρ (negOneSL F) v = -v := hv_odd
    have hv_neg : v = -v := hv_even'.symm.trans hv_odd'
    have h2v : (2 : K) • v = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hv_neg
    have hv0 : v = 0 := (smul_eq_zero.mp h2v).resolve_left h2
    exact hv0 ▸ (⊥ : Subrepresentation ρ).toSubmodule.zero_mem
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let vEven : V := (2 : K)⁻¹ • (v + ρ (negOneSL F) v)
    let vOdd : V := (2 : K)⁻¹ • (v - ρ (negOneSL F) v)
    have hev : vEven ∈ evenSubrep ρ := by
      change ρ (negOneSL F) vEven = vEven
      simp only [vEven, map_smul, map_add, hsq, add_comm]
    have hod : vOdd ∈ oddSubrep ρ := by
      change ρ (negOneSL F) vOdd = -vOdd
      simp only [vOdd, map_smul, map_sub, hsq, ← smul_neg, neg_sub]
    have hsum : vEven + vOdd = v := by
      simp only [vEven, vOdd, ← smul_add, add_add_sub_cancel]
      rw [← two_smul K v, smul_smul, inv_mul_cancel₀ h2, one_smul]
    change v ∈ (evenSubrep ρ).toSubmodule ⊔ (oddSubrep ρ).toSubmodule
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hev) (Submodule.mem_sup_right hod)

/-- Over any field `K` with `(2 : K) ≠ 0`, every irreducible representation of `SL₂(F)` acts on
`-I₂` either as `+id` (factoring through `PSL₂(F)`) or as `-id` (spinor/odd). -/
theorem isIrreducible_negOneSL_eq_id_or_neg_id {F K V : Type*} [CommRing F] [Field K]
    [AddCommGroup V] [Module K V] (h2 : (2 : K) ≠ 0)
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V)
    (hirr : Representation.IsIrreducible ρ) :
    ρ (negOneSL F) = LinearMap.id ∨ ρ (negOneSL F) = -LinearMap.id := by
  rcases hirr.eq_bot_or_eq_top (evenSubrep ρ) with hbot | htop
  · right
    have hod_top : oddSubrep ρ = ⊤ := by
      have hcod : evenSubrep ρ ⊔ oddSubrep ρ = ⊤ :=
        codisjoint_iff.mp (isCompl_evenSubrep_oddSubrep h2 ρ).codisjoint
      rw [hbot, bot_sup_eq] at hcod
      exact hcod
    ext v
    have hv : v ∈ oddSubrep ρ := hod_top.symm ▸ trivial
    exact hv
  · left
    ext v
    have hv : v ∈ evenSubrep ρ := htop.symm ▸ trivial
    exact hv

/-- **Faithfulness criterion for irreducible `SL₂(F)`-representations:** when `4 ≤ Fintype.card F`,
`ringChar F ≠ 2`, and `(2 : K) ≠ 0`, an irreducible `K`-representation `ρ` of `SL₂(F)` is faithful
(`Function.Injective ρ`) if and only if `ρ (-I₂) = -id`. -/
theorem isIrreducible_injective_iff_negOneSL_eq_neg_id {F K V : Type*} [Field F] [Fintype F]
    [Field K] [AddCommGroup V] [Module K V]
    (h4 : 4 ≤ Fintype.card F) (hF2 : ringChar F ≠ 2) (hK2 : (2 : K) ≠ 0)
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V)
    (hirr : Representation.IsIrreducible ρ) :
    Function.Injective ⇑ρ ↔ ρ (negOneSL F) = -LinearMap.id := by
  rw [injective_iff_apply_negOneSL_ne_one h4 hF2 ρ]
  have hne : (-LinearMap.id : V →ₗ[K] V) ≠ LinearMap.id := by
    intro heq
    have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := hirr.bot_ne_top
    have hnt : Nontrivial V := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      apply hbot_ne_top
      ext v
      exact ⟨fun _ => trivial,
        fun _ => Subsingleton.elim v 0 ▸ (⊥ : Subrepresentation ρ).toSubmodule.zero_mem⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hneg : -v = v := LinearMap.congr_fun heq v
    have h2v : (2 : K) • v = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hneg.symm
    exact hv ((smul_eq_zero.mp h2v).resolve_left hK2)
  rcases isIrreducible_negOneSL_eq_id_or_neg_id hK2 ρ hirr with hid | hneg
  · constructor
    · intro hne1; exact absurd hid hne1
    · intro heq; exact absurd (hid.symm.trans heq) hne.symm
  · constructor
    · intro _; exact hneg
    · intro _; rw [hneg]; exact hne

end Cslib.RepresentationTheory.SL2CentralInvolution
