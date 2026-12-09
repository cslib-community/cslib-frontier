/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Subrepresentation

import CslibFrontier.Foundations.GroupTheory.HallSubgroupsAndPSL2Dichotomy
import Mathlib.Algebra.CharP.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Ring

/-!
# Divisibility of `|SL₂(F)|` and Central Involution / Parity Representations of `{-I, +I}`

This module establishes odd-characteristic divisibility of `|SL₂(F)|`, subgroup structure of its
central involution subgroup `Z(SL₂(F)) = {1, -1}`, and generic central-involution parity and
eigenspace decompositions for functions and representations, with zero `Real` or `Complex`
dependencies (`assert_not_exists Real` and `assert_not_exists Complex`).

Intended downstream clients include finite-field `SL₂` exponent theorems
(`Cslib.GroupTheory.SL2Exponents`) and NOF central-twist / group-word cover-rate arguments
(`Computability.Communication.NOF`).

## Main definitions

* `Cslib.RepresentationTheory.SL2CentralInvolution.centralEvenPart` and
  `Cslib.RepresentationTheory.SL2CentralInvolution.centralOddPart`: the `z`-even and `z`-odd
  projection operators on `G → K` for any involution `z` when `(2 : K) ≠ 0`.
* `Cslib.RepresentationTheory.SL2CentralInvolution.evenSubrep` and
  `Cslib.RepresentationTheory.SL2CentralInvolution.oddSubrep`: the `(+1)`- and `(-1)`-eigenspace
  subrepresentations of `(-1 : Matrix.SpecialLinearGroup (Fin 2) F)` using `Module.End.eigenspace`.

## Main results

1. **Divisibility of `|SL₂(F)|`:**
   * `Cslib.RepresentationTheory.SL2CentralInvolution.three_dvd_card_sl2`:
     `3 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F)` for every finite field `F`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.eight_dvd_card_sl2_of_ringChar_ne_two` and
     `Cslib.RepresentationTheory.SL2CentralInvolution.twentyFour_dvd_card_sl2_of_ringChar_ne_two`:
     `8 ∣ Nat.card (SL₂(F))` and `24 ∣ Nat.card (SL₂(F))` when `ringChar F ≠ 2`.
2. **Central involution `(-1 : SL₂(F))` and subgroup properties:**
   * `Cslib.RepresentationTheory.SL2CentralInvolution.sl2_neg_one_ne_one_iff` and
     `Cslib.RepresentationTheory.SL2CentralInvolution.orderOf_sl2_neg_one`:
     `(-1 : SL₂(F)) ≠ 1 ↔ (2 : F) ≠ 0` and `orderOf (-1 : SL₂(F)) = 2`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.mem_center_sl2_iff_eq_one_or_neg_one` and
     `Cslib.RepresentationTheory.SL2CentralInvolution.center_sl2_eq_zpowers_neg_one`: exact
     identification `Z(SL₂(F)) = {1, -1} = ⟨-1⟩`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.eq_one_or_neg_one_of_sq_eq_one`: `-1` is the
     unique involution in `SL₂(F)` whenever `(2 : F) ≠ 0` (`g ^ 2 = 1 ↔ g = 1 ∨ g = -1`).
   * `Cslib.RepresentationTheory.SL2CentralInvolution.disjoint_center_iff_not_two_dvd_card` and
     `Cslib.RepresentationTheory.SL2CentralInvolution.eq_top_of_sup_center_eq_top`: every even-order
     subgroup contains `-1`, and `Z(SL₂(F))` admits no proper supplement (`H ⊔ Z = ⊤ → H = ⊤`);
     in odd characteristic `(2 : F) ≠ 0`, `Z = {±1}` therefore has no subgroup complement.
3. **Normal-subgroup trichotomy and representation parity decomposition:**
   * `Cslib.RepresentationTheory.SL2CentralInvolution.normal_subgroup_sl2_trichotomy`: for every
     finite field `F` with `4 ≤ Fintype.card F` (sharp since `PSL₂(𝔽₃)` has a normal `V₄`), every
     normal subgroup of `SL₂(F)` is `⊥`, `Z(SL₂(F))`, or `⊤`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.injective_iff_apply_neg_one_ne_one`: for
     `4 ≤ Fintype.card F` and `ringChar F ≠ 2`, a homomorphism `φ : SL₂(F) →* H` is injective if
     and only if `φ (-1) ≠ 1`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.isCompl_evenSubrep_oddSubrep` and
     `isIrreducible_injective_iff_neg_one_eq_neg_id`: direct-sum decomposition `V = V₊ ⊕ V₋` of any
     `K`-representation (`(2 : K) ≠ 0`), factoring through `SL₂(F) ⧸ Subgroup.zpowers (-1)` or
     acting as `-id` on irreducibles, and faithfulness iff `ρ (-1) = -id`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.RepresentationTheory.SL2CentralInvolution

open scoped BigOperators Matrix

/-! ### 1. Cardinality and odd-characteristic divisibility of `|SL₂(F)|` -/

private theorem card_sl2_nat (F : Type*) [Field F] [Fintype F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  classical
  have hmul := Matrix.card_SL_mul_card_units (n := Fin 2) (R := F)
  rw [Matrix.card_GL_field, Fin.prod_univ_two] at hmul
  simp only [Nat.card_eq_fintype_card, Fintype.card_units, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one] at hmul
  have hpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hq2 : Fintype.card F ^ 2 - Fintype.card F = Fintype.card F * (Fintype.card F - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, sq]
  rw [hq2, ← mul_assoc, mul_comm (Fintype.card F ^ 2 - 1) (Fintype.card F)] at hmul
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- For every finite field `F`, `3 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F)`. -/
theorem three_dvd_card_sl2 (F : Type*) [Field F] [Finite F] :
    3 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) := by
  let : Fintype F := Fintype.ofFinite F
  rw [card_sl2_nat F]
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
  rw [card_sl2_nat F]
  have hmod : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two h2
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = 2 * k + 1 := ⟨Fintype.card F / 2, by omega⟩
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

/-! ### 2. The central involution `-1` in `SL₂(F)` and unique-involution properties -/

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
theorem mem_center_sl2_iff_eq_one_or_neg_one (F : Type*) [Field F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ↔ g = 1 ∨ g = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨r, hr2, hsc⟩
    rcases sq_eq_one_iff.mp hr2 with rfl | rfl
    · left; exact Subtype.ext (by rw [← hsc, map_one]; rfl)
    · right; exact Subtype.ext (by rw [← hsc, map_neg, map_one]; rfl)
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow 2, by rw [map_one]; rfl⟩
    · exact ⟨-1, by ring, by rw [map_neg, map_one]; rfl⟩

/-- The center `Z(SL₂(F))` equals the cyclic subgroup `Subgroup.zpowers (-1)`. -/
theorem center_sl2_eq_zpowers_neg_one (F : Type*) [Field F] :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = Subgroup.zpowers (-1) := by
  ext g
  rw [mem_center_sl2_iff_eq_one_or_neg_one, Subgroup.mem_zpowers_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left; rw [zpow_mul, zpow_ofNat, neg_sq, one_pow, one_zpow]
    · right; rw [zpow_add, zpow_mul, zpow_ofNat, neg_sq, one_pow, one_zpow, one_mul, zpow_one]

/-- **Unique involution theorem for `SL₂(F)` (`(2 : F) ≠ 0`):** every element `g ∈ SL₂(F)` with
`g ^ 2 = 1` is central (`g = 1 ∨ g = -1`). -/
theorem eq_one_or_neg_one_of_sq_eq_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    g ^ 2 = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg2
    have hAA : g.val ^ 2 = (1 : Matrix (Fin 2) (Fin 2) F) := by
      have := congrArg Subtype.val hg2
      simpa only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
        using this
    have hch := Matrix.aeval_self_charpoly g.val
    simp only [Matrix.charpoly_fin_two, map_add, map_sub, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.aeval_mul] at hch
    rw [hAA, g.property, map_one, ← Algebra.smul_def] at hch
    set t : F := g.val.trace
    have h2id : (1 : Matrix (Fin 2) (Fin 2) F) + 1 = (2 : F) • 1 :=
      (two_smul F (1 : Matrix (Fin 2) (Fin 2) F)).symm
    have hsmul : t • g.val = (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [← h2id]
      exact (sub_eq_zero.mp (by rw [← hch]; abel)).symm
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
    have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 :=
      (Matrix.det_fin_two g.val).symm.trans g.property
    rw [hb0, hc0, mul_zero, sub_zero, ← had, ← sq] at hdet
    rcases sq_eq_one_iff.mp hdet with ha1 | ham1
    · left
      apply Subtype.ext
      rw [Matrix.eta_fin_two g.val, ha1, hb0, hc0, ← had, ha1]
      exact (Matrix.eta_fin_two (1 : Matrix (Fin 2) (Fin 2) F)).symm
    · right
      apply Subtype.ext
      rw [Matrix.eta_fin_two g.val, ← had, ham1, hb0, hc0,
        Matrix.eta_fin_two ((-1 : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)]
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
        Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero]
  · rintro (rfl | rfl)
    · exact one_pow 2
    · rw [neg_sq, one_pow]

/-- When `(2 : F) ≠ 0`, `(-1 : SL₂(F))` is the unique element of order `2` in `SL₂(F)`. -/
theorem orderOf_eq_two_iff_eq_neg_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    orderOf g = 2 ↔ g = -1 := by
  constructor
  · intro ho
    have hsq : g ^ 2 = 1 := by simpa only [ho] using pow_orderOf_eq_one g
    rcases (eq_one_or_neg_one_of_sq_eq_one h2 g).mp hsq with rfl | rfl
    · simp only [orderOf_one] at ho; omega
    · rfl
  · rintro rfl; exact orderOf_sl2_neg_one F h2

/-- Every finite subgroup of `SL₂(F)` of even order contains `-1` (trivially when `(2 : F) = 0`,
where `-1 = 1`, and via Cauchy's theorem and unique-involution rigidity when `(2 : F) ≠ 0`). -/
theorem sl2_neg_one_mem_of_even_card {F : Type*} [Field F]
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) [Finite H]
    (heven : 2 ∣ Nat.card H) : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈ H := by
  by_cases h2 : (2 : F) = 0
  · have h1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) = 1 := by
      by_contra hne
      exact (sl2_neg_one_ne_one_iff F).mp hne h2
    rw [h1]
    exact H.one_mem
  · let : Fintype H := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card] at heven
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 heven
    have hcoe : orderOf (x : Matrix.SpecialLinearGroup (Fin 2) F) = 2 := by
      rw [Subgroup.orderOf_coe]
      exact hx
    exact ((orderOf_eq_two_iff_eq_neg_one h2 _).mp hcoe) ▸ x.property

/-- A finite subgroup `H ≤ SL₂(F)` (`(2 : F) ≠ 0`) meets `Z(SL₂(F)) = {-1, 1}` trivially
if and only if `|H|` is odd (`¬ 2 ∣ Nat.card H`). -/
theorem disjoint_center_iff_not_two_dvd_card {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) [Finite H] :
    H ⊓ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊥ ↔ ¬ 2 ∣ Nat.card H := by
  constructor
  · intro hdisj hdvd
    have hmem : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈
        H ⊓ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :=
      ⟨sl2_neg_one_mem_of_even_card H hdvd,
        (mem_center_sl2_iff_eq_one_or_neg_one F (-1)).mpr (Or.inr rfl)⟩
    rw [hdisj, Subgroup.mem_bot] at hmem
    exact ((sl2_neg_one_ne_one_iff F).mpr h2) hmem
  · intro hodd
    rw [eq_bot_iff]
    intro g ⟨hgH, hgZ⟩
    rcases (mem_center_sl2_iff_eq_one_or_neg_one F g).mp hgZ with rfl | rfl
    · exact Subgroup.mem_bot.mpr rfl
    · exfalso
      apply hodd
      have hord : orderOf (⟨(-1 : Matrix.SpecialLinearGroup (Fin 2) F), hgH⟩ : H) = 2 := by
        rw [← Subgroup.orderOf_coe]
        exact orderOf_sl2_neg_one F h2
      have hdvd : orderOf (⟨(-1 : Matrix.SpecialLinearGroup (Fin 2) F), hgH⟩ : H) ∣ Nat.card H :=
        orderOf_dvd_natCard _
      rwa [hord] at hdvd

private theorem center_sl2_eq_bot_of_ringChar_eq_two {F : Type*} [Field F]
    (h2 : ringChar F = 2) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊥ := by
  have h20 : (2 : F) = 0 := by
    simpa only [Nat.cast_ofNat] using (ringChar.spec F 2).mpr (h2 ▸ dvd_rfl)
  have h1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) = 1 := by
    by_contra hne
    exact (sl2_neg_one_ne_one_iff F).mp hne h20
  rw [eq_bot_iff]
  intro g hg
  rcases (mem_center_sl2_iff_eq_one_or_neg_one F g).mp hg with rfl | rfl
  · exact Subgroup.mem_bot.mpr rfl
  · exact Subgroup.mem_bot.mpr h1

/-- **Non-splitting of `Z(SL₂(F))`:** over every finite field `F`, `Z(SL₂(F))` admits no proper
supplement (`H ⊔ Z = ⊤ → H = ⊤`); in odd characteristic `(2 : F) ≠ 0`, `Z = {±1}` is nontrivial
and admits no subgroup complement (whereas in characteristic `2`, `Z = ⊥` with complement `⊤`). -/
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
      have hZ0 : Z.map π = ⊥ := eq_bot_iff.mpr fun _ ⟨g, hg, hgq⟩ =>
        hgq ▸ Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hg)
      have h1 : (H ⊔ Z).map π = ⊤ :=
        hsup ▸ Subgroup.map_top_of_surjective π QuotientGroup.mk_surjective
      rwa [Subgroup.map_sup, hZ0, sup_bot_eq] at h1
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
      exact ⟨2 * k, by omega⟩
    have hneg_mem : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈ H :=
      sl2_neg_one_mem_of_even_card H (h2_psl.trans hdvd_psl)
    have hZ_le : Z ≤ H := by
      intro g hg
      rcases (mem_center_sl2_iff_eq_one_or_neg_one F g).mp hg with rfl | rfl
      · exact H.one_mem
      · exact hneg_mem
    rw [← hsup]
    exact (sup_eq_left.mpr hZ_le).symm

/-! ### 3. Normal-subgroup trichotomy and faithfulness via `-1` -/

/-- **Normal-subgroup trichotomy for `SL₂(F)` (`4 ≤ |F|`):** over any finite field `F` with
`4 ≤ Fintype.card F` (necessary because in `SL₂(𝔽₃)`, the preimage of `V₄ ◁ PSL₂(𝔽₃)` is a
noncentral proper normal subgroup), every normal subgroup of `SL₂(F)` is `⊥`, `Z(SL₂(F))`, or
`⊤`. -/
theorem normal_subgroup_sl2_trichotomy {F : Type*} [Field F] [Fintype F]
    (h4 : 4 ≤ Fintype.card F) (N : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F))
    [N.Normal] :
    N = ⊥ ∨ N = Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ∨ N = ⊤ := by
  let Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)
  let π := QuotientGroup.mk' Z
  obtain ⟨hsimple_iff, _, _, _, _⟩ :=
    Cslib.GroupTheory.HallAndPSL2.psl2_and_sl2_finite_field_dichotomy F
  have hsimple : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    hsimple_iff.mpr h4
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
      rcases (mem_center_sl2_iff_eq_one_or_neg_one F g).mp (hle_Z hgN) with rfl | rfl
      · exact absurd rfl hgne
      · refine le_antisymm hle_Z fun x hx => ?_
        rcases (mem_center_sl2_iff_eq_one_or_neg_one F x).mp hx with rfl | rfl
        · exact N.one_mem
        · exact hgN
  · right; right
    have hsup : N ⊔ Z = ⊤ := by
      have hcomap : (N.map π).comap π = N ⊔ Z := by
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
      rw [← hcomap, htop, Subgroup.comap_top]
    exact eq_top_of_sup_center_eq_top N hsup

/-- For any finite field `F` with `4 ≤ Fintype.card F` (sharp due to `V₄ ◁ PSL₂(𝔽₃)`) and
`ringChar F ≠ 2`, a monoid homomorphism `φ : SL₂(F) →* H` is injective if and only if
`φ (-1) ≠ 1`. -/
theorem injective_iff_apply_neg_one_ne_one {F H : Type*} [Field F] [Fintype F] [Monoid H]
    (h4 : 4 ≤ Fintype.card F) (h2 : ringChar F ≠ 2)
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* H) :
    Function.Injective φ ↔ φ (-1) ≠ 1 := by
  have hne1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ≠ 1 :=
    (sl2_neg_one_ne_one_iff F).mpr (Ring.two_ne_zero h2)
  constructor
  · intro hinj h1
    exact hne1 (hinj (h1.trans (map_one φ).symm))
  · intro hne
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases normal_subgroup_sl2_trichotomy h4 φ.ker with hbot | hZ | htop
    · exact hbot
    · exfalso
      have hmem : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈ φ.ker :=
        hZ ▸ (mem_center_sl2_iff_eq_one_or_neg_one F (-1)).mpr (Or.inr rfl)
      exact hne (MonoidHom.mem_ker.mp hmem)
    · exfalso
      have hmem : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈ φ.ker :=
        htop ▸ Subgroup.mem_top _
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

private def centralEigenspaceSubrep {F K V : Type*} [CommRing F] [CommRing K]
    [AddCommGroup V] [Module K V]
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) (μ : K) :
    Subrepresentation ρ where
  toSubmodule := Module.End.eigenspace (ρ (-1)) μ
  apply_mem_toSubmodule := fun g v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hcomm : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) * g = g * (-1) := by
      rw [neg_one_mul, mul_neg_one]
    calc
      ρ (-1) (ρ g v) = (ρ (-1 * g)) v := by rw [map_mul]; rfl
      _ = (ρ (g * -1)) v := by rw [hcomm]
      _ = ρ g (ρ (-1) v) := by rw [map_mul]; rfl
      _ = ρ g (μ • v) := by rw [hv]
      _ = μ • ρ g v := map_smul (ρ g) μ v

/-- The `Z`-even (`+1`-eigenspace of `(-1 : SL₂(F))`) subrepresentation of `ρ`. -/
def evenSubrep {F K V : Type*} [CommRing F] [CommRing K]
    [AddCommGroup V] [Module K V]
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) :
    Subrepresentation ρ :=
  centralEigenspaceSubrep ρ 1

/-- The `Z`-odd (`-1`-eigenspace of `(-1 : SL₂(F))`) subrepresentation of `ρ`. -/
def oddSubrep {F K V : Type*} [CommRing F] [CommRing K]
    [AddCommGroup V] [Module K V]
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) :
    Subrepresentation ρ :=
  centralEigenspaceSubrep ρ (-1)

@[simp]
theorem mem_evenSubrep_iff {F K V : Type*} [CommRing F] [CommRing K]
    [AddCommGroup V] [Module K V]
    {ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V} {v : V} :
    v ∈ evenSubrep ρ ↔ ρ (-1) v = v := by
  change v ∈ Module.End.eigenspace (ρ (-1)) 1 ↔ ρ (-1) v = v
  rw [Module.End.mem_eigenspace_iff, one_smul]

@[simp]
theorem mem_oddSubrep_iff {F K V : Type*} [CommRing F] [CommRing K]
    [AddCommGroup V] [Module K V]
    {ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V} {v : V} :
    v ∈ oddSubrep ρ ↔ ρ (-1) v = -v := by
  change v ∈ Module.End.eigenspace (ρ (-1)) (-1) ↔ ρ (-1) v = -v
  rw [Module.End.mem_eigenspace_iff, neg_smul, one_smul]

/-- Every `K`-representation of `SL₂(F)` (`(2 : K) ≠ 0`) splits as a direct sum of its
`Z`-even and `Z`-odd subrepresentations (`IsCompl (evenSubrep ρ) (oddSubrep ρ)`). -/
theorem isCompl_evenSubrep_oddSubrep {F K V : Type*} [CommRing F] [Field K]
    [AddCommGroup V] [Module K V] (h2 : (2 : K) ≠ 0)
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V) :
    IsCompl (evenSubrep ρ) (oddSubrep ρ) := by
  have hsq : ∀ v : V, ρ (-1) (ρ (-1) v) = v := fun v => by
    have h := LinearMap.congr_fun
      (congrArg ρ (show (-1 : Matrix.SpecialLinearGroup (Fin 2) F) * (-1) = 1 by
        rw [neg_mul_neg, one_mul])) v
    simpa only [map_mul, mul_apply_eq_comp, map_one, Module.End.one_eq_id,
      LinearMap.comp_apply, LinearMap.id_apply] using h
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro v ⟨hv_even, hv_odd⟩
    have hv_even' : ρ (-1) v = v := mem_evenSubrep_iff.mp hv_even
    have hv_odd' : ρ (-1) v = -v := mem_oddSubrep_iff.mp hv_odd
    have h2v : (2 : K) • v = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (hv_even'.symm.trans hv_odd')
    have hv0 : v = 0 := (smul_eq_zero.mp h2v).resolve_left h2
    exact hv0 ▸ (⊥ : Subrepresentation ρ).toSubmodule.zero_mem
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let vEven : V := (2 : K)⁻¹ • (v + ρ (-1) v)
    let vOdd : V := (2 : K)⁻¹ • (v - ρ (-1) v)
    have hev : vEven ∈ evenSubrep ρ := by
      rw [mem_evenSubrep_iff]
      simp only [vEven, map_smul, map_add, hsq, add_comm]
    have hod : vOdd ∈ oddSubrep ρ := by
      rw [mem_oddSubrep_iff]
      simp only [vOdd, map_smul, map_sub, hsq, ← smul_neg, neg_sub]
    have hsum : vEven + vOdd = v := by
      simp only [vEven, vOdd, ← smul_add, add_add_sub_cancel]
      rw [← two_smul K v, smul_smul, inv_mul_cancel₀ h2, one_smul]
    change v ∈ (evenSubrep ρ).toSubmodule ⊔ (oddSubrep ρ).toSubmodule
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hev) (Submodule.mem_sup_right hod)

/-- Over any field `K` with `(2 : K) ≠ 0`, every irreducible representation of `SL₂(F)` acts on
`(-1 : SL₂(F))` either as `+id` (factoring through `SL₂(F) ⧸ Subgroup.zpowers (-1)`, which equals
`PSL₂(F)` when `F` is a field) or as `-id` (spinor/odd). -/
theorem isIrreducible_neg_one_eq_id_or_neg_id {F K V : Type*} [CommRing F] [Field K]
    [AddCommGroup V] [Module K V] (h2 : (2 : K) ≠ 0)
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V)
    (hirr : Representation.IsIrreducible ρ) :
    ρ (-1) = LinearMap.id ∨ ρ (-1) = -LinearMap.id := by
  rcases hirr.eq_bot_or_eq_top (evenSubrep ρ) with hbot | htop
  · right
    have hod_top : oddSubrep ρ = ⊤ := by
      have hcod : evenSubrep ρ ⊔ oddSubrep ρ = ⊤ :=
        codisjoint_iff.mp (isCompl_evenSubrep_oddSubrep h2 ρ).codisjoint
      rw [hbot, bot_sup_eq] at hcod
      exact hcod
    ext v
    exact mem_oddSubrep_iff.mp (hod_top.symm ▸ trivial : v ∈ oddSubrep ρ)
  · left
    ext v
    exact mem_evenSubrep_iff.mp (htop.symm ▸ trivial : v ∈ evenSubrep ρ)

/-- **Faithfulness criterion for irreducible `SL₂(F)`-representations:** when `4 ≤ Fintype.card F`
(sharp due to `V₄ ◁ PSL₂(𝔽₃)`), `ringChar F ≠ 2`, and `(2 : K) ≠ 0`, an irreducible
`K`-representation `ρ` of `SL₂(F)` is faithful (`Function.Injective ρ`) if and only if
`ρ (-1) = -id`. -/
theorem isIrreducible_injective_iff_neg_one_eq_neg_id {F K V : Type*} [Field F] [Fintype F]
    [Field K] [AddCommGroup V] [Module K V]
    (h4 : 4 ≤ Fintype.card F) (hF2 : ringChar F ≠ 2) (hK2 : (2 : K) ≠ 0)
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V)
    (hirr : Representation.IsIrreducible ρ) :
    Function.Injective ⇑ρ ↔ ρ (-1) = -LinearMap.id := by
  rw [injective_iff_apply_neg_one_ne_one h4 hF2 ρ]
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
  rcases isIrreducible_neg_one_eq_id_or_neg_id hK2 ρ hirr with hid | hneg
  · constructor
    · intro hne1; exact absurd hid hne1
    · intro heq; exact absurd (hid.symm.trans heq) hne.symm
  · constructor
    · intro _; exact hneg
    · intro _; rw [hneg]; exact hne

end Cslib.RepresentationTheory.SL2CentralInvolution
