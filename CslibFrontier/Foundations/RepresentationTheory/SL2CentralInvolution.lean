/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Subrepresentation

import CslibFrontier.Foundations.GroupTheory.SL2Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic.Ring

/-!
# Divisibility of `|SL₂(F)|` and Central Involution / Parity Representations of `{-I, +I}`

This module builds on the shared elementary `SL₂(F)` facts in
`CslibFrontier.Foundations.GroupTheory.SL2Basic` and Mathlib's `PSL₂(F)` simplicity theorem
(`Matrix.ProjectiveSpecialLinearGroup.rank_two_simple'`) to establish odd-characteristic
divisibility of `|SL₂(F)|`, subgroup structure of its central involution subgroup
`Z(SL₂(F)) = {1, -1}`, and generic central-involution parity and eigenspace decompositions for
functions and representations, with zero `Real` or `Complex` dependencies
(`assert_not_exists Real` and `assert_not_exists Complex`).

Intended downstream clients include NOF central-twist / group-word cover-rate arguments
(`Computability.Communication.NOF`).

## Main definitions

* `Cslib.RepresentationTheory.SL2CentralInvolution.centralEvenPart` and
  `Cslib.RepresentationTheory.SL2CentralInvolution.centralOddPart`: the `z`-even and `z`-odd
  projection operators on `G → K` for any involution `z` when `(2 : K) ≠ 0`.
* `Cslib.RepresentationTheory.SL2CentralInvolution.evenSubrep` and
  `Cslib.RepresentationTheory.SL2CentralInvolution.oddSubrep`: the `(+1)`- and `(-1)`-eigenspace
  subrepresentations of `(-1 : Matrix.SpecialLinearGroup (Fin 2) F)`.

## Main results

1. **Divisibility of `|SL₂(F)|`:**
   * `Cslib.RepresentationTheory.SL2CentralInvolution.three_dvd_card_sl2`:
     `3 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F)` for every finite field `F`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.eight_dvd_card_sl2_of_ringChar_ne_two` and
     `Cslib.RepresentationTheory.SL2CentralInvolution.twentyFour_dvd_card_sl2_of_ringChar_ne_two`:
     `8 ∣ Nat.card (SL₂(F))` and `24 ∣ Nat.card (SL₂(F))` when `ringChar F ≠ 2`.
2. **Subgroup rigidity around `Z(SL₂(F)) = {1, -1}`:**
   * `Cslib.RepresentationTheory.SL2CentralInvolution.sl2_neg_one_mem_of_even_card`,
     `Cslib.RepresentationTheory.SL2CentralInvolution.disjoint_center_iff_not_two_dvd_card`, and
     `Cslib.RepresentationTheory.SL2CentralInvolution.eq_top_of_sup_center_eq_top`: every
     even-order subgroup contains `-1`, and `Z(SL₂(F))` admits no proper supplement
     (`H ⊔ Z = ⊤ → H = ⊤`); in odd characteristic `(2 : F) ≠ 0`, `Z = {±1}` therefore has no
     subgroup complement.
3. **Normal-subgroup trichotomy and representation parity decomposition:**
   * `Cslib.RepresentationTheory.SL2CentralInvolution.normal_subgroup_sl2_trichotomy`: for every
     field `F` with `4 ≤ ENat.card F` (necessary since `A₃ ◁ SL₂(𝔽₂)` and the preimage of
     `V₄ ◁ PSL₂(𝔽₃)` are noncentral proper normal subgroups), every normal subgroup of `SL₂(F)`
     is `⊥`, `Z(SL₂(F))`, or `⊤`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.injective_iff_apply_neg_one_ne_one`: for
     every field `F` with `ringChar F ≠ 2`, a homomorphism `φ : SL₂(F) →* H` is injective if and
     only if `φ (-1) ≠ 1`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.isCompl_evenSubrep_oddSubrep` and
     `isIrreducible_injective_iff_neg_one_eq_neg_id`: direct-sum decomposition `V = V₊ ⊕ V₋` of any
     `K`-representation (`(2 : K) ≠ 0`), factoring through `SL₂(F) ⧸ Subgroup.zpowers (-1)` or
     acting as `-id` on irreducibles, and faithfulness iff `ρ (-1) = -id` for every field `F`
     with `ringChar F ≠ 2`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.RepresentationTheory.SL2CentralInvolution

open scoped BigOperators Matrix

/-! ### 1. Odd-characteristic divisibility of `|SL₂(F)|` -/

/-- For every finite field `F`, `3 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F)`. -/
theorem three_dvd_card_sl2 (F : Type*) [Field F] [Finite F] :
    3 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) := by
  let : Fintype F := Fintype.ofFinite F
  rw [Cslib.GroupTheory.card_sl2 F]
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
  rw [Cslib.GroupTheory.card_sl2 F]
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

/-! ### 2. Subgroup rigidity around the central involution `-1` -/

/-- Every finite subgroup of `SL₂(F)` of even order contains `-1` (trivially when `(2 : F) = 0`,
where `-1 = 1`, and via Cauchy's theorem and unique-involution rigidity when `(2 : F) ≠ 0`). -/
theorem sl2_neg_one_mem_of_even_card {F : Type*} [CommRing F] [IsDomain F]
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) [Finite H]
    (heven : 2 ∣ Nat.card H) : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈ H := by
  by_cases h2 : (2 : F) = 0
  · have h1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) = 1 := by
      by_contra hne
      exact (Cslib.GroupTheory.sl2_neg_one_ne_one_iff F).mp hne h2
    rw [h1]
    exact H.one_mem
  · let : Fintype H := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card] at heven
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 heven
    have hcoe : orderOf (x : Matrix.SpecialLinearGroup (Fin 2) F) = 2 := by
      rw [Subgroup.orderOf_coe]
      exact hx
    exact ((Cslib.GroupTheory.orderOf_eq_two_iff_eq_neg_one h2 _).mp hcoe) ▸ x.property

/-- A finite subgroup `H ≤ SL₂(F)` (`(2 : F) ≠ 0`) meets `Z(SL₂(F)) = {-1, 1}` trivially
if and only if `|H|` is odd (`¬ 2 ∣ Nat.card H`). -/
theorem disjoint_center_iff_not_two_dvd_card {F : Type*} [CommRing F] [IsDomain F]
    (h2 : (2 : F) ≠ 0) (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) [Finite H] :
    H ⊓ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊥ ↔ ¬ 2 ∣ Nat.card H := by
  constructor
  · intro hdisj hdvd
    have hmem : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈
        H ⊓ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :=
      ⟨sl2_neg_one_mem_of_even_card H hdvd,
        (Cslib.GroupTheory.mem_center_sl2_iff (-1)).mpr (Or.inr rfl)⟩
    rw [hdisj, Subgroup.mem_bot] at hmem
    exact ((Cslib.GroupTheory.sl2_neg_one_ne_one_iff F).mpr h2) hmem
  · intro hodd
    rw [eq_bot_iff]
    intro g ⟨hgH, hgZ⟩
    rcases (Cslib.GroupTheory.mem_center_sl2_iff g).mp hgZ with rfl | rfl
    · exact Subgroup.mem_bot.mpr rfl
    · exfalso
      apply hodd
      have hord : orderOf (⟨(-1 : Matrix.SpecialLinearGroup (Fin 2) F), hgH⟩ : H) = 2 := by
        rw [← Subgroup.orderOf_coe]
        exact Cslib.GroupTheory.orderOf_sl2_neg_one F h2
      have hdvd : orderOf (⟨(-1 : Matrix.SpecialLinearGroup (Fin 2) F), hgH⟩ : H) ∣ Nat.card H :=
        orderOf_dvd_natCard _
      rwa [hord] at hdvd

/-- **Non-splitting of `Z(SL₂(F))`:** over every integral domain `F`, `Z(SL₂(F))` admits no proper
supplement (`H ⊔ Z = ⊤ → H = ⊤`); in odd characteristic `(2 : F) ≠ 0`, `Z = {±1}` is nontrivial
and admits no subgroup complement (whereas in characteristic `2`, `Z = ⊥` with complement `⊤`). -/
theorem eq_top_of_sup_center_eq_top {F : Type*} [CommRing F] [IsDomain F]
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F))
    (hsup : H ⊔ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤) :
    H = ⊤ := by
  let Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)
  let S : Matrix.SpecialLinearGroup (Fin 2) F :=
    ⟨!![(0 : F), -1; 1, 0], by
      rw [Matrix.det_fin_two_of]
      ring⟩
  have hS2 : S ^ 2 = -1 := by
    apply Subtype.ext
    rw [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
    ext i j
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨h, hhH, z, hzZ, hhz⟩ :=
    Subgroup.mem_sup_of_normal_right.mp (hsup.symm ▸ Subgroup.mem_top S)
  have hcomm : Commute h z := Subgroup.mem_center_iff.mp hzZ h
  have hz2 : z ^ 2 = 1 := by
    rcases (Cslib.GroupTheory.mem_center_sl2_iff z).mp hzZ with rfl | rfl
    · exact one_pow 2
    · rw [neg_sq, one_pow]
  have hneg_mem : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈ H := by
    have hh2 : h ^ 2 = -1 := by
      calc
        h ^ 2 = h ^ 2 * z ^ 2 := by rw [hz2, mul_one]
        _ = (h * z) ^ 2 := (hcomm.mul_pow 2).symm
        _ = -1 := by rw [hhz, hS2]
    exact hh2 ▸ H.pow_mem hhH 2
  have hZ_le : Z ≤ H := fun g hg =>
    ((Cslib.GroupTheory.mem_center_sl2_iff g).mp hg).elim (· ▸ H.one_mem) (· ▸ hneg_mem)
  exact (sup_eq_left.mpr hZ_le).symm.trans hsup

/-! ### 3. Normal-subgroup trichotomy and faithfulness via `-1` -/

/-- **Normal-subgroup trichotomy for `SL₂(F)` (`4 ≤ |F|`):** over any field `F` with
`4 ≤ ENat.card F` (necessary because `A₃ ◁ SL₂(𝔽₂)` and the preimage of `V₄ ◁ PSL₂(𝔽₃)` are
noncentral proper normal subgroups), every normal subgroup of `SL₂(F)` is `⊥`, `Z(SL₂(F))`, or
`⊤`. -/
theorem normal_subgroup_sl2_trichotomy {F : Type*} [Field F]
    (h4 : 4 ≤ ENat.card F) (N : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F))
    [N.Normal] :
    N = ⊥ ∨ N = Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ∨ N = ⊤ := by
  let Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)
  let π := QuotientGroup.mk' Z
  have hF : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
    by_contra hnot
    push Not at hnot
    have hsurj :
        Function.Surjective (fun i : Fin 3 => match i with | 0 => (0 : F) | 1 => 1 | 2 => -1) := by
      intro a
      by_cases ha0 : a = 0
      · exact ⟨0, ha0.symm⟩
      · rcases sq_eq_one_iff.mp (hnot a ha0) with rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hle := ENat.card_le_card_of_injective (Function.injective_surjInv hsurj)
    rw [ENat.card_eq_coe_fintype_card (α := Fin 3), Fintype.card_fin] at hle
    exact absurd (h4.trans hle) (by decide)
  have hsimple : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' hF
  have hnorm_map : (N.map π).Normal := Subgroup.Normal.map ‹N.Normal› π QuotientGroup.mk_surjective
  rcases hsimple.eq_bot_or_eq_top_of_normal (N.map π) with hbot | htop
  · have hle_Z : N ≤ Z := fun n hn =>
      (QuotientGroup.eq_one_iff n).mp <|
        Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem π hn)
    by_cases hNbot : N = ⊥
    · exact Or.inl hNbot
    · right
      left
      obtain ⟨g, hgN, hgne⟩ : ∃ g ∈ N, g ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hNbot (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx))
      rcases (Cslib.GroupTheory.mem_center_sl2_iff g).mp (hle_Z hgN) with rfl | rfl
      · exact absurd rfl hgne
      · refine le_antisymm hle_Z fun x hx => ?_
        rcases (Cslib.GroupTheory.mem_center_sl2_iff x).mp hx with rfl | rfl
        · exact N.one_mem
        · exact hgN
  · right
    right
    have hsup : N ⊔ Z = ⊤ := by
      have hcomap : (N.map π).comap π = N ⊔ Z := by
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
      rw [← hcomap, htop, Subgroup.comap_top]
    exact eq_top_of_sup_center_eq_top N hsup

open Matrix.SpecialLinearGroup in
/-- For every field `F` with `ringChar F ≠ 2`, a monoid homomorphism `φ : SL₂(F) →* H` is
injective if and only if `φ (-1) ≠ 1`. -/
theorem injective_iff_apply_neg_one_ne_one {F H : Type*} [Field F] [Monoid H]
    (h2 : ringChar F ≠ 2) (φ : Matrix.SpecialLinearGroup (Fin 2) F →* H) :
    Function.Injective φ ↔ φ (-1) ≠ 1 := by
  have hne1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ≠ 1 :=
    (Cslib.GroupTheory.sl2_neg_one_ne_one_iff F).mpr (Ring.two_ne_zero h2)
  refine ⟨fun hinj h1 => hne1 (hinj (h1.trans (map_one φ).symm)), fun hne => ?_⟩
  rw [← MonoidHom.ker_eq_bot_iff]
  by_cases h4 : 4 ≤ ENat.card F
  · rcases normal_subgroup_sl2_trichotomy h4 φ.ker with hbot | hZ | htop
    · exact hbot
    · exact absurd (MonoidHom.mem_ker.mp
        (hZ ▸ (Cslib.GroupTheory.mem_center_sl2_iff (-1)).mpr (Or.inr rfl))) hne
    · exact absurd (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top _)) hne
  · have hlt : ENat.card F < 4 := lt_of_not_ge h4
    have : Finite F := ENat.card_lt_top.mp (lt_of_lt_of_le hlt le_top)
    let : Fintype F := Fintype.ofFinite F
    have hcardF : Fintype.card F = 3 := by
      have hlt' : Fintype.card F < 4 :=
        Nat.cast_lt.mp (ENat.card_eq_coe_fintype_card (α := F) ▸ hlt)
      have := FiniteField.odd_card_of_char_ne_two h2
      have := Fintype.one_lt_card (α := F)
      omega
    have hcardSL : Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = 24 :=
      (Cslib.GroupTheory.card_sl2 F).trans (hcardF ▸ rfl)
    have hnot2 : ¬ 2 ∣ Nat.card φ.ker := fun hdvd =>
      hne (MonoidHom.mem_ker.mp (sl2_neg_one_mem_of_even_card φ.ker hdvd))
    have hdvd3 : Nat.card φ.ker ∣ 3 :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left 3).symm.dvd_of_dvd_mul_left
        (show Nat.card φ.ker ∣ 24 from hcardSL ▸ Subgroup.card_subgroup_dvd_card φ.ker)
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd3 with hK1 | hK3
    · exact Subgroup.card_eq_one.mp hK1
    · exfalso
      have h3zero : (3 : F) = 0 := by
        simpa only [hcardF, nsmul_eq_mul, mul_one, Nat.cast_ofNat] using
          (card_nsmul_eq_zero (x := (1 : F)))
      let π := QuotientGroup.mk' φ.ker
      let : Fintype (Matrix.SpecialLinearGroup (Fin 2) F ⧸ φ.ker) := Fintype.ofFinite _
      have hcardQ : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F ⧸ φ.ker) = 8 := by
        have hmul := Subgroup.card_mul_index φ.ker
        rw [Subgroup.index_eq_card, hK3, hcardSL, Nat.card_eq_fintype_card] at hmul
        omega
      have hu_mem : ∀ {i j : Fin 2} (hij : i ≠ j), transvection hij (1 : F) ∈ φ.ker := fun hij =>
        (QuotientGroup.eq_one_iff _).mp <| by
          let u := transvection hij (1 : F)
          have hg3 : u ^ 3 = 1 := by
            rw [pow_succ, sq, ← transvection_add, ← transvection_add,
              show (1 : F) + 1 + 1 = 3 by ring, h3zero, transvection_coeff_zero]
          have hπ8 : (π u) ^ 8 = 1 := hcardQ ▸ pow_card_eq_one (x := π u)
          have hπ9 : (π u) ^ 9 = 1 := by
            rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, ← map_pow, hg3, map_one, one_pow]
          exact (by simpa only [pow_succ', hπ8, mul_one] using hπ9 : π u = 1)
      let u₁ := transvection (by decide : (0 : Fin 2) ≠ 1) (1 : F)
      let u₂ := transvection (by decide : (1 : Fin 2) ≠ 0) (1 : F)
      have hS2 : (u₁ * u₂⁻¹ * u₁) ^ 2 = -1 := by
        rw [transvection_inv, sq]
        ext i j
        match i, j with
        | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
          simp [u₁, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
      exact hne (MonoidHom.mem_ker.mp
        (hS2 ▸ φ.ker.pow_mem
          (φ.ker.mul_mem (φ.ker.mul_mem (hu_mem _) (φ.ker.inv_mem (hu_mem _))) (hu_mem _)) 2))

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
  toSubmodule := LinearMap.ker (ρ (-1) - μ • LinearMap.id)
  apply_mem_toSubmodule := fun g v hv => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hv ⊢
    have hcomm : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) * g = g * (-1) := by
      rw [neg_one_mul, mul_neg_one]
    calc
      ρ (-1) (ρ g v) = (ρ (-1 * g)) v := by
        rw [map_mul]
        rfl
      _ = (ρ (g * -1)) v := by rw [hcomm]
      _ = ρ g (ρ (-1) v) := by
        rw [map_mul]
        rfl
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
  change v ∈ LinearMap.ker (ρ (-1) - (1 : K) • LinearMap.id) ↔ ρ (-1) v = v
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, one_smul,
    sub_eq_zero]

@[simp]
theorem mem_oddSubrep_iff {F K V : Type*} [CommRing F] [CommRing K]
    [AddCommGroup V] [Module K V]
    {ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V} {v : V} :
    v ∈ oddSubrep ρ ↔ ρ (-1) v = -v := by
  change v ∈ LinearMap.ker (ρ (-1) - (-1 : K) • LinearMap.id) ↔ ρ (-1) v = -v
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, neg_smul,
    one_smul, sub_eq_zero]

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

/-- **Faithfulness criterion for irreducible `SL₂(F)`-representations:** for every field `F` with
`ringChar F ≠ 2` and every field `K` with `(2 : K) ≠ 0`, an irreducible `K`-representation `ρ` of
`SL₂(F)` is faithful (`Function.Injective ρ`) if and only if `ρ (-1) = -id`. -/
theorem isIrreducible_injective_iff_neg_one_eq_neg_id {F K V : Type*} [Field F]
    [Field K] [AddCommGroup V] [Module K V]
    (hF2 : ringChar F ≠ 2) (hK2 : (2 : K) ≠ 0)
    (ρ : Representation K (Matrix.SpecialLinearGroup (Fin 2) F) V)
    (hirr : Representation.IsIrreducible ρ) :
    Function.Injective ⇑ρ ↔ ρ (-1) = -LinearMap.id := by
  rw [injective_iff_apply_neg_one_ne_one hF2 ρ]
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
    · intro hne1
      exact absurd hid hne1
    · intro heq
      exact absurd (hid.symm.trans heq) hne.symm
  · constructor
    · intro _
      exact hneg
    · intro _
      rw [hneg]
      exact hne

end Cslib.RepresentationTheory.SL2CentralInvolution
