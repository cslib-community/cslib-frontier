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
import CslibFrontier.Foundations.GroupTheory.SL2Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Ring

/-!
# Divisibility of `|SL₂(F)|` and Central Involution / Parity Representations of `{-I, +I}`

This module builds on the shared elementary `SL₂(F)` facts in
`CslibFrontier.Foundations.GroupTheory.SL2Basic` and the finite-field `PSL₂(F)` dichotomy in
`CslibFrontier.Foundations.GroupTheory.HallSubgroupsAndPSL2Dichotomy` to establish
odd-characteristic divisibility of `|SL₂(F)|`, subgroup structure of its central involution
subgroup `Z(SL₂(F)) = {1, -1}`, and generic central-involution parity and eigenspace
decompositions for functions and representations, with zero `Real` or `Complex` dependencies
(`assert_not_exists Real` and `assert_not_exists Complex`).

Intended downstream clients include NOF central-twist / group-word cover-rate arguments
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
2. **Subgroup rigidity around `Z(SL₂(F)) = {1, -1}`:**
   * `Cslib.RepresentationTheory.SL2CentralInvolution.sl2_neg_one_mem_of_even_card`,
     `Cslib.RepresentationTheory.SL2CentralInvolution.disjoint_center_iff_not_two_dvd_card`, and
     `Cslib.RepresentationTheory.SL2CentralInvolution.eq_top_of_sup_center_eq_top`: every
     even-order subgroup contains `-1`, and `Z(SL₂(F))` admits no proper supplement
     (`H ⊔ Z = ⊤ → H = ⊤`); in odd characteristic `(2 : F) ≠ 0`, `Z = {±1}` therefore has no
     subgroup complement.
3. **Normal-subgroup trichotomy and representation parity decomposition:**
   * `Cslib.RepresentationTheory.SL2CentralInvolution.normal_subgroup_sl2_trichotomy`: for every
     finite field `F` with `4 ≤ Fintype.card F` (necessary since the preimage of `V₄ ◁ PSL₂(𝔽₃)`
     is a noncentral proper normal subgroup), every normal subgroup of `SL₂(F)` is `⊥`,
     `Z(SL₂(F))`, or `⊤`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.injective_iff_apply_neg_one_ne_one`: for
     `4 ≤ Fintype.card F` (proved here via the simple-quotient trichotomy) and `ringChar F ≠ 2`,
     a homomorphism `φ : SL₂(F) →* H` is injective if and only if `φ (-1) ≠ 1`.
   * `Cslib.RepresentationTheory.SL2CentralInvolution.isCompl_evenSubrep_oddSubrep` and
     `isIrreducible_injective_iff_neg_one_eq_neg_id`: direct-sum decomposition `V = V₊ ⊕ V₋` of any
     `K`-representation (`(2 : K) ≠ 0`), factoring through `SL₂(F) ⧸ Subgroup.zpowers (-1)` or
     acting as `-id` on irreducibles, and faithfulness iff `ρ (-1) = -id` in the
     `4 ≤ Fintype.card F` simple-quotient regime.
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
theorem sl2_neg_one_mem_of_even_card {F : Type*} [Field F]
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
theorem disjoint_center_iff_not_two_dvd_card {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) [Finite H] :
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

private theorem center_sl2_eq_bot_of_ringChar_eq_two {F : Type*} [Field F]
    (h2 : ringChar F = 2) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊥ := by
  have h20 : (2 : F) = 0 := by
    simpa only [Nat.cast_ofNat] using (ringChar.spec F 2).mpr (h2 ▸ dvd_rfl)
  have h1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) = 1 := by
    by_contra hne
    exact (Cslib.GroupTheory.sl2_neg_one_ne_one_iff F).mp hne h20
  rw [eq_bot_iff]
  intro g hg
  rcases (Cslib.GroupTheory.mem_center_sl2_iff g).mp hg with rfl | rfl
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
      rcases (Cslib.GroupTheory.mem_center_sl2_iff g).mp hg with rfl | rfl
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

/-- For any finite field `F` with `4 ≤ Fintype.card F` and `ringChar F ≠ 2`, a monoid homomorphism
`φ : SL₂(F) →* H` is injective if and only if `φ (-1) ≠ 1`.

The hypothesis `4 ≤ Fintype.card F` comes from deriving this criterion through
`normal_subgroup_sl2_trichotomy` (the simple-quotient regime of `PSL₂(F)`); it is not sharp for
faithfulness itself (over `𝔽₃`, the preimage of `V₄ ◁ PSL₂(𝔽₃)` contains `-1`, and no nontrivial
normal subgroup of `SL₂(𝔽₃)` avoids `-1`). -/
theorem injective_iff_apply_neg_one_ne_one {F H : Type*} [Field F] [Fintype F] [Monoid H]
    (h4 : 4 ≤ Fintype.card F) (h2 : ringChar F ≠ 2)
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* H) :
    Function.Injective φ ↔ φ (-1) ≠ 1 := by
  have hne1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ≠ 1 :=
    (Cslib.GroupTheory.sl2_neg_one_ne_one_iff F).mpr (Ring.two_ne_zero h2)
  constructor
  · intro hinj h1
    exact hne1 (hinj (h1.trans (map_one φ).symm))
  · intro hne
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases normal_subgroup_sl2_trichotomy h4 φ.ker with hbot | hZ | htop
    · exact hbot
    · exfalso
      have hmem : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈ φ.ker :=
        hZ ▸ (Cslib.GroupTheory.mem_center_sl2_iff (-1)).mpr (Or.inr rfl)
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

/-- **Faithfulness criterion for irreducible `SL₂(F)`-representations:** when `4 ≤ Fintype.card F`,
`ringChar F ≠ 2`, and `(2 : K) ≠ 0`, an irreducible `K`-representation `ρ` of `SL₂(F)` is faithful
(`Function.Injective ρ`) if and only if `ρ (-1) = -id`.

As in `injective_iff_apply_neg_one_ne_one`, `4 ≤ Fintype.card F` reflects the proof route through
`normal_subgroup_sl2_trichotomy` (the simple-quotient regime) rather than sharpness of the
faithfulness conclusion at `q = 3`. -/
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
