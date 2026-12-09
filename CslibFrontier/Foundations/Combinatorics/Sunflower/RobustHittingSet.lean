/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.ImprovedSunflower
public import CslibFrontier.Foundations.Combinatorics.SetFamily.RaoEncodingStep
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import CslibFrontier.Init
public import Mathlib.Data.Rat.Floor

import CslibFrontier.Foundations.Combinatorics.SetFamily.SpreadLemmaAndSunflowerBound
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sunflower extraction from robust hitting-set bounds

This module provides a reusable library for extracting `r`-sunflowers from hitting-set bounds on
bounded-size set families, supporting deterministic transversal bounds, pure-`ℚ` Bernoulli product
bounds (`Cslib.SetFamily.ratBernProb`), and real-valued `PMF` bounds (`Cslib.bernoulliSubsetPMF`):

1. **Deterministic hitting-set extraction (`exists_pairwiseDisjoint_of_forall_not_isHittingSet`,
   `exists_pairwiseDisjoint_sdiff_of_robustHittingSet_det`):**
   If every member of `F` is nonempty of size at most `k` and no set of size at most `(r - 1) * k`
   hits `F`, then `F` contains `r` pairwise disjoint sets (an `r`-sunflower with empty core). More
   generally, if every set of size at most `(r - 1) * k` misses at least `m` members of `F`, then
   `F \ E` still contains `r` pairwise disjoint sets for every deleted subfamily `E ⊆ F` of size
   `< m`.
2. **Probabilistic robust hitting-set duality and extraction
   (`ratBernProb_hittingSet_eq`, `exists_pairwiseDisjoint_of_ratHittingSet_prob_lt`,
   `bernoulliSubsetPMF_isHittingSet_eq`, `exists_pairwiseDisjoint_of_robustHittingSet_prob_inv`,
   `exists_pairwiseDisjoint_of_robustHittingSet_prob`):**
   A set `H` hits `F` iff its complement `W = univ \ H` contains no member of `F`. Consequently,
   for any `1 ≤ m` and any family `F` of nonempty sets on a finite ground type `α`, if a
   `(1 - 1 / m)`-random subset hits `F` with probability strictly less than `1 - (r - 1) / m`,
   then `F` is an `(m⁻¹, 1 - (r - 1) / m)`-robust sunflower with empty core and hence contains `r`
   pairwise disjoint sets via `Cslib.SetFamily.IsRobustSunflower.exists_isSunflower`
   (after [AlweissLovettWuZhang2021] and [Rao2020]). Setting `m = r` yields the `< 1 / r` robust
   hitting-set extraction for `1 ≤ r`.
3. **Core / link lifting (`containsSunflower_of_link_forall_not_isHittingSet`,
   `containsSunflower_of_link_ratHittingSet_prob_lt`,
   `containsSunflower_of_link_robustHittingSet_prob`):**
   Applying the extraction to the link family `sunflowerLink F T = {S \ T | S ∈ F, T ⊆ S}`
   (for `T ∉ F`) lifts pairwise disjoint petals in the link to an `r`-sunflower in `F` with
   core `T`.
4. **Spread-lemma bridges (`ratHittingSet_prob_lt_of_isRatSpread`,
   `robustHittingSet_prob_lt_of_isSpread`):**
   Connects both the sharpened `log log`-free `C = 10` rational spread lemma
   (`Cslib.SetFamily.rat_spread_lemma`, after [Rao2020], [BellChueluechaWarnke2021],
   [ParkPham2024]) and the Shannon-entropy spread lemma (`Cslib.spread_lemma`,
   [AlweissLovettWuZhang2021]) directly to robust hitting-set bounds.

## Main definitions

* `Cslib.IsHittingSet`: a set `H` meets every member of `F`.
* `Cslib.sunflowerLink`: the link `{S \ T | S ∈ F, T ⊆ S}` at a core `T`.

## Main results

* `Cslib.exists_pairwiseDisjoint_of_forall_not_isHittingSet`: deterministic transversal extraction.
* `Cslib.exists_pairwiseDisjoint_sdiff_of_robustHittingSet_det`: deletion-resilient deterministic
  robust hitting-set extraction.
* `Cslib.containsSunflower_of_link_forall_not_isHittingSet`: core-lifted deterministic extraction.
* `Cslib.ratBernProb_hittingSet_eq`: exact pure-`ℚ` hitting-set / upper-closure duality.
* `Cslib.exists_pairwiseDisjoint_of_ratHittingSet_prob_lt`: general `m`-color pure-`ℚ` robust
  hitting-set extraction.
* `Cslib.containsSunflower_of_link_ratHittingSet_prob_lt`: core-lifted pure-`ℚ` extraction.
* `Cslib.ratHittingSet_prob_lt_of_isRatSpread`: bridge from `Cslib.SetFamily.IsRatSpread`.
* `Cslib.bernoulliSubsetPMF_isHittingSet_eq`: exact `bernoulliSubsetPMF` hitting-set duality.
* `Cslib.exists_pairwiseDisjoint_of_robustHittingSet_prob_inv`: general `m`-color
  `bernoulliSubsetPMF` robust hitting-set extraction.
* `Cslib.exists_pairwiseDisjoint_of_robustHittingSet_prob`: `m = r` (`< 1 / r`)
  `bernoulliSubsetPMF` robust hitting-set extraction.
* `Cslib.containsSunflower_of_link_robustHittingSet_prob`: core-lifted `bernoulliSubsetPMF`
  extraction.
* `Cslib.robustHittingSet_prob_lt_of_isSpread`: bridge from `Cslib.IsSpread`.

## References

* [R. Alweiss, S. Lovett, K. Wu, J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [A. Rao, *Coding for Sunflowers*][Rao2020]
* [T. Bell, S. Chueluecha, L. Warnke, *Note on sunflowers*][BellChueluechaWarnke2021]
* [J. Park, H. T. Pham, *A proof of the Kahn–Kalai conjecture*][ParkPham2024]
-/

public section

namespace Cslib

open Finset
open scoped BigOperators ENNReal
open Probability
open scoped Cslib.Probability.PMF

section Basic

variable {α : Type*} [DecidableEq α]

/-- A set `H` is a hitting set (transversal) of `F` when it meets every member of `F`. -/
@[expose] def IsHittingSet (F : Finset (Finset α)) (H : Finset α) : Prop :=
  ∀ S ∈ F, (S ∩ H).Nonempty

instance (F : Finset (Finset α)) (H : Finset α) : Decidable (IsHittingSet F H) :=
  inferInstanceAs (Decidable (∀ S ∈ F, (S ∩ H).Nonempty))

/-- A set `H` hits `F` iff no member of `F` is disjoint from `H`. -/
theorem isHittingSet_iff_not_disjoint {F : Finset (Finset α)} {H : Finset α} :
    IsHittingSet F H ↔ ∀ S ∈ F, ¬ Disjoint S H := by
  simp only [IsHittingSet, Finset.not_disjoint_iff_nonempty_inter]

/-- Inside an ambient set `U` containing every member of `F`, `H` hits `F` iff `U \ H` contains no
member of `F`. -/
theorem isHittingSet_iff_not_subset_sdiff {F : Finset (Finset α)} {U H : Finset α}
    (hFU : ∀ S ∈ F, S ⊆ U) :
    IsHittingSet F H ↔ ∀ S ∈ F, ¬ S ⊆ U \ H := by
  refine ⟨fun hH S hS hsub => ?_, fun hno S hS => ?_⟩
  · obtain ⟨x, hx⟩ := hH S hS
    rw [Finset.mem_inter] at hx
    exact (Finset.mem_sdiff.mp (hsub hx.1)).2 hx.2
  · by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj
    refine hno S hS fun x hx => Finset.mem_sdiff.mpr ⟨hFU S hS hx, ?_⟩
    exact Finset.disjoint_left.mp hdisj hx

/-- The link family of `F` at core `T`: `{S \ T | S ∈ F, T ⊆ S}`. -/
@[expose] def sunflowerLink (F : Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  (F.filter fun S => T ⊆ S).image fun S => S \ T

private theorem nonempty_of_mem_sunflowerLink {F : Finset (Finset α)} {T : Finset α} (hT : T ∉ F)
    {A : Finset α} (hA : A ∈ sunflowerLink F T) : A.Nonempty := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨hSF, hTS⟩ := Finset.mem_filter.mp hS
  rw [Finset.sdiff_nonempty]
  exact fun hST => hT (Finset.Subset.antisymm hTS hST ▸ hSF)

/-- Lifting `r` pairwise disjoint sets in `sunflowerLink F T` to an `r`-sunflower in `F` with
core `T`. -/
theorem exists_isSunflower_of_pairwiseDisjoint_sunflowerLink {r : ℕ} {F : Finset (Finset α)}
    {T : Finset α} {G : Finset (Finset α)} (hGF : G ⊆ sunflowerLink F T) (hGcard : G.card = r)
    (hGdisj : (G : Set (Finset α)).Pairwise Disjoint) :
    ∃ G' ⊆ F, G'.card = r ∧ IsSunflower G' T := by
  let lift (A : Finset α) : Finset α := A ∪ T
  have hdisj_T : ∀ A ∈ G, Disjoint A T := by
    intro A hA
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp (hGF hA)
    exact disjoint_sdiff_self_left
  have hlift_inj : Set.InjOn lift G := by
    intro A₁ h₁ A₂ h₂ heq
    ext x
    by_cases hxT : x ∈ T
    · exact ⟨fun h => absurd h (Finset.disjoint_right.mp (hdisj_T A₁ h₁) hxT),
             fun h => absurd h (Finset.disjoint_right.mp (hdisj_T A₂ h₂) hxT)⟩
    · simpa only [lift, Finset.mem_union, hxT, or_false] using Finset.ext_iff.mp heq x
  refine ⟨G.image lift, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨A, hAG, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp (hGF hAG)
    rw [Finset.mem_filter] at hSF
    simpa only [lift, Finset.sdiff_union_of_subset hSF.2] using hSF.1
  · rw [Finset.card_image_of_injOn hlift_inj, hGcard]
  · refine ⟨?_, ?_⟩
    · intro X hX
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hX
      exact Finset.subset_union_right
    · intro X hX Y hY hXY
      obtain ⟨A₁, h₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
      obtain ⟨A₂, h₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
      have hdisj : Disjoint A₁ A₂ := hGdisj h₁ h₂ fun h => hXY (congrArg lift h)
      dsimp only [lift]
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨?_, fun hx => ⟨Or.inr hx, Or.inr hx⟩⟩
      rintro ⟨hx₁ | hxT, hx₂ | hxT⟩ <;> try exact hxT
      exact absurd hx₂ (Finset.disjoint_left.mp hdisj hx₁)

end Basic

section Deterministic

variable {α : Type*} [DecidableEq α]

/-- **Deterministic hitting-set extraction:** if every member of `F` is nonempty of size at most
`k` and no set of size at most `(r - 1) * k` is a hitting set of `F`, then `F` contains `r`
pairwise disjoint sets (an `r`-sunflower with empty core). -/
theorem exists_pairwiseDisjoint_of_forall_not_isHittingSet {r k : ℕ}
    {F : Finset (Finset α)} (hFpos : ∀ S ∈ F, S.Nonempty) (hFk : ∀ S ∈ F, S.card ≤ k)
    (hno : ∀ H : Finset α, H.card ≤ (r - 1) * k → ¬ IsHittingSet F H) :
    ∃ G ⊆ F, G.card = r ∧ (G : Set (Finset α)).Pairwise Disjoint := by
  classical
  obtain ⟨D, hDmax⟩ := (F.powerset.filter fun D : Finset (Finset α) =>
    (D : Set (Finset α)).Pairwise Disjoint).exists_maximal
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset F),
        by simp only [Finset.coe_empty, Set.pairwise_empty]⟩⟩
  have hDF : D ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hDmax.1).1
  have hDdisj : (D : Set (Finset α)).Pairwise Disjoint := (Finset.mem_filter.mp hDmax.1).2
  by_cases hrD : r ≤ D.card
  · obtain ⟨G, hGD, hGcard⟩ := Finset.exists_subset_card_eq hrD
    exact ⟨G, hGD.trans hDF, hGcard, hDdisj.mono (Finset.coe_subset.mpr hGD)⟩
  · exfalso
    have hDlt : D.card ≤ r - 1 := by omega
    set U : Finset α := D.biUnion id
    have hUcard : U.card ≤ (r - 1) * k := by
      calc U.card ≤ ∑ S ∈ D, S.card := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ D, k := Finset.sum_le_sum fun S hS => hFk S (hDF hS)
        _ = D.card * k := by simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ (r - 1) * k := Nat.mul_le_mul_right k hDlt
    have hnot : ¬ IsHittingSet F U := hno U hUcard
    rw [isHittingSet_iff_not_disjoint] at hnot
    push Not at hnot
    obtain ⟨S, hSF, hSdisj⟩ := hnot
    have hSD : S ∉ D := fun hmem =>
      (hFpos S hSF).ne_empty
        (disjoint_self.mp (hSdisj.mono_right (Finset.subset_biUnion_of_mem id hmem)))
    have hmax := hDmax.2
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hSF hDF), ?_⟩)
      (Finset.subset_insert S D)
    · exact hSD (hmax (Finset.mem_insert_self S D))
    · intro A hA B hB hAB
      rw [Finset.mem_coe, Finset.mem_insert] at hA hB
      rcases hA with rfl | hAD <;> rcases hB with rfl | hBD
      · exact absurd rfl hAB
      · exact hSdisj.mono_right (Finset.subset_biUnion_of_mem id hBD)
      · exact (hSdisj.mono_right (Finset.subset_biUnion_of_mem id hAD)).symm
      · exact hDdisj hAD hBD hAB

/-- **Deletion-resilient deterministic robust hitting-set extraction:** if every member of `F` is
nonempty of size at most `k` and every set `H` of size at most `(r - 1) * k` misses at least `m`
members of `F`, then deleting any subfamily `E` of size `< m` still leaves `r` pairwise disjoint
sets in `F \ E`. -/
theorem exists_pairwiseDisjoint_sdiff_of_robustHittingSet_det {r k m : ℕ}
    {F E : Finset (Finset α)} (hFpos : ∀ S ∈ F, S.Nonempty) (hFk : ∀ S ∈ F, S.card ≤ k)
    (hE : E.card < m)
    (hrobust : ∀ H : Finset α, H.card ≤ (r - 1) * k →
      m ≤ (F.filter fun S => Disjoint S H).card) :
    ∃ G ⊆ F \ E, G.card = r ∧ (G : Set (Finset α)).Pairwise Disjoint := by
  refine exists_pairwiseDisjoint_of_forall_not_isHittingSet
    (fun S hS => hFpos S (Finset.mem_sdiff.mp hS).1)
    (fun S hS => hFk S (Finset.mem_sdiff.mp hS).1) fun H hHcard hhit => ?_
  have hsub : (F.filter fun S => Disjoint S H) ⊆ E := by
    intro S hS
    obtain ⟨hSF, hdisj⟩ := Finset.mem_filter.mp hS
    by_contra hSE
    exact (isHittingSet_iff_not_disjoint.mp hhit S (Finset.mem_sdiff.mpr ⟨hSF, hSE⟩)) hdisj
  have hle : m ≤ E.card := (hrobust H hHcard).trans (Finset.card_le_card hsub)
  omega

/-- **Core-lifted deterministic hitting-set extraction:** if every member of `F` has size at most
`k`, `T ∉ F`, and `sunflowerLink F T` admits no hitting set of size at most
`(r - 1) * (k - T.card)`, then `F` contains an `r`-sunflower with core `T`. -/
theorem containsSunflower_of_link_forall_not_isHittingSet {r k : ℕ}
    {F : Finset (Finset α)} (hFk : ∀ S ∈ F, S.card ≤ k) {T : Finset α} (hT : T ∉ F)
    (hno : ∀ H : Finset α, H.card ≤ (r - 1) * (k - T.card) →
      ¬ IsHittingSet (sunflowerLink F T) H) :
    ∃ G ⊆ F, G.card = r ∧ IsSunflower G T := by
  obtain ⟨G, hGsub, hGcard, hGdisj⟩ :=
    exists_pairwiseDisjoint_of_forall_not_isHittingSet
      (fun _ hA => nonempty_of_mem_sunflowerLink hT hA)
      (fun A hA => by
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hSF, hTS⟩ := Finset.mem_filter.mp hS
        rw [Finset.card_sdiff_of_subset hTS]
        exact Nat.sub_le_sub_right (hFk S hSF) _)
      hno
  exact exists_isSunflower_of_pairwiseDisjoint_sunflowerLink hGsub hGcard hGdisj

end Deterministic

section Probabilistic

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem ratBernProb_filter_mem_eq (p : ℚ) (x : α) :
    SetFamily.ratBernProb p (Finset.univ.filter fun W : Finset α => x ∈ W) = p := by
  have hcard_sub : Fintype.card {y : α // y ≠ x} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hbij : SetFamily.ratBernProb p (Finset.univ.filter fun W : Finset α => x ∈ W) =
      p * SetFamily.ratBernProb p (Finset.univ : Finset (Finset {y : α // y ≠ x})) := by
    rw [SetFamily.ratBernProb, SetFamily.ratBernProb, Finset.mul_sum]
    refine Finset.sum_bij (fun W _ => Finset.univ.filter fun y : {y : α // y ≠ x} => y.val ∈ W)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro W₁ h₁ W₂ h₂ hEq
      ext z
      by_cases hzx : z = x
      · subst hzx
        exact iff_of_true (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
          Finset.ext_iff.mp hEq ⟨z, hzx⟩
    · intro B _
      refine ⟨insert x (B.image Subtype.val),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x _⟩, ?_⟩
      ext ⟨z, hz⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, hz, false_or]
      exact ⟨fun ⟨w, hw, hEq⟩ => (Subtype.ext hEq : w = ⟨z, hz⟩) ▸ hw, fun hB => ⟨⟨z, hz⟩, hB, rfl⟩⟩
    · intro W hW
      have hxW : x ∈ W := (Finset.mem_filter.mp hW).2
      have hcard_img : (Finset.univ.filter fun y : {y : α // y ≠ x} => y.val ∈ W).card =
          W.card - 1 := by
        have hEq : (Finset.univ.filter fun y : {y : α // y ≠ x} => y.val ∈ W).image Subtype.val =
            W.erase x := by
          ext z
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, Subtype.exists]
          exact ⟨fun ⟨w, hw, hwW, hEq⟩ => hEq ▸ ⟨hw, hwW⟩, fun ⟨hz, hzW⟩ => ⟨z, hz, hzW, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, hEq,
          Finset.card_erase_of_mem hxW]
      have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨x, hxW⟩
      have hWle : W.card ≤ Fintype.card α := Finset.card_le_univ W
      rw [hcard_img, hcard_sub,
        show Fintype.card α - 1 - (W.card - 1) = Fintype.card α - W.card by omega,
        ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hWpos]
  rw [hbij, SetFamily.ratBernProb_univ, mul_one]

/-- Exact pure-`ℚ` duality between the `(1 - p)`-Bernoulli hitting-set probability and the
`p`-Bernoulli upper-closure probability of `F`. -/
theorem ratBernProb_hittingSet_eq (p : ℚ) (F : Finset (Finset α)) :
    SetFamily.ratBernProb (1 - p) (Finset.univ.filter (IsHittingSet F)) =
      1 - SetFamily.ratBernProb p (SetFamily.upperClosure F) := by
  have hadd : SetFamily.ratBernProb p (SetFamily.upperClosure F) +
      SetFamily.ratBernProb p (Finset.univ \ SetFamily.upperClosure F) = 1 := by
    rw [SetFamily.ratBernProb, SetFamily.ratBernProb,
      ← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    exact SetFamily.ratBernProb_univ p
  have hbij : SetFamily.ratBernProb (1 - p) (Finset.univ.filter (IsHittingSet F)) =
      SetFamily.ratBernProb p (Finset.univ \ SetFamily.upperClosure F) := by
    rw [SetFamily.ratBernProb, SetFamily.ratBernProb]
    refine Finset.sum_bij (fun H _ => Finset.univ \ H) ?_ ?_ ?_ ?_
    · intro H hH
      have hhit : IsHittingSet F H := (Finset.mem_filter.mp hH).2
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hup => ?_⟩
      obtain ⟨S, hSF, hsub⟩ := (Finset.mem_filter.mp hup).2
      exact (isHittingSet_iff_not_subset_sdiff (fun T _ => Finset.subset_univ T)).mp hhit S hSF hsub
    · intro H₁ _ H₂ _ hEq
      simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using
        congrArg (fun S => Finset.univ \ S) hEq
    · intro W hW
      refine ⟨Finset.univ \ W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ W)⟩
      rw [isHittingSet_iff_not_subset_sdiff (fun T _ => Finset.subset_univ T),
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ W)]
      intro S hSF hSW
      exact (Finset.mem_sdiff.mp hW).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ W, S, hSF, hSW⟩)
    · intro H _
      have hle : H.card ≤ Fintype.card α := Finset.card_le_univ H
      have hcard : (Finset.univ \ H).card = Fintype.card α - H.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ]
      rw [hcard, show Fintype.card α - (Fintype.card α - H.card) = H.card by omega,
        sub_sub_cancel]
      ring
  linarith

/-- **Pure-`ℚ` general `m`-color robust hitting-set extraction:** if `F` consists of nonempty sets
on a finite ground type `α` and a `(1 - 1 / m)`-random subset (`1 ≤ m`) hits `F` with probability
strictly less than `1 - (r - 1) / m`, then `F` contains `r` pairwise disjoint sets (an
`r`-sunflower with empty core), deduced via `Cslib.SetFamily.IsRobustSunflower.exists_isSunflower`
(after [AlweissLovettWuZhang2021] and [Rao2020]). -/
theorem exists_pairwiseDisjoint_of_ratHittingSet_prob_lt {r m : ℕ} (hm : 1 ≤ m)
    {F : Finset (Finset α)} (hFpos : ∀ S ∈ F, S.Nonempty)
    (hhit : SetFamily.ratBernProb (1 - (m : ℚ)⁻¹) (Finset.univ.filter (IsHittingSet F)) <
      1 - ((r - 1 : ℕ) : ℚ) / (m : ℚ)) :
    ∃ G ⊆ F, G.card = r ∧ (G : Set (Finset α)).Pairwise Disjoint := by
  have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hup : ((r - 1 : ℕ) : ℚ) / (m : ℚ) <
      SetFamily.ratBernProb (m : ℚ)⁻¹ (SetFamily.upperClosure F) := by
    rw [ratBernProb_hittingSet_eq] at hhit
    linarith
  have hFne_of : 0 < SetFamily.ratBernProb (m : ℚ)⁻¹ (SetFamily.upperClosure F) → F.Nonempty := by
    intro hpos
    by_contra h
    have hF0 : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hup0 : SetFamily.upperClosure F = ∅ := by
      ext W
      simp only [SetFamily.upperClosure, Finset.mem_filter, Finset.mem_univ, true_and, hF0,
        Finset.notMem_empty, false_and, exists_false]
    rw [hup0, SetFamily.ratBernProb, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  rcases r with _ | _ | r'
  · exact ⟨∅, Finset.empty_subset _, Finset.card_empty,
      fun _ h => absurd (Finset.mem_coe.mp h) (Finset.notMem_empty _)⟩
  · obtain ⟨S, hS⟩ := hFne_of (by simpa only [Nat.sub_self, Nat.cast_zero, zero_div] using hup)
    exact ⟨{S}, Finset.singleton_subset_iff.mpr hS, Finset.card_singleton S,
      Finset.coe_singleton S ▸ Set.pairwise_singleton S Disjoint⟩
  · have hinv0 : 0 ≤ (m : ℚ)⁻¹ := inv_nonneg.mpr hmpos.le
    have hinv1 : (m : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
    have hFne : F.Nonempty := hFne_of ((div_pos (by exact_mod_cast (by omega : 0 < r' + 2 - 1))
      hmpos).trans hup)
    have hKiff : ∀ x : α, x ∈ (∅ : Finset α) ↔ ∀ A ∈ F, x ∈ A := by
      intro x
      simp only [Finset.notMem_empty, false_iff]
      intro hall
      have hsub : SetFamily.upperClosure F ⊆ Finset.univ.filter fun W : Finset α => x ∈ W := by
        intro W hW
        obtain ⟨A, hAF, hAW⟩ := (Finset.mem_filter.mp hW).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ W, hAW (hall A hAF)⟩
      have hle : SetFamily.ratBernProb (m : ℚ)⁻¹ (SetFamily.upperClosure F) ≤ (m : ℚ)⁻¹ := by
        calc SetFamily.ratBernProb (m : ℚ)⁻¹ (SetFamily.upperClosure F)
            ≤ SetFamily.ratBernProb (m : ℚ)⁻¹ (Finset.univ.filter fun W : Finset α => x ∈ W) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                mul_nonneg (pow_nonneg hinv0 _) (pow_nonneg (sub_nonneg.mpr hinv1) _)
          _ = (m : ℚ)⁻¹ := ratBernProb_filter_mem_eq (m : ℚ)⁻¹ x
      have hinv_le : (m : ℚ)⁻¹ ≤ ((r' + 2 - 1 : ℕ) : ℚ) / (m : ℚ) := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ r' + 2 - 1)) hmpos.le
      linarith
    set β : ℚ := 1 - ((r' + 2 - 1 : ℕ) : ℚ) / (m : ℚ)
    have hrob : SetFamily.IsRobustSunflower (m : ℚ)⁻¹ β F ∅ := by
      refine ⟨hFne, hKiff, fun h0 => (hFpos ∅ h0).ne_empty rfl, ?_⟩
      have him : F.image (· \ ∅) = F := by
        ext A
        simp only [Finset.sdiff_empty, Finset.image_id']
      rw [him]
      simpa only [β, sub_sub_cancel] using hup
    have hrm : ((r' + 2 - 1 : ℕ) : ℚ) ≤ (m : ℚ) * (1 - β) := by
      simp only [β, sub_sub_cancel]
      rw [mul_div_cancel₀ _ hmpos.ne']
    obtain ⟨G, hGF, hGcard, hGsun⟩ := hrob.exists_isSunflower hm hrm
    exact ⟨G, hGF, hGcard, fun A hA B hB hne =>
      Finset.disjoint_iff_inter_eq_empty.mpr (hGsun.2 hA hB hne)⟩

/-- **Core-lifted pure-`ℚ` robust hitting-set extraction:** if `T ∉ F` and `sunflowerLink F T`
satisfies the `(1 - 1 / m)`-random hitting-set bound `< 1 - (r - 1) / m` (`1 ≤ m`), then `F`
contains an `r`-sunflower with core `T`. -/
theorem containsSunflower_of_link_ratHittingSet_prob_lt {r m : ℕ} (hm : 1 ≤ m)
    {F : Finset (Finset α)} {T : Finset α} (hT : T ∉ F)
    (hhit : SetFamily.ratBernProb (1 - (m : ℚ)⁻¹)
        (Finset.univ.filter (IsHittingSet (sunflowerLink F T))) <
      1 - ((r - 1 : ℕ) : ℚ) / (m : ℚ)) :
    ∃ G ⊆ F, G.card = r ∧ IsSunflower G T := by
  obtain ⟨G, hGsub, hGcard, hGdisj⟩ :=
    exists_pairwiseDisjoint_of_ratHittingSet_prob_lt hm
      (fun _ hA => nonempty_of_mem_sunflowerLink hT hA) hhit
  exact exists_isSunflower_of_pairwiseDisjoint_sunflowerLink hGsub hGcard hGdisj

/-- **Sharpened `C = 10` spread-lemma bridge (`ℚ`):** every nonempty `κ`-spread family of sets of
size at most `k` satisfies the `(1 - α_p)`-random hitting-set bound `< ε` whenever
`10 * max 1 (Nat.clog 2 ⌈ε⁻¹⌉₊) * (Nat.log 2 k + 1) ≤ α_p * κ`
(via `Cslib.SetFamily.rat_spread_lemma`, after [Rao2020], [BellChueluechaWarnke2021],
[ParkPham2024]). -/
theorem ratHittingSet_prob_lt_of_isRatSpread {k : ℕ} {F : Finset (Finset α)}
    (hFne : F.Nonempty) (hFk : ∀ S ∈ F, S.card ≤ k) {α_p ε κ : ℚ}
    (hα1 : α_p ≤ 1) (hε0 : 0 < ε) (hκ : 0 < κ) (hsp : SetFamily.IsRatSpread κ F)
    (hthresh : ((10 * max 1 (Nat.clog 2 ⌈ε⁻¹⌉₊) * (Nat.log 2 k + 1) : ℕ) : ℚ) ≤ α_p * κ) :
    SetFamily.ratBernProb (1 - α_p) (Finset.univ.filter (IsHittingSet F)) < ε := by
  rw [ratBernProb_hittingSet_eq]
  have h := SetFamily.rat_spread_lemma hFne hFk hα1 hε0 hκ hsp hthresh
  linarith

/-- Exact duality between the probability that a `(1 - p)`-random subset is a hitting set of `F`
and the probability that a `p`-random subset misses every member of `F`. -/
theorem bernoulliSubsetPMF_isHittingSet_eq (p : Set.Icc (0 : ℝ) 1) (F : Finset (Finset α)) :
    ((bernoulliSubsetPMF (α := α) ⟨1 - (p : ℝ),
        ⟨sub_nonneg.mpr p.property.2, sub_le_self 1 p.property.1⟩⟩).toOuterMeasure
        {H : Finset α | IsHittingSet F H}).toReal =
      ((bernoulliSubsetPMF (α := α) p).toOuterMeasure
        {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal := by
  rw [← bernoulliSubsetPMF_map_compl p, _root_.PMF.toOuterMeasure_map_apply]
  congr 2
  ext W
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [isHittingSet_iff_not_subset_sdiff (fun S _ => Finset.subset_univ S),
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ W)]

/-- **General `m`-color `bernoulliSubsetPMF` robust hitting-set extraction:** if `F` consists of
nonempty sets on a finite ground type `α` and a `(1 - 1 / m)`-random subset (`1 ≤ m`) hits `F`
with probability strictly less than `1 - (r - 1) / m`, then `F` contains `r` pairwise disjoint
sets. -/
theorem exists_pairwiseDisjoint_of_robustHittingSet_prob_inv {r m : ℕ} (hm : 1 ≤ m)
    {F : Finset (Finset α)} (hFpos : ∀ S ∈ F, S.Nonempty)
    (hhit : ((bernoulliSubsetPMF (α := α) ⟨1 - 1 / (m : ℝ),
        ⟨sub_nonneg.mpr (by rw [div_le_one (by positivity)]; exact_mod_cast hm),
         sub_le_self 1 (by positivity)⟩⟩).toOuterMeasure
        {H : Finset α | IsHittingSet F H}).toReal < 1 - ((r - 1 : ℕ) : ℝ) / (m : ℝ)) :
    ∃ G ⊆ F, G.card = r ∧ (G : Set (Finset α)).Pairwise Disjoint := by
  have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hq0 : 0 ≤ (1 : ℚ) - (m : ℚ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  have hq1 : (1 : ℚ) - (m : ℚ)⁻¹ ≤ 1 := sub_le_self 1 (inv_nonneg.mpr hmpos.le)
  have hp_eq : (⟨1 - 1 / (m : ℝ),
      ⟨sub_nonneg.mpr (by rw [div_le_one (by positivity)]; exact_mod_cast hm),
       sub_le_self 1 (by positivity)⟩⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨((1 - (m : ℚ)⁻¹ : ℚ) : ℝ), ⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩⟩ := by
    apply Subtype.ext
    simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast, one_div]
  have hset : ((Finset.univ.filter (IsHittingSet F) : Finset (Finset α)) : Set (Finset α)) =
      {H : Finset α | IsHittingSet F H} := by
    ext H
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [hp_eq, ← hset, bernoulliSubsetPMF_toOuterMeasure_coe_eq_ratBernProb _ hq0 hq1] at hhit
  have hrhs : (1 : ℝ) - ((r - 1 : ℕ) : ℝ) / (m : ℝ) =
      ((1 - ((r - 1 : ℕ) : ℚ) / (m : ℚ) : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hrhs, Rat.cast_lt] at hhit
  exact exists_pairwiseDisjoint_of_ratHittingSet_prob_lt hm hFpos hhit

/-- **`m = r` `bernoulliSubsetPMF` robust hitting-set extraction:** if `F` consists of nonempty
sets on a finite ground type `α` and a `(1 - 1 / r)`-random subset hits `F` with probability
strictly less than `1 / r` (`1 ≤ r`), then `F` contains `r` pairwise disjoint sets (an
`r`-sunflower with empty core). -/
theorem exists_pairwiseDisjoint_of_robustHittingSet_prob {r : ℕ} (hr : 1 ≤ r)
    {F : Finset (Finset α)} (hFpos : ∀ S ∈ F, S.Nonempty)
    (hhit : ((bernoulliSubsetPMF (α := α) ⟨1 - 1 / (r : ℝ),
        ⟨sub_nonneg.mpr (by rw [div_le_one (by positivity)]; exact_mod_cast hr),
         sub_le_self 1 (by positivity)⟩⟩).toOuterMeasure
        {H : Finset α | IsHittingSet F H}).toReal < 1 / (r : ℝ)) :
    ∃ G ⊆ F, G.card = r ∧ (G : Set (Finset α)).Pairwise Disjoint := by
  refine exists_pairwiseDisjoint_of_robustHittingSet_prob_inv hr hFpos ?_
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have heq : (1 : ℝ) - ((r - 1 : ℕ) : ℝ) / (r : ℝ) = 1 / (r : ℝ) := by
    rw [Nat.cast_sub hr, Nat.cast_one]
    field_simp [hr_pos.ne']
    ring
  rwa [heq]

/-- **Core-lifted `bernoulliSubsetPMF` robust hitting-set extraction:** if `T ∉ F` and
`sunflowerLink F T` satisfies the `(1 - 1 / r)`-random hitting-set bound `< 1 / r` (`1 ≤ r`),
then `F` contains an `r`-sunflower with core `T`. -/
theorem containsSunflower_of_link_robustHittingSet_prob {r : ℕ} (hr : 1 ≤ r)
    {F : Finset (Finset α)} {T : Finset α} (hT : T ∉ F)
    (hhit : ((bernoulliSubsetPMF (α := α) ⟨1 - 1 / (r : ℝ),
        ⟨sub_nonneg.mpr (by rw [div_le_one (by positivity)]; exact_mod_cast hr),
         sub_le_self 1 (by positivity)⟩⟩).toOuterMeasure
        {H : Finset α | IsHittingSet (sunflowerLink F T) H}).toReal < 1 / (r : ℝ)) :
    ∃ G ⊆ F, G.card = r ∧ IsSunflower G T := by
  obtain ⟨G, hGsub, hGcard, hGdisj⟩ :=
    exists_pairwiseDisjoint_of_robustHittingSet_prob hr
      (fun _ hA => nonempty_of_mem_sunflowerLink hT hA) hhit
  exact exists_isSunflower_of_pairwiseDisjoint_sunflowerLink hGsub hGcard hGdisj

/-- **ALWZ spread-lemma bridge (`bernoulliSubsetPMF`):** every nonempty
`(spreadThreshold r k)`-spread family of sets of size at most `k` (`1 ≤ r`) satisfies the
`(1 - 1 / r)`-random hitting-set bound `< 1 / r` (via `Cslib.spread_lemma`,
[AlweissLovettWuZhang2021]). -/
theorem robustHittingSet_prob_lt_of_isSpread {r k : ℕ} (hr : 1 ≤ r)
    {F : Finset (Finset α)} (hFne : F.Nonempty) (hFk : ∀ S ∈ F, S.card ≤ k)
    (hspread : IsSpread (spreadThreshold r k : ℝ) F) :
    ((bernoulliSubsetPMF (α := α) ⟨1 - 1 / (r : ℝ),
        ⟨sub_nonneg.mpr (by rw [div_le_one (by positivity)]; exact_mod_cast hr),
         sub_le_self 1 (by positivity)⟩⟩).toOuterMeasure
        {H : Finset α | IsHittingSet F H}).toReal < 1 / (r : ℝ) := by
  let p_r : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / (r : ℝ),
      ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hr⟩⟩
  rw [bernoulliSubsetPMF_isHittingSet_eq p_r F]
  have hsp := spread_lemma hr hFne hFk hspread
  have hcompl_set : ({W : Finset α | ∃ S ∈ F, S ⊆ W} : Set (Finset α))ᶜ =
      {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W} := by
    ext W
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
  have hadd := PMF.toOuterMeasure_toReal_add_compl (bernoulliSubsetPMF (α := α) p_r)
    {W : Finset α | ∃ S ∈ F, S ⊆ W}
  rw [hcompl_set] at hadd
  linarith

end Probabilistic

end Cslib
