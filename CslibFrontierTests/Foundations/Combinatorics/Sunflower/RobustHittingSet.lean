/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Sunflower.RobustHittingSet
import Mathlib.Tactic.NormNum

/-!
# Checked Non-Vacuity Witnesses for `Sunflower.RobustHittingSet`

Exercises every public definition and theorem of
`CslibFrontier.Foundations.Combinatorics.Sunflower.RobustHittingSet` through a plain `module`
client (`import`, never `import all`):

1. Positive and negative `decide` checks for `Cslib.IsHittingSet` and `Cslib.sunflowerLink`.
2. Concrete deterministic transversal extraction (`Fin 4`), deletion-resilient `m = 3` extraction
   with nontrivial deleted subfamily `E ≠ ∅` (`Fin 5`), core-lifted extraction with nonempty core
   `T = {0}` (`Fin 5`), and a star-family tightness / negative control (`Fin 4`).
3. Non-saturated (`0 < prob < 1`) pure-`ℚ` and `bernoulliSubsetPMF` robust hitting-set extraction
   for both `m = 2, r = 2` (`5 / 16 < 1 / 2`) and `m = 3, r = 2` (`16 / 27 < 2 / 3`), including
   core-lifted extraction at `T = {0}` on `Fin 5`.
4. Symbolic non-vacuity witnesses for both spread-lemma bridges (`Fin 20` and `Fin 512`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.Sunflower.RobustHittingSet

open Finset Cslib

/-! ### 1. Positive and Negative Predicate Checks (`decide`) -/

/-- Positive and negative `decide` check for `IsHittingSet` and `sunflowerLink`. -/
example :
    let F : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
    let F' : Finset (Finset (Fin 5)) := {{0, 1, 2}, {0, 3, 4}, {0, 1, 3}}
    ¬ IsHittingSet F {0} ∧ IsHittingSet F {0, 2} ∧
      sunflowerLink F' {0} = {{1, 2}, {3, 4}, {1, 3}} := by
  decide

/-! ### 2. Deterministic Extraction, Deletion Resilience, Core Lifting, and Negative Control -/

/-- Deterministic transversal extraction on `Fin 4` (`univ.powersetCard 2`, `r = 2`, `k = 2`). -/
example :
    let F : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 2
    ∃ G ⊆ F, G.card = 2 ∧ (G : Set (Finset (Fin 4))).Pairwise Disjoint :=
  exists_pairwiseDisjoint_of_forall_not_isHittingSet (r := 2) (k := 2)
    (fun _ hS => Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS).2]; decide))
    (fun _ hS => (Finset.mem_powersetCard.mp hS).2.le)
    (fun H hH => by
      have h : ∀ H : Finset (Fin 4), H.card ≤ (2 - 1) * 2 →
          ¬ IsHittingSet (Finset.univ.powersetCard 2) H := by decide
      exact h H hH)

/-- Deletion-resilient deterministic extraction on `Fin 5` (`m = 3`, nontrivial `E` of size `2`). -/
example :
    let F : Finset (Finset (Fin 5)) := Finset.univ.powersetCard 2
    let E : Finset (Finset (Fin 5)) := {{0, 1}, {2, 3}}
    ∃ G ⊆ F \ E, G.card = 2 ∧ (G : Set (Finset (Fin 5))).Pairwise Disjoint :=
  exists_pairwiseDisjoint_sdiff_of_robustHittingSet_det (r := 2) (k := 2) (m := 3)
    (fun _ hS => Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS).2]; decide))
    (fun _ hS => (Finset.mem_powersetCard.mp hS).2.le) (by decide)
    (fun H hH => by
      have h : ∀ H : Finset (Fin 5), H.card ≤ (2 - 1) * 2 →
          3 ≤ ((Finset.univ.powersetCard 2).filter fun S => Disjoint S H).card := by decide
      exact h H hH)

/-- Core-lifted deterministic extraction on `Fin 5` with nonempty core `T = {0}`. -/
example :
    let F : Finset (Finset (Fin 5)) := (Finset.univ.powersetCard 3).filter fun S => {0} ⊆ S
    ∃ G ⊆ F, G.card = 2 ∧ IsSunflower G {0} :=
  containsSunflower_of_link_forall_not_isHittingSet (r := 2) (k := 3)
    (fun _ hS => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2.le) (by decide)
    (fun H hH => by
      have h : ∀ H : Finset (Fin 5), H.card ≤ (2 - 1) * (3 - ({0} : Finset (Fin 5)).card) →
          ¬ IsHittingSet (sunflowerLink ((Finset.univ.powersetCard 3).filter fun S => {0} ⊆ S) {0})
            H := by decide
      exact h H hH)

/-- Negative / tightness control: the `2`-uniform star `{{0, 1}, {0, 2}, {0, 3}}` on `Fin 4` has a
hitting set `{0}` of size `1 ≤ (2 - 1) * 2`, and contains no `2` pairwise disjoint sets. -/
example :
    let F : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
    IsHittingSet F {0} ∧
      ¬ ∃ G ⊆ F, G.card = 2 ∧ (G : Set (Finset (Fin 4))).Pairwise Disjoint := by
  refine ⟨by decide, ?_⟩
  rintro ⟨G, hGF, hGcard, hGdisj⟩
  obtain ⟨S, hSG, T, hTG, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < G.card)
  have hS0 : (0 : Fin 4) ∈ S := by
    have hmem := hGF hSG
    fin_cases hmem <;> decide
  have hT0 : (0 : Fin 4) ∈ T := by
    have hmem := hGF hTG
    fin_cases hmem <;> decide
  exact Finset.disjoint_left.mp (hGdisj hSG hTG hne) hS0 hT0

/-! ### 3. Non-Saturated Pure-`ℚ` and `bernoulliSubsetPMF` Extraction Witnesses -/

private theorem ratBernProb_eq_sum_card {n : ℕ} (p : ℚ) (U : Finset (Finset (Fin n))) :
    SetFamily.ratBernProb p U =
      ∑ k ∈ Finset.range (n + 1),
        ((U.filter fun W => W.card = k).card : ℚ) * p ^ k * (1 - p) ^ (n - k) := by
  have hpart : U = (Finset.range (n + 1)).biUnion fun k => U.filter fun W => W.card = k := by
    ext W
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hW => ⟨W.card, Nat.lt_succ_of_le
        ((Finset.card_le_univ W).trans_eq (Fintype.card_fin n)), hW, rfl⟩,
      fun ⟨_, _, hW, _⟩ => hW⟩
  conv_lhs => rw [SetFamily.ratBernProb, hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hcongr : ∑ W ∈ U.filter (fun W => W.card = k),
          p ^ W.card * (1 - p) ^ (Fintype.card (Fin n) - W.card) =
        ∑ _W ∈ U.filter (fun W => W.card = k), p ^ k * (1 - p) ^ (n - k) :=
      Finset.sum_congr rfl fun W hW => by
        rw [(Finset.mem_filter.mp hW).2, Fintype.card_fin]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · intro k₁ _ k₂ _ hne
    change Disjoint (U.filter fun W => W.card = k₁) (U.filter fun W => W.card = k₂)
    rw [Finset.disjoint_left]
    intro W h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

/-- Exact rational Bernoulli hitting-set polynomial on the `2`-subsets of `Fin 4`. -/
private theorem ratBernProb_F4_eval (p : ℚ) :
    SetFamily.ratBernProb p (Finset.univ.filter (IsHittingSet (Finset.univ.powersetCard 2 :
        Finset (Finset (Fin 4))))) = 4 * p ^ 3 * (1 - p) + p ^ 4 := by
  rw [ratBernProb_eq_sum_card]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have c0 : ((Finset.univ.filter (IsHittingSet (Finset.univ.powersetCard 2 :
      Finset (Finset (Fin 4))))).filter fun W => W.card = 0).card = 0 := by decide
  have c1 : ((Finset.univ.filter (IsHittingSet (Finset.univ.powersetCard 2 :
      Finset (Finset (Fin 4))))).filter fun W => W.card = 1).card = 0 := by decide
  have c2 : ((Finset.univ.filter (IsHittingSet (Finset.univ.powersetCard 2 :
      Finset (Finset (Fin 4))))).filter fun W => W.card = 2).card = 0 := by decide
  have c3 : ((Finset.univ.filter (IsHittingSet (Finset.univ.powersetCard 2 :
      Finset (Finset (Fin 4))))).filter fun W => W.card = 3).card = 4 := by decide
  have c4 : ((Finset.univ.filter (IsHittingSet (Finset.univ.powersetCard 2 :
      Finset (Finset (Fin 4))))).filter fun W => W.card = 4).card = 1 := by decide
  rw [c0, c1, c2, c3, c4]
  norm_num

/-- Exact rational Bernoulli hitting-set polynomial on the `{0}`-link of `3`-subsets of `Fin 5`. -/
private theorem ratBernProb_F5_eval (p : ℚ) :
    SetFamily.ratBernProb p (Finset.univ.filter (IsHittingSet (sunflowerLink
        ((Finset.univ.powersetCard 3).filter fun S : Finset (Fin 5) => {0} ⊆ S) {0}))) =
      4 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5 := by
  rw [ratBernProb_eq_sum_card]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have c0 : ((Finset.univ.filter (IsHittingSet (sunflowerLink ((Finset.univ.powersetCard 3).filter
      fun S : Finset (Fin 5) => {0} ⊆ S) {0}))).filter fun W => W.card = 0).card = 0 := by decide
  have c1 : ((Finset.univ.filter (IsHittingSet (sunflowerLink ((Finset.univ.powersetCard 3).filter
      fun S : Finset (Fin 5) => {0} ⊆ S) {0}))).filter fun W => W.card = 1).card = 0 := by decide
  have c2 : ((Finset.univ.filter (IsHittingSet (sunflowerLink ((Finset.univ.powersetCard 3).filter
      fun S : Finset (Fin 5) => {0} ⊆ S) {0}))).filter fun W => W.card = 2).card = 0 := by decide
  have c3 : ((Finset.univ.filter (IsHittingSet (sunflowerLink ((Finset.univ.powersetCard 3).filter
      fun S : Finset (Fin 5) => {0} ⊆ S) {0}))).filter fun W => W.card = 3).card = 4 := by decide
  have c4 : ((Finset.univ.filter (IsHittingSet (sunflowerLink ((Finset.univ.powersetCard 3).filter
      fun S : Finset (Fin 5) => {0} ⊆ S) {0}))).filter fun W => W.card = 4).card = 5 := by decide
  have c5 : ((Finset.univ.filter (IsHittingSet (sunflowerLink ((Finset.univ.powersetCard 3).filter
      fun S : Finset (Fin 5) => {0} ⊆ S) {0}))).filter fun W => W.card = 5).card = 1 := by decide
  rw [c0, c1, c2, c3, c4, c5]
  norm_num

/-- Non-saturated rational and `bernoulliSubsetPMF` robust hitting-set extraction witnesses on
`Fin 4` and `Fin 5` (`m = 3, r = 2` with `16 / 27 < 2 / 3`, and `m = 2, r = 2` with
`5 / 16 < 1 / 2`). -/
example :
    let F4 : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 2
    let F5 : Finset (Finset (Fin 5)) := (Finset.univ.powersetCard 3).filter fun S => {0} ⊆ S
    SetFamily.ratBernProb (1 - (3 : ℚ)⁻¹) (Finset.univ.filter (IsHittingSet F4)) = 16 / 27 ∧
      SetFamily.ratBernProb (1 - (2 : ℚ)⁻¹) (Finset.univ.filter (IsHittingSet F4)) = 5 / 16 ∧
      (∃ G ⊆ F4, G.card = 2 ∧ (G : Set (Finset (Fin 4))).Pairwise Disjoint) ∧
      (∃ G ⊆ F5, G.card = 2 ∧ IsSunflower G {0}) ∧
      (∃ G ⊆ F4, G.card = 2 ∧ (G : Set (Finset (Fin 4))).Pairwise Disjoint) ∧
      (∃ G ⊆ F5, G.card = 2 ∧ IsSunflower G {0}) := by
  intro F4 F5
  let pHalf : Set.Icc (0 : ℝ) 1 := ⟨1 - 1 / ((2 : ℕ) : ℝ), ⟨by norm_num, by norm_num⟩⟩
  have hp : pHalf = ⟨((1 / 2 : ℚ) : ℝ), ⟨by norm_num, by norm_num⟩⟩ := by
    apply Subtype.ext
    norm_num
  have h4_pmf : ((bernoulliSubsetPMF (α := Fin 4) pHalf).toOuterMeasure
      {H : Finset (Fin 4) | IsHittingSet F4 H}).toReal < 1 / ((2 : ℕ) : ℝ) := by
    have hset : ((Finset.univ.filter (IsHittingSet F4) : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))) = {H | IsHittingSet F4 H} := by
      ext H
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [hp, ← hset,
      bernoulliSubsetPMF_toOuterMeasure_coe_eq_ratBernProb (1 / 2 : ℚ) (by norm_num) (by norm_num),
      ratBernProb_F4_eval]
    norm_num
  have h5_pmf : ((bernoulliSubsetPMF (α := Fin 5) pHalf).toOuterMeasure
      {H : Finset (Fin 5) | IsHittingSet (sunflowerLink F5 {0}) H}).toReal <
      1 / ((2 : ℕ) : ℝ) := by
    have hset : ((Finset.univ.filter (IsHittingSet (sunflowerLink F5 {0})) :
        Finset (Finset (Fin 5))) : Set (Finset (Fin 5))) =
        {H | IsHittingSet (sunflowerLink F5 {0}) H} := by
      ext H
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [hp, ← hset,
      bernoulliSubsetPMF_toOuterMeasure_coe_eq_ratBernProb (1 / 2 : ℚ) (by norm_num) (by norm_num),
      ratBernProb_F5_eval]
    norm_num
  have hF4pos : ∀ S ∈ F4, S.Nonempty := fun S hS => by
    apply Finset.card_pos.mp
    rw [(Finset.mem_powersetCard.mp hS).2]
    decide
  have hF4_3 : SetFamily.ratBernProb (1 - (3 : ℚ)⁻¹) (Finset.univ.filter (IsHittingSet F4)) =
      16 / 27 := by
    rw [ratBernProb_F4_eval]
    norm_num
  have hF4_2 : SetFamily.ratBernProb (1 - (2 : ℚ)⁻¹) (Finset.univ.filter (IsHittingSet F4)) =
      5 / 16 := by
    rw [ratBernProb_F4_eval]
    norm_num
  have hF4_lt : SetFamily.ratBernProb (1 - (3 : ℚ)⁻¹) (Finset.univ.filter (IsHittingSet F4)) <
      1 - ((2 - 1 : ℕ) : ℚ) / (3 : ℚ) := by
    rw [hF4_3]
    norm_num
  have hF5_lt : SetFamily.ratBernProb (1 - (3 : ℚ)⁻¹)
      (Finset.univ.filter (IsHittingSet (sunflowerLink F5 {0}))) <
      1 - ((2 - 1 : ℕ) : ℚ) / (3 : ℚ) := by
    rw [ratBernProb_F5_eval]
    norm_num
  exact ⟨hF4_3, hF4_2,
    exists_pairwiseDisjoint_of_ratHittingSet_prob_lt (r := 2) (m := 3) (by decide) hF4pos hF4_lt,
    containsSunflower_of_link_ratHittingSet_prob_lt
      (r := 2) (m := 3) (by decide) (by decide) hF5_lt,
    exists_pairwiseDisjoint_of_robustHittingSet_prob (by decide) hF4pos h4_pmf,
    containsSunflower_of_link_robustHittingSet_prob (r := 2) (by decide) (by decide) h5_pmf⟩

/-! ### 4. Symbolic Spread-Lemma Bridge Witnesses -/

private theorem singletons_spread_nat (n : ℕ) (T : Finset (Fin n)) :
    let F : Finset (Finset (Fin n)) := Finset.univ.image fun i : Fin n => ({i} : Finset (Fin n))
    n ^ T.card * (F.filter fun S => T ⊆ S).card ≤ n := by
  intro F
  have hFcard : F.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
      Finset.card_univ, Fintype.card_fin]
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hxT⟩
  · simp only [Finset.card_empty, pow_zero, one_mul, Finset.empty_subset, Finset.filter_true,
      hFcard, le_refl]
  · by_cases h1 : T.card = 1
    · have hle : (F.filter fun S => T ⊆ S).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun S₁ h₁ S₂ h₂ => ?_
        obtain ⟨hS₁, hTS₁⟩ := Finset.mem_filter.mp h₁
        obtain ⟨hS₂, hTS₂⟩ := Finset.mem_filter.mp h₂
        obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hS₁
        obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp hS₂
        exact (Finset.eq_of_subset_of_card_le hTS₁ (by rw [Finset.card_singleton, h1])).symm.trans
          (Finset.eq_of_subset_of_card_le hTS₂ (by rw [Finset.card_singleton, h1]))
      rw [h1, pow_one]
      exact (Nat.mul_le_mul_left n hle).trans_eq (Nat.mul_one n)
    · have h0 : (F.filter fun S => T ⊆ S).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hSF hTS
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hSF
        have hle := Finset.card_le_card hTS
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hxT⟩
        rw [Finset.card_singleton] at hle
        omega
      rw [h0, mul_zero]
      exact Nat.zero_le n

/-- Non-vacuous witnesses for both `ratHittingSet_prob_lt_of_isRatSpread` (`Fin 20`, `κ = 20`)
and `robustHittingSet_prob_lt_of_isSpread` (`Fin 512`, `spreadThreshold 2 1 = 512`). -/
example :
    let F20 : Finset (Finset (Fin 20)) :=
      Finset.univ.image fun i : Fin 20 => ({i} : Finset (Fin 20))
    let F512 : Finset (Finset (Fin 512)) :=
      Finset.univ.image fun i : Fin 512 => ({i} : Finset (Fin 512))
    SetFamily.ratBernProb (1 - (1 / 2 : ℚ)) (Finset.univ.filter (IsHittingSet F20)) < 1 / 2 ∧
      ((bernoulliSubsetPMF (α := Fin 512) ⟨1 - 1 / ((2 : ℕ) : ℝ),
          ⟨sub_nonneg.mpr (by rw [div_le_one (by positivity)]; exact_mod_cast (by decide : 1 ≤ 2)),
           sub_le_self 1 (by positivity)⟩⟩).toOuterMeasure
          {H : Finset (Fin 512) | IsHittingSet F512 H}).toReal < 1 / ((2 : ℕ) : ℝ) := by
  intro F20 F512
  have hF20card : F20.card = 20 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
      Finset.card_univ, Fintype.card_fin]
  have hsp20 : SetFamily.IsRatSpread (20 : ℚ) F20 := fun T => by
    rw [hF20card]
    exact_mod_cast singletons_spread_nat 20 T
  have hthresh :
      ((10 * max 1 (Nat.clog 2 ⌈(1 / 2 : ℚ)⁻¹⌉₊) * (Nat.log 2 1 + 1) : ℕ) : ℚ) ≤
        (1 / 2 : ℚ) * (20 : ℚ) := by
    have hceil : ⌈(1 / 2 : ℚ)⁻¹⌉₊ = 2 := by
      have h2 : ((1 / 2 : ℚ)⁻¹) = (2 : ℕ) := by norm_num
      rw [h2, Nat.ceil_natCast]
    rw [hceil, show Nat.clog 2 2 = 1 by decide, show Nat.log 2 1 = 0 by decide]
    norm_num
  have hF512card : F512.card = 512 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
      Finset.card_univ, Fintype.card_fin]
  have hsp512 : IsSpread (spreadThreshold 2 1 : ℝ) F512 := fun T => by
    rw [show spreadThreshold 2 1 = 512 by decide, hF512card]
    exact_mod_cast singletons_spread_nat 512 T
  exact ⟨ratHittingSet_prob_lt_of_isRatSpread
      ⟨{0}, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      (fun S hS => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
        exact (Finset.card_singleton i).le)
      (by norm_num) (by norm_num) (by norm_num) hsp20 hthresh,
    robustHittingSet_prob_lt_of_isSpread (r := 2) (k := 1) (by decide)
      ⟨{0}, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      (fun S hS => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
        exact (Finset.card_singleton i).le)
      hsp512⟩

end CslibFrontierTests.Foundations.Combinatorics.Sunflower.RobustHittingSet
