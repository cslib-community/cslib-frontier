/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Threshold.ParkPham
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.Threshold.ParkPham`

Concrete instances exercising `IsCover`, `coverCost`, `IsFractionalSpread`,
`isFractionalSpread_inv_of_isSpread`, `productProb_finset_eq_sum_bernoulliSubsetPMF`,
`coverCost_sub_le_productProb`, `kahnKalai_threshold_le`,
`one_le_coverCost_of_isFractionalSpread`, `spread_threshold_ge`, and
`productProb_upperClosure_ge_of_iterated_spread`.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.Threshold.ParkPham

open Cslib Cslib.Threshold Cslib.Probability.Spread Finset

example :
    let singletons (n : ℕ) : Finset (Finset (Fin n)) := Finset.univ.image singleton
    IsCover (singletons 2) (singletons 2) ∧
    productProb (1 / 2 : ℝ)
        ((Cslib.Threshold.upperClosure (singletons 2) : Finset (Finset (Fin 2))) :
          Set (Finset (Fin 2))) =
      ∑ A ∈ Cslib.Threshold.upperClosure (singletons 2),
        (bernoulliSubsetPMF ⟨1 / 2, by norm_num, by norm_num⟩ A).toReal ∧
    ¬ Probability.Spread.IsSmall (1 / 30 : ℝ)
        ((singletons 25 : Finset (Finset (Fin 25))) : Set (Finset (Fin 25))) ∧
    (5 / 6 : ℝ) - 21 / 50 ≤
      productProb (1 / 3 : ℝ)
        ((Cslib.Threshold.upperClosure (singletons 25) : Finset (Finset (Fin 25))) :
          Set (Finset (Fin 25))) ∧
    (1 / 2 : ℝ) <
      productProb (2 / 3 : ℝ)
        ((Cslib.Threshold.upperClosure (singletons 25) : Finset (Finset (Fin 25))) :
          Set (Finset (Fin 25))) := by
  intro singletons
  have hbdd : ∀ S ∈ singletons 25, S.card ≤ 1 := by
    intro S hS
    obtain ⟨x, _, rfl⟩ := mem_image.mp hS
    simp
  have hcov : ∀ G, IsCover G (singletons 25) → (5 / 6 : ℝ) ≤ coverCost (1 / 30 : ℝ) G := by
    intro G hG
    by_cases hemp : (∅ : Finset (Fin 25)) ∈ G
    · exact (by norm_num : (5 / 6 : ℝ) ≤ (1 / 30 : ℝ) ^ (∅ : Finset (Fin 25)).card).trans
        (single_le_sum (f := fun T : Finset (Fin 25) => (1 / 30 : ℝ) ^ T.card)
          (fun _ _ => pow_nonneg (by norm_num) _) hemp)
    · have hsub : singletons 25 ⊆ G := fun S hS => by
        obtain ⟨T, hTG, hTS⟩ := hG S hS
        obtain ⟨x, _, rfl⟩ := mem_image.mp hS
        rcases subset_singleton_iff.mp hTS with rfl | rfl
        · exact absurd hTG hemp
        · exact hTG
      have hcost : (5 / 6 : ℝ) = coverCost (1 / 30 : ℝ) (singletons 25) := by
        have hsum : coverCost (1 / 30 : ℝ) (singletons 25) = ∑ _ ∈ singletons 25, (1 / 30 : ℝ) :=
          sum_congr rfl fun S hS => by
            obtain ⟨x, _, rfl⟩ := mem_image.mp hS
            simp
        rw [hsum, sum_const, nsmul_eq_mul,
          Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_fin]
        norm_num
      exact hcost.le.trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
  have hnot : ¬ Probability.Spread.IsSmall (1 / 30 : ℝ)
      ((singletons 25 : Finset (Finset (Fin 25))) : Set (Finset (Fin 25))) :=
    fun ⟨G, hG, hle⟩ => by
      have hge := hcov G hG
      unfold coverCost at hge
      linarith
  have hlog : Nat.log 2 1 = 0 := by decide
  have hcc := coverCost_sub_le_productProb hbdd (by norm_num) hcov
  rw [show min (1 : ℝ) (10 * ((Nat.log 2 1 + 1 : ℕ) : ℝ) * (1 / 30 : ℝ)) = 1 / 3 by
    rw [hlog]
    norm_num] at hcc
  have hkk := kahnKalai_threshold_le hbdd (by norm_num) hnot
  rw [show min (1 : ℝ) (20 * ((Nat.log 2 1 + 1 : ℕ) : ℝ) * (1 / 30 : ℝ)) = 2 / 3 by
    rw [hlog]
    norm_num] at hkk
  exact ⟨fun S hS => ⟨S, hS, Subset.rfl⟩,
    productProb_finset_eq_sum_bernoulliSubsetPMF ⟨1 / 2, by norm_num, by norm_num⟩ _,
    hnot, hcc, hkk⟩

example :
    let singletons (n : ℕ) : Finset (Finset (Fin n)) := Finset.univ.image singleton
    IsFractionalSpread (15 : ℝ)⁻¹ (singletons 15) ∧
    (1 : ℝ) ≤ coverCost (15 : ℝ)⁻¹ (singletons 15) ∧
    (29 / 50 : ℝ) ≤
      productProb (2 / 3 : ℝ)
        ((Cslib.Threshold.upperClosure (singletons 15) : Finset (Finset (Fin 15))) :
          Set (Finset (Fin 15))) ∧
    1 - (21 / 50 : ℝ) ^ 2 ≤
      productProb (1 / 2 : ℝ)
        ((Cslib.Threshold.upperClosure (singletons 40) : Finset (Finset (Fin 40))) :
          Set (Finset (Fin 40))) := by
  intro singletons
  have hspread (n : ℕ) : Cslib.IsSpread (n : ℝ) (singletons n) := fun T => by
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · by_cases hct : T.card = 1
      · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hct
        have hfilt : (singletons n).filter ({y} ⊆ ·) = {{y}} := by
          ext S
          simp only [singletons, mem_filter, mem_image, mem_univ, true_and, mem_singleton,
            singleton_subset_iff]
          exact ⟨fun ⟨⟨z, hz⟩, hy⟩ => by
              subst hz
              exact congrArg singleton (mem_singleton.mp hy).symm,
            fun h => h ▸ ⟨⟨y, rfl⟩, mem_singleton_self y⟩⟩
        rw [hfilt, card_singleton, card_singleton, pow_one, Nat.cast_one, mul_one,
          Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_fin]
      · have hempty : (singletons n).filter (T ⊆ ·) = ∅ :=
          filter_eq_empty_iff.mpr fun S hS hTS => by
          obtain ⟨z, _, rfl⟩ := mem_image.mp hS
          have hle := card_le_card hTS
          have hpos : 0 < T.card := card_pos.mpr ⟨x, hx⟩
          rw [card_singleton] at hle
          omega
        rw [hempty, card_empty, Nat.cast_zero, mul_zero]
        exact Nat.cast_nonneg _
  have hbdd (n : ℕ) : ∀ S ∈ singletons n, S.card ≤ 1 := fun S hS => by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hS
    simp
  have hlog : Nat.log 2 1 = 0 := by decide
  have hne15 : (singletons 15).Nonempty := ⟨{0}, mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩
  have hfrac : IsFractionalSpread (15 : ℝ)⁻¹ (singletons 15) :=
    isFractionalSpread_inv_of_isSpread hne15 (by norm_num) (hspread 15)
  have hst := spread_threshold_ge (hbdd 15) (by norm_num) hfrac
  rw [show min (1 : ℝ) (10 * ((Nat.log 2 1 + 1 : ℕ) : ℝ) * (15 : ℝ)⁻¹) = 2 / 3 by
    rw [hlog]
    norm_num] at hst
  have hne40 : (singletons 40).Nonempty := ⟨{0}, mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩
  have hsp40 : Cslib.IsSpread (10 * (2 : ℝ) * ((Nat.log 2 1 + 1 : ℕ) : ℝ) / (1 / 2 : ℝ))
      (singletons 40) := by
    rw [show 10 * (2 : ℝ) * ((Nat.log 2 1 + 1 : ℕ) : ℝ) / (1 / 2 : ℝ) = (40 : ℝ) by
      rw [hlog]
      norm_num]
    exact hspread 40
  exact ⟨hfrac, one_le_coverCost_of_isFractionalSpread hfrac fun S hS => ⟨S, hS, Subset.rfl⟩, hst,
    productProb_upperClosure_ge_of_iterated_spread (by decide) (by norm_num) (by norm_num)
      hne40 (hbdd 40) hsp40⟩

end CslibFrontierTests.Foundations.Combinatorics.Threshold.ParkPham
