/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.Threshold.ParkPham
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.Threshold.ParkPham`

Concrete instances exercising `IsCover`, `coverCost`, `IsSmall`, `IsFractionalSpread`,
`pBiasedMeasure`, `isFractionalSpread_inv_of_isSpread`, `pBiasedMeasure_eq_sum_bernoulliSubsetPMF`,
`pBiasedMeasure_upperClosure_mono`, `coverCost_sub_le_pBiasedMeasure`, `kahnKalai_threshold_le`,
`one_le_coverCost_of_isFractionalSpread`, `spread_threshold_ge`, and
`pBiasedMeasure_upperClosure_ge_of_iterated_spread`.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.Threshold.ParkPham

open Cslib Cslib.Threshold Finset

/-- Family of all singletons in `Fin n`. -/
@[expose] def singletons (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.image singleton

private theorem card_singletons (n : ℕ) : (singletons n).card = n := by
  rw [singletons, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_fin]

private theorem isSpread_singletons (n : ℕ) : IsSpread (n : ℝ) (singletons n) := by
  intro T
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · by_cases hcard : T.card = 1
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hcard
      have hfilt : (singletons n).filter ({y} ⊆ ·) = {{y}} := by
        ext S
        simp only [singletons, mem_filter, mem_image, mem_univ, true_and, mem_singleton,
          singleton_subset_iff]
        exact ⟨fun ⟨⟨z, hz⟩, hy⟩ => by
            subst hz; exact congrArg singleton (mem_singleton.mp hy).symm,
          fun h => h ▸ ⟨⟨y, rfl⟩, mem_singleton_self y⟩⟩
      rw [hfilt, card_singleton, card_singleton, pow_one, Nat.cast_one, mul_one, card_singletons]
    · have hempty : (singletons n).filter (T ⊆ ·) = ∅ := by
        rw [filter_eq_empty_iff]
        intro S hS hTS
        obtain ⟨z, _, rfl⟩ := mem_image.mp hS
        have hle := card_le_card hTS
        have hpos : 0 < T.card := card_pos.mpr ⟨x, hx⟩
        rw [card_singleton] at hle
        omega
      rw [hempty, card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _

private theorem singletons_bounded (n : ℕ) : ∀ S ∈ singletons n, S.card ≤ 1 := by
  intro S hS
  obtain ⟨x, _, rfl⟩ := mem_image.mp hS
  simp

private theorem coverCost_singletons_ge {n : ℕ} {q : ℝ} (hq : 0 ≤ q)
    {G : Finset (Finset (Fin n))} (hG : IsCover G (singletons n)) :
    min 1 ((n : ℝ) * q) ≤ coverCost q G := by
  by_cases hemp : (∅ : Finset (Fin n)) ∈ G
  · refine (min_le_left _ _).trans ?_
    have h1 : (1 : ℝ) ≤ q ^ (∅ : Finset (Fin n)).card := by simp
    exact h1.trans (single_le_sum (fun T _ => pow_nonneg hq _) hemp)
  · refine (min_le_right _ _).trans ?_
    have hsub : singletons n ⊆ G := by
      intro S hS
      obtain ⟨T, hTG, hTS⟩ := hG S hS
      obtain ⟨x, _, rfl⟩ := mem_image.mp hS
      rcases subset_singleton_iff.mp hTS with rfl | rfl
      · exact absurd hTG hemp
      · exact hTG
    calc (n : ℝ) * q = ∑ _ ∈ singletons n, q := by rw [sum_const, nsmul_eq_mul, card_singletons]
      _ = coverCost q (singletons n) := by
          refine sum_congr rfl fun S hS => ?_
          obtain ⟨x, _, rfl⟩ := mem_image.mp hS
          simp
      _ ≤ coverCost q G := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq _

example :
    IsCover (singletons 2) (singletons 2) ∧
    pBiasedMeasure (1 / 2 : ℝ) (upperClosure (singletons 2)) =
      ∑ A ∈ upperClosure (singletons 2),
        (bernoulliSubsetPMF ⟨1 / 2, by norm_num, by norm_num⟩ A).toReal :=
  ⟨fun S hS => ⟨S, hS, Subset.rfl⟩,
    pBiasedMeasure_eq_sum_bernoulliSubsetPMF ⟨1 / 2, by norm_num, by norm_num⟩ _⟩

example :
    IsFractionalSpread (15 : ℝ)⁻¹ (singletons 15) ∧
    (1 : ℝ) ≤ coverCost (15 : ℝ)⁻¹ (singletons 15) ∧
    (29 / 50 : ℝ) ≤ pBiasedMeasure (2 / 3 : ℝ) (upperClosure (singletons 15)) ∧
    pBiasedMeasure (2 / 3 : ℝ) (upperClosure (singletons 15)) ≤
      pBiasedMeasure (3 / 4 : ℝ) (upperClosure (singletons 15)) := by
  have hne : (singletons 15).Nonempty := ⟨{0}, mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩
  have hfrac : IsFractionalSpread (15 : ℝ)⁻¹ (singletons 15) :=
    isFractionalSpread_inv_of_isSpread hne (by norm_num) (isSpread_singletons 15)
  have hst := spread_threshold_ge (singletons_bounded 15) (by norm_num) hfrac
  have hlog : Nat.log 2 1 = 0 := by decide
  have hp : min (1 : ℝ) (10 * ((Nat.log 2 1 + 1 : ℕ) : ℝ) * (15 : ℝ)⁻¹) = 2 / 3 := by
    rw [hlog]; norm_num
  rw [hp] at hst
  exact ⟨hfrac, one_le_coverCost_of_isFractionalSpread hfrac fun S hS => ⟨S, hS, Subset.rfl⟩, hst,
    pBiasedMeasure_upperClosure_mono _ (by norm_num) (by norm_num) (by norm_num)⟩

example :
    ¬ IsSmall (1 / 30 : ℝ) (singletons 25) ∧
    (5 / 6 : ℝ) - 21 / 50 ≤ pBiasedMeasure (1 / 3 : ℝ) (upperClosure (singletons 25)) ∧
    (1 / 2 : ℝ) < pBiasedMeasure (2 / 3 : ℝ) (upperClosure (singletons 25)) ∧
    1 - (21 / 50 : ℝ) ^ 2 ≤ pBiasedMeasure (1 / 2 : ℝ) (upperClosure (singletons 40)) := by
  have hcov : ∀ G, IsCover G (singletons 25) → (5 / 6 : ℝ) ≤ coverCost (1 / 30 : ℝ) G := fun G hG =>
    (by norm_num : (5 / 6 : ℝ) ≤ min 1 ((25 : ℝ) * (1 / 30))).trans
      (coverCost_singletons_ge (by norm_num) hG)
  have hnot : ¬ IsSmall (1 / 30 : ℝ) (singletons 25) := fun ⟨G, hG, hle⟩ => by
    have := hcov G hG
    linarith
  have hlog : Nat.log 2 1 = 0 := by decide
  have hcc := coverCost_sub_le_pBiasedMeasure (singletons_bounded 25) (by norm_num) hcov
  have hp1 : min (1 : ℝ) (10 * ((Nat.log 2 1 + 1 : ℕ) : ℝ) * (1 / 30 : ℝ)) = 1 / 3 := by
    rw [hlog]; norm_num
  rw [hp1] at hcc
  have hkk := kahnKalai_threshold_le (singletons_bounded 25) (by norm_num) hnot
  have hp2 : min (1 : ℝ) (20 * ((Nat.log 2 1 + 1 : ℕ) : ℝ) * (1 / 30 : ℝ)) = 2 / 3 := by
    rw [hlog]; norm_num
  rw [hp2] at hkk
  have hne40 : (singletons 40).Nonempty := ⟨{0}, mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩
  have hsp40 : IsSpread (10 * (2 : ℝ) * ((Nat.log 2 1 + 1 : ℕ) : ℝ) / (1 / 2 : ℝ))
      (singletons 40) := by
    have heq : 10 * (2 : ℝ) * ((Nat.log 2 1 + 1 : ℕ) : ℝ) / (1 / 2 : ℝ) = (40 : ℝ) := by
      rw [hlog]; norm_num
    rw [heq]
    exact isSpread_singletons 40
  exact ⟨hnot, hcc, hkk, pBiasedMeasure_upperClosure_ge_of_iterated_spread (by decide)
    (by norm_num) (by norm_num) hne40 (singletons_bounded 40) hsp40⟩

end CslibFrontierTests.Foundations.Combinatorics.Threshold.ParkPham
