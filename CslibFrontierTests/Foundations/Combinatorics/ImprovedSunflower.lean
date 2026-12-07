/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.ImprovedSunflower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Checked witnesses for `CslibFrontier.Foundations.Combinatorics.ImprovedSunflower`

Client tests exercising `Cslib.IsSpread`, `Cslib.bernoulliSubsetPMF`, `Cslib.spreadThreshold`,
`Cslib.improvedSunflowerBound`, `Cslib.multi_round_spread_miss_prob_le`, `Cslib.spread_lemma`,
`Cslib.exists_pairwiseDisjoint_of_isSpread`, `Cslib.containsSunflower_of_improvedSunflowerBound_lt`,
`Cslib.containsSunflower_of_forall_card_le_improved`, and
`Cslib.improvedSunflowerBound_lt_sunflowerBound_eventually`, including positive and negative
spreadness witnesses, a `w = 2` nonempty-core witness on the infinite ground type `ℕ`, and
boundary witnesses at `q = 1`, `r = 0`, and `r = 1`.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.ImprovedSunflower

open Finset Cslib

/-! ### Shared singleton-family spreadness helper -/

private theorem isSpread_singletons (n : ℕ) :
    IsSpread (n : ℝ) (Finset.univ.image fun x : Fin n => ({x} : Finset (Fin n))) := by
  let F : Finset (Finset (Fin n)) := Finset.univ.image fun x : Fin n => ({x} : Finset (Fin n))
  have hFcard : F.card = n := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  intro T
  change (n : ℝ) ^ T.card * (F.filter fun S => T ⊆ S).card ≤ F.card
  rw [hFcard]
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0, pow_zero, one_mul]
    exact_mod_cast (Finset.card_filter_le F _).trans_eq hFcard
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h2
    · rw [← h1, pow_one]
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1.symm
      have hle : (F.filter fun S => ({a} : Finset (Fin n)) ⊆ S).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun S₁ h₁ S₂ h₂ => ?_
        rw [Finset.mem_filter] at h₁ h₂
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h₁.1
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h₂.1
        have hx1 : a = x₁ := Finset.mem_singleton.mp (h₁.2 (Finset.mem_singleton_self a))
        have hx2 : a = x₂ := Finset.mem_singleton.mp (h₂.2 (Finset.mem_singleton_self a))
        rw [← hx1, ← hx2]
      have hmul : n * (F.filter fun S => ({a} : Finset (Fin n)) ⊆ S).card ≤ n := by
        simpa only [mul_one] using Nat.mul_le_mul_left n hle
      exact_mod_cast hmul
    · have h0' : (F.filter fun S => T ⊆ S).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS hTS
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
        have := Finset.card_le_card hTS
        simp only [Finset.card_singleton] at this
        omega
      rw [h0', Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _

/-! ### Concrete threshold and `bernoulliSubsetPMF` evaluations -/

/-- Explicit evaluations of `spreadThreshold` and `improvedSunflowerBound` at `w = 1`. -/
theorem spreadThreshold_and_bound_eval :
    spreadThreshold 2 1 = 512 ∧ improvedSunflowerBound 2 1 = 512 ∧
      spreadThreshold 3 1 = 1728 ∧ improvedSunflowerBound 3 1 = 1728 := by
  decide

/-- Point-mass evaluation of `bernoulliSubsetPMF` on `Fin 2` at `q = 1 / 2`: `{0}` has mass `1 / 4`.
-/
theorem bernoulliSubsetPMF_fin2_singleton :
    (bernoulliSubsetPMF ⟨1 / (2 : ℝ), by norm_num⟩ ({0} : Finset (Fin 2))).toReal = 1 / 4 := by
  rw [bernoulliSubsetPMF_apply]
  norm_num

/-! ### Positive and negative `IsSpread` witnesses -/

/-- The `3` singletons on `Fin 3` are `3`-spread and not `4`-spread (witnessed by `{0}`). -/
theorem singletons_fin3_spread_and_not_four_spread :
    let F : Finset (Finset (Fin 3)) := Finset.univ.image fun x : Fin 3 => ({x} : Finset (Fin 3))
    IsSpread (3 : ℝ) F ∧ ¬ IsSpread (4 : ℝ) F := by
  let F : Finset (Finset (Fin 3)) := Finset.univ.image fun x : Fin 3 => ({x} : Finset (Fin 3))
  refine ⟨isSpread_singletons 3, fun h => ?_⟩
  have h0 := h ({0} : Finset (Fin 3))
  have hcard : (F.filter fun S => ({0} : Finset (Fin 3)) ⊆ S).card = 1 := by decide
  have hFcard : F.card = 3 := by decide
  rw [Finset.card_singleton, pow_one, hcard, hFcard] at h0
  norm_num at h0

/-- A `3`-star `{{0, 1}, {0, 2}, {0, 3}}` is a `3`-sunflower with core `{0}` and is not `2`-spread
(witnessed by its core `T = {0}`). -/
theorem three_star_sunflower_and_not_two_spread :
    let F : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
    IsSunflower F {0} ∧ ContainsSunflower 3 F ∧ ¬ IsSpread (2 : ℝ) F := by
  let F : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
  have hsun : IsSunflower F {0} := by
    refine ⟨?_, ?_⟩
    · intro S hS
      fin_cases hS <;> decide
    · intro S hS T hT hne
      simp only [Finset.mem_coe] at hS hT
      fin_cases hS <;> fin_cases hT <;> simp_all
  refine ⟨hsun, ⟨F, Finset.Subset.rfl, by decide, {0}, hsun⟩, fun hsp => ?_⟩
  have h0 := hsp ({0} : Finset (Fin 4))
  have hfilt : (F.filter fun S => ({0} : Finset (Fin 4)) ⊆ S).card = 3 := by decide
  have hFcard : F.card = 3 := by decide
  rw [Finset.card_singleton, pow_one, hfilt, hFcard] at h0
  norm_num at h0

/-! ### Non-vacuous instantiations and boundary witnesses -/

/-- Non-vacuous witness for `spread_lemma` and `exists_pairwiseDisjoint_of_isSpread`: the `512`
singletons on `Fin 512` form a nonempty `(spreadThreshold 2 1)`-spread family of `1`-sets. -/
theorem spread_lemma_and_disjoint_fin512_witness :
    let F : Finset (Finset (Fin 512)) := Finset.univ.image fun x : Fin 512 => ({x} : Finset _)
    (1 - 1 / (2 : ℝ) <
      ((bernoulliSubsetPMF ⟨1 / (2 : ℝ), by norm_num⟩).toOuterMeasure
        {W : Finset (Fin 512) | ∃ S ∈ F, S ⊆ W}).toReal) ∧
    (∃ G ⊆ F, G.card = 2 ∧ (G : Set (Finset (Fin 512))).Pairwise Disjoint) := by
  let F : Finset (Finset (Fin 512)) := Finset.univ.image fun x : Fin 512 => ({x} : Finset _)
  have hFcard : F.card = 512 := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hFpos : ∀ S ∈ F, S.Nonempty := by
    intro S hS
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.singleton_nonempty x
  have hFw : ∀ S ∈ F, S.card ≤ 1 := by
    intro S hS
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
    simp
  have hspread : IsSpread (spreadThreshold 2 1 : ℝ) F := by
    have hthr : spreadThreshold 2 1 = 512 := by decide
    rw [hthr]
    exact isSpread_singletons 512
  refine ⟨?_, exists_pairwiseDisjoint_of_isSpread hFne hFpos hFw hspread⟩
  have hsp := spread_lemma (r := 2) (w := 1) (by decide) hFne hFw hspread
  exact_mod_cast hsp

/-- Boundary witness at `q = 1` (`multi_round_spread_miss_prob_le`), `r = 1` (`spread_lemma`),
and `r = 0` (`exists_pairwiseDisjoint_of_isSpread`). -/
theorem boundary_q_one_and_small_r_witness :
    let F : Finset (Finset (Fin 3)) := Finset.univ.image fun x : Fin 3 => ({x} : Finset (Fin 3))
    ((bernoulliSubsetPMF ⟨1 - (1 - (1 : ℝ)) ^ 2, by norm_num⟩).toOuterMeasure
      {W : Finset (Fin 3) | ∀ S ∈ F, ¬ S ⊆ W}).toReal ≤
      (Real.logb 2 (2 / (1 : ℝ)) / Real.logb 2 3) ^ 2 * (1 : ℝ) ∧
    (1 - 1 / (1 : ℝ) <
      ((bernoulliSubsetPMF ⟨1 / (1 : ℝ), by norm_num⟩).toOuterMeasure
        {W : Finset (Fin 64) | ∃ S ∈
          (Finset.univ.image fun x : Fin 64 => ({x} : Finset (Fin 64))), S ⊆ W}).toReal) ∧
    (∃ G ⊆ F, G.card = 0 ∧ (G : Set (Finset (Fin 3))).Pairwise Disjoint) := by
  let F : Finset (Finset (Fin 3)) := Finset.univ.image fun x : Fin 3 => ({x} : Finset (Fin 3))
  have hFne : F.Nonempty := ⟨{0}, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  have hFpos : ∀ S ∈ F, S.Nonempty := fun S hS => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.singleton_nonempty x
  have hFw : ∀ S ∈ F, S.card ≤ 1 := fun S hS => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
    simp
  have hsp3 : IsSpread (3 : ℝ) F := isSpread_singletons 3
  have hsp0 : IsSpread (spreadThreshold 0 1 : ℝ) F := by
    have h0 : spreadThreshold 0 1 = 0 := by decide
    rw [h0, Nat.cast_zero]
    exact hsp3.mono le_rfl (by norm_num)
  let F64 : Finset (Finset (Fin 64)) := Finset.univ.image fun x : Fin 64 => ({x} : Finset (Fin 64))
  have hF64ne : F64.Nonempty := ⟨{0}, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  have hF64w : ∀ S ∈ F64, S.card ≤ 1 := fun S hS => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
    simp
  have hsp64 : IsSpread (spreadThreshold 1 1 : ℝ) F64 := by
    have hthr : spreadThreshold 1 1 = 64 := by decide
    rw [hthr]
    exact isSpread_singletons 64
  refine ⟨?_, ?_, exists_pairwiseDisjoint_of_isSpread (r := 0) hFne hFpos hFw hsp0⟩
  · have hm := multi_round_spread_miss_prob_le (q := ⟨1, ⟨zero_le_one, le_rfl⟩⟩) (m := 2) (w := 1)
      hFne hFw (by norm_num : (1 : ℝ) < 3) hsp3 zero_lt_one
    simpa only [Nat.cast_one] using hm
  · have hsp := spread_lemma (r := 1) (w := 1) le_rfl hF64ne hF64w hsp64
    exact_mod_cast hsp

/-- Non-vacuous witness for `containsSunflower_of_improvedSunflowerBound_lt` at `r = 2`, `w = 2` on
the infinite non-`Fintype` ground type `ℕ` with nonempty sunflower core `{0}`. -/
theorem improved_sunflower_nat_star_witness :
    ContainsSunflower 2
      (Finset.univ.image fun x : Fin (improvedSunflowerBound 2 2 + 1) =>
        ({0, x.val + 1} : Finset ℕ)) := by
  let f : Fin (improvedSunflowerBound 2 2 + 1) → Finset ℕ := fun x => {0, x.val + 1}
  have hf_inj : Function.Injective f := by
    intro x y h
    have hmem : x.val + 1 ∈ ({0, y.val + 1} : Finset ℕ) := by
      change x.val + 1 ∈ f y
      rw [← h]
      simp [f]
    rcases Finset.mem_insert.mp hmem with h0 | h1
    · omega
    · have := Finset.mem_singleton.mp h1
      exact Fin.ext (by omega)
  let F : Finset (Finset ℕ) := Finset.univ.image f
  have hFw : ∀ S ∈ F, S.card = 2 := by
    intro S hS
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.card_pair (by omega : (0 : ℕ) ≠ x.val + 1)
  have hlarge : improvedSunflowerBound 2 2 < F.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    omega
  exact containsSunflower_of_improvedSunflowerBound_lt hFw hlarge

/-- Non-vacuous witnesses for `containsSunflower_of_improvedSunflowerBound_lt` (`r = 3, w = 1`),
`containsSunflower_of_forall_card_le_improved` (`r = 3, w = 1` and `r = 0, w = 1`), and
`improvedSunflowerBound_lt_sunflowerBound_eventually` (`r = 2, 3`). -/
theorem uniform_nonuniform_and_asymptotic_witnesses :
    ContainsSunflower 3 (Finset.univ.image fun x : Fin 1729 => ({x} : Finset (Fin 1729))) ∧
    ContainsSunflower 3 (Finset.univ.image fun x : Fin 3457 => ({x} : Finset (Fin 3457))) ∧
    ContainsSunflower 0 (({∅, {0}} : Finset (Finset (Fin 1)))) ∧
    (∃ w₀ : ℕ, ∀ w ≥ w₀, improvedSunflowerBound 2 w < sunflowerBound 2 w) ∧
    (∃ w₀ : ℕ, ∀ w ≥ w₀, improvedSunflowerBound 3 w < sunflowerBound 3 w) := by
  refine ⟨?_, ?_, ?_, improvedSunflowerBound_lt_sunflowerBound_eventually (by decide),
    improvedSunflowerBound_lt_sunflowerBound_eventually (by decide)⟩
  · refine containsSunflower_of_improvedSunflowerBound_lt (w := 1) (fun S hS => ?_) ?_
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
      simp
    · rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
        Fintype.card_fin]
      decide
  · refine containsSunflower_of_forall_card_le_improved (w := 1) (fun S hS => ?_) ?_
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
      simp
    · rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
        Fintype.card_fin]
      decide
  · refine containsSunflower_of_forall_card_le_improved (w := 1) (fun S hS => ?_) (by decide)
    fin_cases hS <;> decide

end CslibFrontierTests.Foundations.Combinatorics.ImprovedSunflower
