/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.SpreadLemma
import Mathlib.Tactic.NormNum

/-!
# Tests for `RealWPluck.SpreadLemma`

Concrete non-vacuous instances of `lemma0_spread_half` and `lemma0_spread_eps` on a uniform
family of singletons on `Fin 36`.
-/

namespace CslibFrontierTests.RealWPluckSpreadLemma

open Cslib.Circuits.Monotone.RealWPluck Cslib.Combinatorics.BernoulliSubset

/-- Concrete non-trivial instantiation of `lemma0_spread_half` (`> 1 / 2`) and `lemma0_spread_eps`
(`> 3 / 4` at `ε = 1 / 4`) on the 36-spread family of all singletons in `Fin 36` at `p = 1 / 2`. -/
example :
    let H : Finset (Finset (Fin 36)) :=
      Finset.univ.image (fun i : Fin 36 => ({i} : Finset (Fin 36)))
    (1 : ℝ) / 2 < bernProb Finset.univ (1 / 2 : ℝ) (fun Y => ∃ A ∈ H, A ⊆ Y) ∧
      (3 : ℝ) / 4 < bernProb Finset.univ (1 / 2 : ℝ) (fun Y => ∃ A ∈ H, A ⊆ Y) := by
  intro H
  have hsp : IsSpread (36 : ℝ) 1 H := by
    have hHcard : H.card = 36 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
        Finset.card_univ, Fintype.card_fin]
    have hwidth : ∀ A ∈ H, A.card ≤ 1 := by
      intro A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      simp
    refine ⟨⟨{0}, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩, hwidth, fun S => ?_⟩
    rw [hHcard]
    by_cases hS : S = ∅
    · subst hS
      have hle : (H.filter (fun A => ∅ ⊆ A)).card ≤ 36 :=
        (Finset.card_filter_le _ _).trans_eq hHcard
      have hleR : ((H.filter (fun A => ∅ ⊆ A)).card : ℝ) ≤ 36 := by exact_mod_cast hle
      simpa using hleR
    · by_cases hS1 : S.card = 1
      · have hle : (H.filter (fun A => S ⊆ A)).card ≤ 1 := by
          have hsub : H.filter (fun A => S ⊆ A) ⊆ {S} := by
            intro A hA
            obtain ⟨hAH, hSA⟩ := Finset.mem_filter.mp hA
            rw [Finset.mem_singleton]
            exact (Finset.eq_of_subset_of_card_le hSA (by have := hwidth A hAH; omega)).symm
          exact (Finset.card_le_card hsub).trans (by simp)
        have hleR : ((H.filter (fun A => S ⊆ A)).card : ℝ) ≤ 1 := by exact_mod_cast hle
        rw [hS1, pow_one]
        linarith
      · have hemp : H.filter (fun A => S ⊆ A) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro A hA hSA
          have h1 := hwidth A hA
          have h2 := Finset.card_le_card hSA
          have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hS)
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
  constructor
  · exact lemma0_spread_half (by norm_num) (by norm_num) hsp (by norm_num)
  · have hceil : Nat.ceil (1 / (1 / 4 : ℝ)) = 4 := by
      have h4 : (1 : ℝ) / (1 / 4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, Nat.ceil_natCast]
    have hlog : Nat.log 2 (Nat.ceil (1 / (1 / 4 : ℝ)) * 1) = 2 := by
      rw [hceil]
      decide
    have hr : 6 * ((Nat.log 2 (Nat.ceil (1 / (1 / 4 : ℝ)) * 1) + 1 : ℕ) : ℝ) / (1 / 2 : ℝ) ≤
        (36 : ℝ) := by
      rw [hlog]
      norm_num
    have h := lemma0_spread_eps (p := 1 / 2) (ε := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) hsp hr
    norm_num at h
    exact h

end CslibFrontierTests.RealWPluckSpreadLemma
