/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.BCWSunflower

/-!
# Checked Witnesses for `BCWSunflower`

Exercises:
1. Boundary evaluations (`w = 0`, `r = 3, w = 16`) of `Cslib.SetFamily.ratSunflowerBase` against
   `Cslib.spreadThreshold` and `Cslib.improvedSunflowerBound`, and asymptotic multiplier separation.
2. Concrete non-vacuous witness instantiating `Cslib.exists_pairwiseDisjoint_of_raoSunflowerBase` at
   `r = 2, w = 1` on the infinite ground type `ℕ` (`raoSunflowerBase 2 1 = 8 < 9`).
-/

namespace CslibFrontierTests.Foundations.Combinatorics.BCWSunflower

open Cslib Cslib.SetFamily

/-- Boundary `w = 0` check and strict domination at `r = 3, w = 16`. -/
example :
    ratSunflowerBase 1 0 < spreadThreshold 1 0 ∧
    ratSunflowerBase 3 16 = 200 ∧
    spreadThreshold 3 16 = 4704 ∧
    (ratSunflowerBase 3 16) ^ 16 < improvedSunflowerBound 3 16 :=
  ⟨ratSunflowerBase_lt_spreadThreshold (by decide) 0, by decide, by decide,
    ratSunflowerBase_pow_lt_improvedSunflowerBound (by decide) (by decide)⟩

/-- Explicit asymptotic multiplier separation at `r = 2, C = 10`. -/
example :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → 10 * ratSunflowerBase 2 w < spreadThreshold 2 w :=
  ratSunflowerBase_mul_lt_spreadThreshold_eventually (by decide) 10

/-- Concrete non-vacuous witness instantiating `exists_pairwiseDisjoint_of_raoSunflowerBase` at
`r = 2, w = 1` on the infinite ground type `ℕ` (`raoSunflowerBase 2 1 = 8 < 9`). -/
example :
    let F : Finset (Finset ℕ) := (Finset.range 9).image fun i => ({i} : Finset ℕ)
    ∃ D ⊆ F, D.card = 2 ∧ (D : Set (Finset ℕ)).Pairwise Disjoint := by
  intro F
  have hFcard : F.card = 9 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
      Finset.card_range]
  have hFne : F.Nonempty := ⟨{0}, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by decide))⟩
  have hFpos : ∀ S ∈ F, S.Nonempty := by
    intro S hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.singleton_nonempty i
  have hFw_eq : ∀ S ∈ F, S.card = 1 := by
    intro S hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.card_singleton i
  have hspread : IsSpread (raoSunflowerBase 2 1 : ℝ) F := by
    intro T
    have hthr : raoSunflowerBase 2 1 = 8 := by decide
    rw [hthr, hFcard]
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hxT⟩
    · simp only [Finset.card_empty, pow_zero, one_mul, Finset.empty_subset, Finset.filter_true]
      exact_mod_cast (show F.card ≤ 9 by omega)
    · by_cases h1 : T.card = 1
      · have hfilt : (F.filter fun S => T ⊆ S).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun S₁ hS₁ S₂ hS₂ => ?_
          obtain ⟨hS₁F, hTS₁⟩ := Finset.mem_filter.mp hS₁
          obtain ⟨hS₂F, hTS₂⟩ := Finset.mem_filter.mp hS₂
          exact (Finset.eq_of_subset_of_card_le hTS₁ (by rw [hFw_eq S₁ hS₁F, h1])).symm.trans
            (Finset.eq_of_subset_of_card_le hTS₂ (by rw [hFw_eq S₂ hS₂F, h1]))
        rw [h1, pow_one]
        exact_mod_cast (show 8 * (F.filter fun S => T ⊆ S).card ≤ 9 by omega)
      · have hzero : (F.filter fun S => T ⊆ S).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro S hSF hTS
          have hle := Finset.card_le_card hTS
          have hpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hxT⟩
          rw [hFw_eq S hSF] at hle
          omega
        simp only [hzero, Nat.cast_zero, mul_zero, Nat.cast_nonneg]
  exact exists_pairwiseDisjoint_of_raoSunflowerBase hFne hFpos (fun S hS => (hFw_eq S hS).le)
    hspread

end CslibFrontierTests.Foundations.Combinatorics.BCWSunflower
