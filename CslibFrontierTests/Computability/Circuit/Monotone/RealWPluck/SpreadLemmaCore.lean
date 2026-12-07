/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.SpreadLemmaCore
import Mathlib.Tactic.NormNum

/-!
# Tests for `RealWPluck.SpreadLemmaCore`

Concrete checks for `roundState`, `roundState_invariants`, and `roundState_drop_sum` on a
2-spread family of singletons on `Fin 2`.
-/

public section

namespace CslibFrontierTests.RealWPluckSpreadLemmaCore

open Cslib.Circuits.Monotone.RealWPluck

/-- Concrete check of `roundState_invariants` and `roundState_drop_sum` on the 2-spread singleton
family `H = {{0}, {1}}` on `Fin 2` for `k = 1`, `q = 1 / 2`, `r = 2`. -/
example :
    let H : Finset (Finset (Fin 2)) := {{0}, {1}}
    (∀ W : Fin 1 → Finset (Fin 2),
      (roundState H 1 1 W).active ⊆ H ∧
        ∀ A ∈ (roundState H 1 1 W).active, (roundState H 1 1 W).residual A = ∅) ∧
      (∑ W : Fin 1 → Finset (Fin 2), prodWeight (1 / 2 : ℝ) W *
        ((H \ (roundState H 1 1 W).active).card : ℝ)) ≤ 1 := by
  intro H
  have hwidth : ∀ A ∈ H, A.card ≤ 1 := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA1
    · simp
    · rw [Finset.mem_singleton.mp hA1]; simp
  have hspread : ∀ S : Finset (Fin 2),
      ((H.filter (fun A => S ⊆ A)).card : ℝ) ≤ ((2 : ℝ) ^ S.card)⁻¹ * (H.card : ℝ) := by
    intro S
    have hHcard : H.card = 2 := by decide
    rw [hHcard]
    by_cases hS : S = ∅
    · subst hS
      have hle : (H.filter (fun A => ∅ ⊆ A)).card ≤ 2 :=
        (Finset.card_filter_le _ _).trans_eq hHcard
      have hleR : ((H.filter (fun A => ∅ ⊆ A)).card : ℝ) ≤ 2 := by exact_mod_cast hle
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
        rw [hS1]
        norm_num at hleR ⊢
        exact hleR
      · have hemp : H.filter (fun A => S ⊆ A) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro A hA hSA
          have h1 := hwidth A hA
          have h2 := Finset.card_le_card hSA
          have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hS)
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
  refine ⟨fun W => ?_, ?_⟩
  · rcases roundState_invariants hwidth 1 W with ⟨hsub, _, hcard, _⟩
    exact ⟨hsub, fun A hA => Finset.card_eq_zero.mp (Nat.le_zero.mp (by simpa using hcard A hA))⟩
  · have hdrop := roundState_drop_sum (H := H) (ℓ := 1) (q := 1 / 2) (r := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hwidth hspread 1
    have hHcard : H.card = 2 := by decide
    rw [hHcard] at hdrop
    norm_num [Fin.sum_univ_one] at hdrop
    exact hdrop

end CslibFrontierTests.RealWPluckSpreadLemmaCore
