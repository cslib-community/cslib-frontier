/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.ListUpdate.BitAndRandomizedLowerBound

/-!
# Client tests for `CslibFrontier.DataStructure.ListUpdate.BitAndRandomizedLowerBound`

Exercises concrete non-vacuous witnesses for:
- Behavioural `BIT` expected-cost equivalence with `Cslib.DataStructure.ListUpdate.bit` and
  `(7 / 4, 0)`-competitiveness;
- Teia's finite-`n` and asymptotic `3 / 2` randomized list-update lower bounds on `Fin 2` and
  general `β` across both mixed and behavioural strategies;
- Sleator–Tarjan `Transpose` non-competitiveness on `Fin 4`.
-/

namespace CslibFrontierTests.DataStructure.ListUpdate.BitAndRandomizedLowerBound

open Cslib.DataStructure.ListUpdate Cslib.DataStructure.Online Finset
open scoped BigOperators ENNReal

/-! ## 1. Concrete behavioural `BIT` witnesses -/

example :
    (bitBehavioral (Fin 2)).expectedCost [0, 1] [1, 0, 1] =
      RandStrategy.expectedCost (bit (Fin 2)) [0, 1] [1, 0, 1] :=
  expectedCost_bitBehavioral_eq ⟨by decide, fun x => by fin_cases x <;> simp⟩ [1, 0, 1]

example :
    RandStrategy.IsCompetitive (bit (Fin 3)) (7 / 4) 0 ∧
      (bitBehavioral (Fin 3)).IsCompetitive (7 / 4) 0 :=
  ⟨bit_isCompetitive, bitBehavioral_isCompetitive (Fin 3)⟩

/-! ## 2. Concrete Teia witnesses -/

example :
    2 * ∑ u : Fin 2 → Bool,
        (problem (Fin 2)).scheduleCost [0, 1] (teiaPhaseReqs [0, 1] u)
          (teiaPhaseSchedule [0, 1] u) = 40 := by
  have harr : IsArrangement ([0, 1] : List (Fin 2)) :=
    ⟨by decide, fun x => by fin_cases x <;> simp⟩
  rw [two_mul_sum_teiaPhaseSchedule_cost harr]
  decide

example :
    4 * (4 * inversions ((mtf (Fin 2)).project [0, 1]) [0, 1] + 22) ≤
      4 * ∑ u : Fin 2 → Bool,
        ((mtf (Fin 2)).costFrom [0, 1] (teiaPhaseReqs [0, 1] u) +
          inversions ((mtf (Fin 2)).project ((mtf (Fin 2)).runMem [0, 1] (teiaPhaseReqs [0, 1] u)))
            (teiaPhaseEnd [0, 1] u)) := by
  have harr : IsArrangement ([0, 1] : List (Fin 2)) :=
    ⟨by decide, fun x => by fin_cases x <;> simp⟩
  have h := teiaPhase_amortized_lower_bound (mtf (Fin 2)) harr harr
  rw [Fintype.card_fin] at h
  exact h

example (μ : RandStrategy (problem (Fin 2))) (B : BehavioralStrategy (problem (Fin 2))) :
    ¬ RandStrategy.IsCompetitive μ 1 5 ∧ ¬ B.IsCompetitive 1 5 := by
  have hlt : (1 : ℝ≥0∞) < ((3 * Fintype.card (Fin 2) + 5 : ℕ) : ℝ≥0∞) /
      ((2 * (Fintype.card (Fin 2) + 3) : ℕ) : ℝ≥0∞) := by
    rw [Fintype.card_fin, ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num))
      (Or.inl (ENNReal.natCast_ne_top _))]
    norm_num
  exact ⟨not_isCompetitive_rand_of_lt_teia (by decide) μ hlt ENNReal.ofNat_ne_top,
    not_isCompetitive_behavioral_of_lt_teia (by decide) B hlt ENNReal.ofNat_ne_top⟩

example :
    ∃ n₀ : ℕ, ∀ (β : Type) [Fintype β] [DecidableEq β], n₀ ≤ Fintype.card β →
      (∀ (μ : RandStrategy (problem β)) {b : ℝ≥0∞}, b ≠ ⊤ →
        ¬ RandStrategy.IsCompetitive μ (4 / 3) b) ∧
      (∀ (B : BehavioralStrategy (problem β)) {b : ℝ≥0∞}, b ≠ ⊤ →
        ¬ B.IsCompetitive (4 / 3) b) := by
  refine exists_card_not_isCompetitive_of_lt_three_halves ?_
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
    ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul,
    ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

/-! ## 3. Concrete `Transpose` witness -/

example :
    ¬ (transposeStrategy (Fin 4)).IsCompetitive 2 10 ∧
      ¬ (transposeStrategy (Fin 1)).IsCompetitive 0 10 :=
  ⟨transposeStrategy_not_isCompetitive_of_lt (by decide),
    transposeStrategy_not_isCompetitive_of_lt (by decide)⟩

end CslibFrontierTests.DataStructure.ListUpdate.BitAndRandomizedLowerBound
