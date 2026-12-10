/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.DataStructure.ListUpdate.Comb
import CslibFrontier.DataStructure.ListUpdate.LowerBound

/-!
# Tests for deterministic and randomized list update

Concrete execution traces, boundary rejections, tight expected-cost evaluations, and cruel
adversary runs for `MoveToFront`, `BIT`, `Timestamp(0)`, and `COMB`.
-/

open scoped ENNReal

set_option linter.privateModule false

namespace CslibFrontierTests.ListUpdate

open Cslib.DataStructure.Online Cslib.DataStructure.ListUpdate

/-! ### Arrangements, inversions, and Move-to-Front traces -/

-- A list missing an item is not an arrangement.
example : ¬ IsArrangement ([0, 1] : List (Fin 3)) := fun h => by
  have := h.2 2
  revert this
  decide

-- Reversal attains `2 * inversions = n (n - 1)`, and MTF/offline/cruel-adversary traces match.
example :
    inversions ([0, 1, 2] : List (Fin 3)) [2, 1, 0] = 3 ∧
    2 * inversions ([0, 1, 2, 3] : List (Fin 4)) [3, 2, 1, 0] = 4 * 3 ∧
    moveToFront (2 : Fin 3) [0, 1, 2] = [2, 0, 1] ∧
    (mtf (Fin 3)).runMem [0, 1, 2] [2, 2, 1] = [1, 2, 0] ∧
    (mtf (Fin 3)).cost [0, 1, 2] [2, 2, 1] = 7 ∧
    (problem (Fin 3)).scheduleCost [0, 1, 2] [2, 2, 1] (List.replicate 3 [2, 1, 0]) = 7 ∧
    accessCost ([2, 2, 1] : List (Fin 3)) (List.replicate 3 [2, 1, 0]) = 4 ∧
    exchangeCost ([0, 1, 2] : List (Fin 3)) [2, 2, 1] (List.replicate 3 [2, 1, 0]) = 3 ∧
    cruelRequests 0 (mtf (Fin 3)) [0, 1, 2] 3 = [2, 1, 0] ∧
    (mtf (Fin 3)).cost [0, 1, 2] (cruelRequests 0 (mtf (Fin 3)) [0, 1, 2] 3) = 9 ∧
    (problem (Fin 3)).scheduleCost [0, 1, 2] [2, 1, 0] (List.replicate 3 [0, 1, 2]) = 6 := by
  decide

/-! ### `BIT` and `Timestamp(0)` execution traces and boundaries -/

-- `BIT` stay vs. move-to-front transitions, `Timestamp(0)` first-access no-move and mid-list
-- insertion boundaries.
example :
    (bitDet (Fin 3) fun i => decide (i = 1)).states [0, 1, 2] [2, 1, 1] =
      [[2, 0, 1], [2, 0, 1], [1, 2, 0]] ∧
    (bitDet (Fin 3) fun i => decide (i = 1)).cost [0, 1, 2] [2, 1, 1] = 9 ∧
    ((timestamp0 (Fin 3)).runMem ⟨[0, 1, 2], []⟩ [2]).list = [0, 1, 2] ∧
    ((timestamp0 (Fin 3)).runMem ⟨[0, 1, 2], []⟩ [2, 0, 0, 1, 2]).list = [0, 2, 1] ∧
    (timestamp0 (Fin 2)).cost [0, 1] [1, 0, 0] = 4 ∧
    (timestamp0 (Fin 2)).cost [0, 1] [1, 1] = 4 := by
  decide

/-! ### Tight expected-cost evaluations for `BIT` and `COMB` -/

-- On `Fin 2`, `[1, 0, 0]` from `[0, 1]`: `E[BIT] = 19 / 4` and `E[COMB] = 23 / 5`, attaining
-- equality in the `7 / 4` and `8 / 5` potential bounds.
example :
    RandStrategy.expectedCost (bit (Fin 2)) [0, 1] [1, 0, 0] = 19 / 4 ∧
    RandStrategy.expectedCost (comb (Fin 2)) [0, 1] [1, 0, 0] = 23 / 5 ∧
    RandStrategy.expectedCost (comb (Fin 2)) [0, 1] [1, 1] = 18 / 5 := by
  have hbit1 : ∑ b : Fin 2 → Bool, (bitDet (Fin 2) b).cost [0, 1] [1, 0, 0] = 19 := by decide
  have hbit2 : ∑ b : Fin 2 → Bool, (bitDet (Fin 2) b).cost [0, 1] [1, 1] = 14 := by decide
  have hts1 : (timestamp0 (Fin 2)).cost [0, 1] [1, 0, 0] = 4 := by decide
  have hts2 : (timestamp0 (Fin 2)).cost [0, 1] [1, 1] = 4 := by decide
  have h4 : (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [expectedCost_bit_eq_sum, ← Nat.cast_sum, hbit1]
    simp
  · rw [expectedCost_comb_eq, expectedCost_bit_eq_sum, ← Nat.cast_sum, hbit1, hts1]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.reducePow, Nat.cast_ofNat]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc
      (4 : ℝ≥0∞) * 5⁻¹ * (19 * 4⁻¹) + 1 * 5⁻¹ * 4
        = (4 * 4⁻¹) * 19 * 5⁻¹ + 4 * 5⁻¹ := by ring
      _ = (19 + 4 : ℝ≥0∞) * 5⁻¹ := by rw [h4]; ring
      _ = 23 * 5⁻¹ := by norm_num
  · rw [expectedCost_comb_eq, expectedCost_bit_eq_sum, ← Nat.cast_sum, hbit2, hts2]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.reducePow, Nat.cast_ofNat]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc
      (4 : ℝ≥0∞) * 5⁻¹ * (14 * 4⁻¹) + 1 * 5⁻¹ * 4
        = (4 * 4⁻¹) * 14 * 5⁻¹ + 4 * 5⁻¹ := by ring
      _ = (14 + 4 : ℝ≥0∞) * 5⁻¹ := by rw [h4]; ring
      _ = 18 * 5⁻¹ := by norm_num

end CslibFrontierTests.ListUpdate
