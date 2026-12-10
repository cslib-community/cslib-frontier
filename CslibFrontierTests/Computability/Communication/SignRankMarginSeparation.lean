/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Communication.SignRankMarginSeparation
import Mathlib.Tactic.NormNum

/-!
# Client tests for `SignRankMarginSeparation`

Strict `module` client (plain `import`, no `import all`) verifying concrete non-vacuity witnesses
for `orEq`, `sparseDisjointness`, `hammingThreshold`, and the exponential separation between
`signRank` and `marginComplexity`.
-/

open Cslib.Communication

/-! ### Concrete evaluation witnesses -/

example : orEq 2 3 ![0, 1] ![1, 2] = false := by decide

example : orEq 2 3 ![0, 1] ![2, 1] = true := by decide

example : hammingThreshold 4 2 ![true, false, true, false] ![true, true, false, false] = true := by
  decide

example : hammingThreshold 4 1 ![true, false, true, false] ![true, true, false, false] = false := by
  decide

/-! ### Concrete margin-complexity and exponential-separation witnesses -/

example : marginComplexity (orEq 3 5) ≤ 7 := by
  have h := marginComplexity_orEq_le 3 5
  norm_num at h
  exact h

example : marginComplexity (orEq 10 (orEqAlphabet 10)) ≤ 21 ∧
    256 ≤ signRank (orEq 10 (orEqAlphabet 10)) ∧
    (8 : ℕ∞) ≤ PrivateCoin.uppComplexityFun (orEq 10 (orEqAlphabet 10)) := by
  have ⟨hmc, hsr, hupp⟩ := exponential_signRank_marginComplexity_separation (k := 10) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · norm_num at hmc
    exact hmc
  · norm_num at hsr
    exact hsr
  · simpa using hupp

example : 256 ≤ signRank (sparseDisjointness (10 * orEqAlphabet 10) 10) ∧
    marginComplexity (sparseDisjointness (10 * orEqAlphabet 10) 10) ≤ 21 := by
  have hsr := two_pow_le_four_mul_signRank_sparseDisjointness (k := 10) (m := orEqAlphabet 10)
    (by norm_num) le_rfl
  have hmc := marginComplexity_sparseDisjointness_le (10 * orEqAlphabet 10) 10
  refine ⟨by omega, ?_⟩
  norm_num at hmc
  exact hmc

example : 256 ≤ signRank (hammingThreshold (10 * orEqAlphabet 10) 18) := by
  have hsr := two_pow_le_four_mul_signRank_hammingThreshold (k := 10) (m := orEqAlphabet 10)
    (by norm_num) le_rfl
  norm_num at hsr
  omega

example : Nat.log 2 (Fintype.card (Fin 10 → Fin (orEqAlphabet 10))) ≤
    1440 * signRank (orEq 10 (orEqAlphabet 10)) := by
  have h := log_card_le_mul_signRank_orEq (k := 10) (by norm_num)
  simpa using h

example : ∃ (r : ℕ), r ≤ signRank (equality (X := Fin 2)) ∧
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin r)) (b : Fin 2 → EuclideanSpace ℝ (Fin r)),
      (∀ x, ‖a x‖ = 1) ∧ (∀ y, ‖b y‖ = 1) ∧
      (∀ x y, 0 < signMatrix ℝ (equality (X := Fin 2)) x y * inner ℝ (a x) (b y)) ∧
      (∀ y, 1 / ((signRank (equality (X := Fin 2)) : ℝ) / Fintype.card (Fin 2) + 1) ≤
        ∑ x : Fin 2, inner ℝ (a x) (b y) ^ 2) :=
  exists_isotropic_unit_vectors (equality (X := Fin 2)) (by norm_num : (0 : ℝ) < 1)
