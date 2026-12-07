/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.Distribution.ClosenessFlattening
import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityOddLowerBound
import Mathlib.Tactic.NormNum

/-!
# Client tests for odd-domain uniformity lower bound and uniformity-to-closeness reduction

Concrete odd- and even-domain instantiations of Paninski's uniformity lower bound and the
uniformity-to-closeness reduction (inhabited by `closenessFlatteningTester`).
-/

open Cslib.DistributionTesting Cslib.Probability.PMF

-- Concrete odd-domain (`n = 1001`) uniformity lower bound at `δ = 1 / 2`.
example {k : ℕ} {T : (Fin k → Fin 1001) → PMF Bool}
    (hT : IsTester T {uniformOfFintype (Fin 1001)} (1 / 2)) :
    (1001 : ℝ) ≤ 810 * (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 4 := by
  have hodd : Odd (Fintype.card (Fin 1001)) := ⟨500, by simp⟩
  simpa [Fintype.card_fin] using
    card_le_of_isTester_uniform_odd (α := Fin 1001) hodd (by simp) hT le_rfl

-- Smallest odd (`n = 3`) and smallest even (`n = 2`) boundary instantiations.
example {k : ℕ} {T : (Fin k → Fin 3) → PMF Bool}
    (hT : IsTester T {uniformOfFintype (Fin 3)} (1 / 4)) :
    (3 : ℝ) ≤ 810 * (k : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 4 := by
  simpa [Fintype.card_fin] using
    card_le_of_isTester_uniform_of_two_le (α := Fin 3)
      (by simp) hT (by norm_num)

example {k : ℕ} {T : (Fin k → Fin 2) → PMF Bool}
    (hT : IsTester T {uniformOfFintype (Fin 2)} (1 / 2)) :
    (2 : ℝ) ≤ 810 * (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 4 := by
  simpa [Fintype.card_fin] using
    card_le_of_isTester_uniform_of_two_le (α := Fin 2)
      (by simp) hT le_rfl

-- `Ω(√n / δ²)` closeness lower bound, acceptance-probability identity, and inhabitation witness
-- via `closenessFlatteningTester`.
example {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (h2 : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (p : PMF α) :
    ∃ (m k : ℕ),
      (Fintype.card α : ℝ) ≤ 810 * ((m + k : ℕ) : ℝ) ^ 2 * ε ^ 4 ∧
      acceptProb (closenessToUniformTester (closenessFlatteningTester (α := α) m k ε)) p =
        acceptProb₂ (closenessFlatteningTester (α := α) m k ε) p (uniformOfFintype α) ∧
      IsTester (closenessToUniformTester (closenessFlatteningTester (α := α) m k ε))
        {uniformOfFintype α} ε := by
  obtain ⟨m, k, _, hT⟩ := exists_isClosenessTester_closenessFlatteningTester (α := α) hε0
  exact ⟨m, k, card_le_of_isClosenessTester h2 hT hε1,
    acceptProb_closenessToUniformTester _ p, isTester_closenessToUniformTester hT⟩
