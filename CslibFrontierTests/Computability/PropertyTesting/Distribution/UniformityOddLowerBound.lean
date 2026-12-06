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
# Client tests for odd-domain uniformity lower bound and Poissonization bridge

Concrete odd- and even-domain instantiations of Paninski's uniformity lower bound, the
uniformity-to-closeness reduction (inhabited by `closenessFlatteningTester`), Poissonization
identities and Chebyshev lower-tail checks, and countable-type Hellinger product bounds.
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

-- `Ω(√n / δ²)` closeness lower bound and inhabitation witness via `closenessFlatteningTester`.
example {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (h2 : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (m k : ℕ),
      (Fintype.card α : ℝ) ≤ 810 * ((m + k : ℕ) : ℝ) ^ 2 * ε ^ 4 ∧
      IsTester (closenessToUniformTester (closenessFlatteningTester (α := α) m k ε))
        {uniformOfFintype α} ε := by
  obtain ⟨m, k, _, hT⟩ := exists_isClosenessTester_closenessFlatteningTester (α := α) hε0
  exact ⟨m, k, card_le_of_isClosenessTester h2 hT hε1, isTester_closenessToUniformTester hT⟩

-- Discrete Poisson base case, strict positivity, and Chebyshev lower-tail bound.
example : poissonPMF 0 le_rfl = PMF.pure 0 := poissonPMF_zero

example (n : ℕ) : 0 < (poissonPMF 4 (by norm_num) n).toReal :=
  poissonPMF_apply_pos (by norm_num) n

example : ∑ n ∈ Finset.range 2, (poissonPMF 8 (by norm_num) n).toReal ≤ 4 / 8 :=
  sum_range_poissonPMF_le_four_div (r := 8) (by norm_num) (k := 2) (by norm_num)

-- Countable-type Hellinger subadditivity over `piFin` on `ℕ`-valued Poisson laws.
example (r₁ r₂ : Fin 3 → ℝ) (hr₁ : ∀ i, 0 ≤ r₁ i) (hr₂ : ∀ i, 0 ≤ r₂ i) :
    hellingerSq (piFin fun i => poissonPMF (r₁ i) (hr₁ i))
        (piFin fun i => poissonPMF (r₂ i) (hr₂ i)) ≤
      ∑ i, hellingerSq (poissonPMF (r₁ i) (hr₁ i)) (poissonPMF (r₂ i) (hr₂ i)) :=
  hellingerSq_piFin_le_sum (fun i => poissonPMF (r₁ i) (hr₁ i))
    (fun i => poissonPMF (r₂ i) (hr₂ i))
