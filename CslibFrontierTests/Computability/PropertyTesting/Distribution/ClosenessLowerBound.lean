/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.Distribution.ClosenessFlattening
import CslibFrontier.Computability.PropertyTesting.Distribution.ClosenessLowerBound
import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityOddLowerBound

/-!
# Client tests for the CDVV closeness testing lower bound

Concrete instantiations of `card_sq_le_of_isClosenessTester` and `max_le_of_isClosenessTester` on
even, odd, and boundary-size domains, a domain-size `n = 1` sharpness witness, and an end-to-end
two-sided `Θ(max(n ^ (2 / 3) / ε ^ (4 / 3), √n / ε ^ 2))` witness connecting
`ClosenessFlattening` to `max_le_of_isClosenessTester`.
-/

namespace CslibFrontierTests.Computability.PropertyTesting.Distribution.ClosenessLowerBound

open Cslib.DistributionTesting Cslib.Probability.PMF

-- Concrete odd-domain (`n = 1001`) closeness testing lower bound at `ε = 1 / 4`.
example {k : ℕ} {T : (Fin k → Fin 1001) → (Fin k → Fin 1001) → PMF Bool}
    (hT : IsClosenessTester T (1 / 4)) :
    max ((1001 : ℝ) ^ (2 / 3 : ℝ) / (1 / 4 : ℝ) ^ (4 / 3 : ℝ))
        (Real.sqrt (1001 : ℝ) / (1 / 4 : ℝ) ^ 2) ≤ 4500 * (k : ℝ) := by
  simpa [Fintype.card_fin] using
    max_le_of_isClosenessTester (α := Fin 1001)
      (by rw [Fintype.card_fin]; decide) hT le_rfl

-- Concrete even-domain (`n = 1000`) closeness testing lower bound at `ε = 1 / 4`.
example {k : ℕ} {T : (Fin k → Fin 1000) → (Fin k → Fin 1000) → PMF Bool}
    (hT : IsClosenessTester T (1 / 4)) :
    (1000 : ℝ) ^ 2 ≤ (9 * 10 ^ 10 : ℝ) * (k : ℝ) ^ 3 * (1 / 4 : ℝ) ^ 4 := by
  simpa [Fintype.card_fin] using
    card_sq_le_of_isClosenessTester (α := Fin 1000)
      (by rw [Fintype.card_fin]; decide) hT le_rfl

-- Boundary domain `n = 2`: any closeness tester at `ε = 1 / 4` needs at least 1 sample.
example {k : ℕ} {T : (Fin k → Fin 2) → (Fin k → Fin 2) → PMF Bool}
    (hT : IsClosenessTester T (1 / 4)) : 0 < k := by
  have h := card_sq_le_of_isClosenessTester (α := Fin 2)
    (by rw [Fintype.card_fin]) hT le_rfl
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp [Fintype.card_fin] at h

-- Sharpness of `2 ≤ Fintype.card α`: on `Fin 1`, a 0-sample constant-`true` rule is a closeness
-- tester at `ε = 1 / 4` (for which `n ^ 2 ≤ C * 0 ^ 3 * ε ^ 4` would fail).
example :
    IsClosenessTester (fun (_ _ : Fin 0 → Fin 1) => PMF.pure true) (1 / 4) where
  accept p := by
    simp only [acceptProb₂_eq, PMF.bind_const, PMF.pure_apply_self, ENNReal.toReal_one]
    norm_num
  reject p q hpq := by
    have heq : p = q := by
      ext x
      rw [Subsingleton.elim x 0]
      have hp1 : p 0 = 1 := by
        simpa [tsum_fintype, Fintype.sum_unique] using p.tsum_coe
      have hq1 : q 0 = 1 := by
        simpa [tsum_fintype, Fintype.sum_unique] using q.tsum_coe
      exact hp1.trans hq1.symm
    subst heq
    rw [dist_self] at hpq
    norm_num at hpq

-- End-to-end two-sided `Θ(max(n^(2/3)/ε^(4/3), √n/ε²))` witness: `ClosenessFlattening` inhabits
-- `IsClosenessTester`, `max_le_of_isClosenessTester` lower-bounds its sample complexity `m + k`,
-- and `closenessToUniformTester` transfers it to a uniformity tester.
example {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (h2 : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ (m k : ℕ),
      max ((Fintype.card α : ℝ) ^ (2 / 3 : ℝ) / ε ^ (4 / 3 : ℝ))
          (Real.sqrt (Fintype.card α) / ε ^ 2) ≤ 4500 * ((m + k : ℕ) : ℝ) ∧
      ((m + k : ℕ) : ℝ) ≤
        520 * max ((Fintype.card α : ℝ) ^ (2 / 3 : ℝ) / ε ^ (4 / 3 : ℝ))
          (Real.sqrt (Fintype.card α) / ε ^ 2) + 3 ∧
      IsTester (closenessToUniformTester (closenessFlatteningTester (α := α) m k ε))
        {uniformOfFintype α} ε := by
  obtain ⟨m, k, hub, hT⟩ := exists_isClosenessTester_closenessFlatteningTester (α := α) hε0
  exact ⟨m, k, max_le_of_isClosenessTester h2 hT hε1, hub,
    isTester_closenessToUniformTester hT⟩

end CslibFrontierTests.Computability.PropertyTesting.Distribution.ClosenessLowerBound
