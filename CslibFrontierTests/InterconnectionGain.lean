/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.LinearAlgebra.InterconnectionGain

/-! # Tests for gain bounds of series and parallel connections

* **Series**: two first-order lags `1 / (s + 1)` in cascade. On `[0, 1]` rad/s each has gain in
  `[1/2, 1]` (`gainGe` with `1/4`, `gainLe` with `1`), so the cascade has squared gain in
  `[1/16, 1]` there, and with `-7 dB ≤ 20 log₁₀ ‖H‖` per stage, at least `-14 dB`.
* **Parallel, cancellation**: the lag and its negative `-1 / (s + 1)` both have gain at least
  `1/2` on `[0, 1]`, but their parallel connection has gain `0` at `ω = 0`
  (`RatLTI.pointOk`, `RatLTI.sq_norm_eq_sqGainAt`): lower bounds alone do not compose in
  parallel. The rule `lo₁ - hi₂` gives only `1/2 - 1 < 0` here.
* **Parallel, upper bounds**: the same two branches, the sum is at most `1 + 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.InterconnectionGain

open Complex Cslib.LinearAlgebra

/-- The lag `1 / (s + 1)`. -/
def lag : RatLTI 1 1 1 := ⟨[[-1]], [[1]], [[1]], [[0]]⟩

/-- Its negative `-1 / (s + 1)`. -/
def negLag : RatLTI 1 1 1 := ⟨[[-1]], [[1]], [[-1]], [[0]]⟩

/-- The band `0 ≤ |ω| ≤ 1`. -/
def B : FreqBand := ⟨0, some 1⟩

theorem lag_checks :
    lag.gainGe 0 0 B (1/4) = true ∧ lag.gainLe 0 0 B 1 = true ∧
      negLag.gainGe 0 0 B (1/4) = true ∧ negLag.gainLe 0 0 B 1 = true ∧
      dbGe (1/4) (-7) = true := by
  decide +kernel

/-- **The cascade of two lags**: `1/16 ≤ ‖H‖² ≤ 1` on `[0, 1]`. -/
theorem series_bounds {ω : ℝ} (hω : B.Mem ω) :
    (1/16 : ℝ) ≤ ‖(lag.series lag).toSystem.transferFunction (ω * I) 0 0‖ ^ 2 ∧
      ‖(lag.series lag).toSystem.transferFunction (ω * I) 0 0‖ ^ 2 ≤ 1 := by
  have h1 := RatLTI.le_sq_norm_series_of_gainGe (by norm_num) lag_checks.1 lag_checks.1 hω hω
    (i := 0) (j := 0)
  have h2 := RatLTI.sq_norm_series_le_of_gainLe lag_checks.2.1 lag_checks.2.1 hω hω
    (i := 0) (j := 0)
  exact ⟨(by norm_num : (1/16 : ℝ) = ((1/4 * (1/4) : ℚ) : ℝ)).trans_le h1,
    h2.trans (by norm_num)⟩

/-- **Decibels add in series**: at least `-14 dB` on `[0, 1]`. -/
theorem series_db {ω : ℝ} (hω : B.Mem ω) :
    (10 : ℝ) ^ ((((-7) + (-7) : ℚ) : ℝ) / 20) ≤
      ‖(lag.series lag).toSystem.transferFunction (ω * I) 0 0‖ :=
  RatLTI.rpow_le_norm_series_of_gainGe lag_checks.1 lag_checks.2.2.2.2 lag_checks.1
    lag_checks.2.2.2.2 hω hω

/-- The parallel connection at `ω = 0`: accepted, with squared gain `0`. -/
theorem parallel_point : (lag.parallel negLag).pointOk B 0 = true ∧
    (lag.parallel negLag).sqGainAt 0 0 0 = 0 := by
  decide +kernel

/-- **Lower bounds do not compose in parallel.** Both branches have gain at least `1/2` on
`[0, 1]`, but their sum vanishes at `ω = 0`. -/
theorem parallel_cancels :
    (∀ ω : ℝ, B.Mem ω → (1/2 : ℝ) ≤ ‖lag.toSystem.transferFunction (ω * I) 0 0‖ ∧
      (1/2 : ℝ) ≤ ‖negLag.toSystem.transferFunction (ω * I) 0 0‖) ∧
    ‖(lag.parallel negLag).toSystem.transferFunction (((0 : ℝ) : ℂ) * I) 0 0‖ = 0 := by
  refine ⟨fun ω hω => ?_, ?_⟩
  · have h1 := lag.le_norm_of_gainGe (γ := 1/2) (by norm_num) (by norm_num; exact lag_checks.1) hω
    have h2 := negLag.le_norm_of_gainGe (γ := 1/2) (by norm_num)
      (by norm_num; exact lag_checks.2.2.1) hω
    push_cast at h1 h2
    exact ⟨h1, h2⟩
  · have h := ((lag.parallel negLag).sq_norm_eq_sqGainAt parallel_point.1 0 0).2.2
    rw [parallel_point.2, Rat.cast_zero] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 h

/-- **Upper bounds add in parallel**: the sum is at most `2` on `[0, 1]`. -/
theorem parallel_le {ω : ℝ} (hω : B.Mem ω) :
    ‖(lag.parallel negLag).toSystem.transferFunction (ω * I) 0 0‖ ≤ ((1 + 1 : ℚ) : ℝ) :=
  RatLTI.norm_parallel_le_of_gainLe (by norm_num) (by norm_num)
    (by norm_num; exact lag_checks.2.1) (by norm_num; exact lag_checks.2.2.2.1) hω hω

end CslibFrontierTests.InterconnectionGain
