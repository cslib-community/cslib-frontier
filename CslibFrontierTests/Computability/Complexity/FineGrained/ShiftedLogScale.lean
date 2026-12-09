/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.ShiftedLogScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Complexity.FineGrained.ShiftedLogScale`

Concrete evaluations, sign checks, iterated-logarithm threshold checks, and asymptotic domination
witnesses for `shiftedLogScale`, `isLittleO_shiftedLogScale`, `shiftedLogScale_nonneg`, and
`one_lt_log_log_of_sixteen_le`.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.FineGrained.ShiftedLogScale

open Filter Cslib.Complexity.SubexponentialSAT

-- Boundary values at `n = 0` (any shift) and at `c = 0, n = 1` (division by `√(log 1) = 0`).
example :
    shiftedLogScale 16 0 = 0 ∧
      shiftedLogScale 0 0 = 0 ∧
      shiftedLogScale (-5) 0 = 0 ∧
      shiftedLogScale 0 1 = 0 := by
  simp [shiftedLogScale]

-- Strict positivity at `c = 16, n = 1` and iterated-logarithm threshold checks at `16` and `20`.
example :
    1 < Real.log (Real.log 16) ∧
      1 < Real.log (Real.log 20) ∧
      0 < shiftedLogScale 16 1 := by
  refine ⟨one_lt_log_log_of_sixteen_le le_rfl,
    one_lt_log_log_of_sixteen_le (by norm_num), ?_⟩
  unfold shiftedLogScale
  push_cast
  have hlog : 0 < Real.log ((1 : ℝ) + 16) := Real.log_pos (by norm_num)
  have hll : 0 < Real.log (Real.log ((1 : ℝ) + 16)) :=
    zero_lt_one.trans (one_lt_log_log_of_sixteen_le (by norm_num))
  exact div_pos (mul_pos one_pos (sq_pos_of_pos hll)) (Real.sqrt_pos.mpr hlog)

-- Nonnegativity across negative and positive shifts, even when `n + c < 0`.
example :
    0 ≤ shiftedLogScale (-10) 3 ∧
      0 ≤ shiftedLogScale 16 42 :=
  ⟨shiftedLogScale_nonneg (-10) 3, shiftedLogScale_nonneg 16 42⟩

-- Concrete asymptotic domination `shiftedLogScale c n ≤ n / 10` for `c = 16` and `c = -3`.
example :
    (∃ N : ℕ, ∀ n ≥ N, shiftedLogScale 16 n ≤ (n : ℝ) / 10) ∧
      (∃ N : ℕ, ∀ n ≥ N, shiftedLogScale (-3) n ≤ (n : ℝ) / 100) := by
  constructor
  · obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (isLittleO_shiftedLogScale 16).bound (show (0 : ℝ) < 1 / 10 by norm_num)
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [Real.norm_of_nonneg (shiftedLogScale_nonneg 16 n),
      Real.norm_of_nonneg (Nat.cast_nonneg n)] at h
    linarith
  · obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (isLittleO_shiftedLogScale (-3)).bound (show (0 : ℝ) < 1 / 100 by norm_num)
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [Real.norm_of_nonneg (shiftedLogScale_nonneg (-3) n),
      Real.norm_of_nonneg (Nat.cast_nonneg n)] at h
    linarith

end CslibFrontierTests.Computability.Complexity.FineGrained.ShiftedLogScale
