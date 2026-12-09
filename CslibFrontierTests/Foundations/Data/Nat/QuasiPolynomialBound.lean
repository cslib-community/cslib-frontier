/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Data.Nat.QuasiPolynomialBound
import Mathlib.Tactic.Linarith

/-!
# Tests for quasi-polynomial bounds

The bound holds for `n ^ log₂ n`, which no polynomial bounds, and fails for `2 ^ n`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.Nat.QuasiPolynomialBound

open Cslib Filter

/-- A function beyond every polynomial is quasi-polynomially bounded. -/
example : QuasiPolynomiallyBounded fun n => n ^ Nat.log 2 n := by
  refine ⟨1, 2, fun n => ?_⟩
  rw [one_mul, sq, pow_mul]
  exact (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le _).trans
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_succ _))

/-- An exponential function is not quasi-polynomially bounded. -/
example : ¬ QuasiPolynomiallyBounded fun n => 2 ^ n := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_le_two_pow_nthRoot (r := 2) two_pos)
  have hle := (Nat.pow_le_pow_iff_right one_lt_two).1 (hN (N + 2) (by omega))
  have hsq := (Nat.le_nthRoot_iff two_ne_zero).1 hle
  nlinarith

end CslibFrontierTests.Foundations.Data.Nat.QuasiPolynomialBound
