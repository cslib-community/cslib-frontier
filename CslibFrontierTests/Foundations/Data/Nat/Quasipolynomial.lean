/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith

/-!
# Tests for quasipolynomial bounds

`n ^ log₂ n` is quasipolynomially bounded, which no polynomial bounds, and `2 ^ n` is not. The
bridge to the bound with `log₂ n`, the composition with a polynomial and the bound by a multiple of
`2 ^ Nat.nthRoot r n` apply to every quasipolynomially bounded function.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.Nat.Quasipolynomial

open Cslib Filter

/-- A function beyond every polynomial is quasipolynomially bounded. -/
example : QuasipolynomiallyBounded fun n => n ^ Nat.log 2 n :=
  .of_le_two_pow_log_succ (c := 1) (k := 2) fun n => by
    rw [one_mul, sq, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_succ _))

/-- An exponential function is not quasipolynomially bounded. -/
example : ¬ QuasipolynomiallyBounded fun n => 2 ^ n := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_le_two_pow_nthRoot (r := 2) two_pos)
  have hle := (Nat.pow_le_pow_iff_right one_lt_two).1 (hN (N + 2) (by omega))
  have hsq := (Nat.le_nthRoot_iff two_ne_zero).1 hle
  nlinarith

/-- The bound with `log₂ n` in place of `log₂ (n + 2)` holds for a quasipolynomially bounded
function, and a quasipolynomially bounded function of a polynomial is again one. -/
example {f : ℕ → ℕ} (h : QuasipolynomiallyBounded f) :
    (∃ c k : ℕ, ∀ n, f n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ k)) ∧
      QuasipolynomiallyBounded fun n => f (n ^ 2 + 1) :=
  ⟨h.exists_le_two_pow_log_succ, h.comp_polynomiallyBounded (by fun_prop)⟩

/-- A quasipolynomially bounded function is below a multiple of every stretched exponential. -/
example {f : ℕ → ℕ} (h : QuasipolynomiallyBounded f) :
    ∃ C, ∀ n, f n ≤ C * 2 ^ Nat.nthRoot 3 n :=
  h.exists_le_mul_two_pow_nthRoot (by norm_num)

end CslibFrontierTests.Foundations.Data.Nat.Quasipolynomial
