/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.BernsteinMajority
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.NormNum

/-! # Tests for Bernstein majority amplification polynomial

Direct evaluation checks for `Cslib.BitString.majPoly`: exact values of `majPoly 0` at `u = 1 / 3`
and `majPoly 1` (`3 u² - 2 u³`) at `u = 1 / 4` (`5 / 32`) and `u = 3 / 4` (`27 / 32`).
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.BernsteinMajority

open Cslib.BitString Finset Polynomial

example :
    (majPoly 0).eval (1 / 3 : ℝ) = 1 / 3 ∧
    (majPoly 1).eval (1 / 4 : ℝ) = 5 / 32 ∧
    (majPoly 1).eval (3 / 4 : ℝ) = 27 / 32 := by
  have h0 : (majPoly 0).eval (1 / 3 : ℝ) = 1 / 3 := by
    simp only [majPoly, show Finset.Icc 1 1 = {1} by decide, sum_singleton]
    norm_num [Nat.choose]
  have h14 : (majPoly 1).eval (1 / 4 : ℝ) = 5 / 32 := by
    simp only [majPoly, show Finset.Icc 2 3 = {2, 3} by decide,
      sum_pair (by decide : (2 : ℕ) ≠ 3)]
    norm_num [Nat.choose]
  have h34 : (majPoly 1).eval (3 / 4 : ℝ) = 27 / 32 := by
    simp only [majPoly, show Finset.Icc 2 3 = {2, 3} by decide,
      sum_pair (by decide : (2 : ℕ) ≠ 3)]
    norm_num [Nat.choose]
  exact ⟨h0, h14, h34⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.BernsteinMajority
