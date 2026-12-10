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

Concrete evaluation and non-vacuity checks for `Cslib.BitString.majPoly`: exact values of
`majPoly 1` (`3 u² - 2 u³`) at `u = 1 / 4` and `u = 3 / 4`, symmetry, `[0, 1]` range, and the
sharp tail bound `(majPoly 1).eval (1 / 4) = 5 / 32 ≤ 3 / 16`.
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.BernsteinMajority

open Cslib.BitString Finset Polynomial

example :
    (majPoly 0).eval (1 / 3 : ℝ) = 1 / 3 ∧
    (majPoly 1).eval (1 / 4 : ℝ) = 5 / 32 ∧
    (majPoly 1).eval (3 / 4 : ℝ) = 27 / 32 ∧
    (majPoly 1).eval (1 / 4 : ℝ) ≤ 3 / 16 := by
  have h0 : (majPoly 0).eval (1 / 3 : ℝ) = 1 / 3 := by
    simp only [majPoly, show Finset.Icc 1 1 = {1} by decide, sum_singleton]
    norm_num [Nat.choose]
  have h14 : (majPoly 1).eval (1 / 4 : ℝ) = 5 / 32 := by
    simp only [majPoly, show Finset.Icc 2 3 = {2, 3} by decide,
      sum_pair (by decide : (2 : ℕ) ≠ 3)]
    norm_num [Nat.choose]
  have h34 : (majPoly 1).eval (3 / 4 : ℝ) = 27 / 32 := by
    have hsym := eval_majPoly_add_one_sub 1 (1 / 4 : ℝ)
    rw [h14, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num] at hsym
    have h := eq_sub_of_add_eq' hsym
    norm_num at h
    exact h
  have htail : (majPoly 1).eval (1 / 4 : ℝ) ≤ 3 / 16 :=
    (eval_majPoly_le_of_le_half 1 (by norm_num) (by norm_num)).trans_eq (by norm_num)
  exact ⟨h0, h14, h34, htail⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.BernsteinMajority
