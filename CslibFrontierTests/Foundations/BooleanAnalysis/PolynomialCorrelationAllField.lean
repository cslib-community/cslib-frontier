/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.PolynomialCorrelationAllField
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for all-field polynomial correlation bounds

Concrete witnesses across characteristic `0` (`ℚ`), odd prime characteristic (`ZMod 3`), and
characteristic `2` (`ZMod 2`), exercising the agreement, correlation, `MvPolynomial`, and
balancedness theorems of `PolynomialCorrelationAllField`.
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.PolynomialCorrelationAllField

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-- Exact balancedness of `xorMajority 1 3`: `4` of `8` inputs evaluate to `true`, matching
`card_filter_xorMajority_eq`. -/
example : #{x : BitString (1 * (2 * 1 + 1)) | xorMajority 1 (2 * 1 + 1) x = true} = 4 := by
  decide

example : 2 * #{x : BitString (2 * (2 * 1 + 1)) | xorMajority 2 (2 * 1 + 1) x = false} = 64 := by
  simpa using card_filter_xorMajority_eq (k := 2) (m := 1) (by omega) false

/-- Characteristic `0` (`ℚ`), non-Boolean-valued constant polynomial `P ≡ 2` (`d = 0`):
`two_mul_card_agree_xorMajority_le_allField` applies without `{0, 1}`-valuedness. -/
example :
    2 * #{x : BitString (1 * (2 * 1 + 1)) |
        (2 : ℚ) = bitVal ℚ (xorMajority 1 (2 * 1 + 1) x)} ≤
      2 ^ (1 * (2 * 1 + 1)) +
        (2 * #{A : Finset (Fin (2 * 1 + 1)) | #A ≤ 1 ∧ 1 < #A + 2 * 0}) ^ 1 := by
  have hP : (fun _ : BitString (1 * (2 * 1 + 1)) => (2 : ℚ)) ∈
      lowDegree ℚ (Fin (1 * (2 * 1 + 1))) 0 :=
    const_mem_lowDegree 0 (2 : ℚ)
  exact two_mul_card_agree_xorMajority_le_allField hP

/-- Odd prime characteristic (`ZMod 3`): analytic agreement bound for a linear polynomial on
`2` blocks of `3` bits. -/
example :
    (#{x : BitString (2 * 3) |
        bitVal (ZMod 3) (x 0) = bitVal (ZMod 3) (xorMajority 2 3 x)} : ℝ) / (2 : ℝ) ^ (2 * 3) ≤
      1 / 2 + (1 / 2 : ℝ) * (4 * (1 : ℝ) / Real.sqrt 3) ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP : (fun x : BitString (2 * 3) => bitVal (ZMod 3) (x 0)) ∈
      lowDegree (ZMod 3) (Fin (2 * 3)) 1 :=
    bitVal_mem_lowDegree (0 : Fin (2 * 3))
  simpa using real_agree_xorMajority_le_allField (k := 2) (ℓ := 3) (d := 1) ⟨1, rfl⟩ hP

/-- Characteristic `2` (`ZMod 2`) correlation bound for `x ↦ x 0` via the all-field theorem. -/
example :
    |𝔼 x : BitString (2 * 3), signVal (xorMajority 2 3 x) * signVal (x 0)| ≤
      (4 * (1 : ℝ) / Real.sqrt 3) ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using abs_expect_signVal_xorMajority_mul_signVal_le_allField (F := ZMod 2)
    (k := 2) (ℓ := 3) (d := 1) ⟨1, rfl⟩ (bitVal_mem_lowDegree (0 : Fin (2 * 3)))

/-- `MvPolynomial` formulation over `ℚ` for `X 0` on `1` block of `3` bits. -/
example :
    |𝔼 x : BitString (1 * 3), signVal (xorMajority 1 3 x) * signVal (x 0)| ≤
      (4 * (1 : ℝ) / Real.sqrt 3) ^ 1 := by
  have hdeg :
      (MvPolynomial.X (0 : Fin (1 * 3)) : MvPolynomial (Fin (1 * 3)) ℚ).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_X]
  simpa using abs_expect_signVal_xorMajority_mul_mvPolynomial_le (F := ℚ)
    (k := 1) (ℓ := 3) (d := 1) ⟨1, rfl⟩ (MvPolynomial.X 0) hdeg (p := fun x => x 0)
    (fun x => by simp [MvPolynomial.eval_X])

/-- Non-trivial correlation regime (`d = 1, ℓ = 25, k = 1`): over `ZMod 3`, `x ↦ x 0` has
correlation with `xorMajority 1 25` strictly below `1`, bounded by `(4 * 1 / √25) ^ 1 = 4 / 5`. -/
example :
    |𝔼 x : BitString (1 * 25), signVal (xorMajority 1 25 x) * signVal (x 0)| ≤ (4 / 5 : ℝ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP : (fun x : BitString (1 * 25) => bitVal (ZMod 3) (x 0)) ∈
      lowDegree (ZMod 3) (Fin (1 * 25)) 1 :=
    bitVal_mem_lowDegree (0 : Fin (1 * 25))
  have h := abs_expect_signVal_xorMajority_mul_signVal_le_allField
    (F := ZMod 3) (k := 1) (ℓ := 25) (d := 1) ⟨12, rfl⟩ hP
  have hsqrt : Real.sqrt ((25 : ℕ) : ℝ) = 5 := by
    rw [show ((25 : ℕ) : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h
  exact h.trans_eq (by norm_num)

end CslibFrontierTests.Foundations.BooleanAnalysis.PolynomialCorrelationAllField
