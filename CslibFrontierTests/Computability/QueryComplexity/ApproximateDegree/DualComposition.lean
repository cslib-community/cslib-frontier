/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.DualComposition
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or

/-!
# Tests for Dual-Polynomial Block Composition and `Ω(√(m · n))` Approximate Degree

Non-vacuity checks on the `approxDegree` / `IsDualPoly` bridge, the dual block-composition operator
`dualComp`, explicit closed-form barycentric dual witnesses `orDualPoly` / `andDualPoly`, explicit
dual witnesses for `AND_m ∘ OR_n` and `BitString.tribes`, and tight `Ω(√(m · n))` approximate-degree
lower bounds.
-/

open Cslib Cslib.BitString Cslib.Communication Cslib.QueryComplexity
open scoped NNReal

/-! ### Section 1 & 3: Explicit closed-form `orDualPoly` / `andDualPoly` witnesses -/

example : IsDualPoly 1 (4 / 5 : ℝ) (threshold 19 1) (orDualPoly 18 1 19) := by
  have h := isDualPoly_orDualPoly (M := 18) (d := 1) (n := 19) (by omega) (by omega)
  convert h using 1; norm_num

example : 2 ≤ approxDegree (1 / 3) (threshold 19 1) := by
  have h := isDualPoly_orDualPoly (M := 18) (d := 1) (n := 19) (by omega) (by omega)
  exact lt_approxDegree_of_isDualPoly h (by norm_num)

example : IsDualPoly 1 (4 / 5 : ℝ) (threshold 19 19) (andDualPoly 18 1 19) := by
  have h := isDualPoly_andDualPoly (M := 18) (d := 1) (n := 19) (by omega) (by omega)
  convert h using 1; norm_num

example :
    falseNegMass (orDualPoly 18 1 19) (threshold 19 1) = 0 ∧
      falsePosMass (orDualPoly 18 1 19) (threshold 19 1) ≤ 1 / 5 := by
  have h : IsDualPoly 1 (4 / 5 : ℝ) (threshold 19 1) (orDualPoly 18 1 19) := by
    convert isDualPoly_orDualPoly (M := 18) (d := 1) (n := 19) (by omega) (by omega) using 1
    norm_num
  have h1 := falseNegMass_eq_zero_of_isDualPoly_threshold_one_right h (by norm_num)
  exact ⟨h1.1, by linarith [h1.2]⟩

/-! ### Section 2 & 3: Explicit dual block composition for `AND_m ∘ OR_n` and `tribes` -/

example :
    IsDualPoly 3 (17 / 25 : ℝ)
      (fun x : BitString (19 * 39) =>
        threshold 19 19 fun j : Fin 19 =>
          threshold 39 1 fun i : Fin 39 => x (finProdFinEquiv (j, i)))
      (dualComp (andDualPoly 18 1 19) (fun _ => orDualPoly 38 1 39)) :=
  isDualPoly_dualComp_andOfOr_explicit (D := 1) (d := 1) (m := 19) (n := 39)
    (by omega) (by omega)

example : 4 ≤ approxDegree (1 / 3) (tribes 39 19) := by
  have h := isDualPoly_dualComp_tribes_explicit (D := 1) (d := 1) (w := 39) (s := 19)
    (by omega) (by omega)
  exact lt_approxDegree_of_isDualPoly h (by norm_num)

example :
    ∃ ψ : BitString 7 → ℝ,
      IsDualPoly 1 (2 / 3 : ℝ) (threshold 7 1) ψ ∧
      (2 / 3 : ℝ) < ∑ z, ψ z * signVal (threshold 7 1 z) := by
  have hlt : 1 < approxDegree (1 / 3) (threshold 7 1) := by
    have hns := card_le_six_mul_approxDegree_threshold_one_right_sq (n := 7)
    nlinarith
  obtain ⟨ψ, h1, h2⟩ := exists_isDualPoly_of_lt_approxDegree (ε := 1 / 3) hlt
  refine ⟨ψ, ?_, ?_⟩
  · convert h1 using 1; norm_num
  · have h23 : 2 * ((1 / 3 : ℝ≥0) : ℝ) = 2 / 3 := by norm_num
    linarith

/-! ### Section 4: Concrete `Ω(√(m · n))` lower bounds on `AND_m ∘ OR_n` and `tribes` -/

example :
    2 ≤ approxDegree (1 / 3)
      (fun x : BitString (20 * 20) =>
        threshold 20 20 fun j : Fin 20 =>
          threshold 20 1 fun i : Fin 20 => x (finProdFinEquiv (j, i))) := by
  have h := mul_le_two_hundred_mul_approxDegree_andOfOr_sq 20 20
  nlinarith

example : 8 ≤ approxDegree (1 / 3) (tribes 100 100) := by
  have h := mul_le_two_hundred_mul_approxDegree_tribes_sq 100 100
  nlinarith
