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

Concrete non-vacuity checks on the explicit closed-form `orDualPoly` witness, explicit dual block
composition for `BitString.tribes`, strong LP duality on `OR_7`, and the unconditional
`Ω(√(m · n))` approximate-degree lower bounds for `AND_m ∘ OR_n` and `BitString.tribes`.
-/

open Cslib Cslib.BitString Cslib.Communication Cslib.QueryComplexity
open scoped NNReal

example : 2 ≤ approxDegree (1 / 3) (threshold 17 1) := by
  have h := isDualPoly_orDualPoly (M := 17) (d := 1) (n := 17) (by omega) (by omega)
  exact lt_approxDegree_of_isDualPoly h (by norm_num)

example : 4 ≤ approxDegree (1 / 3) (tribes 37 17) := by
  have h := isDualPoly_dualComp_tribes_explicit (D := 1) (d := 1) (w := 37) (s := 17)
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
  · convert h1 using 1
    norm_num
  · have h23 : 2 * ((1 / 3 : ℝ≥0) : ℝ) = 2 / 3 := by norm_num
    linarith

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
