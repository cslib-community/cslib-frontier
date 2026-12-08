/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Circuit.Boolean.Formula.FormulaApproxDegree
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Tactic.NormNum

/-!
# Client tests for Reichardt's formula approximate-degree bound (`FormulaApproxDegree`)

Exercises the public interface of
`CslibFrontier.Computability.Circuit.Boolean.Formula.FormulaApproxDegree` from a strict `module`
client using ordinary `import` (no `import all`, no `native_decide`):

* Applying `approxDegree_one_third_le_formulaSize` and `approxDegree_le_formulaSize` to a concrete
  3-leaf De Morgan formula `(x₀ ∧ (x₁ ∨ ¬x₂))`, including extracting a low-degree Fourier polynomial
  at `r = 2` with error `≤ (1 / 5) * (16 / 25) ^ 2` via
  `QueryComplexity.exists_mem_lowDegree_approxDegree`.
* Boundary checks at `n = 0` (constant function on zero bits, `formulaSize = 0`) and `r = 0`.
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.Formula.FormulaApproxDegree

open scoped NNReal
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

/-- Concrete instantiation on the 3-leaf De Morgan formula `x₀ ∧ (x₁ ∨ ¬x₂)`:
`adeg_{1/3} ≤ 40`, and at `r = 2` there exists a degree-`200` Fourier polynomial approximating it
within `(1 / 5) * (16 / 25) ^ 2`. -/
example :
    let F : Formula Boolean.signature 3 :=
      (Formula.input 0).and ((Formula.input 1).or (Formula.input 2).not)
    let f : BooleanFunction 3 := F.eval Boolean.interpretation
    QueryComplexity.approxDegree (1 / 3) f ≤ 40 ∧
    ∃ p : BitString 3 → ℝ,
      (∀ S : Finset (Fin 3), 200 < S.card → BitString.fourierCoeff p S = 0) ∧
      ∀ x : BitString 3, |p x - BitString.bitVal ℝ (f x)| ≤ (1 / 5 : ℝ) * (16 / 25 : ℝ) ^ 2 := by
  intro F f
  have hL : formulaSize f ≤ 3 := by
    have h := formulaSize_le (F := F) (f := f) fun _ => rfl
    simpa [F, Formula.leafSize_and, Formula.leafSize_or, Formula.leafSize_not] using h
  have hsqrt : Nat.sqrt (formulaSize f) ≤ 1 :=
    Nat.le_of_lt_succ (Nat.sqrt_lt'.2 (hL.trans_lt (by norm_num)))
  refine ⟨(approxDegree_one_third_le_formulaSize f).trans (by omega), ?_⟩
  have hdeg := (approxDegree_le_formulaSize f 2).trans (by omega :
    20 * (2 * 2 + 1) * (Nat.sqrt (formulaSize f) + 1) ≤ 200)
  obtain ⟨p, hp_mem, hp_approx⟩ :=
    QueryComplexity.exists_mem_lowDegree_approxDegree
      (ε := (1 / 5 : ℝ≥0) * (16 / 25 : ℝ≥0) ^ 2) (f := f)
  refine ⟨p, fun S hS =>
    BitString.fourierCoeff_eq_zero_of_mem_lowDegree (BitString.lowDegree_mono hdeg hp_mem) hS,
    fun x => ?_⟩
  have hcoe : (((1 / 5 : ℝ≥0) * (16 / 25 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) =
      (1 / 5 : ℝ) * (16 / 25 : ℝ) ^ 2 := by
    push_cast
    rfl
  exact hcoe ▸ hp_approx x

/-- Boundary check at `n = 0` and `r = 0`: `approxDegree_le_formulaSize` and
`approxDegree_one_third_le_formulaSize` hold unconditionally even on zero inputs where
`formulaSize = 0`. -/
example (b : Bool) :
    QueryComplexity.approxDegree ((1 / 5 : ℝ≥0) * (16 / 25 : ℝ≥0) ^ 0)
        (fun _ : BitString 0 => b) ≤ 20 ∧
    QueryComplexity.approxDegree (1 / 3) (fun _ : BitString 0 => b) ≤ 20 := by
  have h0 := approxDegree_le_formulaSize (fun _ : BitString 0 => b) 0
  have h3 := approxDegree_one_third_le_formulaSize (fun _ : BitString 0 => b)
  simp only [formulaSize_const, Nat.sqrt_zero] at h0 h3
  exact ⟨h0, h3⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Formula.FormulaApproxDegree
