/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.GenAndL1
import Mathlib.Tactic.NormNum

/-!
# Tests for `FpFourierSwitching.GenAndL1`

Concrete `p = 3, n = 2` witnesses for generalized `AND`, generalized parity `∑ xᵢ = 0`,
exact `L₁` Fourier mass, `R_q`-expected `L₁` shrinkage, the sharp `q = 1 / (p - 1)` threshold,
and the top-degree `L₂` Fourier tail `(p - 1) / p²`.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.FpFourierSwitching.GenAndL1

open Finset Cslib.Circuits.Boolean.FpFourierSwitching

/-- Pointwise evaluation of `genNonzeroAnd` and `genParityZero` on `(ZMod 3)²`. -/
example :
    genNonzeroAnd 3 2 ![1, 2] = 1 ∧
    genNonzeroAnd 3 2 ![0, 2] = 0 ∧
    genParityZero 3 2 ![1, 2] = 1 ∧
    genParityZero 3 2 ![1, 1] = 0 := by
  have h1 : ∀ i : Fin 2, (![(1 : ZMod 3), 2] i) ≠ (0 : Fin 2 → ZMod 3) i := by decide
  have h2 : ¬ ∀ i : Fin 2, (![(0 : ZMod 3), 2] i) ≠ (0 : Fin 2 → ZMod 3) i := by decide
  have h3 : (∑ i : Fin 2, ![(1 : ZMod 3), 2] i) = 0 := by decide
  have h4 : (∑ i : Fin 2, ![(1 : ZMod 3), 1] i) ≠ 0 := by decide
  exact ⟨by rw [genNonzeroAnd, genAnd]; exact ite_eq_left_iff.2 fun h => absurd h1 h,
    by rw [genNonzeroAnd, genAnd]; simp only [h2, ↓reduceIte],
    by simp only [genParityZero, h3, ↓reduceIte],
    by simp only [genParityZero, h4, ↓reduceIte]⟩

/-- Exact total `L₁` mass `(4 / 3)² = 16 / 9` and level-`1` `L₁` mass `2 * (2 / 3)² = 8 / 9`
for `genNonzeroAnd 3 2`. -/
example :
    fpFourierL1 (genNonzeroAnd 3 2) = 16 / 9 ∧
    fpFourierLevelL1 (genNonzeroAnd 3 2) 1 = 8 / 9 := by
  refine ⟨?_, ?_⟩
  · rw [fpFourierL1_genAnd]; norm_num
  · rw [fpFourierLevelL1_genAnd]; norm_num

/-- Exact `R_{1/4}`-expected `L₁` mass `((2 * 5 / 4) / 3)² = 25 / 36 < 1` at `p = 3, n = 2`,
together with both directions of the `q = 1 / 2` phase transition (`1/4 < 1/2` decays, `3/4` does
not decay). -/
example :
    (∑ J : Finset (Fin 2), ∑ z : Fin 2 → ZMod 3,
      fpRestrictWeight 3 2 (1 / 4) J *
        fpFourierL1 (fun x => genAnd 3 2 0 (J.piecewise x z))) = 25 / 36 ∧
    ((3 : ℝ) - 1) * (1 + 1 / 4) / 3 < 1 ∧
    ¬ (((3 : ℝ) - 1) * (1 + 3 / 4) / 3 < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [expect_fpFourierL1_restrict_genAnd]; norm_num
  · exact (fp_l1_phase_transition (p := 3) (by decide)).1 (by norm_num)
  · exact (fp_l1_phase_transition (p := 3) (by decide)).not.1 (by norm_num)

/-- Exact top-degree `L₂` Fourier tail `W^{≥2}[genParityZero 3 2] = 2 / 9`. -/
example : fpFourierTail (genParityZero 3 2) 2 = 2 / 9 := by
  rw [fpFourierTail_genParityZero (by decide)]
  norm_num

end CslibFrontierTests.Computability.Circuit.Boolean.FpFourierSwitching.GenAndL1
