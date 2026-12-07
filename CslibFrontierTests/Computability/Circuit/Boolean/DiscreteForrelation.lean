/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DiscreteForrelation
import CslibFrontier.Computability.Circuit.Boolean.AC0
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for discrete Raz–Tal distribution and `AC⁰` indistinguishability

Concrete checks for `discreteRTProb_nonneg`, `sum_discreteRTProb`, and
`discreteRT_ac0_indistinguishable` in a non-trivial parameter regime where `rtAC0Bound / 2 < 1`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.DiscreteForrelation

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Cslib.Circuits.Boolean.Forrelation
open scoped BigOperators

/-- Probability normalization for `discreteRTProb 1`. -/
example (x : BitString (2 * 2 ^ 1)) :
    0 ≤ discreteRTProb 1 x ∧ (∑ y : BitString (2 * 2 ^ 1), discreteRTProb 1 y = 1) :=
  ⟨discreteRTProb_nonneg 1 x, sum_discreteRTProb 1⟩

/-- Non-trivial parameter regime check of `discreteRT_ac0_indistinguishable` at
`n = 120, d = 1, S = 1, s = 240`, where `rtAC0Bound 120 1 1 240 / 2 < 1` (strictly tighter than
the trivial probability-difference bound `1`). -/
example :
    let C : Circuit Unbounded.signature (2 * 2 ^ 120) 1 := constCircuit (.id _) false
    |(∑ x : BitString (2 * 2 ^ 120),
        discreteRTProb 120 x * bitVal ℝ (C.eval Unbounded.interpretation x 0)) -
      (𝔼 x : BitString (2 * 2 ^ 120), bitVal ℝ (C.eval Unbounded.interpretation x 0))| ≤
      rtAC0Bound 120 1 1 240 / 2 ∧
    rtAC0Bound 120 1 1 240 / 2 < 1 := by
  intro C
  have hℓ2 : 2 ≤ (2 * 2 ^ 120) / (16 * 240 + 1) ^ (1 + 1) := by norm_num
  refine ⟨discreteRT_ac0_indistinguishable (by norm_num) C (depth_constCircuit_le false)
    (size_constCircuit false).le (by norm_num) hℓ2, ?_⟩
  rw [rtAC0Bound]
  have heps0 : 0 ≤ rtEps 120 := by
    rw [rtEps, Real.log_pow]
    have : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    positivity
  have heps : rtEps 120 ≤ 1 / 7000 := by
    rw [rtEps, one_div]
    refine inv_anti₀ (by norm_num) ?_
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 120) = (2 : ℝ) ^ 60 := by
    rw [show (2 : ℝ) ^ 120 = ((2 : ℝ) ^ 60) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hac0 : Unbounded.ac0L1TwoBound (2 * 2 ^ 120) (1 + 1) (1 + 2) 240 ≤
      8 * (3841 : ℝ) ^ 4 * (240 ^ 2 + 12) := by
    refine (Unbounded.ac0L1TwoBound_le_simplified hℓ2).trans_eq ?_
    push_cast
    ring
  have hac0_nn : 0 ≤ Unbounded.ac0L1TwoBound (2 * 2 ^ 120) (1 + 1) (1 + 2) 240 := by
    rw [Unbounded.ac0L1TwoBound]
    positivity
  have hterm1 : (4 * rtEps 120 / Real.sqrt ((2 : ℝ) ^ 120)) *
      Unbounded.ac0L1TwoBound (2 * 2 ^ 120) (1 + 1) (1 + 2) 240 < 1 := by
    rw [hsqrt]
    calc (4 * rtEps 120 / (2 : ℝ) ^ 60) *
          Unbounded.ac0L1TwoBound (2 * 2 ^ 120) (1 + 1) (1 + 2) 240
        ≤ (4 * (1 / 7000) / (2 : ℝ) ^ 60) * (8 * (3841 : ℝ) ^ 4 * (240 ^ 2 + 12)) := by
          gcongr
      _ < 1 := by norm_num
  have hterm2 : 128 / (2 : ℝ) ^ 120 < 1 / 4 := by norm_num
  have hterm3 : 8 * ((rtSteps 120 : ℝ) + 1) * (2 : ℝ) ^ 120 / ((2 : ℝ) ^ 120) ^ 14 < 1 / 4 := by
    have hst : (rtSteps 120 : ℝ) = ((2 : ℝ) ^ 120) ^ 11 := by
      simp only [rtSteps, Nat.cast_pow, Nat.cast_ofNat]
    rw [hst]
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ 120) ^ 11 := by norm_num
    have hnum : 8 * (((2 : ℝ) ^ 120) ^ 11 + 1) * (2 : ℝ) ^ 120 ≤
        16 * ((2 : ℝ) ^ 120) ^ 12 := by
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 120 by positivity]
    calc 8 * (((2 : ℝ) ^ 120) ^ 11 + 1) * (2 : ℝ) ^ 120 / ((2 : ℝ) ^ 120) ^ 14
        ≤ 16 * ((2 : ℝ) ^ 120) ^ 12 / ((2 : ℝ) ^ 120) ^ 14 := by gcongr
      _ = 16 / ((2 : ℝ) ^ 120) ^ 2 := by ring
      _ < 1 / 4 := by norm_num
  linarith

end CslibFrontierTests.Computability.Circuit.Boolean.DiscreteForrelation
