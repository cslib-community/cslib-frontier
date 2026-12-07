/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.QueryComplexity.AndOrTree.Reluctant
import CslibFrontier.Computability.QueryComplexity.AndOrTree.SaksWigderson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Client tests for Saks–Wigderson and Santha lower bounds on NAND and AND–OR trees

Concrete small-depth checks for the Saks–Wigderson recurrence (`d = 0, 1, 2`), reluctant lifting
and simulation identities, tight upper/lower sandwich verification against Snir's directional
algorithm on both `nandTree` and `andOrTree`, and Santha bounded-error checks including the
`ε = 1 / 2` boundary.
-/

open scoped BigOperators
open Cslib.QueryComplexity Cslib.QueryComplexity.NandTree

example : swCost₀ 0 = 1 ∧ swCost₁ 0 = 1 := by simp
example : swCost₀ 1 = 2 ∧ swCost₁ 1 = 3 / 2 := by norm_num
example : swCost₀ 2 = 3 ∧ swCost₁ 2 = 11 / 4 := by norm_num

-- Reluctant lifting preserves `nandTree` at depth `0` on concrete inputs and coins.
example (y r : (Fin 0 → Bool) → Bool) :
    nandTree 1 (liftInput y r) = nandTree 0 y :=
  nandTree_liftInput y r

-- Lazy simulation evaluates identically to the original tree on lifted inputs.
example (A : Cslib.DecisionTree (Fin 1 → Bool) Bool) (y r : (Fin 0 → Bool) → Bool) :
    (simTree A r).eval y = A.eval (liftInput y r) :=
  eval_simTree A y r

-- One-step weighted-cost contraction for `a = 1, b = 1` at depth `0`.
example (A : Cslib.DecisionTree (Fin 1 → Bool) Bool) (y : (Fin 0 → Bool) → Bool) :
    (𝔼 r, weightedCost (2 * 1) (1 + 1 / 2) (simTree A r) y) ≤
      𝔼 r, weightedCost 1 1 A (liftInput y r) :=
  expect_weightedCost_simTree_le zero_le_one zero_le_one A y

-- Tight sandwich against Snir's directional algorithm for every depth `d`.
example (d : ℕ) :
    directionalRate ^ d ≤ zeroErrorComplexity (nandTree d) ∧
    zeroErrorComplexity (nandTree d) ≤ (directionalRate - 1 / 2) * directionalRate ^ d :=
  ⟨directionalRate_pow_le_zeroErrorComplexity_nandTree d,
    zeroErrorComplexity_nandTree_le_rate d⟩

-- Tight sandwich on `andOrTree k` (`T_{2,k}` on `4 ^ k` leaves) and `orAndTree k`.
example (k : ℕ) :
    ((4 : ℝ) ^ k) ^ Real.logb 2 directionalRate ≤ zeroErrorComplexity (andOrTree k) ∧
    zeroErrorComplexity (andOrTree k) ≤
      (directionalRate - 1 / 2) * ((4 : ℝ) ^ k) ^ Real.logb 2 directionalRate :=
  ⟨rpow_logb_directionalRate_le_zeroErrorComplexity_andOrTree k,
    zeroErrorComplexity_andOrTree_le_rpow_rate k⟩

example (k : ℕ) :
    directionalRate ^ (2 * k) ≤ zeroErrorComplexity (orAndTree k) :=
  directionalRate_pow_le_zeroErrorComplexity_orAndTree k

-- Concrete `1 / 3`-error Monte Carlo bounds via Santha's theorem.
example (d : ℕ) :
    (1 / 3 : ℝ) * ((2 : ℝ) ^ d) ^ Real.logb 2 directionalRate ≤
      (randomizedComplexity (1 / 3 : NNReal) (nandTree d) : ℝ) := by
  have h := one_sub_two_mul_rpow_le_randomizedComplexity_nandTree (1 / 3 : NNReal) d
  have hcoe : ((1 / 3 : NNReal) : ℝ) = 1 / 3 := by norm_num
  rw [hcoe] at h
  linarith

example (k : ℕ) :
    (1 / 3 : ℝ) * ((4 : ℝ) ^ k) ^ Real.logb 2 directionalRate ≤
      (randomizedComplexity (1 / 3 : NNReal) (andOrTree k) : ℝ) := by
  have h := one_sub_two_mul_rpow_le_randomizedComplexity_andOrTree (1 / 3 : NNReal) k
  have hcoe : ((1 / 3 : NNReal) : ℝ) = 1 / 3 := by norm_num
  rw [hcoe] at h
  linarith

-- Boundary case `ε = 1 / 2`: the `(1 - 2 * ε)` prefactor vanishes cleanly.
example (d : ℕ) :
    (0 : ℝ) ≤ (randomizedComplexity (1 / 2 : NNReal) (nandTree d) : ℝ) := by
  have h := one_sub_two_mul_directionalRate_pow_le_randomizedComplexity_nandTree (1 / 2 : NNReal) d
  have hcoe : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [hcoe] at h
  linarith
