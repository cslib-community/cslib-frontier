/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Security.CensorshipResistance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary counterexamples for Red–Blue censorship resistance

* **Pro-censor blue-loving node (§25.4.2, p. 642):** raw Eq. (25.9) ratio exceeds `T`, yet `t = 0`
  uniquely maximizes utility on `[0, T]`.
* **Counterexamples to the p. 643 homogeneity-only equality claim:** `r_i ≠ r_s` with `t_d = t_s`
  both clamped at `0` (`r_c = 3/4`) and both strictly positive at `T / 2` (`u_c = 0`, `r_s = 1/2`),
  contrasted with `r_s = r_c = 1` giving `t_s = 0 < T / 2 = t_d`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.CensorshipResistance

open Cslib.GameTheory

-- Pro-censor blue-loving node: raw unconstrained fraction > T, yet `t = 0` uniquely maximizes.
example :
    let T : ℝ := 10
    let r_i : ℝ := 1 / 5
    let r_s : ℝ := 1 / 2
    let r_c : ℝ := 0
    let uS := redBlueUtility r_i r_s (1 - r_s)
    let uC := redBlueUtility r_i r_c (1 - r_c)
    uS < uC ∧
    T < (T / 2) * ((2 * uC - uS) / (uC - uS)) ∧
    randomDefenseBudget T r_i r_s r_c = 0 ∧
    (∀ t ∈ Set.Icc 0 T,
      IsMaxOn (censorshipUtility (linearSurvival T) T r_i r_s r_c) (Set.Icc 0 T) t → t = 0) := by
  intro T r_i r_s r_c uS uC
  have huS : uS = 91 / 100 := by
    simp only [uS]; rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num [r_i, r_s]
  have huC : uC = 24 / 25 := by
    simp only [uC]; rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num [r_i, r_c]
  have hbudget : randomDefenseBudget T r_i r_s r_c = 0 := by
    simp only [randomDefenseBudget, linearDefenseBudget]
    change (if 2 * uC < uS then _ else 0) = 0
    rw [huS, huC]
    norm_num
  refine ⟨by rw [huS, huC]; norm_num, by rw [huS, huC]; norm_num [T], hbudget,
    fun t ht hmax => ?_⟩
  rw [eq_linearDefenseBudget_of_isMaxOn (by norm_num [T])
    (by change 0 ≤ uC; rw [huC]; norm_num)
    (Or.inr (by change 0 < uC; rw [huC]; norm_num)) ht hmax]
  exact hbudget

-- Boundary counterexamples to homogeneity-only equality: clamped at 0, and `u_c = 0` at `T / 2`.
example :
    randomDefenseBudget 10 (1 / 2) (1 / 4) (3 / 4) = 0 ∧
    discretionaryDefenseBudget 10 (1 / 2) (3 / 4) = 0 ∧
    randomDefenseBudget 10 0 (1 / 2) 1 = 5 ∧
    discretionaryDefenseBudget 10 0 1 = 5 ∧
    randomDefenseBudget 10 0 1 1 = 0 ∧
    randomDefenseBudget 10 0 1 1 < discretionaryDefenseBudget 10 0 1 := by
  have huC1 : redBlueUtility (1 / 2) (3 / 4) (1 - 3 / 4) = 15 / 16 := by
    rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num
  have huS1 : redBlueUtility (1 / 2) (1 / 4) (1 - 1 / 4) = 15 / 16 := by
    rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num
  have huC2 : redBlueUtility 0 1 (1 - 1) = 0 := by
    rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num
  have huS2 : redBlueUtility 0 (1 / 2) (1 - 1 / 2) = 3 / 4 := by
    rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num
  refine ⟨by simp only [randomDefenseBudget, linearDefenseBudget, huC1, huS1]; norm_num,
    by simp only [discretionaryDefenseBudget, linearDefenseBudget, redBlueUtility_self, huC1]
       norm_num,
    by simp only [randomDefenseBudget, linearDefenseBudget, huC2, huS2]; norm_num,
    by simp only [discretionaryDefenseBudget, linearDefenseBudget, redBlueUtility_self, huC2]
       norm_num,
    by simp only [randomDefenseBudget, linearDefenseBudget, huC2]; norm_num, ?_⟩
  rw [randomDefenseBudget_lt_discretionaryDefenseBudget_iff (by norm_num) le_rfl (by norm_num)
    zero_le_one le_rfl zero_le_one le_rfl, huC2]
  exact ⟨by norm_num, by norm_num, Or.inr rfl⟩

end CslibFrontierTests.GameTheory.CensorshipResistance
