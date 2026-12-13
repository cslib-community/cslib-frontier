/-
Copyright (c) 2026 Samuel Schlesinger, vvauted. All rights reserved.
Copyright (c) 2026 vhalan anandarajah, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, vvauted, vhalan anandarajah, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.Data.Nat.InverseAckermann
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Foundations.Data.Nat.LogStar
import CslibFrontier.Foundations.Data.Nat.ProgressionFreeAddress
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith

set_option linter.privateModule false

/-! Values and boundary regimes of `Nat.ackermann`, `Nat.inverseAckermann`, and
`Nat.inverseAckermannTwo`. -/

namespace CslibFrontierTests.InverseAckermann

open Nat

example : ackermann 0 5 = 6 ∧ ackermann 1 0 = 1 ∧ ackermann 1 4 = 9 ∧ ackermann 2 1 = 7 := by
  decide

example : ackermann 3 1 = 2047 := ackermann_three_one

-- Small single-parameter values via structural recursion and `decide`.
example :
    inverseAckermann 0 = 1 ∧
      inverseAckermann 1 = 1 ∧
      inverseAckermann 3 = 1 ∧
      inverseAckermann 4 = 2 ∧
      inverseAckermann 63 = 2 := by
  decide

-- Exact jump from `2` to `3` at `n = 64` (`Nat.log 2 64 + 1 = 7 = ackermann 2 1`).
example : inverseAckermann 64 = 3 := by
  refine le_antisymm ?_ ?_
  · rw [inverseAckermann_le_iff (by decide : 1 ≤ 3), ackermann_three_one]
    decide
  · by_contra h
    have hle : inverseAckermann 64 ≤ 2 := by omega
    have h2 : ackermann 2 1 = 7 := by decide
    rw [inverseAckermann_le_iff (by decide : 1 ≤ 2), h2] at hle
    have hlog : Nat.log 2 64 = 6 := by decide
    omega

-- Two-parameter regimes at `(m, n)`: dense linear collapse (`= 1`) and intermediate (`= 2`, `= 3`).
example :
    inverseAckermannTwo 100 16 = 1 ∧
      inverseAckermannTwo 384 64 = 1 := by
  decide

example : inverseAckermannTwo 256 64 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [inverseAckermannTwo, inverseAckermannAt_le_iff (by decide : 1 ≤ 2),
      max_eq_right (by decide : 1 ≤ 256 / 64 + 1), ackermann_two]
    decide
  · by_contra h
    have hle : inverseAckermannTwo 256 64 ≤ 1 := by omega
    rw [inverseAckermannTwo, inverseAckermannAt_le_iff (Nat.le_refl 1),
      max_eq_right (by decide : 1 ≤ 256 / 64 + 1), ackermann_one] at hle
    have hlog : Nat.log 2 64 = 6 := by decide
    have hdiv : 256 / 64 = 4 := by decide
    omega

example : inverseAckermannTwo 0 64 = 3 := by
  rw [inverseAckermannTwo_of_lt (by decide)]
  refine le_antisymm ?_ ?_
  · rw [inverseAckermann_le_iff (by decide : 1 ≤ 3), ackermann_three_one]
    decide
  · by_contra h
    have hle : inverseAckermann 64 ≤ 2 := by omega
    have h2 : ackermann 2 1 = 7 := by decide
    rw [inverseAckermann_le_iff (by decide : 1 ≤ 2), h2] at hle
    have hlog : Nat.log 2 64 = 6 := by decide
    omega

-- Practical universe sizes below `2 ^ 2046` never exceed `3`.
example : inverseAckermann 1024 ≤ 3 := by
  rw [inverseAckermann_le_iff (by decide : 1 ≤ 3), ackermann_three_one]
  decide

end CslibFrontierTests.InverseAckermann

/-! ## Consolidated tests from `Data/Nat/Choose/Geometric.lean` -/

namespace CslibFrontierTests.Data.Nat.Choose.Geometric

/-!
Concrete controls for the geometric binomial-tail budget. These include a positive radius, a
nonintegral real exponent, zero input/radius, and cases where an omitted premise would fail.
-/

open Finset Cslib

-- The accepted budget is 40 ≤ 64, the radius is one, and the tail counts 65 subsets:
-- one empty subset and 64 singletons. Odd input size and B = 2 exercise both real division
-- and the natural rounded consumer bound; N = 0 and 4 * 15 / 64 = 0 exercise zero radius.
example :
    (∑ j ∈ range (4 * 16 / 64 + 1), ((4 * 16).choose j : ℝ)) = 65 ∧
    (∑ j ∈ range (4 * 16 / 64 + 1), ((4 * 16).choose j : ℝ)) ≤ (2 : ℝ) ^ (16 : ℕ) ∧
    (∑ j ∈ range (4 * 33 / 128 + 1), ((4 * 33).choose j : ℝ)) ≤ (2 : ℝ) ^ (33 / 2 : ℝ) ∧
    (∑ j ∈ range (4 * 33 / 128 + 1), (4 * 33).choose j) ≤ 2 ^ 17 ∧
    (∑ j ∈ range (4 * 0 / 64 + 1), ((4 * 0).choose j : ℝ)) ≤ 1 ∧
    (∑ j ∈ range (4 * 15 / 64 + 1), ((4 * 15).choose j : ℝ)) = 1 ∧
    (∑ j ∈ range (4 * 15 / 64 + 1), (4 * 15).choose j) ≤ 2 ^ 16 := by
  refine ⟨by norm_num [sum_range_succ], ?_,
    sum_choose_le_two_rpow_div (C := 4) (Γ := 4) (M := 128) (B := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) 33,
    sum_choose_le_two_pow_div_add_one (C := 4) (Γ := 4) (M := 128) (B := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) 33,
    (sum_choose_le_two_rpow_div (C := 4) (Γ := 4) (M := 64) (B := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) 0).trans (by norm_num),
    by norm_num,
    sum_choose_le_two_pow_div_add_one (C := 4) (Γ := 4) (M := 64) (B := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) 15⟩
  simpa using sum_choose_le_two_rpow_div (C := 4) (Γ := 4) (M := 64) (B := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) 16

-- M ≥ Γ alone is insufficient (tail 5 > 2^(1/1)), and positivity of B matters even when the
-- multiplied budget test itself holds.
example :
    ¬ (1 * 4 * Nat.clog 2 (4 * 4 * 4) ≤ 4) ∧
    ¬ ((∑ j ∈ range (4 * 1 / 4 + 1), ((4 * 1).choose j : ℝ)) ≤ (2 : ℝ) ^ (1 / 1 : ℝ)) ∧
    0 * 4 * Nat.clog 2 (4 * 4 * 64) ≤ 64 ∧
    ¬ ((∑ j ∈ range (4 * 16 / 64 + 1), ((4 * 16).choose j : ℝ)) ≤ (2 : ℝ) ^ (16 / 0 : ℝ)) := by
  refine ⟨by decide, by norm_num [sum_range_succ], by decide, by norm_num [sum_range_succ]⟩

end CslibFrontierTests.Data.Nat.Choose.Geometric

/-! ## Consolidated tests from `Data/Nat/LogStar.lean` -/

/-! Values of the tower of twos and the iterated logarithm at the tower boundaries. -/

namespace CslibFrontierTests.LogStar

open Nat

example : twoTower 4 = 65536 := by decide

-- The structural tower agrees with Mathlib's `hyperoperation 4 2`, which `decide` cannot evaluate.
example : hyperoperation 4 2 3 = 16 := by
  rw [← twoTower_eq_hyperoperation]
  decide

-- `log* n` is the least `k` with `n ≤ 2 ↑↑ k`, so it steps up just after each tower.
example : logStar 0 = 0 ∧ logStar 1 = 0 ∧ logStar 2 = 1 ∧ logStar 3 = 2 ∧ logStar 4 = 2 := by
  decide
example : logStar 5 = 3 ∧ logStar 16 = 3 ∧ logStar 17 = 4 := by decide
example : logStar 65536 = 4 ∧ logStar 65537 = 5 := by decide

-- Beyond the reach of evaluation, `log*` just above a huge tower.
example : logStar (twoTower 6 + 1) = 7 := by
  rw [logStar_twoTower_add_one]

-- The recursion through `⌈log₂ ·⌉`.
example : logStar 1000 = logStar 10 + 1 := by
  rw [logStar_of_two_le (by decide)]
  decide

-- Three exponentials from `3` stay below the tower of height `3 + log* 3 = 5`.
example : (2 ^ ·)^[3] 3 ≤ twoTower 5 := by
  have h := iterate_two_pow_le_twoTower 3 3
  rwa [show logStar 3 = 2 by decide] at h

end CslibFrontierTests.LogStar

/-! ## Consolidated tests from `Data/Nat/ProgressionFreeAddress.lean` -/

namespace CslibFrontierTests.Data.Nat.ProgressionFreeAddress

open Cslib.ProgressionFreeAddress

example : encode 2 ![1, 0] = 17 := by decide
example : encode 2 ![0, 1] = 20 := by decide
example : encodeBlocks (m := 2) (w := 2) 2 ![0, 1, 1, 0] 1 = 17 := by decide

example : encode 2 ![1, 0] < 48 := by
  exact encode_bound _ (by decide)

example (x y : Fin 2 → ℕ) (hx : ∀ i, x i < 2) (hy : ∀ i, y i < 2)
    (h : encode 2 x + encode 2 y = 34) : x 0 = 1 ∧ y 1 = 0 := by
  have hmid : encode 2 x + encode 2 y = encode 2 ![1, 0] + encode 2 ![1, 0] := h
  obtain ⟨rfl, rfl⟩ := encode_midpoint hx hy (by decide) hmid
  decide

example (x : Fin (2 * 2) → ℕ) (hx : ∀ i, x i < 2)
    (h : encodeBlocks (m := 2) (w := 2) 2 x = ![20, 17]) : x 2 = 1 := by
  have heq : encodeBlocks (m := 2) (w := 2) 2 x =
      encodeBlocks (m := 2) (w := 2) 2 ![0, 1, 1, 0] :=
    h.trans (by decide)
  exact (congrFun (encodeBlocks_injOn hx (by decide) heq) 2).trans (by decide)

example : encode 0 (![] : Fin 0 → ℕ) = 0 := by decide
example : encode 1 ![0] = 0 := by decide
example : encode 1 ![2] % 2 ≠ Behrend.map 2 ![2] := by decide

end CslibFrontierTests.Data.Nat.ProgressionFreeAddress

/-! ## Consolidated tests from `Data/Nat/Quasipolynomial.lean` -/

/-!
# Tests for quasipolynomial bounds

`n ^ log₂ n` is quasipolynomially bounded, which no polynomial bounds, and `2 ^ n` is not.
-/

namespace CslibFrontierTests.Foundations.Data.Nat.Quasipolynomial

open Cslib Filter

/-- A function beyond every polynomial is quasipolynomially bounded. -/
example : QuasipolynomiallyBounded fun n => n ^ Nat.log 2 n :=
  .of_le_two_pow_log_succ (c := 1) (k := 2) fun n => by
    rw [one_mul, sq, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_succ _))

/-- An exponential function is not quasipolynomially bounded. -/
example : ¬ QuasipolynomiallyBounded fun n => 2 ^ n := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_le_two_pow_nthRoot (r := 2) two_pos)
  have hle := (Nat.pow_le_pow_iff_right one_lt_two).1 (hN (N + 2) (by omega))
  have hsq := (Nat.le_nthRoot_iff two_ne_zero).1 hle
  nlinarith

-- `Nat.log2_le_two_mul_log2_add_one` holds at the `k = 0` boundary as well as positive `k`.
example : Nat.log2 0 ≤ 2 * Nat.log2 0 + 1 ∧ Nat.log2 30 ≤ 2 * Nat.log2 6 + 1 :=
  ⟨Nat.log2_le_two_mul_log2_add_one (by decide : 0 ≤ 0 ^ 2),
    Nat.log2_le_two_mul_log2_add_one (by decide : 30 ≤ 6 ^ 2)⟩

end CslibFrontierTests.Foundations.Data.Nat.Quasipolynomial
