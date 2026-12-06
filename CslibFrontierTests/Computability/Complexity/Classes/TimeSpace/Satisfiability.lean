/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Satisfiability

set_option linter.privateModule false

open Cslib.Complexity

/-- The floor of `n ^ (p / 10)` has a tenth power of at most `(n + 1) ^ p`. -/
private theorem floor_rpow_pow_le (p n : ℕ) :
    ⌊(n : ℝ) ^ ((p : ℝ) / 10)⌋₊ ^ 10 ≤ 1 * (n + 1) ^ p := by
  have h : (⌊(n : ℝ) ^ ((p : ℝ) / 10)⌋₊ : ℝ) ^ 10 ≤ (n : ℝ) ^ p := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 10).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_natCast (n : ℝ) p]
    congr 1
    push_cast
    ring
  rw [one_mul]
  exact (show ⌊(n : ℝ) ^ ((p : ℝ) / 10)⌋₊ ^ 10 ≤ n ^ p by exact_mod_cast h).trans
    (Nat.pow_le_pow_left (Nat.le_succ n) p)

/-- Arora and Barak, Theorem 5.13: `SAT ∉ TISP(n ^ 1.1, n ^ 0.1)`. -/
example : SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ (1.1 : ℝ)⌋₊)
    (fun n => ⌊(n : ℝ) ^ (0.1 : ℝ)⌋₊) := by
  rw [show (1.1 : ℝ) = ((11 : ℕ) : ℝ) / 10 by norm_num,
    show (0.1 : ℝ) = ((1 : ℕ) : ℝ) / 10 by norm_num]
  exact not_SAT_mem_TISP (p := 11) (q := 10) (r := 1) (by decide) (by decide) (by decide)
    (floor_rpow_pow_le 11) fun n => floor_rpow_pow_le 1 n

/-- `3SAT` is not decided in linear time and constant work space at once. -/
example : ThreeSAT ∉ TISP encCNF id fun _ => 1 :=
  not_ThreeSAT_mem_TISP (p := 1) (q := 1) (r := 0) (Ct := 1) (Cs := 1) (by decide) (by decide)
    (by decide) (fun n => by simp) fun n => by simp

/-- The `n ^ (√2 - ε)` time–space lower bound for `SAT`, for every `ε > 0`. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ (Real.sqrt 2 - ε)⌋₊)
      (fun n => ⌊(n : ℝ) ^ d⌋₊) :=
  exists_not_SAT_mem_TISP_rpow (sub_lt_self _ hε)

/-- The `n ^ (√2 - ε)` time–space lower bound for `3SAT`. -/
example : ∃ d : ℝ, 0 < d ∧ ThreeSAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ (1.4 : ℝ)⌋₊)
    (fun n => ⌊(n : ℝ) ^ d⌋₊) :=
  exists_not_ThreeSAT_mem_TISP_rpow (Real.lt_sqrt_of_sq_lt (by norm_num))
