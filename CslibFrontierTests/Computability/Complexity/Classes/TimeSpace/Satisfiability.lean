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

/-- Arora and Barak, Theorem 5.13: `SAT ∉ TISP(n ^ 1.1, n ^ 0.1)`. -/
example : SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ (1.1 : ℝ)⌋₊)
    (fun n => ⌊(n : ℝ) ^ (0.1 : ℝ)⌋₊) :=
  SAT_notMem_TISP_rpow (by norm_num) (by norm_num) (by norm_num)

/-- Time exponent `1.4`, close to `√2`, with space exponent `0.01`. -/
example : SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ (1.4 : ℝ)⌋₊)
    (fun n => ⌊(n : ℝ) ^ (0.01 : ℝ)⌋₊) :=
  SAT_notMem_TISP_rpow (by norm_num) (by norm_num) (by norm_num)

/-- `3SAT` is not decided in linear time and constant work space at once. -/
example : ThreeSAT ∉ TISP encCNF id fun _ => 1 :=
  ThreeSAT_notMem_TISP (p := 1) (r := 0) (q := 1) (C := 1) (fun n => by simp) (fun n => by simp)
    (by decide) (by decide) (by decide)

/-- A time exponent below one: `3SAT` is not decided in square-root time and space. -/
example : ThreeSAT ∉ TISP encCNF Nat.sqrt Nat.sqrt :=
  ThreeSAT_notMem_TISP (p := 1) (r := 1) (q := 2) (C := 1)
    (fun n => (Nat.sqrt_le' n).trans (by simp)) (fun n => (Nat.sqrt_le' n).trans (by simp))
    (by decide) (by decide) (by decide)

/-- `SAT` is outside time `n ^ 1.6`, past the `√2` bound, with some space `n ^ d`. -/
example : ∃ d : ℝ, 0 < d ∧ SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ (1.6 : ℝ)⌋₊)
    (fun n => ⌊(n : ℝ) ^ d⌋₊) := by
  have h : (2.2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact exists_SAT_notMem_TISP_rpow_of_lt_goldenRatio
    (show (1.6 : ℝ) < (1 + Real.sqrt 5) / 2 by linarith)

/-- Natural exponents, for `3SAT`: some `Q` rules out time `O(n ^ 1.5)` with space
`O(n ^ (1 / Q))`. -/
example : ∃ Q : ℕ, 0 < Q ∧ ∀ {t s : ℕ → ℕ} {Ct Cs : ℕ}, (∀ n, t n ^ 2 ≤ Ct * (n + 1) ^ 3) →
    (∀ n, s n ^ Q ≤ Cs * (n + 1)) → ThreeSAT ∉ TISP encCNF t s :=
  exists_notMem_TISP_of_mem_iff_satisfiable_of_sq_lt (L := ThreeSAT)
    (fun _ h => ⟨And.right, fun hs => ⟨h, hs⟩⟩) (p := 3) (q := 2) (by decide) (by decide)
    (by decide)
