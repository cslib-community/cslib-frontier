/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Separation

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.TimeSpace.Separation`
-/

open Cslib.Complexity Turing.MultiTapeTM

/-- Virtual-padding speedup at `k = 10`, `p = 6`, `r = 1`, `q = 5`, `a = 8`. -/
example {t s : ℕ → ℕ} {C : ℕ} (hN : NTIME encBits id ⊆ TISP encBits t s)
    (ht : ∀ m, t m ^ 5 ≤ C * (m + 1) ^ 6) (hs : ∀ m, s m ^ 5 ≤ C * (m + 1) ^ 1) :
    NTIME encBits (fun n => (n + 1) ^ 10) ⊆ SigmaTwoTIME encBits (fun n => (n + 1) ^ 8) :=
  NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP hN ht hs (by decide) (by decide)
    (by decide)

/-- Master rational-exponent tradeoff instantiated at `(p, r, q) = (6, 1, 5)`. -/
example {t s : ℕ → ℕ} {C : ℕ}
    (ht : ∀ m, t m ^ 5 ≤ C * (m + 1) ^ 6) (hs : ∀ m, s m ^ 5 ≤ C * (m + 1) ^ 1) :
    ¬ NTIME encBits id ⊆ TISP encBits t s :=
  NTIME_id_not_subset_TISP_of_mul_add_lt ht hs (by decide) (by decide) (by decide)

/-- Explicit real-exponent separation at `(α, β) = (1, 1/4)`. -/
example : ¬ NTIME encBits id ⊆
    TISP encBits (fun n => ⌊(n : ℝ) ^ (1 : ℝ)⌋₊) (fun n => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊) :=
  NTIME_id_not_subset_TISP_rpow (by norm_num) (by norm_num) (by norm_num)

/-- Arora–Barak §5.4 / Fortnow `(6/5, 1/5)` lower bound. -/
example : ¬ NTIME encBits id ⊆
    TISP encBits (fun n => ⌊(n : ℝ) ^ (6 / 5 : ℝ)⌋₊) (fun n => ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊) :=
  NTIME_id_not_subset_TISP_six_fifths

/-- Lipton–Viglas polynomial-space lower bound at `ε = 1 / 4`. -/
example : ∃ δ : ℝ, 0 < δ ∧
    ¬ NTIME encBits id ⊆
      TISP encBits (fun n => ⌊(n : ℝ) ^ (Real.sqrt 2 - 1 / 4)⌋₊) (fun n => ⌊(n : ℝ) ^ δ⌋₊) :=
  NTIME_id_not_subset_TISP_sqrt_two_sub (by norm_num)

/-- Lipton–Viglas polylogarithmic-space lower bound at `ε = 1 / 4`, `d = 3`. -/
example : ¬ NTIME encBits id ⊆
    TISP encBits (fun n => ⌊(n : ℝ) ^ (Real.sqrt 2 - 1 / 4)⌋₊)
      (fun n => (Nat.log2 n + 1) ^ 3) :=
  NTIME_id_not_subset_TISP_sqrt_two_sub_polylog (by norm_num) 3

/-- Polylogarithmic space lies inside `⌊n ^ δ⌋₊` space for `δ = 1 / 2`, `d = 2`. -/
example (t : ℕ → ℕ) :
    TISP encBits t (fun n => (Nat.log2 n + 1) ^ 2) ⊆
      TISP encBits t (fun n => ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊) :=
  TISP_polylog_subset_rpow (by norm_num) 2
