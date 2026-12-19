/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.Simplex.HirschLowerBound
import Mathlib.Tactic.NormNum

/-!
# Tests for the universal simplex pivot-rule superpolynomial lower bound

Exercises `CslibFrontier.Algorithms.Lean.Simplex.HirschLowerBound`:
1. Concrete unit-square `StandardLP` (`max x₀ + x₁` s.t. `0 ≤ x`, `I *ᵥ x ≤ 1`) over `ℚ`: both
   Bland's rule (`run`) and Dantzig's rule (`dantzigRun`) run out of fuel at `fuel = 1` and reach
   the optimal value `2` at `fuel = 2`;
2. Concrete non-vacuity checks for `universal_simplex_pivot_lower_bound`,
   `bland_superpolynomial_lower_bound`, and `dantzig_superpolynomial_lower_bound`, exhibiting an LP
   of size `n` where every sound pivoting rule (including Bland's and Dantzig's rules) runs out of
   fuel on `fuel = n ^ 3`.
-/

public section

namespace CslibFrontierTests.Algorithms.Lean.Simplex.HirschLowerBound

open Cslib.Algorithms.Lean.Simplex Dictionary Filter Matrix

/-- Unit-square LP `max x₀ + x₁` subject to `0 ≤ x`, `I₂ *ᵥ x ≤ (1, 1)` over `ℚ`. -/
@[expose] def squareLP : StandardLP where
  dim := 2
  ineqs := 2
  A := 1
  b := fun _ => 1
  c := fun _ => 1
  rhs_nonneg := fun _ => zero_le_one

/-- Whether a simplex run returned `.optimal` together with its objective constant. -/
@[expose] def optValue {ι K : Type*} : Outcome ι K → Option K
  | .optimal D => some D.objConst
  | .unbounded _ _ => none
  | .outOfFuel _ => none

/-- Bland's rule reaches optimum `2` on `squareLP` in `2` pivots and runs out of fuel at `1`. -/
theorem squareLP_bland :
    optValue (squareLP.dict.run 1) = none ∧ optValue (squareLP.dict.run 2) = some 2 := by
  decide +kernel

/-- Dantzig's rule reaches optimum `2` on `squareLP` in `2` pivots and runs out of fuel at `1`. -/
theorem squareLP_dantzig :
    optValue (squareLP.dict.dantzigRun 1) = none ∧
      optValue (squareLP.dict.dantzigRun 2) = some 2 := by
  decide +kernel

/-- Non-vacuity check for `universal_simplex_pivot_lower_bound`: there exists a bounded rational
`StandardLP` with `dim + ineqs = n ≥ 2`, `0 < b`, and `0 < objRange` on which every sound pivoting
rule runs out of fuel at `fuel = n ^ 3`. -/
theorem exists_cubic_barrier_all_sound_rules :
    ∃ (n : ℕ) (lp : StandardLP), 2 ≤ n ∧ lp.dim + lp.ineqs = n ∧ (∀ i, 0 < lp.b i) ∧
      0 < lp.objRange ∧
      ∀ (step : Dictionary (Fin (lp.dim + lp.ineqs)) ℚ → Step _) (_ : SoundPivotRule step),
        ∃ D_out, lp.dict.runWith step (n ^ 3) = .outOfFuel D_out := by
  obtain ⟨lp, hprops, -, -, hrule, -⟩ := universal_simplex_pivot_lower_bound
  obtain ⟨n, hn2, ⟨hsize, hb, -, hrg⟩, hstep⟩ :=
    ((eventually_ge_atTop 2).and (hprops.and (hrule (4 : ℕ)))).exists
  refine ⟨n, lp n, hn2, hsize, hb, hrg, fun step hs => ?_⟩
  have hlt : ((n ^ 3 : ℕ) : ℝ) < (n : ℝ) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
    exact pow_lt_pow_right₀ (by exact_mod_cast hn2) (by decide)
  exact (hstep step hs (n ^ 3)).2 hlt

/-- Non-vacuity checks for `bland_superpolynomial_lower_bound` and
`dantzig_superpolynomial_lower_bound`. -/
theorem exists_cubic_barrier_bland_and_dantzig :
    (∃ (n : ℕ) (lp : StandardLP), 2 ≤ n ∧ lp.dim + lp.ineqs = n ∧
      ∃ D_out, lp.dict.run (n ^ 3) = .outOfFuel D_out) ∧
    (∃ (n : ℕ) (lp : StandardLP), 2 ≤ n ∧ lp.dim + lp.ineqs = n ∧
      ∃ D_out, lp.dict.dantzigRun (n ^ 3) = .outOfFuel D_out) := by
  constructor
  · obtain ⟨lp, hprops, -, hrun⟩ := bland_superpolynomial_lower_bound
    obtain ⟨n, hn2, ⟨hsize, -⟩, hr⟩ :=
      ((eventually_ge_atTop 2).and (hprops.and (hrun (4 : ℕ)))).exists
    have hlt : ((n ^ 3 : ℕ) : ℝ) < (n : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
      exact pow_lt_pow_right₀ (by exact_mod_cast hn2) (by decide)
    exact ⟨n, lp n, hn2, hsize, (hr (n ^ 3)).2 hlt⟩
  · obtain ⟨lp, hprops, -, hrun⟩ := dantzig_superpolynomial_lower_bound
    obtain ⟨n, hn2, ⟨hsize, -⟩, hr⟩ :=
      ((eventually_ge_atTop 2).and (hprops.and (hrun (4 : ℕ)))).exists
    have hlt : ((n ^ 3 : ℕ) : ℝ) < (n : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
      exact pow_lt_pow_right₀ (by exact_mod_cast hn2) (by decide)
    exact ⟨n, lp n, hn2, hsize, (hr (n ^ 3)).2 hlt⟩

end CslibFrontierTests.Algorithms.Lean.Simplex.HirschLowerBound
