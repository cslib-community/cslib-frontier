/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SaksZhou.DecisionSpace
import CslibFrontier.Foundations.Data.Nat.WeightedIndex
import CslibFrontier.Probability.SaksZhou
import CslibFrontier.Probability.SaksZhou.Sweep
meta import CslibFrontier.Probability.SaksZhou.Nisan
meta import CslibFrontier.Probability.SaksZhou.Sweep
meta import Mathlib.Data.Fin.VecNotation

/-!
# Concrete boundary tests for Saks–Zhou rounding, sweeps, and Nisan replay

Checks `snap` rounding boundaries, `snapCount`, `IsDyadicSubstochastic` (holding on `1/2`, failing
on `1/3`), `scanWeightedRow`, `sweepUpdate`, and compiled `nisanSnapCounts`.
-/

set_option linter.hashCommand false
set_option linter.privateModule false

namespace CslibFrontierTests.SaksZhou

open Cslib.Probability.SaksZhou

-- At precision `d = 1`, shift `0` keeps `1/2`, while shift `1` rounds it down to `0`.
example : snap 1 (1 / 2) 0 = 1 / 2 ∧ snap 1 (1 / 2) 1 = 0 ∧
    snap 1 (3 / 4) 0 = 1 / 2 ∧ snap 1 (3 / 4) 1 = 1 / 2 := by
  simp only [snap_def]; norm_num

example : (snapCount 4 4 16 1, snapCount 4 5 16 1, snapCount 4 0 16 3) = (0, 1, 0) := by decide

-- `1/2` is dyadic substochastic at precision 1; `1/3` is not.
example : IsDyadicSubstochastic 1 (!![1 / 2] : Matrix (Fin 1) (Fin 1) ℝ) where
  nonneg i j := by fin_cases i; fin_cases j; norm_num
  sum_le_one i := by fin_cases i; norm_num
  dyadic i j := by fin_cases i; fin_cases j; exact ⟨1, by norm_num⟩

example : ¬ IsDyadicSubstochastic 1 (!![1 / 3] : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro h
  obtain ⟨k, hk⟩ := h.dyadic 0 0
  have hk' : (2 : ℝ) = 3 * k := by
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] at hk
    field_simp at hk; linarith
  have : (2 : ℕ) = 3 * k := by exact_mod_cast hk'
  omega

-- Empty intervals skipped, boundary labels advance, overflow enters sink.
example : [0, 2, 3, 4, 5].map (Cslib.scanWeightedRow 4 (fun i => [0, 3, 0, 2][i]?.getD 0)) =
    [1, 1, 3, 3, 4] := by decide

example :
    let next := fun q : SweepState =>
      sweepUpdate 1 2 1 0 0 (fun x _ => x) q (if q.current = 0 ∧ q.j = 0 then 1 else 0)
    (next^[2 * ((1 + 2) * 2 + 1)] (sweepStart 1 0)).hits = 1 := by decide

-- Compiled Nisan snap counts: two zero shifts keep 1 while two unit shifts clip it to 0.
/-- info: (1, 0) -/
#guard_msgs in
#eval
  let base : Matrix (Fin 1) (Fin 1) ℕ := !![1]
  let estimate := nisanSnapCounts (Equiv.refl _) 1 1 0 Fin.elim0 base 2
  (estimate (fun _ => 0) 0 0, estimate (fun _ => 1) 0 0)

end CslibFrontierTests.SaksZhou
