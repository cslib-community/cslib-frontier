/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.ColumnSupportMatrix
import Mathlib.Tactic.NormNum

/-!
# Tests for Uniform Column-Support Matrices

Concrete witness checks for column support matrix
bounds under a strict `module` import.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.ColumnSupportMatrix

open Cslib.Circuits.Linear.MatroidGirthLB

/-- `sum_choose_le_two_rpow_entropy` holds for small concrete parameters. -/
example :
    (∑ k ∈ Finset.range 1, (Nat.choose 4 k : ℝ)) ≤
      (2 : ℝ) ^ ((4 : ℝ) * binaryEntropy (1 / 4)) := by
  have h_entropy : 0 < (1 : ℝ) / 4 := by norm_num
  have h_le : (1 : ℝ) / 4 ≤ 1 / 2 := by norm_num
  exact sum_choose_le_two_rpow_entropy h_entropy h_le (by norm_num)

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.ColumnSupportMatrix
