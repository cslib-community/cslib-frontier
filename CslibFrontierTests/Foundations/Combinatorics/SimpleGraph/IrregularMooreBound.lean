/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IrregularMooreBound
import Mathlib.Tactic.NormNum

/-!
# Ordinary-Import Boundary Tests for `SimpleGraph.mooreBound`

Verifies exact values of `SimpleGraph.mooreBound` at classical odd- and even-girth Moore graph
parameters (cycles at `d = 2`, the Petersen graph at `(3, 5)`, and the Heawood graph at `(3, 6)`).
-/

set_option linter.privateModule false

open SimpleGraph Finset

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.IrregularMooreBound

/-- Odd and even cycles (`d = 2`), Petersen graph (`d = 3, g = 5, n₀ = 10`), and Heawood graph
(`d = 3, g = 6, n₀ = 14`). -/
example :
    mooreBound 2 5 = 5 ∧
      mooreBound 2 6 = 6 ∧
      mooreBound 3 5 = 10 ∧
      mooreBound 3 6 = 14 := by
  simp [mooreBound, sum_range_succ]
  norm_num

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.IrregularMooreBound
