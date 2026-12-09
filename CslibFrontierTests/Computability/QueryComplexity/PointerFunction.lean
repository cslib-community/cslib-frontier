/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.QueryComplexity.PointerFunction
import Mathlib.Tactic.NormNum

/-!
# Tests for Pointer Function

Exercises `cellBits`, `pointerBits`, and concrete non-vacuous deterministic lower bounds,
certificate upper bounds, and asymptotic separation on `pointerFn`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.QueryComplexity.PointerFunction

open Cslib.QueryComplexity

example : cellBits 1 = 2 := rfl

example : pointerBits 1 = 4 := rfl

example : 2 ≤ Cslib.DecisionTree.complexity (pointerFn 1) :=
  le_complexity_pointerFn 1

example : 14 ≤ Cslib.DecisionTree.complexity (pointerFn 4) :=
  le_complexity_pointerFn 4

example : certificateComplexity (pointerFn 1) ≤ 8 :=
  certificateComplexity_pointerFn_le 1

example : ∃ m : ℕ, (certificateComplexity (pointerFn m) : ℝ) <
    (Cslib.DecisionTree.complexity (pointerFn m) : ℝ) ^ (3 / 4 : ℝ) :=
  exists_certificateComplexity_lt_complexity_rpow (by norm_num)

end CslibFrontierTests.Computability.QueryComplexity.PointerFunction
