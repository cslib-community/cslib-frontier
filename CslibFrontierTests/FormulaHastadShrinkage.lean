/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (checked example of Håstad's one-variable simplification rule)

import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Simplification

set_option linter.privateModule false

open Cslib.BitString Cslib.Circuits.Formula.Hastad

-- Satisfying the left literal makes its negation on the right false.
example :
    simplifyRestrict (PartialAssignment.empty : PartialAssignment (Fin 1))
        (.and (.lit 0 false) (.lit 0 true)) = .const false := by
  rw [simplifyRestrict_and]
  simp [PartialAssignment.empty, single]
