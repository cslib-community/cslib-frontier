/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Fusion.Tree

namespace CslibFrontierTests.Computability.Circuit.Fusion.Tree

open Cslib Cslib.Circuits.Fusion

/-- Concrete test exercising OR-collapse depth and pair cover complexity on `n = 4`. -/
example : pairCoverComplexity {x : BitString 4 | ∃ i, x i = true}
    (fun i => {x : BitString 4 | x i = true}) = 0 := by
  exact pairCoverComplexity_or_eq_zero

example : relFusionDepth Communication.ExceedsAt
    {x : BitString 4 | ∃ i, x i = true} {y : BitString 4 | ∀ i, y i = false} =
    (Nat.clog 2 4 : ℕ∞) := by
  exact relFusionDepth_or_eq_clog (n := 4) (by decide)

end CslibFrontierTests.Computability.Circuit.Fusion.Tree
