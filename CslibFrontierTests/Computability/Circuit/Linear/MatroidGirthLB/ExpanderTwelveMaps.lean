/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.ExpanderTwelveMaps

/-!
# Tests for Expander Twelve Maps
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB

open Cslib.Circuits.Linear.MatroidGirthLB

/-- Test that exists_expander_matrix can be instantiated for h = 1. -/
example :
    ∃ (A : Matrix (Fin 1) (Fin 2) (ZMod 2)),
      (∀ r, hammingWeight (A r) ≤ 24) ∧
      (∀ c, hammingWeight (A.transpose c) ≤ 12) := by
  rcases exists_expander_matrix 1 (by decide) with ⟨A, hrow, hcol, _⟩
  exact ⟨A, hrow, hcol⟩

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB
