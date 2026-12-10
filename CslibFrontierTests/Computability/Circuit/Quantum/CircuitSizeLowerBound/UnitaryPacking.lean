/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.CircuitSizeLowerBound.UnitaryPacking

/-!
# Tests for unitary operator-norm packing
-/

namespace CslibFrontierTests.UnitaryPacking

open Cslib.Quantum

example (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Finset (Gate n), (1 / (40 * ε)) ^ (4 ^ n - 1) ≤ (P.card : ℝ) := by
  rcases exists_unitary_packing n hε with ⟨P, hcard, _⟩
  exact ⟨P, hcard⟩

end CslibFrontierTests.UnitaryPacking
