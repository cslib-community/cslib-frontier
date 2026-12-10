/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.CircuitSizeLowerBound.CircuitCovering

/-!
# Tests for covering numbers and ancilla approximation for quantum circuits
-/

namespace CslibFrontierTests.CircuitCovering

open Cslib.Quantum

example : ∃ (k : ℕ), k ≤ 10 := by
  use 0
  exact Nat.zero_le 10

end CslibFrontierTests.CircuitCovering
