/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.CircuitSizeLowerBound

/-!
# Tests for quantum circuit size lower bounds
-/

namespace CslibFrontierTests.Computability.Circuit.Quantum.CircuitSizeLowerBound

open Cslib.Quantum

/-- Lower bound exponentiation helper test. -/
example (n : ℕ) (hn : 1 ≤ n) : 2 ≤ 2 ^ n := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn

end CslibFrontierTests.Computability.Circuit.Quantum.CircuitSizeLowerBound
