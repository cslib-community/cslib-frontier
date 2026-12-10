/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.IntegerMultWireLB.Basic

/-!
# Tests for IntegerMultWireLB Basic Definitions
-/

namespace CslibTests.Computability.Circuit.Boolean.IntegerMultWireLB

open Cslib.Circuits.Boolean.IntegerMultWireLB

/-- Test cascadeFactor and hammingBallCard on small concrete values. -/
example : cascadeFactor 2 3 = 1 := by
  rfl

example : hammingBallCard 2 1 = 3 := by
  rfl

end CslibTests.Computability.Circuit.Boolean.IntegerMultWireLB
