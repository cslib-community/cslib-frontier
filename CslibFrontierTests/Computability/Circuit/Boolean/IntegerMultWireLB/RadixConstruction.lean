/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.IntegerMultWireLB.RadixConstruction

public section

namespace Cslib.Circuits.Boolean.IntegerMultWireLB.Tests

/-- Test that `mod_pow_succ_eq` holds on a concrete instance. -/
example : 12345 % 2 ^ (3 + 1) = 12345 % 2 ^ 3 + ((12345 / 2 ^ 3) % 2) * 2 ^ 3 := by
  rfl

end Cslib.Circuits.Boolean.IntegerMultWireLB.Tests
