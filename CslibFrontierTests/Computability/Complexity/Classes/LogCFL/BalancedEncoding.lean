/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.BalancedEncoding

/-!
# Tests for BalancedEncoding
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.LogCFL.BalancedEncoding

open Cslib.Complexity.LogCFL.BalancedEncoding

example : bS2 3 = 9 := rfl

end CslibFrontierTests.Computability.Complexity.Classes.LogCFL.BalancedEncoding
