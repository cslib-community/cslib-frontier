/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.MassProduction.OracleIteration

/-!
# Actual adaptive oracle iteration

A two-bit state queries its own address, then shifts the answer into its first coordinate.
The next address therefore depends on the answer just returned. The example exercises both
different and repeated addresses under the actual transition function.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OracleIteration

open Cslib Cslib.Circuits.Boolean.MassProduction

private def pushAnswer (b : Bool) (x : BitString 2) : BitString 2 :=
  ![b, x 0]

private def xorTable (x : BitString 2) : Bool :=
  x 0 ^^ x 1

-- The first answer changes the second address from [true, false] to [true, true].
-- The all-false input repeatedly queries the same address, which is permitted.
example :
    oracleStep xorTable id pushAnswer ![true, false] = ![true, true] ∧
    (oracleStep xorTable id pushAnswer)^[2] ![true, false] = ![false, true] ∧
    (oracleStep xorTable id pushAnswer)^[3] ![false, false] = ![false, false] := by
  decide

end CslibFrontierTests.OracleIteration
