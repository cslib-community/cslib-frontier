/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.BarringtonA6D8

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.BarringtonA6D8`

Concrete boundary witnesses for Barrington A6/D8 channel specs and alternating NNF compilation.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.BarringtonA6D8

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.BarringtonA6D8

/-- A₆ a₆ is a double transposition. -/
example : IsDoubleTransposition a6 := by
  exact isDoubleTransposition_a6

end CslibFrontierTests.Computability.Circuit.Boolean.BarringtonA6D8
