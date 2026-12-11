/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.MagicSquare

/-! # The magic square game: concrete round acceptance and rejection checks -/

set_option linter.privateModule false

namespace CslibFrontierTests.MagicSquare

open Cslib.PCP.TwoProverGame

/-- Alice's row `(1, 1, 0)` has even parity and Bob's column `(1, 0, 0)` odd parity; they agree on
the cell `(0, 0)`, so this round is won. -/
example : magicSquare.accepts 0 0 (true, true, false) (true, false, false) := by
  decide

/-- Disagreeing on the shared cell loses. -/
example : ¬ magicSquare.accepts 0 1 (true, true, false) (false, false, true) := by
  decide

end CslibFrontierTests.MagicSquare
