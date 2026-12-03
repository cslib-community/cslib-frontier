/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (module client check for the polynomial circuit cutoff)

import CslibFrontier.Computability.MCSP.FormulaLowerBound
import Mathlib.Tactic.Ring

namespace Cslib.MCSP.Tests

-- A module importer can expand the cutoff and compute its cubic polynomial.
example (m : ℕ) : polynomialRestrictionCutoff 0 m = 26 * m ^ 3 + 18 * m ^ 2 + 6 * m + 1 := by
  simp [polynomialRestrictionCutoff]
  ring

end Cslib.MCSP.Tests
