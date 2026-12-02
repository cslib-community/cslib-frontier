/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (checked example of empty polynomial restriction rounds)

import CslibFrontier.Computability.MCSP.FormulaLowerBound

namespace Cslib.MCSP.Tests

open Circuits Circuits.Boolean BitString
open scoped Finset

-- The empty sequence preserves all four addresses, and its zero completion is accepted
-- at a one-gate cutoff.
example :
    4 ≤ formulaSize ((GapMCSP.yesSet fun _ => 1).slice 4) + computableFunctionsLogBound 2 1 := by
  have h := card_free_polynomialRestrictions_le_formulaSize_add_description
    (fun _ => 1) (m := 2) (d := 0) (by decide) 0 [] (by decide)
  simpa [Function.comp_def] using h

end Cslib.MCSP.Tests
