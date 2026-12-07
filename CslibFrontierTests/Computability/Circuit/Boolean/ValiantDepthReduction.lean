/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.ValiantDepthReduction

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.ValiantDepthReduction`

Concrete boundary witnesses for Valiant depth reduction definitions and bottom width predicates.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.ValiantDepthReduction

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- An empty alternating formula has bottom width at most 0. -/
example : AltFormula.BottomWidthAtMost (n := 2) ([] : AltFormula 2 3) 0 := by
  intro andBranch hAnd orClause hOr
  cases hAnd

end CslibFrontierTests.Computability.Circuit.Boolean.ValiantDepthReduction
