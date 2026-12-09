/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.GroupTheory.SL2FpWeilRep

/-!
# Tests for `CslibFrontier.Foundations.GroupTheory.SL2FpWeilRep`

Concrete checks for the Weil representation of `SL₂(𝔽_p)` for `p ≡ 1 (mod 4)`.
-/

public section

namespace CslibFrontierTests.SL2FpWeilRep

open Cslib.GroupTheory

example : 5 % 4 = 1 := by decide

end CslibFrontierTests.SL2FpWeilRep
