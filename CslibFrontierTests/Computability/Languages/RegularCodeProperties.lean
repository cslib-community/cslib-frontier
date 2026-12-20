/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Computability.Languages.Code.RegularOutfix
import CslibFrontier.Computability.Languages.Code.RegularSemaphore
import CslibFrontier.Computability.Languages.Code.RegularSolid
meta import CslibFrontier.Computability.Languages.Code.RegularOutfix
meta import CslibFrontier.Computability.Languages.Code.RegularSemaphore
meta import CslibFrontier.Computability.Languages.Code.RegularSolid

/-!
# Executable checks for the regular-language code-property decision procedures

Runs the decision procedures of `CslibFrontier.Computability.Languages.Code.RegularOutfix`,
`RegularSemaphore` and `RegularSolid` (Jürgensen–Konstantinidis, Table 9.1) on two small DFAs over
`Bool`: one accepting `0*1`, a right semaphore code that is neither s-infix nor solid, and one
accepting `{1}`, which is solid and uniform but not a semaphore code.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.RegularCodeProperties

open Cslib.Language

/-- A DFA for `0*1`: state `0` reads zeros, `1` accepts, `2` is a sink. -/
def zeroStarOne : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 then (if b then 1 else 0) else 2, 0, {1}⟩

instance : DecidablePred (· ∈ zeroStarOne.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- A DFA for the singleton `{1}`. -/
def single : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 ∧ b then 1 else 2, 0, {1}⟩

instance : DecidablePred (· ∈ single.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

#guard decide (IsRightSemaphore zeroStarOne.accepts)
#guard !decide (IsLeftSemaphore zeroStarOne.accepts)
#guard decide (IsPInfix zeroStarOne.accepts)
#guard !decide (IsSInfix zeroStarOne.accepts)
#guard !decide (IsCommaFree zeroStarOne.accepts)
#guard !decide (IsSolid zeroStarOne.accepts)
#guard decide (IsOverlapFree zeroStarOne.accepts)
#guard !decide (∃ n, ∀ w ∈ zeroStarOne.accepts, w.length = n)
#guard decide (IsNPSCode 4 zeroStarOne.accepts)

#guard !decide (IsRightSemaphore single.accepts)
#guard !decide (IsLeftSemaphore single.accepts)
#guard decide (IsPInfix single.accepts)
#guard decide (IsSInfix single.accepts)
#guard decide (IsCommaFree single.accepts)
#guard decide (IsSolid single.accepts)
#guard decide (∃ n, ∀ w ∈ single.accepts, w.length = n)

end CslibFrontierTests.RegularCodeProperties
