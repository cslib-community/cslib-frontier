/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Transition

/-!
# Encoding-word regression test for `Universal.InputCursor.Request`

Checks by `rfl` that `Turing.MultiTapeTM.Universal.InputCursor.eRequest` agrees bit-for-bit with
the former `encProd eCache eObservation` pair encoding.
-/

namespace CslibFrontierTests.UniversalInputCursorRequest

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal.InputCursor

-- `eRequest` agrees bit-for-bit with the former pair encoding.
example (r : Request) :
    eRequest r = encProd eCache eObservation (r.cache, r.observation) := rfl

end CslibFrontierTests.UniversalInputCursorRequest
