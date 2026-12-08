/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Checker

/-!
# Encoding-word regression test for `Counting.Checker.Runtime`

Checks by `rfl` that `Turing.MultiTapeCTM.Checker.encRuntime` agrees bit-for-bit with the former
`encProd encBits (encSilentOption encFiniteConfig)` pair encoding.
-/

namespace CslibFrontierTests.CountingCheckerRuntime

open Turing.MultiTapeCTM.Checker Turing.MultiTapeTM

-- `encRuntime` agrees bit-for-bit with the former pair encoding.
example {k : ℕ} {State : Type} [Finite State] (r : Runtime k State) :
    encRuntime r =
      encProd encBits (encSilentOption encFiniteConfig) (r.remaining, r.storage) := rfl

end CslibFrontierTests.CountingCheckerRuntime
