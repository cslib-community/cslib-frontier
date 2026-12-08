/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of private
-- `QBFProtocol.Machine.encStepData` without exposing private declarations.
import all CslibFrontier.Computability.Complexity.Classes.IP.TQBF.Verifier

/-!
# Encoding-word regression test for `QBFProtocol.Machine.StepData`

Checks by `rfl` that `encStepData` (declared via `private enc_structure`) agrees bit-for-bit with
the former `encProd encLoopInput encVState` pair encoding. Ordinary-import client checks remain in
`CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.Verifier`.
-/

namespace CslibFrontierTests.IPTQBFStepDataEnc

open Cslib.Complexity.QBFProtocol.Machine Turing.MultiTapeTM

-- `encStepData` agrees bit-for-bit with the former pair encoding.
example (a : StepData) :
    encStepData a = encProd encLoopInput encVState (a.input, a.state) := rfl

end CslibFrontierTests.IPTQBFStepDataEnc
