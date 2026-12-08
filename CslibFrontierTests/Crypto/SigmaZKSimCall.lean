/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.SimStep

/-!
# Encoding-word regression test for `SigmaZKInternal.SimCall`

Checks by `rfl` that `Cslib.Crypto.Protocols.UC.SigmaZKInternal.encSimCall` agrees bit-for-bit
with the former right-nested `encProd` tuple encoding.
-/

namespace CslibFrontierTests.Crypto.SigmaZKSimCall

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.SigmaZKInternal Turing.MultiTapeTM

-- `encSimCall` agrees bit-for-bit with the former right-nested tuple encoding.
example {W X T E Z : Type}
    {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (x : SimCall W X T E Z) :
    encSimCall decX decW decT decE decZ x =
      encProd (encPPTParam 2)
        (encProd (sigmaZKRealNetPort decX decW decT decE decZ).query
          (encRawState encX encT encE encZ))
        (x.param, x.query, x.state) := rfl

end CslibFrontierTests.Crypto.SigmaZKSimCall
