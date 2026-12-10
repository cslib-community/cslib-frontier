/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify the `rfl` right-nested `enc_structure` layout of
-- private `PartyStepIn` / `encPartyStepIn` in `UCSymmetricAE.ProtocolPPT` without exposing
-- private declarations.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.ProtocolPPT

/-!
# Encoding-word regression test for `UCSymmetricAE.ProtocolPPT`

Checks by `rfl` that the private flattened right-nested `enc_structure` encoding `encPartyStepIn`
for `PartyStepIn` matches its expected nested `encProd` layout (`ctx`, `state`, `party`, `input`).
-/

namespace CslibFrontierTests.Crypto.Protocols.UC.UCSymmetricAEProtocolPPTEnc

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

example {Ctx S : Type} (encCtx : Ctx ↪ List Bool) (encS : S ↪ List Bool) (x : PartyStepIn Ctx S) :
    encPartyStepIn Ctx S encCtx encS x =
      encProd encCtx (encProd encS (encProd (encFinEnum (Fin 2)) (encSum encBits encUnit)))
        (x.ctx, x.state, x.party, x.input) := rfl

end CslibFrontierTests.Crypto.Protocols.UC.UCSymmetricAEProtocolPPTEnc
