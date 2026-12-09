/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encCorePartyStepIn` (`CorePartyStepIn`) and `encCoreWordStepIn` (`CoreWordStepIn`) in
-- `Crypto.Protocols.UC.Constructions.UCPKE.CoreStep`.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreStep

/-!
# Encoding Layout Tests for `UCPKE.CoreStep`

Checked `rfl` equalities verifying the private `enc_structure` definitions `encCorePartyStepIn`
(`CorePartyStepIn`) and `encCoreWordStepIn` (`CoreWordStepIn`) in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreStep` against their right-nested
`encProd` layouts.
-/

namespace Cslib.Crypto.Protocols.UC.UCPKEInternal

open Turing.MultiTapeTM

example (κ : ℕ) (p : Fin 2) (inp : PKEInput) (s : CorePKEState) :
    encCorePartyStepIn ⟨κ, p, inp, s⟩ =
      encProd encUnary (encProd (encFinEnum (Fin 2))
        (encProd pkeInputPort.query encCorePKEState)) (κ, p, inp, s) := rfl

example (κ : ℕ) (ch : pkeExecWire.Channel) (payload : List Bool) (s : CorePKEState) :
    encCoreWordStepIn ⟨κ, ch, payload, s⟩ =
      encProd encUnary (encProd encPKEChan (encProd encBits encCorePKEState))
        (κ, ch, payload, s) := rfl

end Cslib.Crypto.Protocols.UC.UCPKEInternal
