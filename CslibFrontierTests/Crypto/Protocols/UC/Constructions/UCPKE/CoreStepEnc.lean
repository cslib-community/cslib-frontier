/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encCorePartyStepIn` (`CorePartyStepIn`) in `Crypto.Protocols.UC.Constructions.UCPKE.CoreStep`.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreStep

/-!
# Encoding Layout Tests for `UCPKE.CoreStep`

Checked `rfl` equality verifying the private `enc_structure` definition `encCorePartyStepIn`
(`CorePartyStepIn`) in `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreStep` against its
right-nested `encProd` layout.
-/

namespace Cslib.Crypto.Protocols.UC.UCPKEInternal

open Turing.MultiTapeTM

example (κ : ℕ) (p : Fin 2) (inp : PKEInput) (s : CorePKEState) :
    encCorePartyStepIn ⟨κ, p, inp, s⟩ =
      encProd encUnary (encProd (encFinEnum (Fin 2))
        (encProd pkeInputPort.query encCorePKEState)) (κ, p, inp, s) := rfl

end Cslib.Crypto.Protocols.UC.UCPKEInternal
