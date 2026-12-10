/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the `encProd` layouts of the private `enc_structure`
-- encodings in `UC.Constructions.DHKeyExchange.SimStep`.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimStep
-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `IndexedSignature.Double` `DoubleHandlerIn` `enc_structure` migration without exposing private
-- declarations.
import all CslibFrontier.Crypto.Computational.IndexedSignature.Double

/-!
# Private `enc_structure` Word-Preservation Tests (DHKeyExchange.SimStep, IndexedSignature.Double)

Consolidated `rfl` encoding-preservation checks for private `enc_structure` definitions in
`UC.Constructions.DHKeyExchange.SimStep` and `IndexedSignature.Double`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Merged.DHKeyExchangeSimStepEnc

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

example (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (st : KeGroupStatus F)
    (e : DhExps) (auth : DuplexState) :
    encSyncAuthIn F ⟨C, st, e, auth⟩ =
      encProd (encFinite (Finset (Fin 2)))
        (encProd (encKeGroupStatus F) (encProd encDhExps encDuplexState)) (C, st, e, auth) :=
  rfl

example (C : Finset (Fin 2)) (auth : DuplexState) (party : Fin 2) (msg : Option (List Bool)) :
    encDuplexPartyIn ⟨C, auth, party, msg⟩ =
      encProd (encFinite (Finset (Fin 2)))
        (encProd encDuplexState (encProd (encFinEnum (Fin 2)) (encSilentOption encBits)))
        (C, auth, party, msg) :=
  rfl

example (auth : DuplexState) (isRelease isOne : Bool) :
    encDuplexBackdoorIn ⟨auth, isRelease, isOne⟩ =
      encProd encDuplexState (encProd encBool encBool) (auth, isRelease, isOne) :=
  rfl

example (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc) (e : DhExps)
    (auth : DuplexState) :
    encFlushSlotsIn F ⟨C, d, e, auth⟩ =
      encProd (encFinite (Finset (Fin 2)))
        (encProd F.encDesc (encProd encDhExps encDuplexState)) (C, d, e, auth) :=
  rfl

example (F : DecodablePrimeOrderGroupFamily) (secParam : ℕ) (d : F.Desc) (prev : Option DhExps) :
    encResolveExpsIn F ⟨secParam, d, prev⟩ =
      encProd encUnary (encProd F.encDesc (encSilentOption encDhExps)) (secParam, d, prev) :=
  rfl

end CslibFrontierTests.Crypto.Merged.DHKeyExchangeSimStepEnc

section

namespace CslibFrontierTests.Crypto.IndexedSignatureDoubleHandlerIn

open Cslib.Crypto Cslib.Crypto.IndexedSignatureScheme Cslib.Probability Turing.MultiTapeTM

-- `encDoubleHandlerIn` agrees bit-for-bit with the former `encHandlerCall` tuple encoding.
example (x : DoubleHandlerIn) :
    encDoubleHandlerIn x =
      encHandlerCall encDoubleCaller (encFinEnum Unit) (encList (encProd encUnary encBits))
        (x.caller, x.request, x.log) := rfl

end CslibFrontierTests.Crypto.IndexedSignatureDoubleHandlerIn

end
