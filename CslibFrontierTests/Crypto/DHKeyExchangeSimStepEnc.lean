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

/-!
# Encoding layout tests for `UC.Constructions.DHKeyExchange.SimStep`

Checked equalities confirming the `encProd` layouts of all five private `enc_structure` encodings
in `CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimStep`.
-/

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
