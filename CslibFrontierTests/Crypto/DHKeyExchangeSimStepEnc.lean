/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimStep

/-!
# Encoding-preservation tests for `UC.Constructions.DHKeyExchange.SimStep`

Checked equalities confirming that all nine private `enc_structure` encodings produce the exact
same bitstrings as the former nested-pair tuple encodings.
-/

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

example (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (st : KeGroupStatus F)
    (e : DhExps) (auth : DuplexState) :
    encSyncAuthIn F ⟨C, st, e, auth⟩ =
      encProd (encFinite (Finset (Fin 2)))
        (encProd (encKeGroupStatus F) (encProd encDhExps encDuplexState)) (C, st, e, auth) :=
  rfl

example (C : Finset (Fin 2)) (auth : DuplexState) :
    encDuplexCtx ⟨C, auth⟩ = encProd (encFinite (Finset (Fin 2))) encDuplexState (C, auth) :=
  rfl

example (party : Fin 2) (msg : Option (List Bool)) :
    encDuplexPartyReq ⟨party, msg⟩ =
      encProd (encFinEnum (Fin 2)) (encSilentOption encBits) (party, msg) :=
  rfl

example (C : Finset (Fin 2)) (auth : DuplexState) (party : Fin 2) (msg : Option (List Bool)) :
    encDuplexPartyIn ⟨⟨C, auth⟩, ⟨party, msg⟩⟩ =
      encProd (encProd (encFinite (Finset (Fin 2))) encDuplexState)
        (encProd (encFinEnum (Fin 2)) (encSilentOption encBits)) ((C, auth), (party, msg)) :=
  rfl

example (isRelease isOne : Bool) :
    encDuplexBackdoorReq ⟨isRelease, isOne⟩ = encProd encBool encBool (isRelease, isOne) :=
  rfl

example (C : Finset (Fin 2)) (auth : DuplexState) (isRelease isOne : Bool) :
    encDuplexBackdoorIn ⟨⟨C, auth⟩, ⟨isRelease, isOne⟩⟩ =
      encProd (encProd (encFinite (Finset (Fin 2))) encDuplexState)
        (encProd encBool encBool) ((C, auth), (isRelease, isOne)) :=
  rfl

example (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc) (e : DhExps)
    (auth : DuplexState) :
    encFlushSlotsIn F ⟨C, d, e, auth⟩ =
      encProd (encFinite (Finset (Fin 2)))
        (encProd F.encDesc (encProd encDhExps encDuplexState)) (C, d, e, auth) :=
  rfl

example (F : DecodablePrimeOrderGroupFamily) (secParam : ℕ) (d : F.Desc) :
    encResolveExpsKey F ⟨secParam, d⟩ = encProd encUnary F.encDesc (secParam, d) :=
  rfl

example (F : DecodablePrimeOrderGroupFamily) (secParam : ℕ) (d : F.Desc) (prev : Option DhExps) :
    encResolveExpsIn F ⟨⟨secParam, d⟩, prev⟩ =
      encProd (encProd encUnary F.encDesc) (encSilentOption encDhExps) ((secParam, d), prev) :=
  rfl
