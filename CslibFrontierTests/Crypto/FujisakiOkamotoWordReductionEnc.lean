/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- nested-pair and `encHandlerCall` tuple encodings bit-for-bit.
import all CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordReduction

/-!
# Encoding-preservation tests for `FujisakiOkamoto.WordReduction`

Checked equalities confirming that the private `enc_structure` encodings `encSimCaller`,
`encSimRequest`, `encSimCallStruct`, `encGuessInputStruct`, `encGuessKey`, and `encFilterArgs`
produce the exact same bitstrings as the former nested-pair tuple encodings.
-/

open Cslib.Crypto.Protocols.FujisakiOkamoto Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE
open Cslib.Crypto Turing.MultiTapeTM

example (secParam : ℕ) (pk cStar : List Bool) :
    encSimCaller ⟨secParam, pk, cStar⟩ =
      encProd encUnary (encProd encBits encBits) (secParam, pk, cStar) :=
  rfl

example (op : CCAOp) (payload : List Bool) :
    encSimRequest ⟨op, payload⟩ = encProd (encFinEnum CCAOp) encBits (op, payload) :=
  rfl

example (secParam : ℕ) (pk cStar : List Bool) (op : CCAOp) (payload : List Bool)
    (st : SimState (List Bool) (List Bool) (List Bool) (List Bool)) :
    encSimCallStruct ⟨⟨secParam, pk, cStar⟩, ⟨op, payload⟩, st⟩ =
      encSimCall ((secParam, pk, cStar), (op, payload), st) :=
  rfl

example (secParam : ℕ) (state cStar : List Bool) :
    encGuessInputStruct ⟨secParam, state, cStar⟩ =
      Encryption.encGuessInput (secParam, state, cStar) :=
  rfl

example (secParam : ℕ) (state cStar kStar : List Bool) :
    encGuessKey ⟨⟨secParam, state, cStar⟩, kStar⟩ =
      encProd Encryption.encGuessInput encBits ((secParam, state, cStar), kStar) :=
  rfl

example (secParam : ℕ) (pk : List Bool) (gCache : List (List Bool × List Bool))
    (ciphertext : List Bool) :
    encFilterArgs ⟨secParam, pk, gCache, ciphertext⟩ =
      encFilterInput (secParam, pk, gCache, ciphertext) :=
  rfl
