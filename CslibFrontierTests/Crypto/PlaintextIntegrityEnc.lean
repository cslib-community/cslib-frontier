/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private `enc_structure` word-preservation tests require access to private definitions.
import all CslibFrontier.Crypto.Computational.Encryption.PlaintextIntegrity

/-!
# Encoding word-preservation tests for `Encryption.PlaintextIntegrity`

Checks that the `enc_structure` encodings introduced for the CCA and plaintext-integrity reduction
caller, state, resource, and handler input records produce bit-for-bit identical words to their
former nested `encProd` tuple encodings.
-/

namespace Cslib.Crypto.SymmetricCipher

open Turing.MultiTapeTM

example (n : ℕ) (aux : List Bool) :
    encPICallerParam ⟨n, aux⟩ = encProd encUnary encBits (n, aux) := rfl

example (n : ℕ) (aux rawBits : List Bool) :
    encPICaller ⟨⟨n, aux⟩, rawBits⟩ =
      encProd (encProd encUnary encBits) encBits ((n, aux), rawBits) := rfl

example (tag : Unit) (msg : List Bool) :
    encPIOracleReq ⟨tag, msg⟩ = encProd (encFinEnum Unit) encBits (tag, msg) := rfl

example (idx : ℕ) (usedMsgs : List (List Bool)) :
    encCCAState ⟨idx, usedMsgs⟩ = encProd encUnary (encList encBits) (idx, usedMsgs) := rfl

example (tag : Unit) (msg : List Bool) (idx : ℕ) (usedMsgs : List (List Bool)) :
    encCCAHandlerArgs ⟨⟨tag, msg⟩, ⟨idx, usedMsgs⟩⟩ =
      encProd (encProd (encFinEnum Unit) encBits) (encProd encUnary (encList encBits))
        ((tag, msg), (idx, usedMsgs)) := rfl

example (n : ℕ) (aux rawBits : List Bool) (tag : Unit) (msg : List Bool)
    (idx : ℕ) (usedMsgs : List (List Bool)) :
    encCCAHandlerInput ⟨⟨⟨n, aux⟩, rawBits⟩, ⟨⟨tag, msg⟩, ⟨idx, usedMsgs⟩⟩⟩ =
      encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd (encFinEnum Unit) encBits) (encProd encUnary (encList encBits)))
        (((n, aux), rawBits), ((tag, msg), (idx, usedMsgs))) := rfl

example (n : ℕ) (aux rawBits query : List Bool) :
    encPIResourceInput ⟨⟨⟨n, aux⟩, rawBits⟩, query⟩ =
      encProd (encProd (encProd encUnary encBits) encBits) encBits
        (((n, aux), rawBits), query) := rfl

example (tag : Unit) (msg : List Bool) (idx : ℕ) :
    encRandEncForgeArgs ⟨⟨tag, msg⟩, idx⟩ =
      encProd (encProd (encFinEnum Unit) encBits) encUnary ((tag, msg), idx) := rfl

example (n : ℕ) (aux rawBits : List Bool) (tag : Unit) (msg : List Bool) (idx : ℕ) :
    encRandEncForgeInput ⟨⟨⟨n, aux⟩, rawBits⟩, ⟨⟨tag, msg⟩, idx⟩⟩ =
      encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd (encFinEnum Unit) encBits) encUnary)
        (((n, aux), rawBits), ((tag, msg), idx)) := rfl

end Cslib.Crypto.SymmetricCipher
