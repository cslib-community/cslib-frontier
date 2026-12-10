/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encPICallerParam`, `encPICaller`, `encPIOracleReq`, `encCCAHandlerInput`, and
-- `encRandEncForgeInput` (on private structures `PICallerParam`, `PICaller`, `PIOracleReq`,
-- `CCAHandlerInput`, and `RandEncForgeInput`) in `Encryption.PlaintextIntegrity` match their
-- former nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Crypto.Computational.Encryption.PlaintextIntegrity

/-!
# Encoding word-preservation tests for `Encryption.PlaintextIntegrity`

Checks that the private `enc_structure` encodings `encPICallerParam`, `encPICaller`,
`encPIOracleReq`, `encCCAHandlerInput`, and `encRandEncForgeInput` (for `PICallerParam`,
`PICaller`, `PIOracleReq`, `CCAHandlerInput`, and `RandEncForgeInput`) produce bit-for-bit
identical words to their former nested `encProd` tuple encodings.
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

example (n : ℕ) (aux rawBits : List Bool) (tag : Unit) (msg : List Bool)
    (idx : ℕ) (usedMsgs : List (List Bool)) :
    encCCAHandlerInput ⟨⟨⟨n, aux⟩, rawBits⟩, ⟨tag, msg⟩, idx, usedMsgs⟩ =
      encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd (encFinEnum Unit) encBits) (encProd encUnary (encList encBits)))
        (((n, aux), rawBits), ((tag, msg), (idx, usedMsgs))) := rfl

example (n : ℕ) (aux rawBits : List Bool) (tag : Unit) (msg : List Bool) (idx : ℕ) :
    encRandEncForgeInput ⟨⟨⟨n, aux⟩, rawBits⟩, ⟨tag, msg⟩, idx⟩ =
      encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd (encFinEnum Unit) encBits) encUnary)
        (((n, aux), rawBits), ((tag, msg), idx)) := rfl

end Cslib.Crypto.SymmetricCipher
