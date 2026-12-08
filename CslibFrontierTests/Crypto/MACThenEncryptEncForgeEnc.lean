/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings in
-- `Encryption.MACThenEncrypt.EncForge` match the former nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.EncForge

/-!
# Encodings of MAC-then-Encrypt `EncForge` caller records

Checked equalities verifying that `encCallerParam` and `encMteCaller` in
`CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.EncForge` produce the exact same
encoded words as the former tuple encodings.
-/

open Cslib.Crypto Turing.MultiTapeTM

example (n : ℕ) (aux : List Bool) :
    encCallerParam ⟨n, aux⟩ = encProd encUnary encBits (n, aux) := rfl

example (n : ℕ) (aux ke : List Bool) :
    encMteCaller ⟨⟨n, aux⟩, ke⟩ = encProd (encProd encUnary encBits) encBits ((n, aux), ke) := rfl
