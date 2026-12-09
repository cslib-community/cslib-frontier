/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encETMCallerParam`, `encETMCaller`, `encETMReq`, `encETMHandlerIn`, and `encETMPostIn`
-- (on private structures `ETMCallerParam`, `ETMCaller`, `ETMReq`, `ETMHandlerIn`, and
-- `ETMPostIn`) in `Encryption.EncryptThenMAC` match their former nested `encProd` layouts
-- bit-for-bit.
import all CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC

/-!
# Encoding word-preservation tests for `Encryption.EncryptThenMAC`

Checked equalities verifying that the private `enc_structure` encodings `encETMCallerParam`,
`encETMCaller`, `encETMReq`, `encETMHandlerIn`, and `encETMPostIn` (for `ETMCallerParam`,
`ETMCaller`, `ETMReq`, `ETMHandlerIn`, and `ETMPostIn`) produce bit-for-bit identical words to
their former nested `encProd` tuple encodings.
-/

namespace Cslib.Crypto

open Turing.MultiTapeTM

example (n : ℕ) (aux : List Bool) :
    encETMCallerParam ⟨n, aux⟩ = encProd encUnary encBits (n, aux) := rfl

example (n : ℕ) (aux key : List Bool) :
    encETMCaller ⟨⟨n, aux⟩, key⟩ =
      encProd (encProd encUnary encBits) encBits ((n, aux), key) := rfl

example (tag : Unit) (msg : List Bool) :
    encETMReq ⟨tag, msg⟩ = encProd (encFinEnum Unit) encBits (tag, msg) := rfl

example {S : Type} (encS : S ↪ List Bool) (n : ℕ) (aux key : List Bool) (tag : Unit)
    (msg : List Bool) (state : S) :
    encETMHandlerIn S encS ⟨⟨⟨n, aux⟩, key⟩, ⟨tag, msg⟩, state⟩ =
      encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd (encFinEnum Unit) encBits) encS)
        (((n, aux), key), ((tag, msg), state)) := rfl

example {α S : Type} (encA : α ↪ List Bool) (encS : S ↪ List Bool) (n : ℕ) (aux key : List Bool)
    (out : α) (state : S) :
    encETMPostIn α S encA encS ⟨⟨⟨n, aux⟩, key⟩, out, state⟩ =
      encProd (encProd (encProd encUnary encBits) encBits) (encProd encA encS)
        (((n, aux), key), (out, state)) := rfl

end Cslib.Crypto
