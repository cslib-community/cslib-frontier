/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Adversary

/-!
# Encoding-preservation tests for `UC.Constructions.UCPKE.Adversary`

Checked equalities confirming that the `enc_structure` encodings of `P1SplitInput`, `P1Caller`, and
`P2Caller` produce the exact same bitstrings as the former nested-pair tuple encodings.
-/

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.UCPKEInternal Turing.MultiTapeTM

example (secParam : ℕ) (pk : List Bool) (split : ℕ) :
    encP1SplitInput ⟨secParam, pk, split⟩ =
      encProd encUnary (encProd encBits encUnary) (secParam, pk, split) :=
  rfl

example (secParam : ℕ) (pk : List Bool) (split : ℕ) (aux coins : List Bool) :
    encP1Caller ⟨⟨secParam, pk, split⟩, aux, coins⟩ =
      encProd (encProd encUnary (encProd encBits encUnary)) (encProd encBits encBits)
        ((secParam, pk, split), aux, coins) :=
  rfl

example (secParam : ℕ) (saved : PKESavedState) (ciphertext : List Bool) :
    encP2Caller ⟨secParam, saved, ciphertext⟩ =
      encProd encUnary (encProd encPKESavedActive encBits) (secParam, saved, ciphertext) :=
  rfl
