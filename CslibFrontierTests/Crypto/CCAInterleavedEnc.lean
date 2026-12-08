/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved

/-!
# Encoding-preservation tests for `Encryption.CCA.Interleaved`

Checked equalities confirming that `encLoopKey` and `EInterleavedLoop` produce the exact same
bitstrings as the former nested-pair tuple encodings.
-/

open Cslib.Crypto.Encryption Turing.MultiTapeTM

example (secParam : ℕ) (pk : List Bool) :
    encLoopKey ⟨secParam, pk⟩ = encProd encUnary encBits (secParam, pk) :=
  rfl

example (count secParam : ℕ) (pk : List Bool) (st : InterleavedLoopState) :
    EInterleavedLoop ⟨count, ⟨secParam, pk⟩, st⟩ =
      encProd encUnary (encProd (encProd encUnary encBits) encInterleavedLoopState)
        (count, (secParam, pk), st) :=
  rfl
