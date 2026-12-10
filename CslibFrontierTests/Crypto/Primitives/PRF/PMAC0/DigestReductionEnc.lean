/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the right-nested `encProd` layout of the purely private
-- `encDigestCaller` encoding in `PRF.PMAC0.DigestReduction`.
import all CslibFrontier.Crypto.Primitives.PRF.PMAC0.DigestReduction

/-!
# Encoding layout tests for `PRF.PMAC0.DigestReduction`

Checked equality verifying the wire layout of the purely private `enc_structure` encoding
`encDigestCaller` in `CslibFrontier.Crypto.Primitives.PRF.PMAC0.DigestReduction`.
-/

open Cslib.Crypto.PRF Turing.MultiTapeTM

example (secParam : ℕ) (aux key : List Bool) :
    encDigestCaller ⟨secParam, aux, key⟩ =
      encProd encUnary (encProd encBits encBits) (secParam, aux, key) :=
  rfl
