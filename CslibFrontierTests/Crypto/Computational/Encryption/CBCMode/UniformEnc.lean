/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encCBCFoldPar` (`CBCFoldPar`) and `encCBCQueryInput` (`CBCQueryInput`) in
-- `Crypto.Computational.Encryption.CBCMode.Uniform`.
import all CslibFrontier.Crypto.Computational.Encryption.CBCMode.Uniform

/-!
# Encoding Layout Tests for `CBCMode.Uniform`

Checked `rfl` equalities verifying that the private `enc_structure` definitions `encCBCFoldPar`
(`CBCFoldPar`) and `encCBCQueryInput` (`CBCQueryInput`) in
`CslibFrontier.Crypto.Computational.Encryption.CBCMode.Uniform` match their former nested
`encProd` wire layouts bit-for-bit.
-/

namespace Cslib.Crypto

open Turing.MultiTapeTM

example (x : CBCFoldPar) :
    encCBCFoldPar x =
      encProd encUnary (encProd encUnary encBits) (x.par, x.width, x.key) := rfl

example (x : CBCQueryInput) :
    encCBCQueryInput x =
      encProd encUnary (encProd encBits encBits) (x.width, x.iv, x.msg) := rfl

end Cslib.Crypto
