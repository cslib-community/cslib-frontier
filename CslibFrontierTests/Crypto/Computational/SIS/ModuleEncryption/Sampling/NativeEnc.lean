/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encParams` (`Params`) in `Crypto.Computational.SIS.ModuleEncryption.Sampling.Native`.
import all CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Sampling.Native

/-!
# Encoding Layout Tests for `SIS.ModuleEncryption.Sampling.Native`

Checked `rfl` equality verifying that the private `enc_structure` definition `encParams`
(`Params`) in `CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Sampling.Native` matches
its flat right-nested `encProd` wire layout.
-/

namespace Cslib.Crypto

open Turing.MultiTapeTM

example (a : Params) :
    encParams a =
      encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encUnary (encProd encUnary encNat))))
        (a.rank, a.degree, a.secretWidth, a.errorWidth, a.precision, a.modulus) := rfl

end Cslib.Crypto
