/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the right-nested `encProd` layouts of the purely private
-- `encSamplerParams` and `encExpandInput` encodings in `SIS.Module.MatrixSampling`.
import all CslibFrontier.Crypto.Computational.SIS.Module.MatrixSampling

/-!
# Encoding layout tests for `SIS.Module.MatrixSampling`

Checks the right-nested `encProd` layouts of the purely private `enc_structure` encodings
`encSamplerParams` and `encExpandInput` in
`CslibFrontier.Crypto.Computational.SIS.Module.MatrixSampling`.
-/

namespace Cslib.Crypto

open Turing.MultiTapeTM

example (rows cols deg bitWidth : ℕ) :
    encSamplerParams ⟨rows, cols, deg, bitWidth⟩ =
      encProd encUnary (encProd encUnary (encProd encUnary encUnary))
        (rows, cols, deg, bitWidth) :=
  rfl

example (rows cols deg modulus : ℕ) (coeffs : List (List (List ℕ))) :
    encExpandInput ⟨rows, cols, deg, modulus, coeffs⟩ =
      encProd encUnary
        (encProd encUnary
          (encProd encUnary (encProd encNat (encList (encList (encList encNat))))))
        (rows, cols, deg, modulus, coeffs) :=
  rfl

end Cslib.Crypto
