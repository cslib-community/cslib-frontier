/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encBlockGrid`, `encModuleShape`, `encMatrixParams`, `encSamplerParams`, and `encExpandInput`
-- (on private structures `BlockGrid`, `ModuleShape`, `MatrixParams`, `SamplerParams`, and
-- `ExpandInput`) in `SIS.Module.MatrixSampling` match their `encProd` layouts bit-for-bit.
import all CslibFrontier.Crypto.Computational.SIS.Module.MatrixSampling

/-!
# Encoding word-preservation tests for `SIS.Module.MatrixSampling`

Checks that the private `enc_structure` encodings `encBlockGrid`, `encModuleShape`,
`encMatrixParams`, `encSamplerParams`, and `encExpandInput` (for `BlockGrid`, `ModuleShape`,
`MatrixParams`, `SamplerParams`, and `ExpandInput`) produce bit-for-bit identical words to their
`encProd` tuple layouts.
-/

namespace Cslib.Crypto

open Turing.MultiTapeTM

example (rows cols : ℕ) :
    encBlockGrid ⟨rows, cols⟩ = encProd encUnary encUnary (rows, cols) := rfl

example (rows cols deg : ℕ) :
    encModuleShape ⟨⟨rows, cols⟩, deg⟩ =
      encProd (encProd encUnary encUnary) encUnary ((rows, cols), deg) := rfl

example (rows cols deg modulus : ℕ) :
    encMatrixParams ⟨⟨⟨rows, cols⟩, deg⟩, modulus⟩ =
      encProd (encProd (encProd encUnary encUnary) encUnary) encNat
        (((rows, cols), deg), modulus) := rfl

example (rows cols deg bitWidth : ℕ) :
    encSamplerParams ⟨⟨⟨rows, cols⟩, deg⟩, bitWidth⟩ =
      encProd (encProd (encProd encUnary encUnary) encUnary) encUnary
        (((rows, cols), deg), bitWidth) := rfl

example (rows cols deg modulus : ℕ) (coeffs : List (List (List ℕ))) :
    encExpandInput ⟨⟨⟨⟨rows, cols⟩, deg⟩, modulus⟩, coeffs⟩ =
      encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encNat)
        (encList (encList (encList encNat)))
        (((((rows, cols), deg), modulus), coeffs)) := rfl

end Cslib.Crypto
