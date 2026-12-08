/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Uses `import all` solely to verify bit-for-bit encoding layouts of the private `enc_structure`
-- definitions (`encFieldMulIn`, `encPolyHashIn`, `encPolyHashStepIn`, `encHashLookupPar`) and
-- helper structures (`FieldMulIn`, `PolyHashIn`, `PolyHashStepIn`, `HashLookupPar`) in
-- `CslibFrontier.Computability.Complexity.ExplicitObstructions`.
import all CslibFrontier.Computability.Complexity.ExplicitObstructions

/-!
# Encoding layout tests for `ExplicitObstructions`

Checks that the private `enc_structure` definitions (`encFieldMulIn`, `encPolyHashIn`,
`encPolyHashStepIn`, `encHashLookupPar`) over the private parameter records (`FieldMulIn`,
`PolyHashIn`, `PolyHashStepIn`, `HashLookupPar`) match their right-nested `encProd` encodings
bit-for-bit by `rfl`.
-/

namespace CslibFrontierTests.Computability.Complexity.ExplicitObstructionsEnc

open Cslib.Complexity Turing.MultiTapeTM

example (p : FieldMulIn) :
    encFieldMulIn p =
      encProd encBits (encProd encBits encBits) (p.modulus, p.lhs, p.rhs) :=
  rfl

example (p : PolyHashIn) :
    encPolyHashIn p =
      encProd encBits (encProd encBits encBits) (p.modulus, p.point, p.msg) :=
  rfl

example (p : PolyHashStepIn) :
    encPolyHashStepIn p =
      encProd encBits (encProd encBits (encProd encBits (encProd encBits encBool)))
        (p.modulus, p.point, p.pow, p.acc, p.bit) :=
  rfl

example (p : HashLookupPar) :
    encHashLookupPar p =
      encProd encBits (encProd encBits encBits) (p.modulus, p.point, p.target) :=
  rfl

end CslibFrontierTests.Computability.Complexity.ExplicitObstructionsEnc
