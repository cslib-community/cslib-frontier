/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private encoding symbols read: `BasisArgs`, `encBasisArgsStruct`.
import all CslibFrontier.Computability.TreeEval.Ary.Packed.InterpolationSpace

/-!
# TreeEval Packed InterpolationSpace Private Encoding Layout Tests

Checks the `enc_structure` wire layout of the private encoding helper in
`CslibFrontier.Computability.TreeEval.Ary.Packed.InterpolationSpace`:
`BasisArgs` (`encBasisArgsStruct`, bit-for-bit identical to `encBasisArgs`).
-/

namespace CslibFrontierTests.Computability.TreeEval.Ary.Packed.InterpolationSpaceEnc

open Cslib.TreeEval.Ary.Packed

example (p s a x : ℕ) :
    encBasisArgsStruct ⟨p, s, a, x⟩ = encBasisArgs (p, s, a, x) :=
  rfl

end CslibFrontierTests.Computability.TreeEval.Ary.Packed.InterpolationSpaceEnc
