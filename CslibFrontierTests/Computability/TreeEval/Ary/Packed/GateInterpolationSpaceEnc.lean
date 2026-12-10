/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private encoding symbols read: `GridBasisArgs`, `encGridBasisArgs`.
import all CslibFrontier.Computability.TreeEval.Ary.Packed.GateInterpolationSpace

/-!
# TreeEval Packed GateInterpolationSpace Private Encoding Layout Tests

Checks the `enc_structure` wire layout of the private encoding helper in
`CslibFrontier.Computability.TreeEval.Ary.Packed.GateInterpolationSpace`:
`GridBasisArgs` (`encGridBasisArgs`, bit-for-bit identical to `encBasisArgs`).
-/

namespace CslibFrontierTests.Computability.TreeEval.Ary.Packed.GateInterpolationSpaceEnc

open Cslib.TreeEval.Ary.Packed

example (p s n k : ℕ) :
    encGridBasisArgs ⟨p, s, n, k⟩ = encBasisArgs (p, s, n, k) :=
  rfl

end CslibFrontierTests.Computability.TreeEval.Ary.Packed.GateInterpolationSpaceEnc
