/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify the `rfl` right-nested `enc_structure` layout of
-- private `InsertPivotIn` / `encInsertPivotIn` in `PolyTime.ZModLinAlg` without exposing private
-- declarations.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg

/-!
# Encoding-word regression test for `PolyTime.ZModLinAlg`

Checks by `rfl` that the private flattened right-nested `enc_structure` encoding `encInsertPivotIn`
for `InsertPivotIn` matches its expected nested `encProd` layout (`modulus`, `basis`, `vec`,
`pivot`).
-/

namespace CslibFrontierTests.Computability.PolyTime.ZModLinAlgEnc

open Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM

example (x : InsertPivotIn) :
    encInsertPivotIn x =
      encProd encNat (encProd encPivotBasis (encProd encZModVec encUnary))
        (x.modulus, x.basis, x.vec, x.pivot) := rfl

end CslibFrontierTests.Computability.PolyTime.ZModLinAlgEnc
