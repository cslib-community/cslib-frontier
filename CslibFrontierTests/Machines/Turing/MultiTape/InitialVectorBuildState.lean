/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `BlockComputation.InitialVector` `BuildState` `enc_structure` migration without exposing private
-- declarations.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.InitialVector

/-!
# Encoding-word regression test for private `BuildState`

Checks by `rfl` that `encBuildState` (declared via `private enc_structure`) agrees bit-for-bit
with the former right-nested `encProd` triple encoding.
-/

namespace CslibFrontierTests.InitialVectorBuildState

open Turing.MultiTapeTM Turing.MultiTapePTM.BlockComputation.InitialVector

-- `encBuildState` agrees bit-for-bit with the former right-nested triple encoding.
example (s : BuildState) :
    encBuildState s =
      encProd encNat (encProd encNat (encList encNat)) (s.chunkWidth, s.index, s.out) := rfl

end CslibFrontierTests.InitialVectorBuildState
