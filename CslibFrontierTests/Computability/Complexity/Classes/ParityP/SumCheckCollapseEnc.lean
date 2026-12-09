/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify the `rfl` right-nested `enc_structure` layout of
-- private `ModSumCheck.ExtOracleCall` / `ModSumCheck.encExtOracleCall` in
-- `ParityP.SumCheckCollapse` without exposing private declarations.
import all CslibFrontier.Computability.Complexity.Classes.ParityP.SumCheckCollapse

/-!
# Encoding-word regression test for `ParityP.SumCheckCollapse`

Checks by `rfl` that the private flattened right-nested `enc_structure` encoding
`ModSumCheck.encExtOracleCall` (on `ModSumCheck.ExtOracleCall`) matches its expected
nested `encProd` layout.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.ParityP.SumCheckCollapseEnc

open Cslib.Complexity Cslib.Complexity.ModSumCheck Turing.MultiTapeTM

example {γ : Type} (encIn : γ ↪ List Bool) (x : ExtOracleCall γ) :
    encExtOracleCall γ encIn x =
      encProd encIn (encProd (encList (encList encUnary)) encUnary)
        (x.ctx, x.prefixVals, x.point) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.ParityP.SumCheckCollapseEnc
