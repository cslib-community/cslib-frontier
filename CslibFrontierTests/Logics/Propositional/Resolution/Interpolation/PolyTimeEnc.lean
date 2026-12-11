/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify the `rfl` right-nested `enc_structure` layouts of
-- private `Interpolant.StepGateIn` / `Interpolant.encStepGateIn` and `Interpolant.LineGateIn` /
-- `Interpolant.encLineGateIn` in `Resolution.Interpolation.PolyTime` without exposing private
-- declarations.
import all CslibFrontier.Logics.Propositional.Resolution.Interpolation.PolyTime

/-!
# Encoding-word regression test for `Resolution.Interpolation.PolyTime`

Checks by `rfl` that the private flattened right-nested `enc_structure` encodings
`Interpolant.encStepGateIn` (on `Interpolant.StepGateIn`) and `Interpolant.encLineGateIn` (on
`Interpolant.LineGateIn`) match their expected right-nested `encProd` layouts.
-/

namespace CslibFrontierTests.Logics.Propositional.Resolution.Interpolation.PolyTimeEnc

open Cslib.Logic.PL Cslib.Logic.PL.Interpolant Turing.MultiTapeTM

example {Y Z : Type} (encY : Y ↪ List Bool) (encZ : Z ↪ List Bool) (x : StepGateIn Y Z) :
    encStepGateIn Y Z encY encZ x =
      encProd (encCNFOver (encSum encNat encY))
        (encProd encNat (encProd encNat (encProd encNat (encSum encNat (encSum encY encZ)))))
        (x.formulaA, x.base, x.w₁, x.w₂, x.pivot) := rfl

example {Y Z : Type} (encY : Y ↪ List Bool) (encZ : Z ↪ List Bool) (x : LineGateIn Y Z) :
    encLineGateIn Y Z encY encZ x =
      encProd encUnary
        (encProd (encCNFOver (encSum encNat encY))
          (encProd (encCNFOver (encSum encNat encZ))
            (encProd (encList (encClause (encSum encNat (encSum encY encZ))))
              (encClause (encSum encNat (encSum encY encZ))))))
        (x.numInputs, x.formulaA, x.formulaB, x.earlier, x.clause) := rfl

end CslibFrontierTests.Logics.Propositional.Resolution.Interpolation.PolyTimeEnc
