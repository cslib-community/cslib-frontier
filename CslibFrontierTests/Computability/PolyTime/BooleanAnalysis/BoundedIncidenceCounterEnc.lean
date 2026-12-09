/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- `import all`: reads private `DesignStageIn`, `encDesignStageIn`, `NodeSubCtx`, and
-- `encNodeSubCtx` from `BooleanAnalysis.BoundedIncidenceCounter` to check their `enc_structure`
-- layouts by `rfl`.
import all CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceCounter
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceStepCert

/-!
# Encoding layout tests for `BooleanAnalysis.BoundedIncidenceCounter`

Checks by `rfl` that the private `enc_structure` encodings `encDesignStageIn` (for
`DesignStageIn`, bit-for-bit identical to the former `encProd`) and `encNodeSubCtx` (for
`NodeSubCtx`, a flat right-nested private helper) expand to their documented `encProd` layouts
(no public encoded words change).
-/

namespace CslibFrontierTests.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceCounterEnc

open Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
open Cslib.LinearAlgebra
open Turing.MultiTapeTM

example (inp : BranchEvalInput) (data : ReplacementDesignData) :
    encDesignStageIn ⟨inp, data⟩ =
      encProd encBranchEvalInput encReplacementDesignData (inp, data) := rfl

example (inp : BranchEvalInput) (data : ReplacementDesignData)
    (eqRowTables : List (List (List (List ℤ)))) :
    encNodeSubCtx ⟨inp, data, eqRowTables⟩ =
      encProd encBranchEvalInput (encProd encReplacementDesignData
        (encList (encList (encList (encList encIntBin))))) (inp, data, eqRowTables) := rfl

end CslibFrontierTests.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceCounterEnc
