/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

import CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceStepCert

/-! Regression tests for
`CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceStepCert`. -/

namespace CslibFrontierTests.BoundedIncidenceStepCert

open Cslib Cslib.BitString Cslib.LinearAlgebra Turing.MultiTapeTM
open Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

private def sampleDesign : ReplacementDesignData :=
  buildReplacementDesignData 2 1 1 2 1 1 [[0], [1]] [[0], [1]] [[0], [1]]

private def sampleGrpCtx (indE : List Bool) : GroupEvalCtx :=
  { numVars := 2, jetOrder := 1, precision := 2, maxDegree := 1, node := 0, denom := 1,
    varGroup := [0, 1], measMatrix := [[1, 1]], targetMeas := [1],
    indE := indE, indU := [false, false], baseAssignment := [false, false],
    groupEqs := [([[0]], [[[1], [0]], [[0], [1]]])] }

private def sampleMeasCtx : MeasStepCtx :=
  { numVars := 2, numGroups := 1, measRows := 1, jetOrder := 1, precision := 2, maxDegree := 1,
    node := 0, denom := 1, varGroups := [[0, 1]], groupMeasMatrices := [[[1, 1]]],
    indE := [false, false], indU := [false, false],
    groupEqLists := [[([[0]], [[[1], [0]], [[0], [1]]])]] }

private def sampleSubCtx : SubsetStepCtx :=
  { numVars := 2, numGroups := 1, measRows := 1, measCount := 1, entryCap := 1,
    jetOrder := 1, precision := 2, maxDegree := 1, node := 0, denom := 1,
    varGroups := [[0, 1]], groupMeasMatrices := [[[1, 1]]],
    groupEqLists := [[([[0]], [[[1], [0]], [[0], [1]]])]] }

-- Wire-layout preservation: `encGroupEvalCtx`, `encMeasStepCtx`, and `encSubsetStepCtx` produce
-- the exact same encoded words as the former nested tuple encodings.
example (ctx : GroupEvalCtx) :
    encGroupEvalCtx ctx =
      encProd
        (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
        (encProd
          (encProd encIntBin encIntBin)
          (encProd
            (encProd (encList encNat) (encProd (encList (encList encIntBin)) (encList encIntBin)))
            (encProd
              (encProd encBits (encProd encBits encBits))
              (encList (encProd (encList (encList encNat))
                (encList (encList (encList encIntBin))))))))
        ((ctx.numVars, ctx.jetOrder, ctx.precision, ctx.maxDegree),
          (ctx.node, ctx.denom),
          (ctx.varGroup, ctx.measMatrix, ctx.targetMeas),
          (ctx.indE, ctx.indU, ctx.baseAssignment), ctx.groupEqs) :=
  rfl

example (ctx : MeasStepCtx) :
    encMeasStepCtx ctx =
      encProd
        (encProd encUnary (encProd encUnary encUnary))
        (encProd
          (encProd encUnary (encProd encUnary encUnary))
          (encProd
            (encProd encIntBin encIntBin)
            (encProd
              (encProd (encList (encList encNat)) (encList (encList (encList encIntBin))))
              (encProd
                (encProd encBits encBits)
                (encList (encList
                  (encProd (encList (encList encNat))
                    (encList (encList (encList encIntBin))))))))))
        ((ctx.numVars, ctx.numGroups, ctx.measRows),
          (ctx.jetOrder, ctx.precision, ctx.maxDegree),
          (ctx.node, ctx.denom),
          (ctx.varGroups, ctx.groupMeasMatrices),
          (ctx.indE, ctx.indU), ctx.groupEqLists) :=
  rfl

example (ctx : SubsetStepCtx) :
    encSubsetStepCtx ctx =
      encProd
        (encProd encUnary (encProd encUnary encUnary))
        (encProd
          (encProd encUnary encNat)
          (encProd
            (encProd encUnary (encProd encUnary encUnary))
            (encProd
              (encProd encIntBin encIntBin)
              (encProd
                (encProd (encList (encList encNat)) (encList (encList (encList encIntBin))))
                (encList (encList
                  (encProd (encList (encList encNat))
                    (encList (encList (encList encIntBin))))))))))
        ((ctx.numVars, ctx.numGroups, ctx.measRows),
          (ctx.measCount, ctx.entryCap),
          (ctx.jetOrder, ctx.precision, ctx.maxDegree),
          (ctx.node, ctx.denom),
          (ctx.varGroups, ctx.groupMeasMatrices), ctx.groupEqLists) :=
  rfl

example :
    validBranchEvalParams
      { numVars := 16, maxDegree := 2, factorIncidence := 1, factorWidth := 2,
        augmentedIncidence := 2, incidenceExponent := 1, numGroups := 2, numNodes := 2,
        rowBound := 1, intervalStart := 2, equations := [[[0, 1]]] } = true ∧
    validBranchEvalParams
      { numVars := 15, maxDegree := 2, factorIncidence := 1, factorWidth := 2,
        augmentedIncidence := 2, incidenceExponent := 1, numGroups := 2, numNodes := 2,
        rowBound := 1, intervalStart := 2, equations := [[[0, 1]]] } = false ∧
    validDesignShape 2 2 1 sampleDesign = true ∧
    validDesignShape 2 2 1 { sampleDesign with varGroups := [[[0, 1, 2, 3, 4]]] } = false ∧
    maxGroupDim 2 2 [[0, 1, 2], [3]] = 3 ∧
    maxGroupDim 1 2 [[0, 1, 2], [3]] = 2 ∧
    maxAllGroupDim 2 2 2 [[[0]], [[0, 1, 2], [3]]] = 3 := by decide +kernel

example : evalGroupFactorJet (sampleGrpCtx [false, false], (2, [false, true])) = [[1, 0]] ∧
    evalGroupFactorJet (sampleGrpCtx [false, false], (2, [true, false])) = [[0, 0]] ∧
    evalGroupFactorJet (sampleGrpCtx [false, true], (2, [true, false])) = [[0, 0]] ∧
    evalGroupFactorJet (sampleGrpCtx [false, false], (2, [false, false])) = [[0, 0]] ∧
    evalMeasPayload ([1], sampleMeasCtx) = some [[1, 0]] ∧
    evalMeasPayload ([3], sampleMeasCtx) = none ∧
    (measurementStepBody (((0, 0), [1]), (sampleMeasCtx, [[5, 7]]))).2 = [[6, 7]] ∧
    (measurementStepBody (((0, 0), [3]), (sampleMeasCtx, [[5, 7]]))).2 = [[5, 7]] ∧
    encGroupEvalCtx (sampleGrpCtx [false, false]) ≠ [] ∧
    encMeasStepCtx sampleMeasCtx ≠ [] ∧
    encSubsetStepCtx sampleSubCtx ≠ [] := by decide +kernel

example (inp : ((ℕ × ℕ) × List ℤ) × (MeasStepCtx × JetRows)) :
    measurementStepBody inp =
      (evalMeasPayload (inp.1.2, inp.2.1)).elim inp.2
        (fun pj => (inp.2.1, addJet inp.2.1.jetOrder inp.2.1.precision inp.2.2 pj)) :=
  measurementStepBody_eq inp

example : ComputableInPolyTime validBranchEvalParams encBranchEvalInput encBool ∧
    ComputableInPolyTime (fun d : ReplacementDesignData => validDesignShape 2 2 1 d)
      encReplacementDesignData encBool ∧
    ComputableInPolyTime evalGroupFactorJet
      (encProd encGroupEvalCtx (encProd encUnary encBits)) (encList (encList encIntBin)) :=
  ⟨computableInPolyTime_validBranchEvalParams,
   computableInPolyTime_validDesignShape (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop),
   computableInPolyTime_evalGroupFactorJet⟩

example : ∃ P : List ℤ × MeasStepCtx → ℕ,
    PolyBounded (fun wc => (encProd (encList encIntBin) encMeasStepCtx wc).length) P ∧
    ComputableInO evalMeasPayload (encProd (encList encIntBin) encMeasStepCtx)
      (encSilentOption (encList (encList encIntBin)))
      (fun wc =>
        (wc.2.numGroups * (2 ^ maxGroupDim wc.2.numVars wc.2.numGroups wc.2.varGroups + 1) + 1) *
          P wc) P :=
  exists_computableInO_measPayload

end CslibFrontierTests.BoundedIncidenceStepCert
