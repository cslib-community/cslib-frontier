/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the framed right-nested `encProd` layouts of the purely
-- private `enc_structure` encodings `encApplyGroupPar`, `encBuildBasePar`, and `encMeasAssigned`
-- (on private structures `ApplyGroupPar`, `BuildBasePar`, and `MeasAssigned`) in
-- `PolyTime.BooleanAnalysis.BoundedIncidenceStepCert`.
import all CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceStepCert

/-!
# Encoding layout tests for `PolyTime.BooleanAnalysis.BoundedIncidenceStepCert`

Checked equalities verifying the framed right-nested `encProd` layouts of the purely private
`enc_structure` encodings `encApplyGroupPar`, `encBuildBasePar`, and `encMeasAssigned` (for
`ApplyGroupPar`, `BuildBasePar`, and `MeasAssigned`): `encApplyGroupPar` and `encBuildBasePar`
preserve their former nested `encProd` layouts bit-for-bit, while `encMeasAssigned` flattens a
left-nested private helper tuple without changing any public encoded words.
-/

namespace Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

open Turing.MultiTapeTM

example (n i : ℕ) (vg : List ℕ) (ug : List Bool) :
    encApplyGroupPar ⟨n, i, vg, ug⟩ =
      encProd encNat (encProd encNat (encProd (encList encNat) encBits)) (n, (i, (vg, ug))) := rfl

example (n : ℕ) (vgs : List (List ℕ)) (reps : List (List Bool)) :
    encBuildBasePar ⟨n, vgs, reps⟩ =
      encProd encUnary (encProd (encList (encList encNat)) (encList encBits))
        (n, (vgs, reps)) := rfl

example (target : List ℤ) (ctx : MeasStepCtx) (base : List Bool) :
    encMeasAssigned ⟨target, ctx, base⟩ =
      encProd (encList encIntBin) (encProd encMeasStepCtx encBits) (target, (ctx, base)) := rfl

end Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
