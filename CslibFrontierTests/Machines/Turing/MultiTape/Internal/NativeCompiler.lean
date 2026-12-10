/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Replicate

/-! # Checked boundary clients for the named native compiler primitives -/

set_option linter.privateModule false

namespace CslibFrontierTests.Internal.NativeCompilerWitness

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Turing.MultiTapeTM.Internal
  Turing.MultiTapeTM.Internal.NativeCompiler

private def malformedReframe : NativeCompiler (fun word => delimit (undelimit word))
    encBits encBits :=
  (NativeCompiler.encodeFrame encBits).comp NativeCompiler.undelimitDecoder

example : delimit (undelimit [true]) = [false] := by decide

example : malformedReframe.table.toTM.ComputesTidilyInTimeAndSpace [true] [false]
    (malformedReframe.time [true]) (malformedReframe.workspace [true]) := by
  simpa [undelimit, delimit] using malformedReframe.computes [true]

example : encProd encBool encBool (false, true) ≠ encProd encBool encBool (true, true) := by
  decide

/-! ## Codec boundaries -/

example :
    (optionSome encUnary).outputBits 3 = 4 ∧
      (sumInl encUnary encBool).outputBits 3 = 4 ∧
      (sumInr encUnary encBool).outputBits true = 2 ∧
      (framedValue encUnary).outputBits 3 = 7 ∧
      (undelimitValue encUnary).outputBits 3 = 3 := by
  decide

example :
    isEmpty.outputBits [] = 1 ∧ isEmpty.outputBits [true] = 1 ∧
      unaryIsZero.outputBits 0 = 1 ∧ unaryPred.outputBits 0 = 0 ∧
      unaryPred.outputBits 3 = 2 ∧
      boolToTest.outputBits false = 0 ∧ boolToTest.outputBits true = 1 ∧
      (optionIsSomeBool encUnary).outputBits none = 1 ∧
      (optionIsSomeBool encUnary).outputBits (some 3) = 1 ∧
      (optionIsSomeTest encUnary).outputBits none = 0 ∧
      (optionIsSomeTest encUnary).outputBits (some 3) = 1 ∧
      unaryIsZeroTest.outputBits 0 = 1 ∧ unaryIsZeroTest.outputBits 1 = 0 := by
  decide

-- Dangling final marker is discarded rather than becoming an additional empty frame.
example :
    (frames [true, false, true]).map List.length = [1] ∧
      unaryListDecoder.outputBits [true, false, true] = 3 := by
  have hframes : frames [true, false, true] = [[false]] := by
    rw [frames_of_ne_nil (by decide)]
    simp [frames_nil]
  constructor
  · rw [hframes]
    rfl
  · simp only [NativeCompiler.outputBits, hframes, List.map_cons, List.map_nil, encList_cons,
      encList_nil, encUnary_apply, length_delimit, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]

/-! ## Comparison, equality, Nat, IntBinary, Replicate, Sum, List, FirstMatch -/

example :
    unaryLtBool.outputBits (0, 0) = 1 ∧ unaryLtBool.outputBits (0, 1) = 1 ∧
      unaryLtTest.outputBits (0, 0) = 0 ∧ unaryLtTest.outputBits (0, 1) = 1 ∧
      unaryLtTest.outputBits (3, 2) = 0 ∧
      (wordEqBool encUnary).outputBits (2, 2) = 1 ∧
      (wordEqBool encUnary).outputBits (2, 3) = 1 ∧
      (wordEqTest encUnary).outputBits (2, 2) = 1 ∧
      (wordEqTest encUnary).outputBits (2, 3) = 0 := by
  decide

example :
    natSucc.outputBits 0 = 1 ∧ natSucc.outputBits 3 = 3 ∧
      natPred.outputBits 0 = 0 ∧ natPred.outputBits 4 = 2 ∧
      natIsZeroBool.outputBits 0 = 1 ∧ natIsZeroBool.outputBits 1 = 1 ∧
      natIsZeroTest.outputBits 0 = 1 ∧ natIsZeroTest.outputBits 1 = 0 ∧
      unaryTrueListCompiler.outputBits 0 = 0 ∧ unaryTrueListCompiler.outputBits 3 = 9 ∧
      (replicateUnaryCompiler encUnary).outputBits (4, 0) = 0 ∧
      (replicateUnaryCompiler encUnary).outputBits (4, 2) = 18 := by
  decide

-- Long borrow without leading zero and underflow to empty word.
example :
    natSub.table.toTM.ComputesInTimeAndSpace (encProd encNat encNat (65536, 1))
      (List.replicate 16 true) (natSub.time (65536, 1)) (natSub.workspace (65536, 1)) ∧
    natSub.table.toTM.ComputesInTimeAndSpace (encProd encNat encNat (1, 65536))
      [] (natSub.time (1, 65536)) (natSub.workspace (1, 65536)) := by
  have h (p : ℕ × ℕ) := natSub.computesInTimeAndSpace p
  have e₁ : encNat (65536 - 1) = List.replicate 16 true := by decide +kernel
  have e₂ : encNat (1 - 65536) = [] := by decide +kernel
  exact ⟨e₁ ▸ h (65536, 1), e₂ ▸ h (1, 65536)⟩

example :
    (sumTag encUnary encBool).outputBits (Sum.inl 3) = 1 ∧
      (sumTag encUnary encBool).outputBits (Sum.inr true) = 1 ∧
      (sumLeftD 5 encUnary encBool).outputBits (Sum.inl 3) = 3 ∧
      (sumLeftD 5 encUnary encBool).outputBits (Sum.inr true) = 5 ∧
      (sumRightD false encUnary encBool).outputBits (Sum.inl 3) = 1 ∧
      (sumRightD false encUnary encBool).outputBits (Sum.inr true) = 1 ∧
      (optionGetD 9 encUnary).outputBits none = 9 ∧
      (optionGetD 9 encUnary).outputBits (some 3) = 3 ∧
      (listHeadD 9 encUnary).outputBits [] = 9 ∧
      (listHeadD 9 encUnary).outputBits [3, 4] = 3 ∧
      (listGetDUnary 9 encUnary).outputBits ([3, 4], 1) = 4 ∧
      (listGetDUnary 9 encUnary).outputBits ([3, 4], 2) = 9 := by
  decide

example :
    (listConsCompiler encUnary).outputBits (3, [1, 2]) = 15 ∧
      (listTailCompiler encUnary).outputBits [3, 1, 2] = 8 ∧
      (listTailCompiler encUnary).outputBits [] = 0 ∧
      (listAppendCompiler encUnary).outputBits ([1], [2]) = 8 ∧
      (optionToListCompiler encUnary).outputBits (some 2) = 5 ∧
      (optionToListCompiler encUnary).outputBits none = 0 ∧
      (listGet?NatCompiler encUnary).outputBits ([], 0) = 0 ∧
      (listGet?NatCompiler encUnary).outputBits ([3, 4], 0) = 4 ∧
      (listGet?NatCompiler encUnary).outputBits ([3, 4], 2) = 0 ∧
      (listGetDNatCompiler 9 encUnary).outputBits ([], 0) = 9 ∧
      (listGetDNatCompiler 9 encUnary).outputBits ([3, 4], 0) = 3 ∧
      (listGetDNatCompiler 9 encUnary).outputBits ([3, 4], 2) = 9 ∧
      (listMapCompiler encUnary encUnary unaryPred).outputBits [3, 0, 2] = 9 ∧
      listZipWithLeft 0 Prod.fst [1, 2] [3] = [1, 2] ∧
      (listZipWithLeftCompiler 0 encUnary encUnary encUnary
        (NativeCompiler.first encUnary encUnary)).outputBits ([1, 2], [3]) = 8 ∧
      (listReplaceUnaryCompiler encUnary).outputBits ([1, 2, 3], 1, 4) = 19 ∧
      (listReplaceUnaryCompiler encUnary).outputBits ([1, 2, 3], 3, 4) = 15 := by
  decide

example :
    firstMatch (([] : List (ℕ × ℕ)), 1) = none ∧
      firstMatch ([(1, 7), (2, 8), (1, 9)], 1) = some 7 ∧
      firstMatch ([(1, 7), (2, 8), (1, 9)], 3) = none ∧
      (firstMatchCompiler encUnary encUnary).outputBits ([], 1) = 0 ∧
      (firstMatchCompiler encUnary encUnary).outputBits ([(1, 7), (2, 8), (1, 9)], 1) = 8 ∧
      (firstMatchCompiler encUnary encUnary).outputBits ([(1, 7)], 3) = 0 := by
  decide

/-! ## Universal and deterministic step boundaries -/

example :
    intUnaryPayloadCompiler.outputBits (4 : ℤ) = 4 ∧
      intUnaryPayloadCompiler.outputBits (-3 : ℤ) = 2 ∧
      intUnaryNonnegativeTest.outputBits (4 : ℤ) = 1 ∧
      intUnaryNonnegativeTest.outputBits (-3 : ℤ) = 0 ∧
      intSucc.outputBits (-1 : ℤ) = 1 ∧ intPred.outputBits (0 : ℤ) = 1 ∧
      tapeRead.outputBits ⟨0, [], []⟩ = 0 ∧
      tapeRead.outputBits ⟨0, [], [some 4]⟩ = 5 ∧
      reads.outputBits [⟨0, [], [some 1]⟩, ⟨0, [], []⟩] = 6 ∧
      inputSymbol.outputBits ([5, 2], 0) = 0 ∧
      inputSymbol.outputBits ([5, 2], 1) = 6 ∧
      inputSymbol.outputBits ([5, 2], 3) = 0 ∧
      moveInput.outputBits (3, none, .zero) = 2 ∧
      moveInput.outputBits (3, none, .neg) = 2 ∧
      moveInput.outputBits (0, none, .pos) = 1 ∧
      moveInput.outputBits (3, some 7, .pos) = 3 ∧
      moveInput.outputBits (3, none, .pos) = 2 := by
  decide

example :
    let tape : Tape := ⟨0, [], [some 1]⟩
    tapeApply.outputBits (tape, some (some 4), .zero) =
        (eTape (tape.write (some 4))).length ∧
      applyTapes.outputBits ([tape], []) = (encList eTape [tape]).length := by
  decide

example :
    let description : Desc := ⟨0, 0, []⟩
    let halted : SCfg := ⟨none, 1, []⟩
    let active : SCfg := ⟨some 0, 1, []⟩
    (Universal.stepWith description halted none).1.state = none ∧
      (Universal.stepWith description halted none).1.inputPos = 1 ∧
      (Universal.stepWith description halted none).2 = none ∧
      (Universal.stepWith description active none).1.state = none := by
  decide

example :
    let cfg : SCfg := ⟨some 0, 1, []⟩
    let key : Key := ⟨0, none, []⟩
    let firstAction : Act := ⟨0, [], some 3, some 1⟩
    let secondAction : Act := ⟨0, [], some 4, some 2⟩
    let description : Desc := ⟨0, 0, [(key, firstAction), (key, secondAction)]⟩
    (Universal.stepWith description cfg none).1.state = some 1 ∧
      (Universal.stepWith description cfg none).1.inputPos = 1 ∧
      (Universal.stepWith description cfg none).2 = some 3 ∧
      stepWithCompiler.outputBits (description, cfg, none) =
        (encProd eCfg eSym (Universal.stepWith description cfg none)).length := by
  decide

end CslibFrontierTests.Internal.NativeCompilerWitness
