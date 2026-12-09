/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.ScanMachine

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.LogCFL.ScanMachine`
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.LogCFL.ScanMachine

open Cslib.Complexity.LogCFL.UniformScan
open _root_.Turing _root_.Turing.MultiTapeTM

/-- Sample `ScanState` constructor used by concrete callback tests. -/
@[expose] def sampleState (ph : ScanPhase) (res : Bool := false)
    (pushBit : Bool := false) (guessRem : ℕ := 0) : ScanState :=
  { cfg := ⟨0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 0, []⟩⟩
    phase := ph
    resultAccept := res
    outer := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    scan := ⟨0, 0, 0, 0, 0, false, 0, false⟩
    dfs := ⟨0, 0, 0, pushBit, 0, guessRem, 0, false⟩ }

example : phaseList.length = 17 ∧ phaseCode .initSeed = 0 ∧ phaseCode .haltDone = 16 :=
  ⟨rfl, rfl, rfl⟩

example (ph : ScanPhase) : phaseList.getD (phaseCode ph) .haltReject = ph :=
  phaseList_getD_phaseCode ph

example :
    scanHalted (sampleState .haltDone true) = true ∧
    scanAccept (sampleState .haltDone true) = true ∧
    scanAccept (sampleState .haltDone false) = false ∧
    scanHalted (sampleState .haltReject true) = true ∧
    scanAccept (sampleState .haltReject true) = false ∧
    scanHalted (sampleState .initSeed) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    scanBranches (sampleState .scanBranch) = true ∧
    scanBranches (sampleState .dfsGuessOr false false 2) = true ∧
    scanBranches (sampleState .dfsGuessOr false false 0) = false ∧
    scanBranches (sampleState .dfsStep) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

example :
    scanStackOp (sampleState .dfsPushDelim) = .push none ∧
    scanStackOp (sampleState .dfsPushBit false true) = .push (some true) ∧
    scanStackOp (sampleState .dfsPushBit false false) = .push (some false) ∧
    scanStackOp (sampleState .dfsPopBit) = .pop ∧
    scanStackOp (sampleState .dfsPopDone) = .pop ∧
    scanStackOp (sampleState .outerLoop) = .stay :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example : encScanState (sampleState .initSeed) ≠ encScanState (sampleState .haltDone) :=
  fun h => by cases encScanState.injective h

example (M : AuxPDA 1 Bool Bool Bool) (w : List Bool) :
    (scanStart encBits M 1 1 1 w).phase = .initSeed ∧
    (scanStart encBits M 1 1 1 w).resultAccept = false :=
  ⟨rfl, rfl⟩

example (M : AuxPDA 1 Bool Bool Bool) (cSpace At Dt : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanStart encBits M cSpace At Dt) encBits encScanState
      (fun w => Nat.log2 (encBits w).length + 1) ∧
    ComputableInSpace (scanQuery (k := 1) (StackSym := Bool) (State := Bool) cSpace)
      encScanState encNat (fun st => (encScanState st).length) ∧
    ComputableInSpace scanHalted encScanState encBool (fun st => (encScanState st).length) ∧
    ComputableInSpace scanAccept encScanState encBool (fun st => (encScanState st).length) ∧
    ComputableInSpace scanBranches encScanState encBool (fun st => (encScanState st).length) ∧
    ComputableInSpace scanStackOp encScanState encStackOp (fun st => (encScanState st).length) ∧
    ComputableInSpace (scanMachine M cSpace targetAccept).next
      (encProd encScanState encStepEnv) encScanState
      (fun p => (encProd encScanState encStepEnv p).length) :=
  ⟨scanStart_inSpace encBits M cSpace At Dt, scanQuery_inSpace cSpace, scanHalted_inSpace,
   scanAccept_inSpace, scanBranches_inSpace, scanStackOp_inSpace,
   scanNext_inSpace M cSpace targetAccept⟩

end CslibFrontierTests.Computability.Complexity.Classes.LogCFL.ScanMachine
