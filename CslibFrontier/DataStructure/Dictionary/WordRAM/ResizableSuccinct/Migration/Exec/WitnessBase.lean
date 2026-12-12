/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.StreamStep
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard

/-!
# Retained `RealizesBounded` Witnesses and Scratch Budget for Epoch Migration

Internal module retaining the `RealizesBounded.Witness` instances and combined scratch-register
budget `scratchMigrate` shared across `Migration.Exec` submodules.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM.Realization

/-- Retained `RealizesBounded` witness for `computeTargetCapProg`. -/
noncomputable def wTargetCap := randFreeWitness realizesBounded_computeTargetCap
/-- Retained `RealizesBounded` witness for `writeEpochParamsGenProg`. -/
noncomputable def wWriteParams := randFreeWitness realizesBounded_writeEpochParamsGen
/-- Retained `RealizesBounded` witness for `copyRightwardProg`. -/
noncomputable def wCopyRight := randFreeWitness realizesBounded_copyRightward
/-- Retained `RealizesBounded` witness for `copyLeftwardProg`. -/
noncomputable def wCopyLeft := randFreeWitness realizesBounded_copyLeftward
/-- Retained `RealizesBounded` witness for `initNewEpochMetaProg`. -/
noncomputable def wInitNewMeta := randFreeWitness realizesBounded_initNewEpochMeta
/-- Retained `RealizesBounded` witness for `readOldItemKeyValGenProg`. -/
noncomputable def wReadOldKV := randFreeWitness realizesBounded_readOldItemKeyValGen
/-- Retained `RealizesBounded` witness for `streamInsertFreshGenProg`. -/
noncomputable def wStreamIns := randFreeWitness realizesBounded_streamInsertFreshGen
/-- Retained `RealizesBounded` witness for `streamAllItemsProg`. -/
noncomputable def wStreamAll := randFreeWitness realizesBounded_streamAllItems

@[simp] theorem isRandFree_wTargetCap {r : ℕ} (fr : Fin r) (src tmp) :
    (wTargetCap.code fr src tmp).IsRandFree := isRandFree_randFreeWitness ..
@[simp] theorem isRandFree_wWriteParams {r : ℕ} (fr : Fin r) (src tmp) :
    (wWriteParams.code fr src tmp).IsRandFree := isRandFree_randFreeWitness ..
@[simp] theorem isRandFree_wCopyRight {r : ℕ} (fr : Fin r) (src tmp) :
    (wCopyRight.code fr src tmp).IsRandFree := isRandFree_randFreeWitness ..
@[simp] theorem isRandFree_wCopyLeft {r : ℕ} (fr : Fin r) (src tmp) :
    (wCopyLeft.code fr src tmp).IsRandFree := isRandFree_randFreeWitness ..
@[simp] theorem isRandFree_wInitNewMeta {r : ℕ} (fr : Fin r) (src tmp) :
    (wInitNewMeta.code fr src tmp).IsRandFree := isRandFree_randFreeWitness ..
@[simp] theorem isRandFree_wReadOldKV {r : ℕ} (fr : Fin r) (src tmp) :
    (wReadOldKV.code fr src tmp).IsRandFree := isRandFree_randFreeWitness ..
@[simp] theorem isRandFree_wStreamIns {r : ℕ} (fr : Fin r) (src tmp) :
    (wStreamIns.code fr src tmp).IsRandFree := isRandFree_randFreeWitness ..
@[simp] theorem isRandFree_wStreamAll {r : ℕ} (fr : Fin r) (src tmp) :
    (wStreamAll.code fr src tmp).IsRandFree := isRandFree_randFreeWitness ..

/-- Combined `RealizesBounded` scratch-register budget above register `160` across all epoch
migration subroutines. -/
noncomputable def scratchMigrate : ℕ :=
  max (1 + wItemWords.scratchSize + 1) <|
  max (1 + wTargetCap.scratchSize + 1) <|
  max (2 + wWriteParams.scratchSize + 1) <|
  max (0 + wCopyRight.scratchSize + 1) <|
  max (0 + wCopyLeft.scratchSize + 1) <|
  max (0 + wInitNewMeta.scratchSize + 1) <|
  max (2 + wReadOldKV.scratchSize + 1) <|
  max (0 + wStreamIns.scratchSize + 1)
      (1 + wStreamAll.scratchSize + 1)

theorem scratch_wItemWords_le : 1 + wItemWords.scratchSize + 1 ≤ scratchMigrate :=
  le_max_left _ _
theorem scratch_wTargetCap_le : 1 + wTargetCap.scratchSize + 1 ≤ scratchMigrate :=
  le_max_of_le_right (le_max_left _ _)
theorem scratch_wWriteParams_le : 2 + wWriteParams.scratchSize + 1 ≤ scratchMigrate :=
  le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
theorem scratch_wCopyRight_le : 0 + wCopyRight.scratchSize + 1 ≤ scratchMigrate :=
  le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
theorem scratch_wCopyLeft_le : 0 + wCopyLeft.scratchSize + 1 ≤ scratchMigrate :=
  le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_left _ _))))
theorem scratch_wInitNewMeta_le : 0 + wInitNewMeta.scratchSize + 1 ≤ scratchMigrate :=
  le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
theorem scratch_wReadOldKV_le : 2 + wReadOldKV.scratchSize + 1 ≤ scratchMigrate :=
  le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))
theorem scratch_wStreamIns_le : 0 + wStreamIns.scratchSize + 1 ≤ scratchMigrate :=
  le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))
theorem scratch_wStreamAll_le : 1 + wStreamAll.scratchSize + 1 ≤ scratchMigrate :=
  le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))))))

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
