/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeRouting
public import CslibFrontierTests.SubconstantParams

/-!
# Shared Test Fixtures for Subconstant-Redundancy Seed Samplers

Shared `canonicalSchedule sublinearRegime` root-occupancy fixtures (`canonP`, `zero_lt_depth`,
`one_le_depth`, `rootSetHi`, `card_rootSetHi`, `sentinel0`, `sentinel0_mem_rootSetHi`, `rootSetLo`,
`card_rootSetLo`, `rootBounds_rootSetHi`, `rootBounds_rootSetLo`) reused across
`SubconstantSingleNodeExec`, `SubconstantSeedTruncExec`, and `SubconstantRehashExec`.
-/

public section

namespace CslibFrontierTests.DataStructure.SubconstantSeedTestSupport

open Cslib
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open CslibFrontierTests.SubconstantParams
open Finset

/-- Canonical sublinear-regime schedule shared across seed-sampler test suites. -/
abbrev canonP : TreeSchedule := canonicalSchedule sublinearRegime

/-- Positive depth of `canonP`. -/
theorem zero_lt_depth : 0 < canonP.depth :=
  Nat.lt_of_lt_of_le Nat.zero_lt_two canonP.two_le_depth

/-- Depth of `canonP` is at least `1`. -/
theorem one_le_depth : 1 ≤ canonP.depth :=
  Nat.le_trans (by decide) canonP.two_le_depth

/-- Initial padded domain of `canonP.initPaddedDict`. -/
@[expose] def rootSetHi : Finset (Fin canonP.paddedUniv) :=
  canonP.paddedDom canonP.initPaddedDict

/-- Cardinality of `rootSetHi` equals `canonP.cap`. -/
theorem card_rootSetHi : #rootSetHi = canonP.cap := by
  dsimp only [rootSetHi]
  rw [canonP.paddedDom_initPaddedDict, card_map, card_univ, Fintype.card_fin]

/-- First sentinel key of `canonP`. -/
@[expose] def sentinel0 : Fin canonP.paddedUniv :=
  canonP.sentinelKey ⟨0, Nat.lt_of_lt_of_le (by decide) canonP.two_le_cap⟩

/-- `sentinel0` belongs to `rootSetHi`. -/
theorem sentinel0_mem_rootSetHi : sentinel0 ∈ rootSetHi := by
  dsimp only [rootSetHi, sentinel0]
  rw [canonP.paddedDom_initPaddedDict, mem_map]
  exact ⟨⟨0, Nat.lt_of_lt_of_le (by decide) canonP.two_le_cap⟩, mem_univ _, rfl⟩

/-- Root key set obtained by erasing `sentinel0` from `rootSetHi`. -/
@[expose] def rootSetLo : Finset (Fin canonP.paddedUniv) :=
  rootSetHi.erase sentinel0

/-- Cardinality of `rootSetLo` equals `canonP.cap - 1`. -/
theorem card_rootSetLo : #rootSetLo = canonP.cap - 1 := by
  dsimp only [rootSetLo]
  rw [card_erase_of_mem sentinel0_mem_rootSetHi, card_rootSetHi]

/-- `rootSetHi` satisfies the root occupancy window of `canonP`. -/
theorem rootBounds_rootSetHi :
    canonP.nLow 0 ≤ #rootSetHi ∧ #rootSetHi ≤ canonP.nHigh 0 :=
  ⟨canonP.matchesExternal_initPaddedDict.card_lo, canonP.matchesExternal_initPaddedDict.card_hi⟩

/-- `rootSetLo` satisfies the root occupancy window of `canonP`. -/
theorem rootBounds_rootSetLo :
    canonP.nLow 0 ≤ #rootSetLo ∧ #rootSetLo ≤ canonP.nHigh 0 := by
  dsimp only [TreeSchedule.nLow, TreeSchedule.nHigh]
  rw [card_rootSetLo]
  exact ⟨le_rfl, Nat.sub_le _ _⟩

end CslibFrontierTests.DataStructure.SubconstantSeedTestSupport
