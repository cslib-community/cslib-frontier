/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.RehashExec
public import CslibFrontierTests.DataStructure.SubconstantSeedTestSupport
public import CslibFrontierTests.SubconstantParams
import CslibFrontier.Languages.Probabilistic.SupportEval
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Tests for `RehashExec`

Exercises `CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.RehashExec` via plain
`public import`:
* concrete 2-step `PaddedStep` chain `[stepDel, stepIns]` (`rootSetHi → rootSetLo → rootSetHi`)
  for `TreeSchedule.PaddedStep`, `TreeSchedule.mkDeleteStep`, `TreeSchedule.mkInsertStep`, and
  `TreeSchedule.ChainSteps`;
* explicit non-emptiness of `(canonP.execIdealSeedSteps rootSetHi [stepDel, stepIns]).support`,
  final-state global goodness via `TreeSchedule.mem_support_execIdealSeedSteps`, and the
  `1 / nFloor 1`-preserving bound `TreeSchedule.expectedCost_execIdealSeedSteps_le`.
-/

public section

namespace CslibFrontierTests.DataStructure.SubconstantRehashExec

open scoped ENNReal
open Cslib Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.OracleComp
open CslibFrontierTests.DataStructure.SubconstantSeedTestSupport
open CslibFrontierTests.SubconstantParams Finset

/-- First padded step deleting `sentinel0` from `rootSetHi` to `rootSetLo`. -/
@[expose] def stepDel : canonP.PaddedStep :=
  canonP.mkDeleteStep rootSetHi sentinel0 rootBounds_rootSetLo

/-- Second padded step inserting `sentinel0` back into `rootSetLo` to recover `rootSetHi`. -/
@[expose] def stepIns : canonP.PaddedStep :=
  canonP.mkInsertStep rootSetLo sentinel0
    (by simpa [rootSetLo, insert_erase sentinel0_mem_rootSetHi] using rootBounds_rootSetHi)

/-- `[stepDel, stepIns]` forms a valid sequential `ChainSteps` trace from `rootSetHi`. -/
theorem chain_del_ins : TreeSchedule.ChainSteps rootSetHi [stepDel, stepIns] :=
  ⟨rfl, rfl, trivial⟩

/-- Concrete non-vacuity witness for `execIdealSeedSteps` on `[stepDel, stepIns]`: verifies
support non-emptiness, global final-state goodness via `mem_support_execIdealSeedSteps`, and the
`1 / nFloor 1`-preserving query-count bound via `expectedCost_execIdealSeedSteps_le`. -/
theorem execIdealSeedSteps_del_ins_nonvacuous :
    let hcr := sublinearConcentrationReady
    let h := canonP.goodSeedLaw hcr
    let sts := [stepDel, stepIns]
    (canonP.nFloor 1 : ℝ≥0∞) * expectedCost h (canonP.levelQueryCost 1)
        (canonP.execIdealSeedSteps rootSetHi sts) ≤
      (canonP.cap : ℝ≥0∞) + 80 / (canonP.nFloor 1 : ℝ≥0∞) ∧
    (∃ seeds, seeds ∈ (canonP.execIdealSeedSteps rootSetHi sts).support) ∧
    ∀ seeds ∈ (canonP.execIdealSeedSteps rootSetHi sts).support,
      seeds.AllGoodSeeds rootSetHi := by
  intro hcr h sts
  have h80 : (40 : ℝ≥0∞) * (sts.length : ℝ≥0∞) = 80 := by
    simp [sts]
    norm_num
  obtain ⟨sWit, hsWit⟩ := (evalWith h (canonP.execIdealSeedSteps rootSetHi sts)).support_nonempty
  refine ⟨?_, ⟨sWit, mem_support_of_mem_support_evalWith hsWit⟩, fun seeds hs => ?_⟩
  · rw [← h80]
    exact TreeSchedule.expectedCost_execIdealSeedSteps_le hcr one_le_depth
      rootBounds_rootSetHi chain_del_ins
  · have hgood := TreeSchedule.mem_support_execIdealSeedSteps rootBounds_rootSetHi sts hs
    have hlast : (sts.map TreeSchedule.PaddedStep.postSet).getLastD rootSetHi = rootSetHi := by
      simp only [sts, List.map_cons, List.map_nil, List.getLastD_cons, List.getLastD_nil,
        stepIns, rootSetLo]
      exact insert_erase sentinel0_mem_rootSetHi
    rwa [hlast] at hgood

end CslibFrontierTests.DataStructure.SubconstantRehashExec
