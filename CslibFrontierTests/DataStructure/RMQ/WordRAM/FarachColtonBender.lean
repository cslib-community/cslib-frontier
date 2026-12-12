/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender
public import CslibFrontier.DataStructure.RMQ.WordRAM.LCA
public import CslibFrontier.DataStructure.RMQ.WordRAM.PM1Query

/-!
# Concrete End-to-End Tests for Farach-Colton–Bender `⟨O(n), O(1)⟩` RMQ and LCA on Word RAM

This test suite exercises every layer of
`CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender` on concrete, non-degenerate instances:

1. **Four-Russians `±1` RMQ (`m = 16`, `blockSize = 2`)**: concrete non-monotone `±1` sequence
   exercising same-block, adjacent-block, and multi-block macro sparse-table queries, plus a
   canonical `State.init` / `ComputesListInTime` execution witness for `pm1RmqProgram`.
2. **Rooted-Tree LCA (`n = 7` non-path branching tree)**: concrete tree with asymmetric depths,
   Euler tour (`length = 13`), `±1` depth invariant, ground-truth LCA verification, and canonical
   `State.init` / `ComputesListInTime` execution witness for `lcaProgram`.
3. **General Array RMQ (`n = 8` non-monotone array with ties)**: concrete array with duplicate
   minima and peaks, Cartesian tree RMQ-to-LCA reduction, decoded answer verification (uniquely
   identifying exact indices on non-tied ranges and exact minimum values on all ranges), and
   canonical `State.init` / `ComputesListInTime` execution witness for `rmqProgram`.
4. **Width-blindness and determinism**: checks `¬ReadsWidth` and `IsRandFree` across all three
   canonical Word-RAM programs.
-/

public section

namespace CslibFrontierTests.DataStructure.RMQ.WordRAM.FarachColtonBender

open Cslib.WordRAM
open Cslib.DataStructure.RMQ
open Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

/-! ### 1. Concrete `±1` RMQ Witness (`m = 16`, `blockSize = 2`, Multi-Block Sparse Table) -/

/-- Concrete `±1` depth sequence of length `16` with multiple local minima (`blockSize 16 = 2`). -/
@[expose] def pm1SampleArr (i : Fin 16) : ℕ :=
  match i.val with
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 3
  | 4 => 2 | 5 => 1 | 6 => 2 | 7 => 3
  | 8 => 2 | 9 => 1 | 10 => 0 | 11 => 1
  | 12 => 2 | 13 => 1 | 14 => 2 | 15 => 3
  | _ => 0

/-- Concrete `PM1RMQInput` with same-block `(0, 1)`, adjacent-block `(1, 3)`, and multi-block
spanning `(0, 7)`, `(2, 14)`, `(6, 15)`, `(11, 15)` queries. -/
@[expose] def pm1Sample : PM1RMQInput where
  len := 16
  len_pos := by decide
  depth := pm1SampleArr
  pm1 := by
    intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      simp [pm1SampleArr]
    | n + 15 => omega
  queries := [(0, 1), (1, 3), (0, 7), (2, 14), (6, 15), (11, 15)]
  queries_valid := by decide

/-- Block size, block count, mask count, and linear table-size bounds on `m = 16`. -/
theorem test_pm1_params :
    blockSize 16 = 2 ∧ numBlocks 16 = 8 ∧ numMasks 16 = 2 ∧
      numMasks 16 * (blockSize 16 * blockSize 16) ≤ 16 ∧
      (maxLog 16 + 1) * numBlocks 16 ≤ 4 * 16 := by
  refine ⟨by decide, by decide, by decide, microTableSize_le (by decide),
    sparseTableSize_le (by decide)⟩

/-- Ground-truth verification of `pm1BatchAnswers pm1Sample` on all six queries. -/
theorem test_pm1_ground_truth :
    (pm1BatchAnswers pm1Sample).length = 6 ∧
      decodeAnswer (pm1BatchAnswers pm1Sample) 0 = some 0 ∧
      decodeAnswer (pm1BatchAnswers pm1Sample) 2 = some 5 ∧
      decodeAnswer (pm1BatchAnswers pm1Sample) 3 = some 10 ∧
      decodeAnswer (pm1BatchAnswers pm1Sample) 4 = some 10 ∧
      decodeAnswer (pm1BatchAnswers pm1Sample) 5 = some 11 ∧
      (∀ j (hj : j < pm1Sample.queries.length),
        ∃ idx, decodeAnswer (pm1BatchAnswers pm1Sample) j = some idx ∧
          IsRMQ pm1Sample.depthFn pm1Sample.queries[j].1 pm1Sample.queries[j].2 idx) := by
  refine ⟨length_pm1BatchAnswers pm1Sample, by decide, by decide, by decide, by decide, by decide,
    fun j hj => isRMQ_decodeAnswer_pm1Batch pm1Sample hj⟩

/-- Non-vacuous canonical `WordRAM` execution witness for `pm1RmqProgram` on `pm1Sample` at
word width `w = 64` (from `State.init (encodePM1Input pm1Sample)`). -/
theorem test_pm1_wordram_exec :
    ∃ t, ExecutesList 64 pm1RmqProgram (State.init (encodePM1Input pm1Sample))
        (pm1BatchAnswers pm1Sample) t ∧
      t ≤ 247 * 16 + 75 * 6 + 81 := by
  have hvalid : Fits 64 (11 * pm1Sample.len + 3 * pm1Sample.queries.length + 10) ∧
      Fits 64 (pm1Sample.depthFn (pm1Sample.len - 1) + blockSize pm1Sample.len) := by decide
  have hfit : InputFits 64 (encodePM1Input pm1Sample) := by decide
  exact pm1RmqProgram_computesListInTime pm1Sample 64 hvalid hfit

/-! ### 2. Concrete Non-Path Rooted Tree (`n = 7`) and `lcaProgram` Witness -/

/-- Concrete 7-vertex branching rooted tree with unequal branch depths:
root `0`, children `0 ↦ [1, 2]`, `1 ↦ [3, 4]`, `2 ↦ [5]`, `4 ↦ [6]`. -/
@[expose] def sampleTree7 : RootedTree 7 where
  root := ⟨0, by decide⟩
  children
    | ⟨0, _⟩ => [⟨1, by decide⟩, ⟨2, by decide⟩]
    | ⟨1, _⟩ => [⟨3, by decide⟩, ⟨4, by decide⟩]
    | ⟨2, _⟩ => [⟨5, by decide⟩]
    | ⟨4, _⟩ => [⟨6, by decide⟩]
    | _ => []
  parent
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩ => ⟨0, by decide⟩
    | ⟨3, _⟩ => ⟨1, by decide⟩
    | ⟨4, _⟩ => ⟨1, by decide⟩
    | ⟨5, _⟩ => ⟨2, by decide⟩
    | ⟨6, _⟩ => ⟨4, by decide⟩
  depth
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
    | ⟨4, _⟩ => 2
    | ⟨5, _⟩ => 2
    | ⟨6, _⟩ => 3
  parent_root := rfl
  depth_root := rfl
  mem_children_iff := by decide
  children_nodup := by decide
  depth_of_ne_root := by decide

/-- Concrete batch LCA query instance on `sampleTree7`. -/
@[expose] def lcaSample : LCAInput where
  n := 7
  tree := sampleTree7
  queries := [
    (⟨3, by decide⟩, ⟨6, by decide⟩),
    (⟨6, by decide⟩, ⟨5, by decide⟩),
    (⟨1, by decide⟩, ⟨6, by decide⟩),
    (⟨4, by decide⟩, ⟨4, by decide⟩),
    (⟨3, by decide⟩, ⟨2, by decide⟩)]

/-- Verifies Euler tour length (`2 * 7 - 1 = 13`), `±1` Euler depth property, exact ground-truth
LCA outputs `[1, 0, 1, 4, 0]`, and `decodeAnswer_lcaBatch` on `lcaSample`. -/
theorem test_lca_ground_truth :
    sampleTree7.eulerTour.length = 13 ∧
      IsPM1 sampleTree7.eulerDepth 13 ∧
      lcaBatchAnswers lcaSample = [1, 0, 1, 4, 0] ∧
      (∀ j (hj : j < lcaSample.queries.length),
        decodeAnswer (lcaBatchAnswers lcaSample) j =
          some (sampleTree7.lca lcaSample.queries[j].1 lcaSample.queries[j].2).val) :=
  ⟨sampleTree7.length_eulerTour, sampleTree7.eulerDepth_pm1, by decide,
    fun j hj => decodeAnswer_lcaBatch lcaSample hj⟩

/-- Non-vacuous canonical `WordRAM` execution witness for `lcaProgram` on `lcaSample` at
word width `w = 64` (from `State.init (encodeLCAInput lcaSample)`). -/
theorem test_lca_wordram_exec :
    ∃ t, ExecutesList 64 lcaProgram (State.init (encodeLCAInput lcaSample))
        [1, 0, 1, 4, 0] t ∧
      t ≤ 558 * 7 + 87 * 5 + 111 := by
  have hvalid : Fits 64 (32 * lcaSample.n + 3 * lcaSample.queries.length + 16) := by
    simp [lcaSample, Fits]
  have hfit : InputFits 64 (encodeLCAInput lcaSample) := by decide
  have hgt : lcaBatchAnswers lcaSample = [1, 0, 1, 4, 0] := by decide
  rw [← hgt]
  exact lcaProgram_computesListInTime lcaSample 64 hvalid hfit

/-! ### 3. Concrete General Array RMQ (`n = 8` with Ties) and `rmqProgram` Witness -/

/-- Non-monotone array `[5, 2, 7, 2, 9, 1, 4, 1]` with duplicate minima (`2` and `1`) and peaks. -/
@[expose] def rmqSampleArr (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => 5 | 1 => 2 | 2 => 7 | 3 => 2
  | 4 => 9 | 5 => 1 | 6 => 4 | 7 => 1
  | _ => 0

/-- Concrete batch general-array RMQ instance on `rmqSampleArr`. -/
@[expose] def rmqSample : RMQInput where
  n := 8
  n_pos := by decide
  arr := rmqSampleArr
  queries := [
    (⟨0, by decide⟩, ⟨7, by decide⟩),
    (⟨0, by decide⟩, ⟨4, by decide⟩),
    (⟨2, by decide⟩, ⟨4, by decide⟩),
    (⟨2, by decide⟩, ⟨2, by decide⟩),
    (⟨4, by decide⟩, ⟨6, by decide⟩),
    (⟨6, by decide⟩, ⟨7, by decide⟩)]
  queries_le := by decide

/-- Verifies decoded `IsRMQ` optimality on all six queries of `rmqSample`, pinning down exact
unique minimum indices on non-tied ranges (`3, 2, 5, 7`) and exact minimum values on tied ranges
(`[0, 7] ↦ 1`, `[0, 4] ↦ 2`). -/
theorem test_rmq_ground_truth :
    (rmqBatchAnswers rmqSample).length = 6 ∧
      (∃ k, decodeAnswer (rmqBatchAnswers rmqSample) 0 = some k ∧ (k = 5 ∨ k = 7)) ∧
      (∃ k, decodeAnswer (rmqBatchAnswers rmqSample) 1 = some k ∧ (k = 1 ∨ k = 3)) ∧
      decodeAnswer (rmqBatchAnswers rmqSample) 2 = some 3 ∧
      decodeAnswer (rmqBatchAnswers rmqSample) 3 = some 2 ∧
      decodeAnswer (rmqBatchAnswers rmqSample) 4 = some 5 ∧
      decodeAnswer (rmqBatchAnswers rmqSample) 5 = some 7 := by
  obtain ⟨k0, hdec0, hrmq0⟩ := decodeAnswer_rmqBatch rmqSample (j := 0) (by decide)
  obtain ⟨k1, hdec1, hrmq1⟩ := decodeAnswer_rmqBatch rmqSample (j := 1) (by decide)
  obtain ⟨k2, hdec2, hrmq2⟩ := decodeAnswer_rmqBatch rmqSample (j := 2) (by decide)
  obtain ⟨k3, hdec3, hrmq3⟩ := decodeAnswer_rmqBatch rmqSample (j := 3) (by decide)
  obtain ⟨k4, hdec4, hrmq4⟩ := decodeAnswer_rmqBatch rmqSample (j := 4) (by decide)
  obtain ⟨k5, hdec5, hrmq5⟩ := decodeAnswer_rmqBatch rmqSample (j := 5) (by decide)
  have hk0 : k0 = 5 ∨ k0 = 7 := by
    have hle5 := hrmq0.min_le 5 (by decide) (by decide)
    have hlo := hrmq0.left_le
    have hhi := hrmq0.le_right
    simp only [rmqSample, List.getElem_cons_zero] at hlo hhi hle5
    match k0 with
    | 0 | 1 | 2 | 3 | 4 | 6 => simp [rmqSampleArr] at hle5
    | 5 => exact Or.inl rfl
    | 7 => exact Or.inr rfl
    | _ + 8 => omega
  have hk1 : k1 = 1 ∨ k1 = 3 := by
    have hle1 := hrmq1.min_le 1 (by decide) (by decide)
    have hlo := hrmq1.left_le
    have hhi := hrmq1.le_right
    simp only [rmqSample, List.getElem_cons_succ, List.getElem_cons_zero] at hlo hhi hle1
    match k1 with
    | 0 | 2 | 4 => simp [rmqSampleArr] at hle1
    | 1 => exact Or.inl rfl
    | 3 => exact Or.inr rfl
    | _ + 5 => omega
  have hk2 : k2 = 3 := by
    have hle3 := hrmq2.min_le 3 (by decide) (by decide)
    have hlo := hrmq2.left_le
    have hhi := hrmq2.le_right
    simp only [rmqSample, List.getElem_cons_succ, List.getElem_cons_zero] at hlo hhi hle3
    match k2 with
    | 2 | 4 => simp [rmqSampleArr] at hle3
    | 3 => rfl
    | 0 | 1 | _ + 5 => omega
  have hk3 : k3 = 2 := by
    have hlo := hrmq3.left_le
    have hhi := hrmq3.le_right
    simp only [rmqSample, List.getElem_cons_succ, List.getElem_cons_zero] at hlo hhi
    omega
  have hk4 : k4 = 5 := by
    have hle5 := hrmq4.min_le 5 (by decide) (by decide)
    have hlo := hrmq4.left_le
    have hhi := hrmq4.le_right
    simp only [rmqSample, List.getElem_cons_succ, List.getElem_cons_zero] at hlo hhi hle5
    match k4 with
    | 4 | 6 => simp [rmqSampleArr] at hle5
    | 5 => rfl
    | 0 | 1 | 2 | 3 | _ + 7 => omega
  have hk5 : k5 = 7 := by
    have hle7 := hrmq5.min_le 7 (by decide) (by decide)
    have hlo := hrmq5.left_le
    have hhi := hrmq5.le_right
    simp only [rmqSample, List.getElem_cons_succ, List.getElem_cons_zero] at hlo hhi hle7
    match k5 with
    | 6 => simp [rmqSampleArr] at hle7
    | 7 => rfl
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 8 => omega
  exact ⟨length_rmqBatchAnswers rmqSample, ⟨k0, hdec0, hk0⟩, ⟨k1, hdec1, hk1⟩,
    hk2 ▸ hdec2, hk3 ▸ hdec3, hk4 ▸ hdec4, hk5 ▸ hdec5⟩

/-- Non-vacuous canonical `WordRAM` execution witness for `rmqProgram` on `rmqSample` at
word width `w = 64` (from `State.init (encodeRMQInput rmqSample)`). -/
theorem test_rmq_wordram_exec :
    ∃ t, ExecutesList 64 rmqProgram (State.init (encodeRMQInput rmqSample))
        (rmqBatchAnswers rmqSample) t ∧
      t ≤ 640 * 8 + 87 * 6 + 142 := by
  have hvalid : Fits 64 (38 * rmqSample.n + 3 * rmqSample.queries.length + 16) := by
    simp [rmqSample, Fits]
  have hfit : InputFits 64 (encodeRMQInput rmqSample) := by decide
  exact rmqProgram_computesListInTime rmqSample 64 hvalid hfit

/-! ### 4. Width-Blindness and Determinism -/

/-- All three canonical Word-RAM programs are width-blind (`¬ReadsWidth`) and deterministic
(`IsRandFree`). -/
theorem test_width_blind_and_deterministic :
    ¬pm1RmqProgram.ReadsWidth ∧ pm1RmqProgram.IsRandFree ∧
      ¬lcaProgram.ReadsWidth ∧ lcaProgram.IsRandFree ∧
      ¬rmqProgram.ReadsWidth ∧ rmqProgram.IsRandFree :=
  ⟨pm1RmqProgram_not_readsWidth, pm1RmqProgram_isRandFree,
   lcaProgram_not_readsWidth, lcaProgram_isRandFree,
   rmqProgram_not_readsWidth, rmqProgram_isRandFree⟩

end CslibFrontierTests.DataStructure.RMQ.WordRAM.FarachColtonBender
