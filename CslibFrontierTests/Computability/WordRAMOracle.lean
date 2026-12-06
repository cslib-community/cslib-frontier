/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.Oracle

/-!
# Tests and concrete witnesses for Oracle Word-RAM

* **T1 (Embedding):** `IsOracleFree` embedding agrees two-way with `WordRAM.runRand` and
  deterministic `WordRAM.Runs` / `Executes` (`retConst_embeds_two_way`, `retConst_evals`).
* **T2 (Safety, slice overflow, packing bounds & marshalling clock):** faults cleanly on non-`w`-bit
  reply words, oversized reply lengths, `decodeRep = none`, and request/reply slice address
  overflow (`w = 2, base = 3, len = 2`); `WordOracleCodec.packed` tests malformed request
  truncation (`[3, 1]` and `[1]`) and `3`-bit replies at `w = 2`; successful calls charge
  `1 + reqLen + repLen` ticks (`1` atomic step plus `reqLen + repLen` idle `.marshalling` ticks).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMOracle

open Cslib Cslib.WordRAM Cslib.Probability

/-! ### T1: Two-way `IsOracleFree` embedding with `runRand` and deterministic `Executes` -/

/-- Two-instruction base Word-RAM program returning `7`. -/
private def retConstBase : Program .standard 1 :=
  [.op (.const 0 7), .halt 0]

/-- Lifted oracle-free `OracleProgram` corresponding to `retConstBase`. -/
private def retConstOracle : OracleProgram .standard 1 Unit :=
  OracleProgram.ofProgram retConstBase

private theorem retConstOracle_isOracleFree : retConstOracle.IsOracleFree :=
  OracleProgram.ofProgram_isOracleFree retConstBase

private theorem retConstOracle_isRandFree : retConstOracle.IsRandFree := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  rcases List.mem_cons.mp hj with rfl | hj
  · trivial
  · rcases List.mem_singleton.mp hj with rfl; trivial

private theorem retConst_embeds_two_way :
    (∃ d, runOracle 4 retConstOracle 2 (.running (.init [])) = pure (OracleCfg.halted 7 d)) ↔
      ∃ n ≤ 2, Executes 4 retConstBase (.init []) 7 n := by
  have h := exists_data_runOracleWith_eq_pure_halted_iff_executes
    (doQuery := queryWithCodec (.packed 4))
    (w := 4) (T := 2) (s := .init []) (v := 7)
    retConstOracle_isOracleFree retConstOracle_isRandFree
  simpa [retConstOracle, runOracle, runOracleCodec] using h

private theorem retConst_evals :
    ∃ d, runOracle 4 retConstOracle 2 (.running (.init [])) = pure (OracleCfg.halted 7 d) := by
  refine retConst_embeds_two_way.mpr
    ⟨2, le_rfl, ⟨⟨1, (Data.init (r := 1) []).set 0 7⟩, 1, ?_, ?_, rfl⟩⟩
  · refine Relation.RelatesInSteps.tail _ _ _ _ (.refl _) ?_
    simp [Next, State.init, step, retConstBase, Op.eval, Data.put, Fits]
  · simp [step, retConstBase]

/-! ### T2: Clean faulting, slice overflow, packing bounds, and marshalling clock -/

private theorem finishOracleStep_faults_on_non_w_bit_word :
    finishOracleStep 4 (State.init (r := 2) []) 1 0 1 (some [16]) = .faulted := by
  simp [finishOracleStep, OracleReplyValid, Fits]

private theorem finishOracleStep_faults_on_length_overflow :
    finishOracleStep 1 (State.init (r := 2) []) 1 0 1 (some [0, 0]) = .faulted := by
  simp [finishOracleStep, OracleReplyValid, Fits]

private theorem finishOracleStep_faults_on_none :
    finishOracleStep 4 (State.init (r := 2) []) 1 0 1 none = .faulted := rfl

private theorem finishOracleStep_faults_on_rep_slice_overflow :
    let s : State 2 := ⟨0, (Data.init (r := 2) []).set 0 3⟩
    finishOracleStep 2 s 1 0 1 (some [0, 0]) = .faulted := by
  simp [finishOracleStep, OracleReplyValid, SliceInBounds, Fits, Data.set_regs]

private theorem stepOracleWith_faults_on_req_slice_overflow :
    let p : OracleProgram .standard 2 Unit := [.oracle () 0 1 0 1]
    let s : State 2 := ⟨0, ((Data.init (r := 2) []).set 0 3).set 1 2⟩
    stepOracleWith 2 p (queryWithCodec (.packed 2)) (.running s) = pure .faulted := by
  simp [stepOracleWith, SliceInBounds, Data.set_regs]

private theorem packed_codec_faults_at_width_zero :
    (WordOracleCodec.packed 0).decodeRep [true] = none := by
  simp

private theorem packBits_three_two : packBits 2 [true, false, true] = [1, 1] := by
  rw [packBits_cons (by decide)]
  simp [BitString.lsbValue]

private theorem packedRepFits_two_three : PackedRepFits 2 3 := by
  refine ⟨by decide, by unfold Fits; decide, by unfold Fits; decide⟩

private theorem not_packedRepFits_one_one : ¬ PackedRepFits 1 1 := by
  intro ⟨_, _, hlen⟩
  unfold Fits at hlen
  omega

private theorem packed_encodeReq_truncated_two :
    (WordOracleCodec.packed 2).encodeReq [3, 1] = [true, false] := by
  rw [WordOracleCodec.packed_encodeReq_cons]
  decide

private theorem packed_req_boundaries_at_width_two :
    (WordOracleCodec.packed 2).encodeReq [] = [] ∧
      (WordOracleCodec.packed 2).encodeReq [1] = [] ∧
      (WordOracleCodec.packed 2).encodeReq [3, 1] = [true, false] := by
  exact ⟨WordOracleCodec.packed_encodeReq_nil 2,
    WordOracleCodec.packed_encodeReq_singleton 2 1,
    packed_encodeReq_truncated_two⟩

private theorem packed_three_bit_reply_at_width_two :
    ∃ next,
      let s : State 3 := ⟨0, (Data.init (r := 3) []).set 0 1⟩
      finishOracleStep 2 s 1 0 1 ((WordOracleCodec.packed 2).decodeRep [true, false, true]) =
        .marshalling 3 next := by
  have hw2 : 0 < (2 : ℕ) := by decide
  have hdec : (WordOracleCodec.packed 2).decodeRep [true, false, true] = some [3, 1, 1] := by
    rw [WordOracleCodec.packed_decodeRep_eq hw2, List.length_cons, List.length_cons,
      List.length_singleton, packBits_three_two]
  have hval : OracleReplyValid 2 ⟨0, (Data.init (r := 3) []).set 0 1⟩ 0 [3, 1, 1] := by
    refine ⟨by decide, fun v hv => ?_, by simp [SliceInBounds, Data.set_regs]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  dsimp only
  rw [hdec]
  simp only [finishOracleStep, hval, ↓reduceDIte, List.length_cons, List.length_nil]
  exact ⟨_, rfl⟩

private theorem finishOracleStep_charges_marshalling_ticks :
    ∃ next, finishOracleStep 4 (State.init (r := 2) []) 1 0 1 (some [3]) = .marshalling 1 next := by
  simp [finishOracleStep, OracleReplyValid, SliceInBounds, Fits, State.init, Data.init]

private theorem runOracleWith_charges_three_ticks :
    let p : OracleProgram .standard 2 Unit := [.oracle () 0 1 0 1]
    let s : State 2 := ⟨0, (Data.init (r := 2) []).set 1 1⟩
    let okQuery : Unit → List ℕ → ProbOracleComp (fun _ : Unit × List ℕ => List ℕ)
        (Option (List ℕ)) := fun _ _ => pure (some [3])
    runOracleWith 4 p okQuery 3 (.running s) =
      pure (.running ⟨1, (writeSlice s.data (s.data.regs 0) [3]).set 1 1⟩) := by
  intro p s okQuery
  have hlen : (readSlice s.data (s.data.regs 0) (s.data.regs 1)).length = 1 := by
    simp [s, readSlice, Data.set_regs]
  have hval : OracleReplyValid 4 s 0 [3] := by
    simp [s, OracleReplyValid, SliceInBounds, Fits, Data.set_regs]
  have hr := runOracleWith_oracle (w := 4) (p := p) (s := s) (doQuery := okQuery)
    (op := ()) (reqPtr := 0) (reqLen := 1) (repPtr := 0) (repLenDst := 1) (rep := [3])
    rfl (by simp [s, SliceInBounds, Data.set_regs]) rfl hval
  simpa [hlen] using hr

private theorem runOracleWith_charges_one_tick_empty :
    let p : OracleProgram .standard 2 Unit := [.oracle () 0 1 0 1]
    let s : State 2 := State.init (r := 2) []
    let emptyQuery : Unit → List ℕ → ProbOracleComp (fun _ : Unit × List ℕ => List ℕ)
        (Option (List ℕ)) := fun _ _ => pure (some [])
    runOracleWith 4 p emptyQuery 1 (.running s) =
      pure (.running ⟨1, (writeSlice s.data (s.data.regs 0) []).set 1 0⟩) := by
  intro p s emptyQuery
  have hlen : (readSlice s.data (s.data.regs 0) (s.data.regs 1)).length = 0 := by
    simp [s, readSlice, State.init, Data.init]
  have hval : OracleReplyValid 4 s 0 [] := by
    simp [s, OracleReplyValid, SliceInBounds, Fits, State.init, Data.init]
  have hr := runOracleWith_oracle (w := 4) (p := p) (s := s) (doQuery := emptyQuery)
    (op := ()) (reqPtr := 0) (reqLen := 1) (repPtr := 0) (repLenDst := 1) (rep := [])
    rfl (by simp [s, SliceInBounds, State.init, Data.init]) rfl hval
  simpa [hlen, s, State.init] using hr

end CslibFrontierTests.WordRAMOracle
