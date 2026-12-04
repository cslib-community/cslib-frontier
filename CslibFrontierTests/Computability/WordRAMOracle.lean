/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Oracle
public import CslibFrontier.Crypto.Game.WordRAM
import CslibFrontier.Probability.PMF.Bind

/-!
# Tests and concrete witnesses for Oracle Word-RAM and `WithinWordRAM`

* **T1 (Embedding):** `IsOracleFree` embedding agrees two-way with `WordRAM.runRand` and
  deterministic `WordRAM.Runs` / `Executes`.
* **T2 (Safety & honest I/O cost):** `stepOracle` faults cleanly on non-`w`-bit reply words,
  out-of-range reply lengths, and `decodeRep = none`; oracle calls charge `1 + reqLen + repLen`.
* **T3 (`O(1)`-per-query indexed table lookup):** an explicit 15-instruction `OracleProgram`
  over an arbitrary `N`-entry RAM table performs `Q` oracle-mediated lookups in `10 * Q + 8` steps
  and at most `Q + 2` accessed cells, both independent of `N`.
* **T4 (`Game.IndistinguishableWithin` + negative witnesses):** instantiates
  `WithinWordRAM` in a concrete distinguishing game and exhibits an explicit `OracleProgram`
  distinguisher alongside negative witnesses showing budget failure and advantage non-vacuity.
-/

public section

namespace CslibFrontierTests.WordRAMOracle

open Cslib Cslib.WordRAM Cslib.Probability Cslib.Crypto Cslib.Crypto.Game
open scoped NNReal

/-! ### T1: Two-way `IsOracleFree` embedding with `runRand` and deterministic `Executes` -/

/-- Two-instruction base Word-RAM program returning `7`. -/
@[expose] def retConstBase : Program .standard 1 :=
  [.op (.const 0 7), .halt 0]

/-- Lifted oracle-free `OracleProgram` corresponding to `retConstBase`. -/
@[expose] def retConstOracle : OracleProgram .standard 1 Unit :=
  OracleProgram.ofProgram retConstBase

theorem retConstOracle_isOracleFree : retConstOracle.IsOracleFree :=
  OracleProgram.ofProgram_isOracleFree retConstBase

theorem retConstOracle_isRandFree : retConstOracle.IsRandFree := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  rcases List.mem_cons.mp hj with rfl | hj
  · trivial
  · rcases List.mem_singleton.mp hj with rfl; trivial

theorem retConst_embeds_two_way :
    (∃ d, runOracle 4 retConstOracle 2 (.running (.init [])) = pure (OracleCfg.halted 7 d)) ↔
      ∃ n ≤ 2, Executes 4 retConstBase (.init []) 7 n := by
  have h := exists_data_runOracleWith_eq_pure_halted_iff_executes
    (doQuery := queryWithCodec (.packed 4))
    (w := 4) (T := 2) (s := .init []) (v := 7)
    retConstOracle_isOracleFree retConstOracle_isRandFree
  simpa [retConstOracle, runOracle, runOracleCodec] using h

theorem retConst_evals :
    ∃ d, runOracle 4 retConstOracle 2 (.running (.init [])) = pure (OracleCfg.halted 7 d) := by
  refine retConst_embeds_two_way.mpr
    ⟨2, le_rfl, ⟨⟨1, (Data.init (r := 1) []).set 0 7⟩, 1, ?_, ?_, rfl⟩⟩
  · refine Relation.RelatesInSteps.tail _ _ _ _ (.refl _) ?_
    simp [Next, State.init, step, retConstBase, Op.eval, Data.put, Fits]
  · simp [step, retConstBase]

/-! ### T2: Clean faulting on invalid replies and honest marshalling cost -/

theorem finishOracleStep_faults_on_non_w_bit_word :
    finishOracleStep 4 (State.init (r := 2) []) 1 0 1 (some [16]) = .faulted := by
  simp [finishOracleStep, Fits]

theorem finishOracleStep_faults_on_length_overflow :
    finishOracleStep 1 (State.init (r := 2) []) 1 0 1 (some [0, 0]) = .faulted := by
  simp [finishOracleStep, Fits]

theorem finishOracleStep_faults_on_none :
    finishOracleStep 4 (State.init (r := 2) []) 1 0 1 none = .faulted := rfl

theorem packed_codec_faults_at_width_zero :
    (WordOracleCodec.packed 0).decodeRep [true] = none := by
  simp [WordOracleCodec.packed]

theorem finishOracleStep_charges_marshalling_ticks :
    ∃ next, finishOracleStep 4 (State.init (r := 2) []) 1 0 1 (some [3]) = .marshalling 1 next := by
  simp [finishOracleStep, Fits]

private theorem stepOracleTraceWith_op {B : Basis} {r : ℕ} {Op Query : Type} {Spec : Query → Type}
    {doQuery : Op → List ℕ → ProbOracleComp Spec (Option (List ℕ))}
    {w : ℕ} {p : OracleProgram B r Op} {s : State r} {o : WordRAM.Op B r} {x : Data r}
    {acc : Finset ℕ}
    (hp : p[s.pc]? = some (.base (.op o))) (ho : o.eval w s.data = some x) :
    stepOracleTraceWith w p doQuery (.running s, acc) =
      pure (.running ⟨s.pc + 1, x⟩, acc ∪ opAccesses o s.data) := by
  simp [stepOracleTraceWith, hp, stepBaseInstr, ho, OracleCfg.ofRandCfg]

private theorem stepOracleTraceWith_jump {B : Basis} {r : ℕ} {Op Query : Type} {Spec : Query → Type}
    {doQuery : Op → List ℕ → ProbOracleComp Spec (Option (List ℕ))}
    {w : ℕ} {p : OracleProgram B r Op} {s : State r} {t : ℕ} {acc : Finset ℕ}
    (hp : p[s.pc]? = some (.base (.jump t))) :
    stepOracleTraceWith w p doQuery (.running s, acc) =
      pure (.running ⟨t, s.data⟩, acc) := by
  simp [stepOracleTraceWith, hp, stepBaseInstr, OracleCfg.ofRandCfg]

private theorem stepOracleTraceWith_halt {B : Basis} {r : ℕ} {Op Query : Type} {Spec : Query → Type}
    {doQuery : Op → List ℕ → ProbOracleComp Spec (Option (List ℕ))}
    {w : ℕ} {p : OracleProgram B r Op} {s : State r} {i : Fin r} {acc : Finset ℕ}
    (hp : p[s.pc]? = some (.base (.halt i))) :
    stepOracleTraceWith w p doQuery (.running s, acc) =
      pure (.halted (s.data.regs i) s.data, acc) := by
  simp [stepOracleTraceWith, hp, stepBaseInstr, OracleCfg.ofRandCfg]

private theorem stepOracleTraceWith_oracle {B : Basis} {r : ℕ} {Op Query : Type}
    {Spec : Query → Type} {doQuery : Op → List ℕ → ProbOracleComp Spec (Option (List ℕ))}
    {w : ℕ} {p : OracleProgram B r Op} {s : State r} {op : Op}
    {reqPtr reqLen repPtr repLenDst : Fin r} {acc : Finset ℕ}
    (hp : p[s.pc]? = some (.oracle op reqPtr reqLen repPtr repLenDst)) :
    stepOracleTraceWith w p doQuery (.running s, acc) = (do
      let reqWords := readSlice s.data (s.data.regs reqPtr) (s.data.regs reqLen)
      let rep? ← doQuery op reqWords
      pure (finishOracleStep w s reqWords.length repPtr repLenDst rep?,
        acc ∪ oracleAccesses s reqPtr reqLen repPtr rep?)) := by
  simp [stepOracleTraceWith, hp]

private theorem runOracleTraceWith_marshalling {B : Basis} {r : ℕ} {Op Query : Type}
    {Spec : Query → Type} {doQuery : Op → List ℕ → ProbOracleComp Spec (Option (List ℕ))}
    (w : ℕ) (p : OracleProgram B r Op) (k : ℕ) (next : State r) (acc : Finset ℕ) :
    runOracleTraceWith w p doQuery (k + 1) (.marshalling k next, acc) =
      pure (.running next, acc) := by
  induction k with
  | zero => simp [runOracleTraceWith_succ, stepOracleTraceWith]
  | succ k ih =>
    rw [runOracleTraceWith_succ]
    simp only [stepOracleTraceWith, pure_bind, ih]

/-! ### T3: Concrete `O(1)`-per-query indexed table lookup + oracle relay witness -/

/-- Reference `WordRAMOracleComp` specification for `Q` oracle-mediated table lookups starting from
accumulator `acc` over an arbitrary `N`-entry table. -/
def tableRelaySpec (table : List ℕ) (acc : ℕ) : ℕ → WordRAMOracleComp Unit ℕ
  | 0 => pure acc
  | q + 1 => do
    let rep ← ProbOracleComp.query ((), [acc])
    tableRelaySpec table (table.getD (rep.headD 0) 0) q

/-- Register index holding the running XOR/table accumulator. -/
@[expose] def rAcc : Fin 7 := 0
/-- Register index holding the remaining loop iteration counter. -/
@[expose] def rCnt : Fin 7 := 1
/-- Register index holding constant `1`. -/
@[expose] def rOne : Fin 7 := 2
/-- Register index holding constant `2`. -/
@[expose] def rTwo : Fin 7 := 3
/-- Register index holding the pointer to the oracle request buffer. -/
@[expose] def rPtr0 : Fin 7 := 4
/-- Register index holding the pointer to the oracle reply buffer. -/
@[expose] def rPtr1 : Fin 7 := 5
/-- Register index holding loop scratch values. -/
@[expose] def rTmp : Fin 7 := 6

/-- Explicit 15-instruction `OracleProgram` performing `Q` oracle-mediated `O(1)` lookups into an
`N`-entry table laid out in `State.init (Q :: table)`. -/
@[expose] def tableRelayProg : OracleProgram .standard 7 Unit :=
  [ .base (.op (.const rPtr0 0))
  , .base (.op (.const rPtr1 1))
  , .base (.op (.const rOne 1))
  , .base (.op (.const rTwo 2))
  , .base (.op (.load rCnt rPtr1))
  , .base (.op (.const rAcc 0))
  , .base (.branch (.lt rCnt rOne) 14)
  , .base (.op (.store rPtr0 rAcc))
  , .oracle () rPtr0 rOne rPtr1 rTmp
  , .base (.op (.load rTmp rPtr1))
  , .base (.op (.bin .add rTmp rTmp rTwo))
  , .base (.op (.load rAcc rTmp))
  , .base (.op (.bin .sub rCnt rCnt rOne))
  , .base (.jump 6)
  , .base (.halt rAcc) ]

theorem tableRelayProg_length : tableRelayProg.length = 15 := rfl

private def RelayState (w q acc : ℕ) (table : List ℕ) (s : State 7) : Prop :=
  s.pc = 6 ∧
    s.data.Bounded w ∧
    s.data.regs rAcc = acc ∧
    s.data.regs rCnt = q ∧
    s.data.regs rOne = 1 ∧
    s.data.regs rTwo = 2 ∧
    s.data.regs rPtr0 = 0 ∧
    s.data.regs rPtr1 = 1 ∧
    ∀ i (hi : i < table.length), s.data.mem (2 + i) = table[i]

private theorem fits_two {w : ℕ} (hw : 2 ≤ w) : Fits w 2 :=
  lt_of_lt_of_le (by decide : 2 < 4) (Nat.pow_le_pow_right (by decide : 0 < 2) hw)

private theorem fits_one {w : ℕ} (hw : 2 ≤ w) : Fits w 1 :=
  (fits_two hw).of_le (by decide)

private def relaySetupState (Q : ℕ) (table : List ℕ) : State 7 :=
  ⟨6, (((((((Data.init (Q :: table)).set rPtr0 0).set rPtr1 1).set
    rOne 1).set rTwo 2).set rCnt Q).set rAcc 0)⟩

private theorem setup_relay_run {w : ℕ} (hw : 2 ≤ w) (Q : ℕ) (table : List ℕ)
    (hfit : InputFits w (Q :: table)) :
    runOracleWords w tableRelayProg 6 (.running (.init (Q :: table))) =
        pure (.running (relaySetupState Q table)) ∧
      RelayState w Q 0 table (relaySetupState Q table) := by
  have h0 := fits_zero w
  have h1 := fits_one hw
  have h2 := fits_two hw
  have hQ : Fits w Q := hfit.2 Q (List.mem_cons_self ..)
  refine ⟨?_, rfl, ((((((Data.Bounded.init (r := 7) hfit).set h0).set h1).set h1).set
    h2).set hQ).set h0,
    by simp [relaySetupState, Data.set_regs, rAcc],
    by simp [relaySetupState, Data.set_regs, rCnt, rAcc],
    by simp [relaySetupState, Data.set_regs, rOne, rTwo, rCnt, rAcc],
    by simp [relaySetupState, Data.set_regs, rTwo, rCnt, rAcc],
    by simp [relaySetupState, Data.set_regs, rPtr0, rPtr1, rOne, rTwo, rCnt, rAcc],
    by simp [relaySetupState, Data.set_regs, rPtr1, rOne, rTwo, rCnt, rAcc],
    fun i hi => ?_⟩
  · rw [runOracleWords, runOracleWith_succ,
      stepOracleWith_op rfl (by simp [Op.eval, Data.put, h0]; rfl), pure_bind]
    rw [runOracleWith_succ,
      stepOracleWith_op rfl (by simp [Op.eval, Data.put, h1]; rfl), pure_bind]
    rw [runOracleWith_succ,
      stepOracleWith_op rfl (by simp [Op.eval, Data.put, h1]; rfl), pure_bind]
    rw [runOracleWith_succ,
      stepOracleWith_op rfl (by simp [Op.eval, Data.put, h2]; rfl), pure_bind]
    rw [runOracleWith_succ, stepOracleWith_op rfl rfl, pure_bind]
    rw [runOracleWith_succ,
      stepOracleWith_op rfl (by simp [Op.eval, Data.put, h0]; rfl), pure_bind,
      runOracleWith_zero]
    simp [relaySetupState, State.init, Data.set, Function.update_of_ne, rCnt, rPtr1, rTwo, rOne,
      rPtr0, Data.init_mem_succ, rAcc]
  · simp only [relaySetupState, Data.set_mem, Data.init_mem_succ, List.getD_eq_getElem?_getD,
      show 2 + i = (i + 1) + 1 by omega]
    simp [hi]

/-- Handler contract for indexed table lookup: each call returns `[idx]` with `idx < N`. -/
def ValidIndexHandler (N : ℕ) {State : Type}
    (oracle : Unit × List ℕ → StateT State PMF (List ℕ)) : Prop :=
  ∀ req s rep s', (rep, s') ∈ (oracle req s).support →
    ∃ idx, rep = [idx] ∧ idx < N

private theorem exit_relay_run {w acc : ℕ} {table : List ℕ} {s : State 7}
    (hs : RelayState w 0 acc table s) :
    runOracleWords w tableRelayProg 2 (.running s) = pure (.halted acc s.data) := by
  obtain ⟨hpc, _, hacc, hcnt, hone, _, _, _, _⟩ := hs
  have hb : tableRelayProg[s.pc]? = some (.base (.branch (.lt rCnt rOne) 14)) := by
    simp [tableRelayProg, hpc]
  have hc : Cond.Holds (.lt rCnt rOne) s.data := by simp [Cond.Holds, hcnt, hone]
  rw [runOracleWords, runOracleWith_succ, stepOracleWith_branch hb]
  simp only [hc, ↓reduceIte, pure_bind, runOracleWith_succ]
  rw [stepOracleWith_halt (i := rAcc) (by simp [tableRelayProg]), hacc, pure_bind,
    runOracleWith_zero]

private def relayIterState (s : State 7) (table : List ℕ) (idx : ℕ) : State 7 :=
  let data₁ := (((s.data.write 0 (s.data.regs rAcc)).write 1 idx).set rTmp 1)
  let data₂ := data₁.set rTmp idx
  let data₃ := data₂.set rTmp (idx + 2)
  let data₄ := data₃.set rAcc (table.getD idx 0)
  ⟨6, data₄.set rCnt (s.data.regs rCnt - 1)⟩

private theorem relayIterState_inv {w q acc idx : ℕ} {table : List ℕ}
    (hw : Fits w (2 + table.length)) (hidx : idx < table.length)
    {s : State 7} (hs : RelayState w (q + 1) acc table s) :
    RelayState w q (table.getD idx 0) table (relayIterState s table idx) := by
  obtain ⟨_, hb, _, hcnt, hone, htwo, hptr0, hptr1, hmem⟩ := hs
  simp only [rCnt, rOne, rTwo, rPtr0, rPtr1] at hcnt hone htwo hptr0 hptr1
  have h1 : Fits w 1 := hw.of_le (by omega)
  have hidxF : Fits w idx := hw.of_le (by omega)
  have h2idx : Fits w (idx + 2) := hw.of_le (by omega)
  have hval : Fits w (table.getD idx 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
      ← hmem idx hidx]
    exact hb.2 (2 + idx)
  have hb' : (relayIterState s table idx).data.Bounded w :=
    ((((hb.write (hb.1 rAcc)).write hidxF).set h1).set hidxF).set h2idx |>.set hval |>.set
      ((hb.1 rCnt).of_le (Nat.sub_le _ 1))
  refine ⟨rfl, hb',
    by simp [relayIterState, rAcc, rCnt],
    by simp [relayIterState, hcnt, rCnt],
    by simp [relayIterState, hone, rOne, rCnt, rAcc, rTmp],
    by simp [relayIterState, htwo, rTwo, rCnt, rAcc, rTmp],
    by simp [relayIterState, hptr0, rPtr0, rCnt, rAcc, rTmp],
    by simp [relayIterState, hptr1, rPtr1, rCnt, rAcc, rTmp],
    fun i hi => ?_⟩
  simp only [relayIterState, Data.set_mem, Data.write_mem,
    Function.update_of_ne (by omega : 2 + i ≠ 1), Function.update_of_ne (by omega : 2 + i ≠ 0)]
  exact hmem i hi

private theorem iter_relay_tail {w q acc idx : ℕ} {table : List ℕ}
    (hw : Fits w (2 + table.length)) (hpos : 2 ≤ w) (hidx : idx < table.length)
    {s : State 7} (hs : RelayState w (q + 1) acc table s) :
    runOracleWords w tableRelayProg 7
        (finishOracleStep w (⟨8, s.data.write 0 acc⟩ : State 7) 1 rPtr1 rTmp (some [idx])) =
      pure (.running (relayIterState s table idx)) := by
  obtain ⟨_, hb, hacc, hcnt, hone, htwo, _, hptr1, hmem⟩ := hs
  simp only [rAcc, rCnt, rOne, rTwo, rPtr1] at hacc hcnt hone htwo hptr1
  have h1 := fits_one hpos
  have hidxF : Fits w idx := hw.of_le (by omega)
  have h2idx : Fits w (idx + 2) := hw.of_le (by omega)
  have hq : Fits w q := (hb.1 rCnt).of_le (by simp [rCnt, hcnt])
  have hc1 : Fits w 1 ∧ ∀ v ∈ [idx], Fits w v := ⟨h1, by simpa using hidxF⟩
  have hfin : finishOracleStep w (⟨8, s.data.write 0 acc⟩ : State 7) 1 rPtr1 rTmp (some [idx]) =
      .marshalling 1 ⟨9, ((s.data.write 0 acc).write 1 idx).set rTmp 1⟩ := by
    simp [finishOracleStep, hc1, writeSlice, rPtr1, hptr1]
  rw [hfin, runOracleWords, runOracleWith_succ, stepOracleWith_marshalling_succ, pure_bind]
  rw [runOracleWith_succ, stepOracleWith_marshalling_zero, pure_bind]
  rw [runOracleWith_succ, stepOracleWith_op (by simp [tableRelayProg]; rfl) rfl, pure_bind]
  rw [runOracleWith_succ, stepOracleWith_op (o := .bin .add rTmp rTmp rTwo)
    (by simp [tableRelayProg])
    (by simp [Op.eval_bin, Data.put, BinOp.eval, rTmp, rTwo, rPtr1, htwo, h2idx, hptr1]; rfl),
    pure_bind]
  rw [runOracleWith_succ, stepOracleWith_op (by simp [tableRelayProg]; rfl) rfl, pure_bind]
  rw [runOracleWith_succ, stepOracleWith_op (o := .bin .sub rCnt rCnt rOne)
    (by simp [tableRelayProg])
    (by simp [Op.eval_bin, Data.put, BinOp.eval, rCnt, rOne, rAcc, rTmp, hcnt, hone, hq]; rfl),
    pure_bind]
  rw [runOracleWith_succ, stepOracleWith_jump (t := 6) (by simp [tableRelayProg]), pure_bind,
    runOracleWith_zero]
  rw [Nat.add_comm idx 2, hmem idx hidx]
  simp [relayIterState, hacc, hcnt, List.getD_eq_getElem?_getD, hidx, rTmp, rCnt, rAcc,
    Nat.add_comm 2 idx]

private theorem iter_relay_step10 {w q acc : ℕ} {table : List ℕ}
    (hw : Fits w (2 + table.length)) (hpos : 2 ≤ w)
    {s : State 7} (hs : RelayState w (q + 1) acc table s)
    {StateT_S : Type} (oracle : Unit × List ℕ → StateT StateT_S PMF (List ℕ))
    (hval : ValidIndexHandler table.length oracle) (st : StateT_S) :
    (ProbOracleComp.runWith oracle (runOracleWords w tableRelayProg 10 (.running s)) st).bind
        (fun x => ProbOracleComp.runWith oracle
          (OracleCfg.result? <$> runOracleWords w tableRelayProg (10 * q + 2) x.1) x.2) =
      (oracle ((), [acc]) st).bind fun (rep, st') =>
        ProbOracleComp.runWith oracle
          (OracleCfg.result? <$> runOracleWords w tableRelayProg (10 * q + 2)
            (.running (relayIterState s table (rep.headD 0)))) st' := by
  obtain ⟨hpc, _, hacc, hcnt, hone, _, hptr0, hptr1, _⟩ := id hs
  have hnc : ¬Cond.Holds (.lt rCnt rOne) s.data := by simp [Cond.Holds, hcnt, hone]
  have hb6 : tableRelayProg[s.pc]? = some (.base (.branch (.lt rCnt rOne) 14)) := by
    simp [tableRelayProg, hpc]
  have h10 : runOracleWords w tableRelayProg 10 (.running s) = (do
      let rep ← ProbOracleComp.query ((), [acc])
      runOracleWords w tableRelayProg 7
        (finishOracleStep w (⟨8, s.data.write 0 acc⟩ : State 7) 1 rPtr1 rTmp (some rep))) := by
    rw [runOracleWords, runOracleWith_succ, stepOracleWith_branch hb6]
    simp only [hnc, ↓reduceIte, pure_bind]
    rw [runOracleWith_succ, stepOracleWith_op (by simp [tableRelayProg, hpc]; rfl) rfl, pure_bind]
    rw [runOracleWith_succ,
      stepOracleWith_oracle (op := ()) (reqPtr := rPtr0) (reqLen := rOne) (repPtr := rPtr1)
        (repLenDst := rTmp) (by simp [tableRelayProg, hpc])]
    simp only [queryWordSlice, readSlice, Data.write_regs, Data.write_mem,
      Function.update_apply, hacc, hone, hptr0, hpc]
    rfl
  rw [h10, ProbOracleComp.runWith_bind]
  have hrq : ProbOracleComp.runWith oracle
      (ProbOracleComp.query (spec := fun _ : Unit × List ℕ => List ℕ) ((), [acc])) st =
      oracle ((), [acc]) st := by
    simp [ProbOracleComp.runWith_query]
  rw [hrq, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨rep, st'⟩ hmem => ?_
  obtain ⟨idx, rfl, hidx⟩ := hval ((), [acc]) st rep st' hmem
  rw [iter_relay_tail hw hpos hidx hs, ProbOracleComp.runWith_pure, PMF.pure_bind]
  rfl

private theorem relay_loop_run {w q acc : ℕ} {table : List ℕ}
    (hw : Fits w (2 + table.length)) (hpos : 2 ≤ w)
    {s : State 7} (hs : RelayState w q acc table s)
    {StateT_S : Type} (oracle : Unit × List ℕ → StateT StateT_S PMF (List ℕ))
    (hval : ValidIndexHandler table.length oracle) (st : StateT_S) :
    ProbOracleComp.runWith oracle
        (OracleCfg.result? <$> runOracleWords w tableRelayProg (10 * q + 2) (.running s)) st =
      ProbOracleComp.runWith oracle (Option.some <$> tableRelaySpec table acc q) st := by
  induction q generalizing acc s st with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, exit_relay_run hs]
    simp [tableRelaySpec, ProbOracleComp.runWith_pure]
  | succ q ih =>
    rw [show 10 * (q + 1) + 2 = 10 + (10 * q + 2) by omega, runOracleWords, runOracleWith_add,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, PMF.map_bind]
    have hmap : (fun x : OracleCfg 7 × StateT_S =>
        PMF.map (Prod.map OracleCfg.result? id)
          (ProbOracleComp.runWith oracle
            (runOracleWith w tableRelayProg queryWordSlice (10 * q + 2) x.1) x.2)) =
        fun x => ProbOracleComp.runWith oracle
          (OracleCfg.result? <$> runOracleWords w tableRelayProg (10 * q + 2) x.1) x.2 := by
      funext ⟨cfg, st'⟩; exact (ProbOracleComp.runWith_map _ _ _ _).symm
    simp_rw [hmap]
    rw [show runOracleWith w tableRelayProg queryWordSlice 10 (.running s) =
      runOracleWords w tableRelayProg 10 (.running s) from rfl]
    rw [iter_relay_step10 hw hpos hs oracle hval st, ProbOracleComp.runWith_map]
    simp only [tableRelaySpec, ProbOracleComp.runWith_bind, PMF.map_bind]
    rw [ProbOracleComp.runWith_query]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨rep, st'⟩ hmem => ?_
    obtain ⟨idx, rfl, hidx⟩ := hval ((), [acc]) st rep st' hmem
    rw [← ProbOracleComp.runWith_map]
    exact ih (relayIterState_inv hw hidx hs) st'

/-- **`O(1)`-per-query indexed table lookup + oracle relay theorem:** for ANY `N = table.length`
and ANY query count `Q`, `tableRelayProg` computes `tableRelaySpec table 0 Q` in `10 * Q + 8`
Word-RAM steps (completely independent of `N`) across every valid indexed stateful handler. -/
theorem tableRelayProg_correct {w Q : ℕ} {table : List ℕ}
    (hw : Fits w (2 + table.length)) (hpos : 2 ≤ w) (hfit : InputFits w (Q :: table))
    {StateT_S : Type} (oracle : Unit × List ℕ → StateT StateT_S PMF (List ℕ))
    (hval : ValidIndexHandler table.length oracle) (st : StateT_S) :
    ProbOracleComp.runWith oracle
        (OracleCfg.result? <$>
          runOracleWords w tableRelayProg (10 * Q + 8) (.running (.init (Q :: table)))) st =
      ProbOracleComp.runWith oracle (Option.some <$> tableRelaySpec table 0 Q) st := by
  obtain ⟨hsetup, hinv⟩ := setup_relay_run hpos Q table hfit
  rw [runOracleWords] at hsetup
  rw [show 10 * Q + 8 = 6 + (10 * Q + 2) by omega, runOracleWords, runOracleWith_add, hsetup,
    pure_bind]
  exact relay_loop_run hw hpos hinv oracle hval st

private theorem setup_relay_trace {w : ℕ} (hw : 2 ≤ w) (Q : ℕ) (table : List ℕ)
    (hfit : InputFits w (Q :: table)) :
    runOracleTraceWith w tableRelayProg queryWordSlice 6
        (.running (.init (Q :: table)), ∅) = pure (.running (relaySetupState Q table), {1}) ∧
      RelayState w Q 0 table (relaySetupState Q table) := by
  obtain ⟨-, hinv⟩ := setup_relay_run hw Q table hfit
  have h0 := fits_zero w
  have h1 := fits_one hw
  have h2 := fits_two hw
  refine ⟨?_, hinv⟩
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl (by simp [Op.eval, Data.put, h0]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl (by simp [Op.eval, Data.put, h1]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl (by simp [Op.eval, Data.put, h1]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl (by simp [Op.eval, Data.put, h2]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl rfl, pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl (by simp [Op.eval, Data.put, h0]; rfl),
    pure_bind, runOracleTraceWith_zero]
  refine congrArg pure (Prod.ext ?_ ?_)
  · simp [relaySetupState, State.init, Data.set, Function.update_of_ne, rCnt, rPtr1, rTwo, rOne,
      rPtr0, Data.init_mem_succ, rAcc]
  · ext x; simp [opAccesses, Data.set_regs, rPtr1, rPtr0, rOne, rTwo]

private theorem relay_iter_trace10 {w q acc idx : ℕ} {table : List ℕ}
    (hw : Fits w (2 + table.length)) (hpos : 2 ≤ w) (hidx : idx < table.length)
    {s : State 7} (hs : RelayState w (q + 1) acc table s) (acc0 : Finset ℕ) :
    runOracleTraceWith w tableRelayProg queryWordSlice 7
        (finishOracleStep w (⟨8, s.data.write 0 acc⟩ : State 7) 1 rPtr1 rTmp (some [idx]),
          acc0 ∪ {0} ∪ oracleAccesses (⟨8, s.data.write 0 acc⟩) rPtr0 rOne rPtr1 (some [idx])) =
      pure (.running (relayIterState s table idx), acc0 ∪ {0, 1, 2 + idx}) := by
  obtain ⟨_, hb, hacc, hcnt, hone, htwo, hptr0, hptr1, hmem⟩ := hs
  simp only [rAcc, rCnt, rOne, rTwo, rPtr0, rPtr1] at hacc hcnt hone htwo hptr0 hptr1
  have h1 := fits_one hpos
  have hidxF : Fits w idx := hw.of_le (by omega)
  have h2idx : Fits w (idx + 2) := hw.of_le (by omega)
  have hq : Fits w q := (hb.1 rCnt).of_le (by simp [rCnt, hcnt])
  have hc1 : Fits w 1 ∧ ∀ v ∈ [idx], Fits w v := ⟨h1, by simpa using hidxF⟩
  have hfin : finishOracleStep w (⟨8, s.data.write 0 acc⟩ : State 7) 1 rPtr1 rTmp (some [idx]) =
      .marshalling 1 ⟨9, ((s.data.write 0 acc).write 1 idx).set rTmp 1⟩ := by
    simp [finishOracleStep, hc1, writeSlice, rPtr1, hptr1]
  have h7 : runOracleTraceWith w tableRelayProg queryWordSlice 7
      (.marshalling 1 ⟨9, ((s.data.write 0 acc).write 1 idx).set rTmp 1⟩,
        acc0 ∪ {0} ∪ oracleAccesses (⟨8, s.data.write 0 acc⟩) rPtr0 rOne rPtr1 (some [idx])) =
      runOracleTraceWith w tableRelayProg queryWordSlice (2 + 5)
        (.marshalling 1 ⟨9, ((s.data.write 0 acc).write 1 idx).set rTmp 1⟩,
          acc0 ∪ {0} ∪ oracleAccesses (⟨8, s.data.write 0 acc⟩) rPtr0 rOne rPtr1
            (some [idx])) := rfl
  rw [hfin, h7, runOracleTraceWith_add, runOracleTraceWith_marshalling, pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op (by simp [tableRelayProg]; rfl) rfl,
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op (o := .bin .add rTmp rTmp rTwo)
    (by simp [tableRelayProg])
    (by simp [Op.eval_bin, Data.put, BinOp.eval, rTmp, rTwo, rPtr1, htwo, h2idx, hptr1]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op (by simp [tableRelayProg]; rfl) rfl,
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op (o := .bin .sub rCnt rCnt rOne)
    (by simp [tableRelayProg])
    (by simp [Op.eval_bin, Data.put, BinOp.eval, rCnt, rOne, rAcc, rTmp, hcnt, hone, hq]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_jump (t := 6) (by simp [tableRelayProg]),
    pure_bind, runOracleTraceWith_zero]
  refine congrArg pure (Prod.ext ?_ ?_)
  · rw [Nat.add_comm idx 2, hmem idx hidx]
    simp [relayIterState, hacc, hcnt, List.getD_eq_getElem?_getD, hidx, rTmp, rCnt, rAcc,
      Nat.add_comm 2 idx]
  · have hIco0 : Finset.Ico 0 (0 + 1) = ({0} : Finset ℕ) := by decide
    have hIco1 : Finset.Ico 1 (1 + 1) = ({1} : Finset ℕ) := by decide
    simp only [opAccesses, oracleAccesses, Data.set_regs, Data.write_regs,
      Function.update_apply, rTmp, rAcc, rCnt, rOne, rPtr1, rPtr0, hptr0, hone, hptr1,
      List.length_cons, List.length_nil, hIco0, hIco1, Nat.add_comm 2 idx]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto

private theorem relay_loop_trace_card {w q acc : ℕ} {table : List ℕ}
    (hw : Fits w (2 + table.length)) (hpos : 2 ≤ w)
    {s : State 7} (hs : RelayState w q acc table s) (acc0 : Finset ℕ)
    {StateT_S : Type} (oracle : Unit × List ℕ → StateT StateT_S PMF (List ℕ))
    (hval : ValidIndexHandler table.length oracle) (st : StateT_S) :
    ∀ cfg touched st',
      ((cfg, touched), st') ∈ (ProbOracleComp.runWith oracle
        (runOracleTraceWith w tableRelayProg queryWordSlice (10 * q + 2) (.running s, acc0))
        st).support →
      (touched \ {0, 1}).card ≤ (acc0 \ {0, 1}).card + q := by
  induction q generalizing acc s acc0 st with
  | zero =>
    intro cfg touched st' hmem
    obtain ⟨hpc, _, hacc, hcnt, hone, _, _, _, _⟩ := hs
    have hc : Cond.Holds (.lt rCnt rOne) s.data := by simp [Cond.Holds, hcnt, hone]
    have h2 : runOracleTraceWith w tableRelayProg queryWordSlice 2 (.running s, acc0) =
        pure (.halted acc s.data, acc0) := by
      simp [runOracleTraceWith_succ, stepOracleTraceWith, tableRelayProg, hpc, stepBaseInstr, hc,
        OracleCfg.ofRandCfg, hacc, runOracleTraceWith_zero]
    rw [Nat.mul_zero, Nat.zero_add, h2, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hmem
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmem
    simp
  | succ q ih =>
    intro cfg touched st' hmem
    rw [show 10 * (q + 1) + 2 = 10 + (10 * q + 2) by omega, runOracleTraceWith_add,
      ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨⟨cfg1, acc1⟩, st1⟩, hmem1, hrest⟩ := hmem
    have hnc : ¬Cond.Holds (.lt rCnt rOne) s.data := by
      simp [Cond.Holds, hs.2.2.2.1, hs.2.2.2.2.1]
    have h10 : runOracleTraceWith w tableRelayProg queryWordSlice 10 (.running s, acc0) = (do
        let rep ← ProbOracleComp.query ((), [acc])
        runOracleTraceWith w tableRelayProg queryWordSlice 7
          (finishOracleStep w (⟨8, s.data.write 0 acc⟩ : State 7) 1 rPtr1 rTmp (some rep),
            acc0 ∪ {0} ∪ oracleAccesses (⟨8, s.data.write 0 acc⟩) rPtr0 rOne rPtr1 (some rep))) :=
      by simp [runOracleTraceWith_succ, stepOracleTraceWith, hs.1, tableRelayProg, stepBaseInstr,
        hnc, OracleCfg.ofRandCfg, opAccesses, hs.2.2.2.2.2.2.1, hs.2.2.1, queryWordSlice,
        readSlice, hs.2.2.2.2.1]
    rw [h10, ProbOracleComp.runWith_bind] at hmem1
    simp only [ProbOracleComp.runWith_query] at hmem1
    obtain ⟨⟨rep, stMid⟩, hmRep, hmTail⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem1
    obtain ⟨idx, rfl, hidx⟩ := hval ((), [acc]) st rep stMid hmRep
    rw [relay_iter_trace10 hw hpos hidx hs acc0, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hmTail
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmTail
    have hrec := ih (relayIterState_inv hw hidx hs) (acc0 ∪ {0, 1, 2 + idx}) stMid cfg touched
      st' hrest
    have hcard1 : ((acc0 ∪ {0, 1, 2 + idx}) \ {0, 1}).card ≤ (acc0 \ {0, 1}).card + 1 := by
      have hsub : (acc0 ∪ {0, 1, 2 + idx}) \ {0, 1} ⊆ (acc0 \ {0, 1}) ∪ {2 + idx} := by
        intro x hx; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢; tauto
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))
    omega

/-- Workspace bound for `tableRelayProg`: touches at most `Q + 2` cells regardless of `N`. -/
theorem tableRelayProg_workspace {w Q : ℕ} {table : List ℕ}
    (hw : Fits w (2 + table.length)) (hpos : 2 ≤ w) (hfit : InputFits w (Q :: table))
    {StateT_S : Type} (oracle : Unit × List ℕ → StateT StateT_S PMF (List ℕ))
    (hval : ValidIndexHandler table.length oracle) (st : StateT_S) :
    ∀ cfg touched st',
      ((cfg, touched), st') ∈ (ProbOracleComp.runWith oracle
        (runOracleTraceWith w tableRelayProg queryWordSlice (10 * Q + 8)
          (.running (.init (Q :: table)), ∅)) st).support →
      touched.card ≤ Q + 2 := by
  obtain ⟨hsetup, hinv⟩ := setup_relay_trace hpos Q table hfit
  intro cfg touched st' hmem
  rw [show 10 * Q + 8 = 6 + (10 * Q + 2) by omega, runOracleTraceWith_add, hsetup,
    pure_bind] at hmem
  have h1 := relay_loop_trace_card hw hpos hinv {1} oracle hval st cfg touched st' hmem
  have h01 : (({1} : Finset ℕ) \ {0, 1}).card = 0 := by simp
  rw [h01, Nat.zero_add] at h1
  have hsplit : touched ⊆ (touched \ {0, 1}) ∪ {0, 1} := by
    intro x hx; by_cases hx01 : x ∈ ({0, 1} : Finset ℕ) <;> simp [hx]
  exact (Finset.card_le_card hsplit).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 Finset.card_le_two))

/-! ### T4: Concrete `Game.IndistinguishableWithin` via `WithinWordRAM` + negative witnesses -/

/-- A toy one-bit coin-distinguishing oracle: if `real = true`, each call returns `[true]`
with probability `1 / 2 ^ n`; if `real = false`, every call returns `[false]`. -/
noncomputable def coinOracle (real : Bool) (n : ℕ) :
    Unit × List Bool → StateT Unit PMF (List Bool) :=
  fun _ _ =>
    if real then
      (ProbComp.eval (ProbComp.unifFin (2 ^ n - 1))).map fun k => ([decide (k.val = 0)], ())
    else
      PMF.pure ([false], ())

/-- Concrete distinguishing game backed by `coinOracle`. -/
noncomputable def coinGame (real : Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) : Game :=
  PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle real n) (adv n []) ())

private theorem advantage_coinGame_le {n Q : ℕ} {comp : WordOracleComp Unit Bool}
    (hq : comp.IsQueryBounded Q) :
    advantage (PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle true n) comp ()))
      (PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle false n) comp ())) ≤
      (Q : ℝ≥0) * (2 ^ n : ℝ≥0)⁻¹ := by
  induction hq with
  | pure a m =>
    simp [ProbOracleComp.runWith_pure]
  | liftBind q cont m _ ih =>
    change advantage (PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle true n)
        (OracleComp.query q >>= cont) ()))
      (PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle false n)
        (OracleComp.query q >>= cont) ())) ≤ _
    cases q with
    | inl k =>
      have hrun (b : Bool) :
          PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle b n)
              (OracleComp.query (Sum.inl k) >>= cont) ()) =
            (PMF.uniformOfFintype (Fin (k + 1))).bind fun r =>
              PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle b n) (cont r) ()) := by
        rw [ProbOracleComp.runWith_bind]
        simp [ProbOracleComp.runWith, OracleComp.sumHandler, ProbComp.unifOracle,
          PMF.map_bind, Function.comp_def]
      rw [hrun true, hrun false]
      exact Game.advantage_bind_le_nnreal _ _ _ fun r => ih r
    | inr req =>
      have htrue :
          PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle true n)
              (OracleComp.query (Sum.inr req) >>= cont) ()) =
            (PMF.uniformOfFintype (Fin (2 ^ n - 1 + 1))).bind fun k =>
              PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle true n)
                (cont [decide (k.val = 0)]) ()) := by
        rw [ProbOracleComp.runWith_bind]
        change PMF.map Prod.fst ((ProbOracleComp.runWith (coinOracle true n)
            (ProbOracleComp.query req) ()).bind _) = _
        rw [ProbOracleComp.runWith_query]
        simp [coinOracle, ProbComp.eval_unifFin, PMF.map_bind, Function.comp_def]
      have hfalse :
          PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle false n)
              (OracleComp.query (Sum.inr req) >>= cont) ()) =
            PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle false n) (cont [false]) ()) := by
        rw [ProbOracleComp.runWith_bind]
        change PMF.map Prod.fst ((ProbOracleComp.runWith (coinOracle false n)
            (ProbOracleComp.query req) ()).bind _) = _
        rw [ProbOracleComp.runWith_query]
        simp [coinOracle]
      rw [htrue, hfalse]
      have hhop1 : advantage
          ((PMF.uniformOfFintype (Fin (2 ^ n - 1 + 1))).bind fun k =>
            PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle true n)
              (cont [decide (k.val = 0)]) ()))
          (PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle true n) (cont [false]) ())) ≤
          (2 ^ n : ℝ≥0)⁻¹ := by
        have hcard : Fintype.card (Fin (2 ^ n - 1 + 1)) = 2 ^ n := by
          have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; simp only [Fintype.card_fin]; omega
        refine (Game.advantage_bind_uniformOfFintype_of_ne_le (0 : Fin (2 ^ n - 1 + 1))
          (fun k => PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle true n)
            (cont [decide (k.val = 0)]) ()))
          (PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle true n) (cont [false]) ()))
          fun k hk => ?_).trans_eq (by rw [hcard]; push_cast; rfl)
        have hne : k.val ≠ 0 := fun hz => hk (Fin.ext hz)
        simp [hne]
      refine (Game.advantage_triangle _
        (PMF.map Prod.fst (ProbOracleComp.runWith (coinOracle true n) (cont [false]) ())) _).trans
        ?_
      have hhop2 := ih [false]
      calc advantage _ _ + advantage _ _
          ≤ (2 ^ n : ℝ≥0)⁻¹ + (m : ℝ≥0) * (2 ^ n : ℝ≥0)⁻¹ := add_le_add hhop1 hhop2
        _ = ((m + 1 : ℕ) : ℝ≥0) * (2 ^ n : ℝ≥0)⁻¹ := by
          push_cast; ring

/-- Canonical embedding `Bool ↪ ℕ` used by the `coinGame` test adversary. -/
def encBoolNat : Bool ↪ ℕ :=
  ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

/-- Width-admission predicate requiring at least 2-bit words. -/
def allowWidthTwo (_ : ℕ × List Bool) (w : ℕ) : Prop := 2 ≤ w

/-- Positive `IndistinguishableWithin` instantiation via `WithinWordRAM`: every concrete
`WithinWordRAM` adversary achieves at most `r.totalQueries * (2 ^ n)⁻¹` distinguishing
advantage between `coinGame true` and `coinGame false`. -/
theorem coinGame_indistinguishableWithin_wordRAM :
    IndistinguishableWithin (coinGame true) (coinGame false)
      (WithinWordRAM .standard encBoolNat allowWidthTwo (fun _ => 1))
      (fun n r => (r.totalQueries : ℝ≥0) * (2 ^ n : ℝ≥0)⁻¹) :=
  IndistinguishableWithin.of_queryBounded_withinWordRAM .standard
    (fun n Q => (Q : ℝ≥0) * (2 ^ n : ℝ≥0)⁻¹)
    fun _ _ _ hq => advantage_coinGame_le hq

/-- Concrete `1`-query adversary checking if the oracle returned `[true]`. -/
def oneQueryAdv (_ : ℕ) (_ : List Bool) : WordOracleComp Unit Bool := do
  let rep ← ProbOracleComp.query ((), [true])
  return rep.headD false

private def oneQueryProg : OracleProgram .standard 5 Unit :=
  [ .base (.op (.const 0 0))
  , .base (.op (.const 1 1))
  , .base (.op (.const 2 1))
  , .base (.op (.const 4 2))
  , .base (.op (.store 0 2))
  , .base (.op (.store 1 2))
  , .base (.op (.const 3 3))
  , .base (.op (.const 1 0))
  , .base (.op (.store 3 1))
  , .oracle () 0 4 4 1
  , .base (.op (.load 3 3))
  , .base (.op (.bin .and 3 3 2))
  , .base (.halt 3) ]

private theorem oneQueryProg_body {w : ℕ} (hw : 2 ≤ w) (mem : ℕ → ℕ) (hmem3 : mem 3 = 0)
    (rep : List Bool) (hrep : rep.length ≤ 1) :
    ∃ d, runOracleWith w oneQueryProg (queryWithCodec (.packed w)) 9
        (finishOracleStep w ⟨9, { regs := ![0, 0, 1, 3, 2], mem := mem }⟩ 2 4 1
          ((WordOracleCodec.packed w).decodeRep rep)) =
      pure (.halted (rep.headD false).toNat d) := by
  have h0 := fits_zero w
  have h1 := fits_one hw
  have h2 := fits_two hw
  have hwpos : 0 < w := by omega
  rcases rep with _ | ⟨b, _ | ⟨_, _⟩⟩
  · have hfit : Fits w 1 ∧ ∀ v ∈ [0], Fits w v := ⟨h1, by simp [h0]⟩
    have hfin : finishOracleStep w ⟨9, { regs := ![0, 0, 1, 3, 2], mem := mem }⟩ 2 4 1
        ((WordOracleCodec.packed w).decodeRep []) =
        .marshalling 2
          ⟨10, ((Data.write { regs := ![0, 0, 1, 3, 2], mem := mem } 2 0).set 1 1)⟩ := by
      simp [WordOracleCodec.packed, hwpos.ne', packBits, packBitsAux, finishOracleStep, hfit,
        writeSlice]
    rw [hfin, show (9 : ℕ) = 3 + 6 by decide, runOracleWith_add,
      runOracleWith_marshalling w oneQueryProg 2 _, pure_bind]
    rw [runOracleWith_succ, stepOracleWith_op (by simp [oneQueryProg]; rfl) rfl, pure_bind]
    rw [runOracleWith_succ, stepOracleWith_op (o := .bin .and 3 3 2)
      (by simp [oneQueryProg])
      (by simp [Op.eval_bin, Data.put, BinOp.eval, Data.set_regs, Data.write_regs, hmem3, h0]; rfl),
      pure_bind]
    rw [runOracleWith_succ, stepOracleWith_halt (by simp [oneQueryProg]; rfl), pure_bind,
      runOracleWith_halted]
    rw [show ((((Data.write { regs := ![0, 0, 1, 3, 2], mem := mem } 2 0).set 1 1).set 3 0).set 3
        0).regs 3 = 0 by simp [Data.set_regs, Data.write_regs]]
    exact ⟨_, rfl⟩
  · have hbF : Fits w b.toNat := by cases b <;> [exact h0; exact h1]
    have hfit : Fits w 2 ∧ ∀ v ∈ [1, b.toNat], Fits w v := ⟨h2, by simp [h1, hbF]⟩
    have hpack : packBits w [b] = [b.toNat] := by
      cases w with | zero => omega | succ w' => simp [packBits, packBitsAux, bitsToWord]
    have hfin : finishOracleStep w ⟨9, { regs := ![0, 0, 1, 3, 2], mem := mem }⟩ 2 4 1
        ((WordOracleCodec.packed w).decodeRep [b]) =
        .marshalling 3
          ⟨10, (((Data.write { regs := ![0, 0, 1, 3, 2], mem := mem } 2 1).write 3 b.toNat).set 1
            2)⟩ := by
      simp [WordOracleCodec.packed, hwpos.ne', hpack, finishOracleStep, hfit, writeSlice]
    rw [hfin, show (9 : ℕ) = 4 + 5 by decide, runOracleWith_add,
      runOracleWith_marshalling w oneQueryProg 3 _, pure_bind]
    rw [runOracleWith_succ, stepOracleWith_op (by simp [oneQueryProg]; rfl) rfl, pure_bind]
    rw [runOracleWith_succ, stepOracleWith_op (o := .bin .and 3 3 2)
      (by simp [oneQueryProg])
      (by simp [Op.eval_bin, Data.put, BinOp.eval, Data.set_regs, Data.write_regs,
        show b.toNat &&& 1 = b.toNat by cases b <;> decide, hbF]; rfl),
      pure_bind]
    rw [runOracleWith_succ, stepOracleWith_halt (by simp [oneQueryProg]; rfl), pure_bind,
      runOracleWith_halted]
    rw [show (((((Data.write { regs := ![0, 0, 1, 3, 2], mem := mem } 2 1).write 3 b.toNat).set 1
        2).set 3 b.toNat).set 3 b.toNat).regs 3 = b.toNat by
      simp [Data.set_regs, Data.write_regs]]
    exact ⟨_, rfl⟩
  · simp at hrep

private def oneQueryMidData (n : ℕ) (aux : List Bool) : Data 5 :=
  ⟨![0, 0, 1, 3, 2],
    ((((Data.init (r := 5) (n :: aux.map Bool.toNat)).write 0 1).write 1 1).write 3 0).mem⟩

private theorem oneQuery_encodeReq {w n : ℕ} (hw : 2 ≤ w) (aux : List Bool) :
    (WordOracleCodec.packed w).encodeReq (readSlice (oneQueryMidData n aux) 0 2) = [true] := by
  have hw1 : 1 ≤ w := by omega
  have hw0 : w ≠ 0 := by omega
  have hread : readSlice (oneQueryMidData n aux) 0 2 = [1, 1] := by
    simp [oneQueryMidData, readSlice, List.range_succ]
  rw [hread]
  refine List.ext_getElem
    (by simp [WordOracleCodec.packed, unpackBitsRaw, hw0, hw1]) fun i hi _ => ?_
  have hi0 : i = 0 := by
    simp [WordOracleCodec.packed, unpackBitsRaw, hw0, hw1] at hi; omega
  subst hi0
  simp [WordOracleCodec.packed, unpackBitsRaw, wordToBits, hw0, Nat.testBit_zero]

private theorem oneQueryProg_setup (w n : ℕ) (hw : 2 ≤ w) (aux : List Bool) :
    runOracle w oneQueryProg 9 (.running (.init (n :: aux.map Bool.toNat))) =
      pure (.running ⟨9, oneQueryMidData n aux⟩) := by
  have h0 := fits_zero w
  have h1 := fits_one hw
  have h2 := fits_two hw
  have h3 : Fits w 3 :=
    lt_of_lt_of_le (by decide : 3 < 4) (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  rw [runOracle, runOracleCodec]
  rw [runOracleWith_succ, stepOracleWith_op rfl (by simp [Op.eval, Data.put, h0]; rfl), pure_bind]
  rw [runOracleWith_succ, stepOracleWith_op rfl (by simp [Op.eval, Data.put, h1]; rfl), pure_bind]
  rw [runOracleWith_succ, stepOracleWith_op rfl (by simp [Op.eval, Data.put, h1]; rfl), pure_bind]
  rw [runOracleWith_succ, stepOracleWith_op rfl (by simp [Op.eval, Data.put, h2]; rfl), pure_bind]
  rw [runOracleWith_succ, stepOracleWith_op rfl rfl, pure_bind]
  rw [runOracleWith_succ, stepOracleWith_op rfl rfl, pure_bind]
  rw [runOracleWith_succ, stepOracleWith_op rfl (by simp [Op.eval, Data.put, h3]; rfl), pure_bind]
  rw [runOracleWith_succ, stepOracleWith_op rfl (by simp [Op.eval, Data.put, h0]; rfl), pure_bind]
  rw [runOracleWith_succ, stepOracleWith_op rfl rfl, pure_bind, runOracleWith_zero]
  refine congrArg pure (congrArg OracleCfg.running (State.ext rfl (Data.ext ?_ ?_)))
  · ext i; fin_cases i <;> simp [oneQueryMidData, Data.set, Data.write]
  · simp [oneQueryMidData, Data.set, Data.write, State.init]

private theorem oneQueryAdv_law (w n : ℕ) (hw : 2 ≤ w) (aux : List Bool)
    {StateT_S : Type} (oracle : Unit × List Bool → StateT StateT_S PMF (List Bool))
    (st : StateT_S) (hval : ValidBitHandler w 1 oracle) :
    ProbOracleComp.runWith oracle ((Option.some ∘ encBoolNat) <$> oneQueryAdv n aux) st =
      ProbOracleComp.runWith oracle
        (OracleCfg.result? <$> runOracle w oneQueryProg 19
          (.running (.init (n :: aux.map Bool.toNat)))) st := by
  have hstep :
      runOracle w oneQueryProg 10 (.running ⟨9, oneQueryMidData n aux⟩) =
        (do
          let rep ← ProbOracleComp.query ((), [true])
          runOracleWith w oneQueryProg (queryWithCodec (.packed w)) 9
            (finishOracleStep w ⟨9, oneQueryMidData n aux⟩ 2 4 1
              ((WordOracleCodec.packed w).decodeRep rep))) := by
    rw [runOracle, runOracleCodec, runOracleWith_succ,
      stepOracleWith_oracle (op := ()) (reqPtr := 0) (reqLen := 4) (repPtr := 4) (repLenDst := 1)
        (by simp [oneQueryProg])]
    simp only [queryWithCodec, bind_assoc]
    rw [show ({ pc := 9, data := oneQueryMidData n aux } : State 5).data.regs 0 = 0 from rfl,
      show ({ pc := 9, data := oneQueryMidData n aux } : State 5).data.regs 4 = 2 from rfl,
      oneQuery_encodeReq hw aux]
    simp [oneQueryMidData]
  rw [runOracle, runOracleCodec] at hstep
  rw [show (19 : ℕ) = 9 + 10 by decide, runOracle, runOracleCodec, runOracleWith_add,
    show runOracleWith w oneQueryProg (queryWithCodec (.packed w)) 9 _ =
      runOracle w oneQueryProg 9 _ from rfl, oneQueryProg_setup w n hw aux, pure_bind]
  simp only [oneQueryAdv, encBoolNat, Function.comp_def, Functor.map]
  conv_rhs =>
    rw [PFunctor.FreeM.map_eq_map, hstep, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind]
  rw [show (ProbOracleComp.query ((), [true]) : WordOracleComp Unit (List Bool)) =
    ProbOracleComp.query ((), [true]) from rfl]
  simp only [ProbOracleComp.runWith_query, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨rep, st'⟩ hmem => ?_
  have hrep := (hval.2 ((), [true]) st rep st' hmem).1
  obtain ⟨d, hd⟩ := oneQueryProg_body hw (oneQueryMidData n aux).mem
    (by simp [oneQueryMidData]) rep hrep
  have hd' : runOracleWith w oneQueryProg (queryWithCodec (.packed w)) 9
      (finishOracleStep w { pc := 9, data := oneQueryMidData n aux } 2 4 1
        ((WordOracleCodec.packed w).decodeRep rep)) =
      pure (.halted (rep.headD false).toNat d) := hd
  rw [PFunctor.FreeM.map_eq_map, hd', ProbOracleComp.runWith_pure, PMF.pure_map]
  simp only [Prod.map]
  rfl

private theorem oneQueryProg_trace_body_nil {w : ℕ} (hw : 2 ≤ w) (mem : ℕ → ℕ)
    (hmem3 : mem 3 = 0) :
    let initS : State 5 := ⟨9, { regs := ![0, 0, 1, 3, 2], mem := mem }⟩
    let accMid : Finset ℕ :=
      {0, 1, 3} ∪ oracleAccesses initS 0 4 4 ((WordOracleCodec.packed w).decodeRep [])
    ∃ d acc', runOracleTraceWith w oneQueryProg (queryWithCodec (.packed w)) 9
        (finishOracleStep w initS 2 4 1 ((WordOracleCodec.packed w).decodeRep []), accMid) =
      pure (.halted 0 d, acc') ∧ acc' ⊆ {0, 1, 2, 3} := by
  have h0 := fits_zero w
  have h1 := fits_one hw
  have hwpos : 0 < w := by omega
  have hfit : Fits w 1 ∧ ∀ v ∈ [0], Fits w v := ⟨h1, by simp [h0]⟩
  have hdec : (WordOracleCodec.packed w).decodeRep [] = some [0] := by
    simp [WordOracleCodec.packed, hwpos.ne', packBits, packBitsAux]
  have hfin : finishOracleStep w ⟨9, { regs := ![0, 0, 1, 3, 2], mem := mem }⟩ 2 4 1
      ((WordOracleCodec.packed w).decodeRep []) =
      .marshalling 2
        ⟨10, ((Data.write { regs := ![0, 0, 1, 3, 2], mem := mem } 2 0).set 1 1)⟩ := by
    simp [hdec, finishOracleStep, hfit, writeSlice]
  dsimp only
  rw [hdec] at hfin ⊢
  rw [hfin, show (9 : ℕ) = 3 + 6 by decide, runOracleTraceWith_add,
    runOracleTraceWith_marshalling, pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op (by simp [oneQueryProg]; rfl) rfl, pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op (o := .bin .and 3 3 2)
    (by simp [oneQueryProg])
    (by simp [Op.eval_bin, Data.put, BinOp.eval, Data.set_regs, Data.write_regs,
      hmem3, h0]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_halt (by simp [oneQueryProg]; rfl), pure_bind,
    runOracleTraceWith_halted]
  refine ⟨_, _, rfl, ?_⟩
  have hreg0 : (![0, 0, 1, 3, 2] : Fin 5 → ℕ) 0 = 0 := rfl
  have hreg4 : (![0, 0, 1, 3, 2] : Fin 5 → ℕ) 4 = 2 := rfl
  have hreg3 :
      ((Data.write { regs := ![0, 0, 1, 3, 2], mem := mem } 2 0).set 1 1).regs 3 = 3 := by
    simp [Data.set_regs, Data.write_regs]
  have hsub :
      insert 0 (insert 1 (insert 3
        (Finset.Ico 0 2 ∪ (Finset.Ico 2 3 ∪ insert 3 ∅)))) ⊆ ({0, 1, 2, 3} : Finset ℕ) := by
    decide
  simpa only [opAccesses, oracleAccesses, Op.bin, hreg0, hreg4, hreg3, List.length_cons,
    List.length_nil, Nat.reduceAdd, Fin.isValue, Finset.insert_union, Finset.singleton_union,
    Finset.union_assoc] using hsub

private theorem oneQueryProg_trace_body_cons {w : ℕ} (hw : 2 ≤ w) (mem : ℕ → ℕ) (b : Bool) :
    let initS : State 5 := ⟨9, { regs := ![0, 0, 1, 3, 2], mem := mem }⟩
    let accMid : Finset ℕ :=
      {0, 1, 3} ∪ oracleAccesses initS 0 4 4 ((WordOracleCodec.packed w).decodeRep [b])
    ∃ d acc', runOracleTraceWith w oneQueryProg (queryWithCodec (.packed w)) 9
        (finishOracleStep w initS 2 4 1 ((WordOracleCodec.packed w).decodeRep [b]), accMid) =
      pure (.halted b.toNat d, acc') ∧ acc' ⊆ {0, 1, 2, 3} := by
  have h0 := fits_zero w
  have h1 := fits_one hw
  have h2 := fits_two hw
  have hwpos : 0 < w := by omega
  have hbF : Fits w b.toNat := by cases b <;> [exact h0; exact h1]
  have hfit : Fits w 2 ∧ ∀ v ∈ [1, b.toNat], Fits w v := ⟨h2, by simp [h1, hbF]⟩
  have hpack : packBits w [b] = [b.toNat] := by
    cases w with | zero => omega | succ w' => simp [packBits, packBitsAux, bitsToWord]
  have hdec : (WordOracleCodec.packed w).decodeRep [b] = some [1, b.toNat] := by
    simp [WordOracleCodec.packed, hwpos.ne', hpack]
  have hfin : finishOracleStep w ⟨9, { regs := ![0, 0, 1, 3, 2], mem := mem }⟩ 2 4 1
      ((WordOracleCodec.packed w).decodeRep [b]) =
      .marshalling 3
        ⟨10, (((Data.write { regs := ![0, 0, 1, 3, 2], mem := mem } 2 1).write 3 b.toNat).set 1
          2)⟩ := by
    simp [hdec, finishOracleStep, hfit, writeSlice]
  dsimp only
  rw [hdec] at hfin ⊢
  rw [hfin, show (9 : ℕ) = 4 + 5 by decide, runOracleTraceWith_add,
    runOracleTraceWith_marshalling, pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op (by simp [oneQueryProg]; rfl) rfl, pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op (o := .bin .and 3 3 2)
    (by simp [oneQueryProg])
    (by simp [Op.eval_bin, Data.put, BinOp.eval, Data.set_regs, Data.write_regs,
      show b.toNat &&& 1 = b.toNat by cases b <;> decide, hbF]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_halt (by simp [oneQueryProg]; rfl), pure_bind,
    runOracleTraceWith_halted]
  rw [show (((((Data.write { regs := ![0, 0, 1, 3, 2], mem := mem } 2 1).write 3 b.toNat).set 1
      2).set 3 b.toNat).set 3 b.toNat).regs 3 = b.toNat by
    simp [Data.set_regs, Data.write_regs]]
  refine ⟨_, _, rfl, ?_⟩
  have hreg0 : (![0, 0, 1, 3, 2] : Fin 5 → ℕ) 0 = 0 := rfl
  have hreg4 : (![0, 0, 1, 3, 2] : Fin 5 → ℕ) 4 = 2 := rfl
  have hreg3 :
      (((Data.write { regs := ![0, 0, 1, 3, 2], mem := mem } 2 1).write 3 b.toNat).set 1
        2).regs 3 = 3 := by
    simp [Data.set_regs, Data.write_regs]
  have hsub :
      insert 0 (insert 1 (insert 3
        (Finset.Ico 0 2 ∪ (Finset.Ico 2 4 ∪ insert 3 ∅)))) ⊆ ({0, 1, 2, 3} : Finset ℕ) := by
    decide
  simpa only [opAccesses, oracleAccesses, Op.bin, hreg0, hreg4, hreg3, List.length_cons,
    List.length_nil, Nat.reduceAdd, Fin.isValue, Finset.insert_union, Finset.singleton_union,
    Finset.union_assoc] using hsub

private theorem oneQueryProg_trace_body {w : ℕ} (hw : 2 ≤ w) (mem : ℕ → ℕ) (hmem3 : mem 3 = 0)
    (rep : List Bool) (hrep : rep.length ≤ 1) :
    let initS : State 5 := ⟨9, { regs := ![0, 0, 1, 3, 2], mem := mem }⟩
    let accMid : Finset ℕ :=
      {0, 1, 3} ∪ oracleAccesses initS 0 4 4 ((WordOracleCodec.packed w).decodeRep rep)
    ∃ d acc', runOracleTraceWith w oneQueryProg (queryWithCodec (.packed w)) 9
        (finishOracleStep w initS 2 4 1 ((WordOracleCodec.packed w).decodeRep rep), accMid) =
      pure (.halted (rep.headD false).toNat d, acc') ∧ acc' ⊆ {0, 1, 2, 3} := by
  rcases rep with _ | ⟨b, _ | ⟨_, _⟩⟩
  · exact oneQueryProg_trace_body_nil hw mem hmem3
  · exact oneQueryProg_trace_body_cons hw mem b
  · simp at hrep

private theorem oneQueryProg_trace_setup (w n : ℕ) (hw : 2 ≤ w) (aux : List Bool) :
    runOracleTraceWith w oneQueryProg (queryWithCodec (.packed w)) 9
        (.running (.init (n :: aux.map Bool.toNat)), ∅) =
      pure (.running ⟨9, oneQueryMidData n aux⟩, {0, 1, 3}) := by
  have h0 := fits_zero w
  have h1 := fits_one hw
  have h2 := fits_two hw
  have h3 : Fits w 3 :=
    lt_of_lt_of_le (by decide : 3 < 4) (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl (by simp [Op.eval, Data.put, h0]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl (by simp [Op.eval, Data.put, h1]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl (by simp [Op.eval, Data.put, h1]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl (by simp [Op.eval, Data.put, h2]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl rfl, pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl rfl, pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl (by simp [Op.eval, Data.put, h3]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl (by simp [Op.eval, Data.put, h0]; rfl),
    pure_bind]
  rw [runOracleTraceWith_succ, stepOracleTraceWith_op rfl rfl, pure_bind, runOracleTraceWith_zero]
  refine congrArg pure (Prod.ext (congrArg OracleCfg.running (State.ext rfl (Data.ext ?_ ?_))) ?_)
  · ext i; fin_cases i <;> simp [oneQueryMidData, Data.set, Data.write]
  · simp [oneQueryMidData, Data.set, Data.write, State.init]
  · ext x; simp [opAccesses, Data.set_regs]

private theorem oneQueryProg_workspace (w n : ℕ) (hw : 2 ≤ w) (aux : List Bool)
    {StateT_S : Type} (oracle : Unit × List Bool → StateT StateT_S PMF (List Bool))
    (st : StateT_S) (hval : ValidBitHandler w 1 oracle) :
    ∀ cfg acc st',
      ((cfg, acc), st') ∈ (ProbOracleComp.runWith oracle
        (runOracleTraceWith w oneQueryProg (queryWithCodec (.packed w)) 19
          (.running (.init (n :: aux.map Bool.toNat)), ∅)) st).support →
      acc.card ≤ 19 := by
  intro cfg acc st' hmem
  rw [show (19 : ℕ) = 9 + 10 by decide, runOracleTraceWith_add,
    oneQueryProg_trace_setup w n hw aux, pure_bind, runOracleTraceWith_succ,
    stepOracleTraceWith_oracle (op := ()) (reqPtr := 0) (reqLen := 4) (repPtr := 4) (repLenDst := 1)
      (by simp [oneQueryProg])] at hmem
  simp only [queryWithCodec, bind_assoc] at hmem
  rw [show ({ pc := 9, data := oneQueryMidData n aux } : State 5).data.regs 0 = 0 from rfl,
    show ({ pc := 9, data := oneQueryMidData n aux } : State 5).data.regs 4 = 2 from rfl,
    oneQuery_encodeReq hw aux] at hmem
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map] at hmem
  rw [show (ProbOracleComp.query ((), [true]) : WordOracleComp Unit (List Bool)) =
    ProbOracleComp.query ((), [true]) from rfl, ProbOracleComp.runWith_query] at hmem
  obtain ⟨⟨rep?, stMid⟩, hmMap, hmRest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
  obtain ⟨⟨rep, st0⟩, hmRep, hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp hmMap
  cases hpair
  have hrep := (hval.2 ((), [true]) st rep st0 hmRep).1
  obtain ⟨d, acc', hd, hsub⟩ := oneQueryProg_trace_body hw (oneQueryMidData n aux).mem
    (by simp [oneQueryMidData]) rep hrep
  rw [show (readSlice (oneQueryMidData n aux) 0 2).length = 2 by
      simp [oneQueryMidData, readSlice], pure_bind] at hmRest
  rw [show (⟨9, oneQueryMidData n aux⟩ : State 5) =
    ⟨9, { regs := ![0, 0, 1, 3, 2], mem := (oneQueryMidData n aux).mem }⟩ from rfl] at hmRest
  rw [hd, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hmRest
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmRest
  exact (Finset.card_le_card hsub).trans (by decide)

/-- Negative witness 2 (advantage non-vacuity): `oneQueryAdv` is genuinely realized by
`oneQueryProg` inside `WithinWordRAM` (with `totalQueries = 1`), and achieves advantage `(2 ^ n)⁻¹`,
strictly refuting any overly tight claimed bound `(2 ^ (n + 1))⁻¹`. -/
theorem oneQueryAdv_withinWordRAM (n : ℕ) :
    WithinWordRAM .standard encBoolNat allowWidthTwo (fun _ => 1) n
      ⟨19, 13, 19, 1, fun _ => 1, fun _ => 1⟩ oneQueryAdv := by
  refine ⟨fun _ _ => ⟨19, 13, 19, 1, fun _ => 1, fun _ => 1⟩,
    fun _ _ => WordRAMBudget.fits_refl _, inferInstance, fun _ => ?_, 5, oneQueryProg,
    fun _ => by simp [oneQueryProg], fun ⟨k, aux⟩ w ha hfit => ?_⟩
  · refine ⟨?_, fun _ => ?_, ?_⟩
    · simp only [oneQueryAdv, ProbOracleComp.query, OracleComp.query]
      exact (OracleComp.IsCostBounded.query (Sum.inr ((), [true]))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
    · simp only [oneQueryAdv, ProbOracleComp.query, OracleComp.query]
      exact (OracleComp.IsCostBounded.query (Sum.inr ((), [true]))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
    · simp only [oneQueryAdv, ProbOracleComp.query, OracleComp.query]
      exact (OracleComp.QueriesSatisfy.query (by simp)).bind fun _ =>
        OracleComp.QueriesSatisfy.pure _
  · have hw : 2 ≤ w := ha
    exact ⟨by omega, fun StateT_S oracle st hval =>
      ⟨oneQueryAdv_law w k hw aux oracle st hval,
       oneQueryProg_workspace w k hw aux oracle st hval⟩⟩

theorem not_indistinguishableWithin_coinGame_tight :
    ¬ IndistinguishableWithin (coinGame true) (coinGame false)
      (WithinWordRAM .standard encBoolNat allowWidthTwo (fun _ => 1))
      (fun n _ => (2 ^ (n + 1) : ℝ≥0)⁻¹) := by
  intro h
  have h0 := h 0 ⟨19, 13, 19, 1, fun _ => 1, fun _ => 1⟩ oneQueryAdv (oneQueryAdv_withinWordRAM 0)
  have hadv : advantage (coinGame true oneQueryAdv 0) (coinGame false oneQueryAdv 0) = 1 := by
    have hcoin : coinOracle true 0 ((), [true]) () = PMF.pure ([true], ()) := by
      ext x
      simp only [coinOracle, ite_true, ProbComp.eval_unifFin, PMF.map_apply, PMF.pure_apply,
        tsum_fintype]
      rw [Fintype.sum_eq_single (0 : Fin (2 ^ 0 - 1 + 1)) (fun k hk => by
        exfalso; apply hk; ext; have := k.isLt; omega)]
      simp [PMF.uniformOfFintype_apply]
    have htrue : coinGame true oneQueryAdv 0 = PMF.pure true := by
      simp [coinGame, oneQueryAdv, ProbOracleComp.runWith_query, hcoin]
    have hfalse : coinGame false oneQueryAdv 0 = PMF.pure false := by
      simp [coinGame, oneQueryAdv, coinOracle, ProbOracleComp.runWith_query]
    rw [htrue, hfalse, Game.advantage_pure_true_left]
    simp [Game.failProbability, PMF.pure_apply]
  rw [hadv] at h0
  have hreal : (1 : ℝ) ≤ (2 ^ (0 + 1) : ℝ)⁻¹ := by exact_mod_cast h0
  norm_num at hreal

/-- Negative witness 1 (budget violation): a 2-query adversary fails `WithinWordRAM` for any
budget with `totalQueries ≤ 1`. -/
def twoQueryAdv (_ : ℕ) (_ : List Bool) : WordOracleComp Unit Bool := do
  let _ ← ProbOracleComp.query ((), [true])
  let _ ← ProbOracleComp.query ((), [true])
  return true

theorem twoQueryAdv_not_withinWordRAM_one (n : ℕ) (r : WordRAMBudget Unit)
    (hr : r.totalQueries ≤ 1) :
    ¬ WithinWordRAM .standard encBoolNat allowWidthTwo (fun _ => 1) n r twoQueryAdv := by
  intro hw
  have hqb : (twoQueryAdv n []).IsQueryBounded 1 := hw.withinQueries.mono hr
  have hsub := ProbOracleComp.isCostBounded_iff_transcript_cost_le.mp hqb Unit (coinOracle false n)
    () () true [⟨((), [true]), [false]⟩, ⟨((), [true]), [false]⟩] (by
      simp [twoQueryAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        OracleComp.withTranscript, coinOracle])
  simp at hsub

end CslibFrontierTests.WordRAMOracle
