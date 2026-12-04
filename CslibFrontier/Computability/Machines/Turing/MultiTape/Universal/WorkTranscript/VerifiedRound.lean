/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.RepeatRound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Verdict
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.FinCases

/-!
# Attaching the work-tape verdict to the counted writer

The writer appends the transcript and parks the encoded output prefix. Its reserved tapes
hold the replay templates and the comparison word. A single deterministic continuation
checks a completed transcript and rejects unfinished occurrences.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib Cslib.Encoding WorkCell MultiTapeCTM MultiTapeMachine
  MultiTapeMachine.RepeatUntilBlank

variable {K g s f r a m o : ℕ} {input : List Bool}
variable {layout : TranscriptRoundTapes K g s f r a m o}
variable {timed : TimedRoundTapes layout}

private def replayTapes (log : Fin K) (reserve : Fin 10 ↪ Fin K)
    (fresh : ∀ i, reserve i ≠ log) : Fin 9 ↪ Fin K :=
  ⟨Fin.insertNth 1 log (fun i => reserve (i.castAdd 2)), by
    intro x y he
    rcases Fin.eq_self_or_eq_succAbove 1 x with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove 1 y with rfl | ⟨j, rfl⟩
    · rfl
    · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at he
      exact (fresh (j.castAdd 2) he.symm).elim
    · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at he
      exact (fresh (i.castAdd 2) he).elim
    · simp only [Fin.insertNth_apply_succAbove] at he
      rw [Fin.castAdd_inj.mp (reserve.injective he)]⟩

private theorem replayTapes_log (log : Fin K) (reserve : Fin 10 ↪ Fin K)
    (fresh : ∀ i, reserve i ≠ log) : replayTapes log reserve fresh 1 = log :=
  Fin.insertNth_apply_same (α := fun _ => Fin K) (1 : Fin 9) log (fun i => reserve (i.castAdd 2))

private theorem replayTapes_reserve (log : Fin K) (reserve : Fin 10 ↪ Fin K)
    (fresh : ∀ i, reserve i ≠ log) (i : Fin 8) :
    replayTapes log reserve fresh ((1 : Fin 9).succAbove i) = reserve (i.castAdd 2) :=
  Fin.insertNth_apply_succAbove (α := fun _ => Fin K) (1 : Fin 9) log
    (fun j => reserve (j.castAdd 2)) i

private theorem log_mem_read : layout.read.append.writer 1 ∈ layout.read.registers :=
  Or.inr (Or.inr ⟨_, rfl⟩)

private theorem reserve_ne_log (reserve : Fin 10 ↪ Fin K)
    (fresh : ∀ i, layout.FreshTape (reserve i)) (i : Fin 10) :
    reserve i ≠ layout.read.append.writer 1 :=
  fun h => (fresh i).1 (h.symm ▸ log_mem_read)

private theorem output_mem_advance (reset : RoundRefreshTapes timed) :
    reset.output 1 ∈ layout.advance.registers := by
  rw [reset.outputSource]
  exact Or.inr ⟨_, rfl⟩

private theorem output_ne_log (reset : RoundRefreshTapes timed) :
    reset.output 1 ≠ layout.read.append.writer 1 := by
  intro h
  have separate : reset.output 1 ≠ layout.advance.pack 1 := by
    rw [reset.outputSource]
    exact fun h => layout.outputResponse ⟨_, h⟩
  exact layout.advanceSeparate _ (output_mem_advance reset) separate (h.symm ▸ log_mem_read)

/-- Attach the verdict to the writer's transcript and output ports. The other ten
tapes are reserved for replay, width words, and the accepting word. -/
public def RoundRefreshTapes.verdictTapes (reset : RoundRefreshTapes timed)
    (reserve : Fin 10 ↪ Fin K) (fresh : ∀ i, layout.FreshTape (reserve i)) :
    TranscriptVerdictTapes K := by
  let log := layout.read.append.writer 1
  let out := reset.output 1
  have hlog (i : Fin 10) : reserve i ≠ log := reserve_ne_log reserve fresh i
  have hout (i : Fin 10) : out ≠ reserve i := fun h =>
    (fresh i).2 (h ▸ output_mem_advance reset)
  let replay := replayTapes log reserve hlog
  let cmp := threeTapes out (reserve 8) (reserve 9) (hout 8) (hout 9)
    (reserve.injective.ne (by decide))
  refine ⟨timed.clock 4, replay, cmp, ?_⟩
  intro i
  rintro ⟨j, hj⟩
  have hAtLog : replay 1 = log := replayTapes_log ..
  have hAtReserve (z : Fin 8) : replay ((1 : Fin 9).succAbove z) =
      reserve (z.castAdd 2) := replayTapes_reserve ..
  rcases Fin.eq_self_or_eq_succAbove 1 j with rfl | ⟨j, rfl⟩
  · rw [hAtLog] at hj
    fin_cases i
    · exact output_ne_log reset hj.symm
    · exact hlog 8 hj.symm
    · exact hlog 9 hj.symm
  · rw [hAtReserve] at hj
    fin_cases i
    · exact hout (j.castAdd 2) hj.symm
    · have h := reserve.injective (show reserve (j.castAdd 2) = reserve 8 from hj)
      exact (show (j.castAdd 2 : Fin 10) ≠ 8 by
        intro he
        have hv : j.val = 8 := congrArg Fin.val he
        omega) h
    · have h := reserve.injective (show reserve (j.castAdd 2) = reserve 9 from hj)
      exact (show (j.castAdd 2 : Fin 10) ≠ 9 by
        intro he
        have hv : j.val = 9 := congrArg Fin.val he
        omega) h

/-- The verdict reads the writer's completion flag. -/
public theorem RoundRefreshTapes.verdictTapes_completed (reset : RoundRefreshTapes timed)
    (reserve : Fin 10 ↪ Fin K) (fresh : ∀ i, layout.FreshTape (reserve i)) :
    (reset.verdictTapes reserve fresh).completed = timed.clock 4 := by
  unfold RoundRefreshTapes.verdictTapes
  rfl

/-- The ten reserved words for the verdict. The scratch tape and failure flag start
blank, and all width and column-count templates start at their first cell. -/
@[expose] public def verdictReserveWords (w k : ℕ) : Fin 10 → List Bool :=
  let gap := columnGap w k
  ![[], encUnary w, encUnary gap, [], encUnary (2 + 2 * w + gap),
    encUnary (scratchStride w gap), encUnary (2 + 2 * w), encUnary k,
    acceptingOutputWord, encUnary (acceptingOutputWord.length + 1)]

/-- Each verdict register word is computable in polynomial time in the encoded
description. The clocks and strides have unary encodings. -/
public theorem computableInPolyTime_verdictReserveWord (i : Fin 10) :
    ComputableInPolyTime (fun d : Desc => verdictReserveWords (descLen d + 2) d.tapes i)
      eDesc encBits := by
  have hw : ComputableInPolyTime (fun d : Desc => descLen d + 2) eDesc encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.encoding_length eDesc)
      (ComputableInPolyTime.const 2)
  have hk : ComputableInPolyTime Desc.tapes eDesc encUnary := by fun_prop
  have hgap : ComputableInPolyTime (fun d : Desc => columnGap (descLen d + 2) d.tapes)
      eDesc encUnary := by unfold columnGap; fun_prop
  have hstride : ComputableInPolyTime
      (fun d : Desc => scratchStride (descLen d + 2) (columnGap (descLen d + 2) d.tapes))
      eDesc encUnary := by unfold scratchStride columnClock; fun_prop
  have hsingle : ComputableInPolyTime (fun d : Desc => 2 + 2 * (descLen d + 2))
      eDesc encUnary := by fun_prop
  have hfull := ComputableInPolyTime.unary_add' hsingle hgap
  fin_cases i
  · exact ComputableInPolyTime.const ([] : List Bool)
  · exact hw.encoding_comp
  · exact hgap.encoding_comp
  · exact ComputableInPolyTime.const ([] : List Bool)
  · exact hfull.encoding_comp
  · exact hstride.encoding_comp
  · exact hsingle.encoding_comp
  · exact hk.encoding_comp
  · exact ComputableInPolyTime.const acceptingOutputWord
  · exact ComputableInPolyTime.const (encUnary (acceptingOutputWord.length + 1))

private theorem verdictReady (reset : RoundRefreshTapes timed)
    (reserve : Fin 10 ↪ Fin K) (fresh : ∀ i, layout.FreshTape (reserve i))
    (d : Desc) (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (out : List ℕ)
    (c : Cfg K Bool Unit input)
    (stored : StoredRows (layout.read.append.writer 1) d start rows c)
    (words : HoldsRegisterWords reserve c (verdictReserveWords (descLen d + 2) d.tapes))
    (hw : c.workTapes (reset.output 1) = tapeOfList (encList encUnary out))
    (hp : c.workTapePos (reset.output 1) = 0) (silent : c.output = []) :
    TranscriptVerdictReady (reset.verdictTapes reserve fresh) (descLen d + 2) start rows out c := by
  let tapes := reset.verdictTapes reserve fresh
  let c₈ := viewCfg (Fin.castSuccEmb : Fin 8 ↪ Fin 9) (viewCfg tapes.replay c)
  have log : tapes.replay 1 = layout.read.append.writer 1 :=
    replayTapes_log _ reserve (reserve_ne_log reserve fresh)
  have replay (i : Fin 8) : tapes.replay ((1 : Fin 9).succAbove i) = reserve (i.castAdd 2) :=
    replayTapes_reserve _ reserve (reserve_ne_log reserve fresh) i
  have word (i : Fin 8) :
      c.workTapes (tapes.replay ((1 : Fin 9).succAbove i)) =
        tapeOfList (verdictReserveWords (descLen d + 2) d.tapes (i.castAdd 2)) := by
    rw [replay]
    exact words.1 _
  have head (i : Fin 8) :
      c.workTapePos (tapes.replay ((1 : Fin 9).succAbove i)) = 0 := by
    rw [replay]
    exact words.2 _
  have hlog : c₈.workTapes 1 = c.workTapes (layout.read.append.writer 1) :=
    congrArg c.workTapes log
  have hlogPos : c₈.workTapePos 1 = c.workTapePos (layout.read.append.writer 1) :=
    congrArg c.workTapePos log
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, head 3, ?_, ?_, ?_, silent⟩,
    word 7, head 7, stored.readFits, stored.writeFits, hw, hp,
    words.1 8, words.2 8, ?_⟩
  · rw [hlog]
    exact stored.transcript
  · rw [hlog]
    exact stored.logBefore
  · exact hlogPos.trans stored.frontier
  · have h : c₈.workTapes 0 = tapeOfList [] := word 0
    intro z _
    change c₈.workTapes 0 z = none
    rw [h, tapeOfList_nil]
  · have h : c₈.workTapes 2 = tapeOfList (encUnary (descLen d + 2)) := word 1
    rw [h, show c₈.workTapePos 2 = 0 from head 1]
    exact WidthAt.unary _
  · have h : c₈.workTapes 3 = tapeOfList (encUnary (columnGap (descLen d + 2) d.tapes)) := word 2
    rw [h, show c₈.workTapePos 3 = 0 from head 2]
    exact WidthAt.unary _
  · have h : c₈.workTapes 4 = tapeOfList [] := word 3
    rw [h, tapeOfList_nil]
    change (fun _ : ℤ => (none : Option Bool)) = Function.update (fun _ => none) 0 none
    exact (Function.update_eq_self _ _).symm
  · have h := word 4
    change WidthAt (c₈.workTapes 5) (c₈.workTapePos 5) _
    rw [show c₈.workTapes 5 = _ from h, show c₈.workTapePos 5 = 0 from head 4]
    exact WidthAt.unary _
  · have h := word 5
    change WidthAt (c₈.workTapes 6) (c₈.workTapePos 6) _
    rw [show c₈.workTapes 6 = _ from h, show c₈.workTapePos 6 = 0 from head 5]
    exact WidthAt.unary _
  · have h := word 6
    change WidthAt (c₈.workTapes 7) (c₈.workTapePos 7) _
    rw [show c₈.workTapes 7 = _ from h, show c₈.workTapePos 7 = 0 from head 6]
    exact WidthAt.unary _
  · change WidthAt (c.workTapes (reserve 9)) (c.workTapePos (reserve 9)) _
    rw [words.1 9, words.2 9]
    exact WidthAt.unary _

private theorem verdictClock_mono_arity (w : ℕ) {k l : ℕ} (h : k ≤ l) :
    checkTranscriptClock w k 1 ≤ checkTranscriptClock w l 1 := by
  simp only [checkTranscriptClock, checkColumnsFromFrontierClock, checkColumnsClock,
    checkOneColumnClock, rewindColumnClock, columnClock, scratchStride, columnGap]
  gcongr

private theorem verdictClock_poly :
    PolynomiallyBounded (fun n => checkTranscriptClock (n + 2) n 1) := by
  simp only [checkTranscriptClock, checkColumnsFromFrontierClock, checkColumnsClock,
    checkOneColumnClock, rewindColumnClock, columnClock, scratchStride, columnGap]
  fun_prop

/-- With both flags blank, the writer and verdict halt without a single accepting
occurrence. This uses just the initial blank test and the incomplete verdict. -/
public theorem checkedTranscript_inactive {Q : Type} (body : MultiTapeCTM K Bool Q)
    (hbody : body.Nonblocking) (flag : Fin K) (ports : TranscriptVerdictTapes K)
    (c : Cfg K Bool Unit input) (hlive : c.workTapeSymbols flag = none)
    (hcomplete : c.workTapeSymbols ports.completed = none) (hsilent : c.output = []) :
    let tm := (startAtCheck flag body).seq (ofDeterministic (checkTranscript ports))
    let start := c.withState (some tm.initial)
    HaltsWithin tm 3 start ∧ branchCount tm (fun word => decide (word = [true])) 3 start = 0 := by
  intro tm start
  let writer : MultiTapeCTM K Bool (Q ⊕ Unit) := startAtCheck flag body
  let cfg := Config.emptyOracleEquiv.symm (c.withState (some writer.initial))
  have hwriter := haltsWithin_runList_repeatUntilBlank flag body hbody 0
    (fun n (q : Cfg K Bool Unit input) => n = 0 ∧ q.workTapeSymbols flag = none)
    (fun _ h => h.2) (fun n _ h _ => (Nat.succ_ne_zero n h.1).elim) 0 c ⟨rfl, hlive⟩
  have hconst : writer.runList 1 cfg.tapes = [c.withState none] := hwriter.2
  have hnon : Nonblocking writer := hbody.repeatUntilBlank flag
  have h := haltsWithin_runList_seq_ofDeterministic (checkTranscript ports) cfg
    (t := 1) (u := 2) hnon hwriter.1 (fun _ => c) (by
      intro q hq
      rw [hconst] at hq
      obtain rfl := List.mem_singleton.mp hq
      exact checkTranscript_run_incomplete ports c hcomplete 1 le_rfl)
  refine ⟨h.1, ?_⟩
  have hr : runList tm 3 start = [c.withState none] := by
    change runList (writer.seq (ofDeterministic (checkTranscript ports))) (1 + 2)
      (Sequential.left (ofDeterministic (checkTranscript ports)) cfg).tapes = _
    rw [h.2, hconst, List.map_singleton]
  rw [← countP_runList, hr]
  simp [Cfg.withState, hsilent]

/-- On prepared registers, the counted writer followed by the verdict halts within
the sum of the two clocks. Its accepting branch count is one precisely when the
description has a completed accepting binary transcript within the supplied fuel. -/
public theorem exists_checkedTranscript :
    ∃ (g s f r a m o : ℕ), ∀ {K : ℕ} (layout : TranscriptRoundTapes K g s f r a m o)
      (timed : TimedRoundTapes layout) (reset : RoundRefreshTapes timed)
      (_hscratch : ∀ i, i ∈ reset.scratch ↔
        ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed)
      (reserve : Fin 10 ↪ Fin K) (hreserve : ∀ i, layout.Preserves (reserve i) ∧
        layout.FreshTape (reserve i) ∧ reserve i ∉ Set.range timed.clock ∧
        reserve i ∉ reset.localRegisters),
      ∃ (State : Type) (_ : Finite State) (body : MultiTapeCTM K Bool State)
        (clock : Desc → ℕ) (bound : ℕ → ℕ), body.Nonblocking ∧ PolynomiallyBounded bound ∧
        (∀ d, clock d ≤ bound (descLen d)) ∧ reset.Executes body clock ∧
        ∀ {input : List Bool} (c : Cfg K Bool Unit input) (d : Desc)
          (saved : List Bool) (start : ℤ) (fuel : ℕ),
          reset.Ready d d.q₀ saved start [] [] 0 fuel c → 0 < fuel →
          c.inputPos.val = 1 →
          c.workTapeSymbols (timed.clock 3) ≠ none →
          c.workTapeSymbols (timed.clock 4) = none →
          HoldsRegisterWords reserve c (verdictReserveWords (descLen d + 2) d.tapes) →
          let writer : MultiTapeCTM K Bool (State ⊕ Unit) := startAtCheck (timed.clock 3) body
          let ports := reset.verdictTapes reserve (fun i =>
            let ⟨_, fresh, _, _⟩ := hreserve i
            fresh)
          let verdict := checkTranscript ports
          let tm := writer.seq (ofDeterministic verdict)
          let writeTime := fuel * (clock d + 1) + 1
          let readTime := (fuel + 1) * checkTranscriptClock (descLen d + 2) d.tapes 1
          let initial := c.withState (some tm.initial)
          writeTime + readTime ≤ (fuel + 1) * bound (descLen d) ∧
            HaltsWithin tm (writeTime + readTime) initial ∧
            branchCount tm (fun word => decide (word = [true])) (writeTime + readTime) initial =
              @ite ℕ (AcceptsBinaryTranscript d input fuel) (Classical.propDecidable _) 1 0 := by
  obtain ⟨g, s, f, r, a, m, o, hwriter⟩ := exists_repeatingTranscript
  refine ⟨g, s, f, r, a, m, o, fun {K} layout timed reset hscratch reserve hreserve => ?_⟩
  obtain ⟨Q, hQ, body, clock, bound, hn, hb, hclock, hExec, hloop⟩ :=
    hwriter layout timed reset hscratch
  let cost (n : ℕ) := bound n + (checkTranscriptClock (n + 2) n 1 + 2)
  have hc : PolynomiallyBounded cost := by
    dsimp only [cost]
    exact hb.add (verdictClock_poly.add (PolynomiallyBounded.const 2))
  have hbound (d : Desc) : clock d ≤ cost (descLen d) :=
    (hclock d).trans (Nat.le_add_right _ _)
  refine ⟨Q, hQ, body, clock, cost, hn, hc, hbound, hExec, ?_⟩
  intro input c d saved start fuel ready hFuel head live doneBlank words
    writer ports verdict tm writeTime readTime initial
  obtain ⟨hhalt, hwriterExact, hend⟩ :=
    hloop c d d.q₀ saved start [] [] 0 fuel ready hFuel doneBlank
  have writerHalt : writer.HaltsWithin writeTime (c.withState (some writer.initial)) := by
    simpa only [Nat.sub_zero] using hhalt
  let judged (out : Cfg K Bool Unit input) :=
    verdict.runFrom (out.withState (some verdict.q₀)) readTime
  let finish (out : Cfg K Bool (Q ⊕ Unit) input) :=
    (judged (out.withState (none : Option Unit))).withState (none : Option Unit)
  let accepts (out : Cfg K Bool Unit input) := decide ((judged out).output = [true])
  have reject (out : Cfg K Bool Unit input)
      (hdone : out.workTapeSymbols (timed.clock 4) = none) :
      judged out = out.withState none := by
    have htime : 2 ≤ readTime := by
      have hprod : checkTranscriptClock (descLen d + 2) d.tapes 1 ≤ readTime :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos fuel)
      exact (show 2 ≤ checkTranscriptClock (descLen d + 2) d.tapes 1 by
        unfold checkTranscriptClock
        omega).trans hprod
    have ht : readTime = 1 + (readTime - 1) := by omega
    change verdict.runFrom (out.withState (some verdict.q₀)) readTime = _
    rw [ht]
    exact checkTranscript_run_incomplete ports out hdone (readTime - 1) (by omega)
  have compare (out : Cfg K Bool Unit input) (rows : List (WorkTranscriptRow d.tapes))
      (prefixWord : List ℕ) (frame : reset.PreservesAux c out)
      (hdone : out.workTapeSymbols (timed.clock 4) ≠ none) (hlen : rows.length ≤ fuel)
      (stored : StoredRows (layout.read.append.writer 1) d start rows out)
      (hword : out.workTapes (reset.output 1) = tapeOfList (encList encUnary prefixWord))
      (hpos : out.workTapePos (reset.output 1) = 0) :
      (judged out).Halted ∧ (accepts out = true ↔
        (∀ i, checkTape i Tape.blank rows = true) ∧ prefixWord = [eBit true]) := by
    have hwords : HoldsRegisterWords reserve out
        (verdictReserveWords (descLen d + 2) d.tapes) := by
      have hframe (i : Fin 10) := frame.2 (reserve i) (hreserve i).1
        (hreserve i).2.2.2 (hreserve i).2.2.1
      exact ⟨fun i => (hframe i).1.trans (words.1 i),
        fun i => (hframe i).2.trans (words.2 i)⟩
    have hvReady := verdictReady reset reserve (fun i => (hreserve i).2.1) d start rows
      prefixWord out stored hwords hword hpos frame.1
    let t := checkTranscriptClock (descLen d + 2) d.tapes rows.length
    have hv := checkTranscript_run_completed ports out hdone (by omega : 0 < descLen d + 2)
      start rows prefixWord hvReady
    have ht : t ≤ readTime :=
      (checkTranscriptClock_le (descLen d + 2) d.tapes rows.length).trans
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ hlen))
    have hr : judged out = verdict.runFrom (out.withState (some verdict.q₀)) t :=
      runFrom_eq_of_halt _ _ ht hv.1
    exact ⟨hr ▸ hv.1, by simpa only [accepts, decide_eq_true_eq, hr] using hv.2⟩
  have endpoint (out : Cfg K Bool (Q ⊕ Unit) input)
      (ho : out ∈ writer.runList writeTime (c.withState (some writer.initial))) :
      (judged (out.withState (none : Option Unit))).Halted := by
    let src := out.withState (none : Option Unit)
    have hm : out ∈ writer.runList ((fuel - 0) * (clock d + 1) + 1)
        (c.withState (some writer.initial)) := by simpa only [Nat.sub_zero] using ho
    obtain ⟨_, frame, stored⟩ := hend out hm
    by_cases hdone : src.workTapeSymbols (timed.clock 4) = none
    · change (judged src).Halted
      rw [reject src hdone]
      rfl
    · obtain ⟨rows, emitted, hrows, _, hstored, hword, hpos⟩ := stored hdone
      exact (compare src rows (emitted.take 2) frame hdone
        (by simpa only [Nat.sub_zero] using hrows) (by simpa only [List.nil_append] using hstored)
        (by
          change out.workTapes (reset.output 1) = _
          simpa only [List.nil_append] using hword) hpos).1
  let config := Config.emptyOracleEquiv.symm (c.withState (some writer.initial))
  have hnon : writer.Nonblocking := hn.repeatUntilBlank (timed.clock 3)
  have he := haltsWithin_runList_seq_ofDeterministic verdict config hnon writerHalt finish
    (fun out ho => Cfg.ext (endpoint out ho) rfl rfl rfl rfl)
  have hcount := countP_runRounds_transcript hExec hscratch c d start fuel saved ready head live
    doneBlank accepts (fun out hframe hdone => by
      simp only [accepts, reject out hdone]
      change decide (out.output = [true]) = false
      simp [hframe.1])
    (fun out rows pref hf hd hl hs hw hp => (compare out rows pref hf hd hl hs hw hp).2)
  have halted : HaltsWithin tm (writeTime + readTime) initial := he.1
  refine ⟨?_, halted, ?_⟩
  · have hread := verdictClock_mono_arity (descLen d + 2) (tapes_le d)
    have htotal := Nat.mul_le_mul_left fuel (Nat.add_le_add_right (hclock d) 1)
    have hread' := Nat.mul_le_mul_left (fuel + 1) hread
    change fuel * (clock d + 1) + 1 +
      (fuel + 1) * checkTranscriptClock (descLen d + 2) d.tapes 1 ≤ _
    simp only [cost, Nat.mul_add, Nat.add_mul, Nat.one_mul] at htotal hread' ⊢
    omega
  · have hs : runList tm (writeTime + readTime) initial =
        (writer.runList writeTime (c.withState (some writer.initial))).map
          (fun out => (finish out).withState none) := he.2
    have hw : writer.runList writeTime (c.withState (some writer.initial)) =
        (runRounds (timed.clock 3) body (clock d) fuel c).map
          (fun out => out.withState none) := by
      simpa only [Nat.sub_zero] using hwriterExact
    rw [halted.branchCount_eq_countP, hs, List.countP_map, hw, List.countP_map]
    exact hcount

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
