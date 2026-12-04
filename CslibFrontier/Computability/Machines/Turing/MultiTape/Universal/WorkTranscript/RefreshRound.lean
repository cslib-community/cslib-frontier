/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.ResetWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Sequential
import Mathlib.Tactic.FinCases

/-!
# Refreshing registers after a successful timed round

The tagged state and the next output prefix are already on local tapes. Copy them
into the next round's input registers, then erase the bounded scratch words. The append-only
transcript, unary fuel and clock flags need no sweep.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib Cslib.Encoding MultiTapeCTM MultiTapeMachine

variable {K g s f r a m o : ℕ} {input : List Bool}
variable {layout : TranscriptRoundTapes K g s f r a m o}

/-- The state and prefix are carried forward by copy. These other words already
occupy their final positions and must survive cleanup. -/
@[expose] public def RoundRefreshTapes.retained (timed : TimedRoundTapes layout) : List (Fin K) :=
  [layout.read.guess 0, layout.read.guess 1] ++ layout.read.append.carryRegisters ++
    [layout.advance.pack 0, timed.clock 2, timed.clock 3, timed.clock 4]

/-- The two copy operations and the scratch to erase. The copy operations use
fresh markers, and all their ports are separate from the moving tag head. -/
public structure RoundRefreshTapes (timed : TimedRoundTapes layout) where
  /-- Destination, optional-state source and marker for the next-state copy. -/
  state : Fin 3 ↪ Fin K
  /-- Destination, output-prefix source and marker for the next-prefix copy. -/
  output : Fin 3 ↪ Fin K
  /-- Scratch that is cleared after the control data has been copied. -/
  scratch : List (Fin K)
  /-- Each scratch word is cleared once. -/
  nodup : scratch.Nodup
  /-- The state copy writes the state field of the next lookup key. -/
  stateTarget : state 0 = layout.read.append.key 1
  /-- The state copy reads the tagged next state. -/
  stateSource : state 1 = timed.clock 1
  /-- The prefix copy writes the old prefix register. -/
  outputTarget : output 0 = layout.advance.pack 0
  /-- The prefix copy reads the output of the current advance phase. -/
  outputSource : output 1 = layout.advance.outputRegs ((Fin.last o).castAdd 2)
  /-- The two copies do not interfere. -/
  copyFrame : state 0 ∉ Set.range output
  /-- The new state word stays in place. -/
  keepState : state 0 ∉ scratch
  /-- The new prefix word stays in place. -/
  keepOutput : output 0 ∉ scratch
  /-- The state marker is untouched before refresh. -/
  stateMarker : layout.Preserves (state 2)
  /-- The output marker is untouched before refresh. -/
  outputMarker : layout.Preserves (output 2)
  /-- Both copy markers start among the temporary registers. -/
  markerTemp : state 2 ∉ RoundRefreshTapes.retained timed ∧
    output 2 ∉ RoundRefreshTapes.retained timed
  /-- The other local words are scratch, apart from the two copy destinations. -/
  localCarry : ∀ i ∈ Set.range state ∪ Set.range output ∪ {j | j ∈ scratch},
    i ∈ RoundRefreshTapes.retained timed → i = state 0 ∨ i = output 0
  /-- Copy ports are parked, separate from the tagged row word and its moving head. -/
  tagFrame : layout.read.append.writer 0 ∉ Set.range state ∪ Set.range output
  /-- Long-lived roles neither take part in the copies nor get cleared. -/
  protects : ∀ i ∈ Set.range state ∪ Set.range output ∪ {j | j ∈ scratch},
    i ≠ layout.read.guess 1 ∧ i ≠ layout.read.append.writer 1 ∧
      i ≠ timed.clock 2 ∧ i ≠ timed.clock 3 ∧ i ≠ timed.clock 4

/-- All tapes needed to certify the local copies and scratch clear. -/
@[expose] public def RoundRefreshTapes.localRegisters {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) : Set (Fin K) :=
  Set.range reset.state ∪ Set.range reset.output ∪ {i | i ∈ reset.scratch}

private theorem advance_not_mem_retained (timed : TimedRoundTapes layout)
    (i : Fin K) (hi : i ∈ layout.advance.registers) (hne : i ≠ layout.advance.pack 0) :
    i ∉ RoundRefreshTapes.retained timed := by
  let l := layout.read
  have hr (hi' : i ∈ l.registers) : i = layout.advance.pack 1 := by
    by_contra h
    exact layout.advanceSeparate i hi h hi'
  have hg (j : Fin 3) : i ≠ l.guess j := by
    intro he
    have hs := hr (Or.inl (Or.inl (Or.inl ⟨j, he.symm⟩)))
    exact l.guess_not_mem_append j (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨2, layout.responseShared.symm.trans (hs.symm.trans he)⟩))))
  have hc : i ∉ l.append.carryRegisters := by
    intro hm
    have he := hr (Or.inr (l.append.carryRegisters_subset_registers hm))
    exact layout.repeatSeparate.response ((he.trans layout.responseShared) ▸ hm)
  have ht (j : Fin 3) : i ≠ timed.clock (Fin.natAdd 2 j) :=
    fun h => (timed.fresh j).2 (h ▸ hi)
  simp only [RoundRefreshTapes.retained, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_append, List.not_mem_nil, or_false, not_or]
  exact ⟨hg 0, hg 1, hc, hne, ht 0, ht 1, ht 2⟩

private theorem read_not_mem_retained (timed : TimedRoundTapes layout)
    (i : Fin K) (hi : i ∈ layout.read.registers)
    (hg0 : i ≠ layout.read.guess 0) (hg1 : i ≠ layout.read.guess 1)
    (hc : i ∉ layout.read.append.carryRegisters) : i ∉ RoundRefreshTapes.retained timed := by
  let l := layout.advance
  have hp : i ≠ l.pack 0 := fun h =>
    layout.advanceSeparate _ (Or.inl (Or.inr ⟨0, rfl⟩))
      (l.pack.injective.ne (by decide)) (h ▸ hi)
  have ht (j : Fin 3) : i ≠ timed.clock (Fin.natAdd 2 j) :=
    fun h => (timed.fresh j).1 (h ▸ hi)
  simp only [RoundRefreshTapes.retained, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_append, List.not_mem_nil, or_false, not_or]
  exact ⟨hg0, hg1, hc, hp, ht 0, ht 1, ht 2⟩

/-- A parked prefix and blank remaining advance registers prepare the next control update. -/
public theorem RoundRefreshTapes.advanceReady_of_blank (timed : TimedRoundTapes layout)
    (c : Cfg K Bool Unit input) (d : Desc) (prior : List ℕ)
    (hlen : prior.length ≤ 2) (hprior : ∀ a ∈ prior, a ≤ descLen d)
    (hword : c.workTapes (layout.advance.pack 0) = tapeOfList (encList encUnary prior))
    (hpos : c.workTapePos (layout.advance.pack 0) = 0)
    (hblank : ∀ i ∈ layout.advance.registers, i ∉ RoundRefreshTapes.retained timed →
      c.workTapes i = tapeOfList [] ∧ c.workTapePos i = 0) :
    ResponseControlReady layout.advance d none prior c := by
  let l := layout.advance
  have state (j) := hblank (l.stateRegs j) (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))
    (advance_not_mem_retained timed _ (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))
      (fun he => l.priorSeparate (Or.inl (Or.inl ⟨j, he⟩))))
  have move (j) := hblank (l.moveRegs j) (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    (advance_not_mem_retained timed _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
      (fun he => l.priorSeparate (Or.inl (Or.inr ⟨j, he⟩))))
  have output (j) := hblank (l.outputRegs j) (Or.inr ⟨j, rfl⟩)
    (advance_not_mem_retained timed _ (Or.inr ⟨j, rfl⟩)
      (fun he => l.priorSeparate (Or.inr ⟨j, he⟩)))
  have pack (j : Fin 4) (hj : j ≠ 0) :=
    hblank (l.pack j) (Or.inl (Or.inr ⟨j, rfl⟩))
      (advance_not_mem_retained timed _ (Or.inl (Or.inr ⟨j, rfl⟩)) (l.pack.injective.ne hj))
  exact ⟨hlen, hprior, fun j _ => (state j).1, fun j => (state j).2,
    fun j _ => (move j).1, fun j => (move j).2,
    fun j => by fin_cases j <;> first | exact hword | exact (pack _ (by decide)).1,
    fun j => by fin_cases j <;> first | exact hpos | exact (pack _ (by decide)).2,
    fun j => (output j).1, fun j => (output j).2⟩

/-- Add one marker per copy and erase just the controller's written scratch words.
All additional reserved tapes remain available for the replay and its result. -/
public theorem RoundRefreshTapes.exists_standard (g s f r a m o reserve : ℕ) :
    ∃ (K : ℕ) (layout : TranscriptRoundTapes K g s f r a m o)
      (timed : TimedRoundTapes layout) (reset : RoundRefreshTapes timed)
      (extra : Fin reserve ↪ Fin K),
      (∀ i, i ∈ reset.scratch ↔ ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed) ∧
      ∀ i, layout.Preserves (extra i) ∧ layout.FreshTape (extra i) ∧
        extra i ∉ Set.range timed.clock ∧
        extra i ∉ reset.localRegisters := by
  classical
  obtain ⟨K, layout, timed, fresh, hfresh⟩ :=
    TimedRoundTapes.exists_standard g s f r a m o (reserve + 2)
  let l := layout.read.append
  let st := timed.clock 1
  let src := layout.advance.outputRegs ((Fin.last o).castAdd 2)
  let prior := layout.advance.pack 0
  let markState := fresh (Fin.natAdd reserve (0 : Fin 2))
  let markOut := fresh (Fin.natAdd reserve (1 : Fin 2))
  have hst : st ∈ layout.advance.registers := Or.inl (Or.inl (Or.inl ⟨_, timed.next.symm⟩))
  have hsrc : src ∈ layout.advance.registers := Or.inr ⟨_, rfl⟩
  have hprior : prior ∈ layout.advance.registers := Or.inl (Or.inr ⟨_, rfl⟩)
  have hstSep : st ≠ layout.advance.pack 1 := by
    change timed.clock 1 ≠ layout.advance.pack 1
    rw [timed.next, ← layout.advance.stateSource]
    exact layout.advance.stateRegs.injective.ne
      (Fin.castAdd_ne_natAdd (Fin.last a) (0 : Fin 2))
  have hsrcSep : src ≠ layout.advance.pack 1 :=
    fun h => layout.outputResponse ⟨_, h⟩
  have hpSep : prior ≠ layout.advance.pack 1 := layout.advance.pack.injective.ne (by decide)
  have hstRead := layout.advanceSeparate st hst hstSep
  have hsrcRead := layout.advanceSeparate src hsrc hsrcSep
  have hpRead := layout.advanceSeparate prior hprior hpSep
  have keyReg : l.key 1 ∈ layout.read.registers :=
    Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))))))
  have writerReg (i) : l.writer i ∈ layout.read.registers := Or.inr (Or.inr ⟨_, rfl⟩)
  have markerReg : layout.read.guess 1 ∈ layout.read.registers :=
    Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))
  have hkey : l.key 1 ≠ layout.read.guess 1 := fun h =>
    (layout.read.readFrame _ (Or.inl ⟨1, by decide, rfl⟩)).1 ⟨1, h.symm⟩
  have avoidRead (j) (i) (hi : i ∈ layout.read.registers) : i ≠ fresh j :=
    fun h => (hfresh j).2.1.1 (h ▸ hi)
  have avoidAdvance (j) (i) (hi : i ∈ layout.advance.registers) : i ≠ fresh j :=
    fun h => (hfresh j).2.1.2 (h ▸ hi)
  let state := threeTapes (l.key 1) st markState
    (fun h => hstRead (h ▸ keyReg)) (avoidRead _ _ keyReg) (avoidAdvance _ _ hst)
  let output := threeTapes prior src markOut
    (fun h => layout.advance.priorSeparate (Or.inr ⟨_, h.symm⟩))
    (avoidAdvance _ _ hprior) (avoidAdvance _ _ hsrc)
  let scratch := (List.finRange K).filter
    (fun i => decide (¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed))
  have hscratch (i) :
      i ∈ scratch ↔ ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed := by
    simp [scratch]
  have hreadClock (i) (hi : i ∈ layout.read.registers) (j : Fin 3) :
      i ≠ timed.clock (Fin.natAdd 2 j) :=
    fun h => (timed.fresh j).1 (h ▸ hi)
  have hadvClock (i) (hi : i ∈ layout.advance.registers) (j : Fin 3) :
      i ≠ timed.clock (Fin.natAdd 2 j) :=
    fun h => (timed.fresh j).2 (h ▸ hi)
  have protectsRead (i) (hi : i ∈ layout.read.registers)
      (hm : i ≠ layout.read.guess 1) (hw : i ≠ l.writer 1) :
      i ≠ layout.read.guess 1 ∧ i ≠ l.writer 1 ∧
        i ≠ timed.clock 2 ∧ i ≠ timed.clock 3 ∧ i ≠ timed.clock 4 :=
    ⟨hm, hw, hreadClock i hi 0, hreadClock i hi 1, hreadClock i hi 2⟩
  have protectsAdvance (i) (hi : i ∈ layout.advance.registers) (hr : i ∉ layout.read.registers) :
      i ≠ layout.read.guess 1 ∧ i ≠ l.writer 1 ∧
        i ≠ timed.clock 2 ∧ i ≠ timed.clock 3 ∧ i ≠ timed.clock 4 :=
    ⟨fun h => hr (h.symm ▸ markerReg), fun h => hr (h.symm ▸ writerReg 1),
      hadvClock i hi 0, hadvClock i hi 1, hadvClock i hi 2⟩
  have protectsFresh (j) : fresh j ≠ layout.read.guess 1 ∧ fresh j ≠ l.writer 1 ∧
      fresh j ≠ timed.clock 2 ∧ fresh j ≠ timed.clock 3 ∧ fresh j ≠ timed.clock 4 :=
    ⟨(avoidRead j _ markerReg).symm, (avoidRead j _ (writerReg 1)).symm,
      fun h => (hfresh j).2.2 ⟨2, h.symm⟩, fun h => (hfresh j).2.2 ⟨3, h.symm⟩,
      fun h => (hfresh j).2.2 ⟨4, h.symm⟩⟩
  have freshTemp (j) : fresh j ∉ RoundRefreshTapes.retained timed := by
    have hg (i : Fin 3) : fresh j ≠ layout.read.guess i :=
      (avoidRead j _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))).symm
    have hc : fresh j ∉ l.carryRegisters := fun h =>
      (hfresh j).2.1.1 (Or.inr (l.carryRegisters_subset_registers h))
    have h := protectsFresh j
    simp only [RoundRefreshTapes.retained, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨hg 0, hg 1, hc, (avoidAdvance j _ hprior).symm, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  let reset : RoundRefreshTapes timed := {
    state := state
    output := output
    scratch := scratch
    nodup := (List.nodup_finRange _).filter _
    stateTarget := rfl
    stateSource := rfl
    outputTarget := rfl
    outputSource := rfl
    copyFrame := by
      rintro ⟨i, hi⟩
      fin_cases i
      · exact hpRead ((show prior = l.key 1 from hi).symm ▸ keyReg)
      · exact hsrcRead ((show src = l.key 1 from hi).symm ▸ keyReg)
      · exact avoidRead _ _ keyReg hi.symm
    keepState := fun h => (hscratch _).mp h |>.2
      (show l.key 1 ∈ retained timed by simp [retained, LookupAppendTapes.carryRegisters, l])
    keepOutput := fun h => (hscratch _).mp h |>.2
      (show prior ∈ retained timed by simp [retained, LookupAppendTapes.carryRegisters, prior])
    stateMarker := (hfresh _).1
    outputMarker := (hfresh _).1
    markerTemp := ⟨freshTemp _, freshTemp _⟩
    localCarry := by
      rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | hs) hi
      · fin_cases j
        · exact Or.inl rfl
        · exact (advance_not_mem_retained timed st hst
            (fun he => layout.advance.priorSeparate (Or.inl (Or.inl
              ⟨_, timed.next.symm.trans he⟩)))) hi |>.elim
        · exact (freshTemp _ hi).elim
      · fin_cases j
        · exact Or.inr rfl
        · exact (advance_not_mem_retained timed src hsrc
            (fun he => layout.advance.priorSeparate (Or.inr ⟨_, he⟩)) hi).elim
        · exact (freshTemp _ hi).elim
      · exact (((hscratch _).mp hs).2 hi).elim
    tagFrame := by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · fin_cases i
        · exact layout.repeatSeparate.stateWriter 0 hi
        · exact hstRead ((show st = l.writer 0 from hi).symm ▸ writerReg 0)
        · exact avoidRead _ _ (writerReg 0) hi.symm
      · fin_cases i
        · exact hpRead ((show prior = l.writer 0 from hi).symm ▸ writerReg 0)
        · exact hsrcRead ((show src = l.writer 0 from hi).symm ▸ writerReg 0)
        · exact avoidRead _ _ (writerReg 0) hi.symm
    protects := by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hi)
      · fin_cases i
        · exact protectsRead _ keyReg hkey (layout.repeatSeparate.stateWriter 1)
        · exact protectsAdvance st hst hstRead
        · exact protectsFresh _
      · fin_cases i
        · exact protectsAdvance prior hprior hpRead
        · exact protectsAdvance src hsrc hsrcRead
        · exact protectsFresh _
      · have hk := ((hscratch _).mp hi).2
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;>
          exact hk (by simp [retained, LookupAppendTapes.carryRegisters, he]) }
  let extra := (Fin.castAddEmb (n := reserve) 2).trans fresh
  refine ⟨K, layout, timed, reset, extra, hscratch, fun i => ?_⟩
  have h := hfresh (i.castAdd 2)
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  rintro ((⟨j, hj⟩ | ⟨j, hj⟩) | hj)
  · fin_cases j
    · exact avoidRead _ _ keyReg hj
    · exact avoidAdvance _ _ hst hj
    · exact Fin.castAdd_ne_natAdd i 0 (fresh.injective hj.symm)
  · fin_cases j
    · exact avoidAdvance _ _ hprior hj
    · exact avoidAdvance _ _ hsrc hj
    · exact Fin.castAdd_ne_natAdd i 1 (fresh.injective hj.symm)
  · exact ((hscratch _).mp hj).1 h.1

private theorem stateReg {timed : TimedRoundTapes layout} (reset : RoundRefreshTapes timed)
    (i : Fin 3) : reset.state i ∈ reset.localRegisters :=
  Or.inl (Or.inl ⟨i, rfl⟩)

private theorem outputReg {timed : TimedRoundTapes layout} (reset : RoundRefreshTapes timed)
    (i : Fin 3) : reset.output i ∈ reset.localRegisters :=
  Or.inl (Or.inr ⟨i, rfl⟩)

private theorem clockPreserves (timed : TimedRoundTapes layout)
    (before after : Cfg K Bool Unit input) (tape : Fin K)
    (hgo : tape ≠ timed.clock 3) (hdone : tape ≠ timed.clock 4)
    (hw : after.workTapes tape = before.workTapes tape)
    (hp : after.workTapePos tape = before.workTapePos tape) :
    (finishRoundClockOn timed.clock after).workTapes tape = before.workTapes tape ∧
      (tape ≠ timed.clock 2 →
        (finishRoundClockOn timed.clock after).workTapePos tape = before.workTapePos tape) :=
  ⟨(finishRoundClockOn_workTape timed.clock after tape hgo hdone).trans hw,
    fun hfuel => (finishRoundClockOn_workTapePos timed.clock after tape hfuel).trans hp⟩

private theorem appendPreserves (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ)
    (bits : List Bool) (work : Fin d.tapes → Option ℕ)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes))
    (tape : Fin K) (hframe : layout.read.Preserves tape) :
    let decoded := decodedReadCfg layout.read.guess layout.read.decoded c (2 * d.tapes) bits
    let appended := lookupAppendCfg layout.read.append decoded d q work start rows
    appended.workTapes tape = c.workTapes tape ∧
      appended.workTapePos tape = c.workTapePos tape := by
  intro decoded appended
  obtain ⟨hdw, hdp⟩ := decodedReadCfg_frame layout.read.guess layout.read.decoded
    c (2 * d.tapes) bits tape hframe.1 hframe.2.1
  obtain ⟨hlw, hlp⟩ := lookupAppendCfg_frame layout.read.append decoded d q work start rows
    tape hframe.2.2
  exact ⟨hlw.trans hdw, hlp.trans hdp⟩

/-- The timed endpoint on every tape preserved by the phases and the clock. -/
private theorem timedRound_frame (timed : TimedRoundTapes layout)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ)
    (tape : Fin K) (hframe : layout.Preserves tape)
    (hgo : tape ≠ timed.clock 3) (hdone : tape ≠ timed.clock 4) :
    let bits := tagCells (List.ofFn reads)
    let work := fun i => (reads i).map eBit
    let response :=
      lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn work⟩)
    let decoder := decodedReadCfg layout.read.guess layout.read.decoded c (2 * d.tapes) bits
    let append := lookupAppendCfg layout.read.append decoder d q work start rows
    let advanced :=
      (advanceControlCfg layout.advance append response prior).withState (none : Option Unit)
    let endpoint := finishRoundClockOn timed.clock advanced
    endpoint.workTapes tape = c.workTapes tape ∧
      (tape ≠ timed.clock 2 → endpoint.workTapePos tape = c.workTapePos tape) := by
  intro bits work response decoder append advanced endpoint
  obtain ⟨hlw, hlp⟩ := appendPreserves (layout := layout) c d q bits work start rows tape hframe.1
  obtain ⟨haw, hap⟩ := advanceControlCfg_frame layout.advance append response prior tape hframe.2
  exact clockPreserves timed c advanced tape hgo hdone (haw.trans hlw) (hap.trans hlp)

/-- The expected physical endpoint after carrying control data and clearing scratch. -/
@[expose] public def RoundRefreshTapes.refreshedCfg {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) (c : Cfg K Bool Unit input)
    (nextState : Option ℕ) (nextOutput : List Bool) : Cfg K Bool Unit input :=
  let carry := Function.update (Function.update c.workTapes (layout.read.append.key 1)
    (tapeOfList (encUnary (nextState.getD 0)))) (layout.advance.pack 0) (tapeOfList nextOutput)
  { c with
    workTapes := fun i => if i ∈ reset.scratch then fun _ => none else carry i
    workTapePos := fun i => if i ∈ reset.scratch then 0 else c.workTapePos i }

/-- The state and prefix copies and scratch clear leave unselected tape words and heads alone. -/
public theorem RoundRefreshTapes.refreshedCfg_frame {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) (c : Cfg K Bool Unit input)
    (nextState : Option ℕ) (nextOutput : List Bool) {i : Fin K} (hi : i ∉ reset.localRegisters) :
    (reset.refreshedCfg c nextState nextOutput).workTapes i = c.workTapes i ∧
      (reset.refreshedCfg c nextState nextOutput).workTapePos i = c.workTapePos i := by
  have hs : i ≠ layout.read.append.key 1 := fun h =>
    hi ((h.trans reset.stateTarget.symm) ▸ stateReg reset 0)
  have ho : i ≠ layout.advance.pack 0 := fun h =>
    hi ((h.trans reset.outputTarget.symm) ▸ outputReg reset 0)
  have hc : i ∉ reset.scratch := fun h => hi (Or.inr h)
  simp [refreshedCfg, hs, ho, hc]

/-- The refresh installs the next key and prefix on the two carry registers. -/
public theorem RoundRefreshTapes.refreshedCfg_controlWords {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) (c : Cfg K Bool Unit input)
    (nextState : Option ℕ) (nextOutput : List Bool) :
    let after := reset.refreshedCfg c nextState nextOutput
    after.workTapes (layout.read.append.key 1) = tapeOfList (encUnary (nextState.getD 0)) ∧
      after.workTapes (layout.advance.pack 0) = tapeOfList nextOutput ∧
      after.workTapePos (layout.read.append.key 1) = c.workTapePos (layout.read.append.key 1) ∧
      after.workTapePos (layout.advance.pack 0) = c.workTapePos (layout.advance.pack 0) := by
  have hn : layout.read.append.key 1 ≠ layout.advance.pack 0 := fun h =>
    reset.copyFrame ⟨0, reset.outputTarget.trans (h.symm.trans reset.stateTarget.symm)⟩
  have hs : layout.read.append.key 1 ∉ reset.scratch := reset.stateTarget ▸ reset.keepState
  have ho : layout.advance.pack 0 ∉ reset.scratch := reset.outputTarget ▸ reset.keepOutput
  simp only [refreshedCfg, ite_eq_right hs, ite_eq_right ho, Function.update_of_ne hn,
    Function.update_self, and_self]

/-- Every selected scratch tape is erased and parked before the next round starts. -/
public theorem RoundRefreshTapes.refreshedCfg_cleared {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) (c : Cfg K Bool Unit input)
    (nextState : Option ℕ) (nextOutput : List Bool) {i : Fin K} (hi : i ∈ reset.scratch) :
    (reset.refreshedCfg c nextState nextOutput).workTapes i = tapeOfList [] ∧
      (reset.refreshedCfg c nextState nextOutput).workTapePos i = 0 := by
  simp only [refreshedCfg, ite_eq_left hi, tapeOfList_nil, and_self]

/-- The expected tape configuration after a canonical continuing round and its refresh. -/
@[expose] public def RoundRefreshTapes.continuingCfg (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed) (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ)
    (reads : Fin d.tapes → Option Bool) (start : ℤ)
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) : Cfg K Bool Unit input :=
  let bits := tagCells (List.ofFn reads)
  let work := fun i => (reads i).map eBit
  let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit,
    List.ofFn work⟩)
  let decoder := decodedReadCfg layout.read.guess layout.read.decoded c (2 * d.tapes) bits
  let append := lookupAppendCfg layout.read.append decoder d q work start rows
  let advanced :=
    (advanceControlCfg layout.advance append response prior).withState (none : Option Unit)
  let endpoint := finishRoundClockOn timed.clock advanced
  let nextState := response.elim none Act.state
  let nextOutput := encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2)
  reset.refreshedCfg endpoint nextState nextOutput

/-- The round only moves the fuel cursor. The unary fuel word stays on its tape. -/
public theorem RoundRefreshTapes.continuingCfg_fuelWord (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) :
    (reset.continuingCfg timed c d q reads start rows prior).workTapes (timed.clock 2) =
      c.workTapes (timed.clock 2) := by
  let i := timed.clock 2
  have hn : i ∉ reset.localRegisters := fun h => (reset.protects i h).2.2.1 rfl
  exact (reset.refreshedCfg_frame _ _ _ hn).1.trans
    ((timedRound_frame timed c d q reads start rows prior i timed.fuel
      (timed.clock.injective.ne (by decide)) (timed.clock.injective.ne (by decide))).1)

/-- On the standard layout, any blank and parked tape outside the retained registers
stays blank and parked after the complete successful round and refresh. -/
public theorem RoundRefreshTapes.refreshedCfg_blank (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (hscratch : ∀ i, i ∈ reset.scratch ↔ ¬ layout.Preserves i ∧ i ∉ retained timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (i : Fin K)
    (hi : i ∉ retained timed) (hw : c.workTapes i = tapeOfList []) (hp : c.workTapePos i = 0) :
    let after := reset.continuingCfg timed c d q reads start rows prior
    after.workTapes i = tapeOfList [] ∧ after.workTapePos i = 0 := by
  dsimp only [continuingCfg]
  classical
  by_cases h : i ∈ reset.scratch
  · exact reset.refreshedCfg_cleared _ _ _ h
  · have hframe : layout.Preserves i := by
      by_contra hn
      exact h ((hscratch i).mpr ⟨hn, hi⟩)
    have hne (j) (hj : j ∈ retained timed) : i ≠ j := fun he => hi (he.symm ▸ hj)
    have hkey := hne (layout.read.append.key 1)
      (by simp [retained, LookupAppendTapes.carryRegisters])
    have hprior := hne (layout.advance.pack 0) (by simp [retained])
    have hfuel := hne (timed.clock 2) (by simp [retained, LookupAppendTapes.carryRegisters])
    have hgo := hne (timed.clock 3) (by simp [retained, LookupAppendTapes.carryRegisters])
    have hdone := hne (timed.clock 4) (by simp [retained, LookupAppendTapes.carryRegisters])
    obtain ⟨hword, hpos⟩ := timedRound_frame timed c d q reads start rows prior i hframe
      hgo hdone
    simpa only [refreshedCfg, ite_eq_right h, Function.update_of_ne hkey,
      Function.update_of_ne hprior] using And.intro (hword.trans hw) ((hpos hfuel).trans hp)

/-- The nonwritten description and width, the sampled observation, and the copied
state prepare the next lookup. The other lookup registers are blank again. -/
public theorem RoundRefreshTapes.continuingCfg_lookupReady (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (hscratch : ∀ i, i ∈ reset.scratch ↔ ¬ layout.Preserves i ∧ i ∉ retained timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (saved : List Bool)
    (ready : LookupAppendReady layout.read.append d q saved c)
    (hblank : ∀ i ∈ layout.read.append.blankRegisters, i ∉ retained timed →
      c.workTapes i = tapeOfList [] ∧ c.workTapePos i = 0) :
    let k : Key :=
      ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn fun i => (reads i).map eBit⟩
    let response := lookupAction (d, k)
    let nextState := response.elim none Act.state
    LookupAppendReady layout.read.append d (nextState.getD 0)
      (peekWord (inputSymbolAt input c.inputPos))
      (reset.continuingCfg timed c d q reads start rows prior) := by
  intro k response nextState
  let l := layout.read.append
  have noClock (i) (hi : i ∈ l.registers) (j : Fin 3) :
      i ≠ timed.clock (Fin.natAdd 2 j) := fun h => (timed.fresh j).1 (h ▸ Or.inr hi)
  have carries (i) (hi : i ∈ l.carryRegisters) : i ∉ layout.advance.registers := by
    intro ha
    have hn : i ≠ layout.advance.pack 1 := fun h =>
      layout.repeatSeparate.response ((h.trans layout.responseShared) ▸ hi)
    exact layout.advanceSeparate i ha hn (Or.inr (l.carryRegisters_subset_registers hi))
  have noPrefix (i) (hi : i ∈ l.carryRegisters) : i ≠ layout.advance.pack 0 := fun h =>
    carries i hi (Or.inl (Or.inr ⟨0, h.symm⟩))
  have keep (i) (hi : i ∈ l.carryRegisters) (hkey : i ≠ l.key 1) :
      ∀ p : Cfg K Bool Unit input, ∀ st out,
        (reset.refreshedCfg p st out).workTapes i = p.workTapes i ∧
          (reset.refreshedCfg p st out).workTapePos i = p.workTapePos i := by
    intro p st out
    have hn : i ∉ reset.scratch :=
      fun h => ((hscratch i).mp h).2 (by simp [retained, l, hi])
    have ha : i ≠ layout.read.append.key 1 := hkey
    simp only [refreshedCfg, ite_eq_right hn, Function.update_of_ne ha,
      Function.update_of_ne (noPrefix i hi), and_self]
  have immutable (i) (hi : i ∈ l.carryRegisters) (hr : l.ReadFrame i)
      (hw : i ∉ l.writes) (hkey : i ≠ l.key 1) :
      let after := reset.continuingCfg timed c d q reads start rows prior
      after.workTapes i = c.workTapes i ∧ after.workTapePos i = c.workTapePos i := by
    have reg := l.carryRegisters_subset_registers hi
    have preserve : layout.Preserves i := ⟨⟨(layout.read.readFrame i hr).1,
      (layout.read.readFrame i hr).2, hw⟩, fun h => carries i hi
        (layout.advance.writes_subset_registers i h)⟩
    obtain ⟨ht, hp⟩ := timedRound_frame timed c d q reads start rows prior i preserve
      (noClock i reg 1) (noClock i reg 2)
    exact ⟨(keep i hi hkey _ _ _).1.trans ht, (keep i hi hkey _ _ _).2.trans (hp (noClock i reg 0))⟩
  have hd := immutable (l.key 0) (by simp [LookupAppendTapes.carryRegisters])
    (Or.inl ⟨0, by decide, rfl⟩) layout.repeatSeparate.description
    (l.key.injective.ne (by decide))
  have hw := immutable (l.request 0) (by simp [LookupAppendTapes.carryRegisters])
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by decide, rfl⟩))))
    layout.repeatSeparate.width (by
      have h := layout.repeatSeparate.carryNodup
      simp only [LookupAppendTapes.carryRegisters, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      exact fun he => h.2.1.2.1 he.symm)
  let work := fun i : Fin d.tapes => (reads i).map eBit
  let decoder := decodedReadCfg layout.read.guess layout.read.decoded c
    (2 * d.tapes) (tagCells (List.ofFn reads))
  let appended := lookupAppendCfg l decoder d q work start rows
  let advanced := (advanceControlCfg layout.advance appended response prior).withState
    (none : Option Unit)
  let endpoint := finishRoundClockOn timed.clock advanced
  have decoderHead (i : Fin K) (hi : i ∈ l.carryRegisters) :
      decoder.workTapePos i = c.workTapePos i :=
    let ⟨hg, hf⟩ := layout.read.readFrame i (l.readFrame_of_mem_carry hi)
    (decodedReadCfg_frame layout.read.guess layout.read.decoded c
      (2 * d.tapes) (tagCells (List.ofFn reads)) i hg hf).2
  have sample : (reset.continuingCfg timed c d q reads start rows prior).workTapes (l.sample 1) =
      tapeOfList (peekWord (inputSymbolAt input c.inputPos)) ∧
      (reset.continuingCfg timed c d q reads start rows prior).workTapePos (l.sample 1) = 0 := by
    have hp : l.sample 1 ∈ l.carryRegisters := by simp [LookupAppendTapes.carryRegisters]
    have hreg := l.carryRegisters_subset_registers hp
    have hn : l.sample 1 ≠ l.key 1 := fun h => l.sampleKeyFrame 1 (by decide) ⟨1, h⟩
    have hread := decoderHead (l.sample 1) hp
    obtain ⟨hword, hpos⟩ := lookupAppendCfg_saved l decoder d q work start rows
    obtain ⟨ha, hb⟩ := advanceControlCfg_frame layout.advance appended response prior (l.sample 1)
      (fun h => carries _ hp (layout.advance.writes_subset_registers _ h))
    have hend := finishRoundClockOn_workTape timed.clock advanced _ (noClock _ hreg 1)
      (noClock _ hreg 2)
    have hhead := finishRoundClockOn_workTapePos timed.clock advanced _ (noClock _ hreg 0)
    have hinput : decoder.inputPos = c.inputPos := rfl
    have hc := keep _ hp hn endpoint nextState
      (encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2))
    exact ⟨hc.1.trans (hend.trans (ha.trans (by simpa only [hinput] using hword))),
      hc.2.trans (hhead.trans (hb.trans (hpos.trans (hread.trans (ready.sample.2 1)))))⟩
  have hstate : (reset.continuingCfg timed c d q reads start rows prior).workTapes (l.key 1) =
      tapeOfList (encUnary (nextState.getD 0)) ∧
      (reset.continuingCfg timed c d q reads start rows prior).workTapePos (l.key 1) = 0 := by
    -- The scan and append preserve the key head; only the tag and transcript heads can move.
    have hi : l.key 1 ∈ l.carryRegisters := by simp [LookupAppendTapes.carryRegisters]
    have hreg := l.carryRegisters_subset_registers hi
    have hr := decoderHead (l.key 1) hi
    have ha : appended.workTapePos (l.key 1) = decoder.workTapePos (l.key 1) := by
      simp only [appended, lookupAppendCfg, rowWriteCfg]
      split
      · have writer (j) : l.key 1 ≠ l.writer j := layout.repeatSeparate.stateWriter j
        simp only [Function.update_of_ne (writer 0), Function.update_of_ne (writer 1)]
      · rfl
    have hb : advanced.workTapePos (l.key 1) = appended.workTapePos (l.key 1) := rfl
    have hc := finishRoundClockOn_workTapePos timed.clock advanced (l.key 1) (noClock _ hreg 0)
    obtain ⟨hword, _, hhead, _⟩ := refreshedCfg_controlWords reset
      (finishRoundClockOn timed.clock advanced) nextState
      (encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2))
    exact ⟨hword, hhead.trans (hc.trans (hb.trans (ha.trans (hr.trans (ready.keyHeads 1)))))⟩
  apply LookupAppendReady.of_blank l d (nextState.getD 0) _ _ (lookupAction_state_getD_le d k) rfl
  · exact ⟨hd.1.trans (ready.key 0 (by decide)), hd.2.trans (ready.keyHeads 0)⟩
  · exact hstate
  · exact sample
  · exact ⟨hw.1.trans (ready.request 0 (by decide) (by decide)),
      hw.2.trans (ready.requestHeads 0)⟩
  · intro i hi
    have reg := l.blankRegisters_subset_registers hi
    have hn := read_not_mem_retained timed i (Or.inr reg)
      (fun h => layout.read.guess_not_mem_append 0 (h ▸ reg))
      (fun h => layout.read.guess_not_mem_append 1 (h ▸ reg))
      (layout.repeatSeparate.blank i hi)
    obtain ⟨hword, hhead⟩ := hblank i hi hn
    exact reset.refreshedCfg_blank timed hscratch c d q reads start rows prior i hn hword hhead

/-- After a continuing round, the updated prefix is ready for the next advance phase. -/
public theorem RoundRefreshTapes.continuingCfg_advanceReady (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (hscratch : ∀ i, i ∈ reset.scratch ↔ ¬ layout.Preserves i ∧ i ∉ retained timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ)
    (hprior : ∀ a ∈ prior, a ≤ descLen d)
    (hhead : c.workTapePos (layout.advance.pack 0) = 0)
    (hblank : ∀ i ∈ layout.advance.registers, i ∉ retained timed →
      c.workTapes i = tapeOfList [] ∧ c.workTapePos i = 0) :
    let k : Key :=
      ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn fun i => (reads i).map eBit⟩
    let response := lookupAction (d, k)
    let nextPrior := (prior ++ (response.elim none Act.output).toList).take 2
    ResponseControlReady layout.advance d none nextPrior
      (reset.continuingCfg timed c d q reads start rows prior) := by
  intro k response nextPrior
  let l := layout.advance
  let i := l.pack 0
  have hi : i ∈ l.registers := Or.inl (Or.inr ⟨0, rfl⟩)
  have readPreserves : layout.read.Preserves i :=
    layout.advanceFrame i hi (l.pack.injective.ne (by decide : (0 : Fin 4) ≠ 1))
  have advancePreserves : i ∉ l.writes := by
    have houtput := l.outputFrame i (Or.inl ⟨0, rfl⟩)
    simp only [i, ResponseControlTapes.writes, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨houtput.1, houtput.2, l.pack.injective.ne (by decide),
      fun h => l.priorSeparate (Or.inr ⟨_, h.symm⟩)⟩
  have clockSep (j : Fin 3) : i ≠ timed.clock (Fin.natAdd 2 j) :=
    fun h => (timed.fresh j).2 (h ▸ hi)
  obtain ⟨_, hp⟩ := timedRound_frame timed c d q reads start rows prior i
    ⟨readPreserves, advancePreserves⟩ (clockSep 1) (clockSep 2)
  apply advanceReady_of_blank timed _ d nextPrior (List.length_take_le 2 _)
    (mem_advanceOutputPrefix_le d k prior hprior)
  · exact (refreshedCfg_controlWords reset _ _ _).2.1
  · exact (refreshedCfg_controlWords reset _ _ _).2.2.2.trans ((hp (clockSep 0)).trans hhead)
  · intro j hj hn
    obtain ⟨hw, hh⟩ := hblank j hj hn
    exact reset.refreshedCfg_blank timed hscratch c d q reads start rows prior j hn hw hh

/-- The continuing round restores the decoder and read-field registers to blank words. -/
public theorem RoundRefreshTapes.continuingCfg_decoderReady (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (hscratch : ∀ i, i ∈ reset.scratch ↔ ¬ layout.Preserves i ∧ i ∉ retained timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ)
    (hblank : ∀ i ∈ layout.read.registers, i ∉ retained timed →
      c.workTapes i = tapeOfList [] ∧ c.workTapePos i = 0) :
    let after := reset.continuingCfg timed c d q reads start rows prior
    HoldsRegisterWords layout.read.decoder after (fun _ => []) ∧
      HoldsRegisterWords layout.read.decoded after (fun _ => []) := by
  intro after
  let l := layout.read
  have preserve (i) (hi : i ∈ l.registers) (hg0 : i ≠ l.guess 0) (hg1 : i ≠ l.guess 1)
      (hc : i ∉ l.append.carryRegisters) :
      after.workTapes i = tapeOfList [] ∧ after.workTapePos i = 0 := by
    have hn := read_not_mem_retained timed i hi hg0 hg1 hc
    obtain ⟨hw, hh⟩ := hblank i hi hn
    exact reset.refreshedCfg_blank timed hscratch c d q reads start rows prior i hn hw hh
  have decoderGuess (j : Fin (g + 3)) (k : Fin 3) (hk : k ≠ 2) : l.decoder j ≠ l.guess k := by
    intro he
    by_cases hj : j = Fin.natAdd (g + 1) (0 : Fin 2)
    · exact hk (l.guess.injective (he.symm.trans ((congrArg l.decoder hj).trans l.decoderSource)))
    · exact l.decoderGuessFrame j hj ⟨k, he.symm⟩
  have decoder (j : Fin (g + 3)) :=
    preserve (l.decoder j) (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
      (decoderGuess j 0 (by decide)) (decoderGuess j 1 (by decide))
      (fun h => l.decoderAppendFrame j (l.append.carryRegisters_subset_registers h))
  have fields (j : Fin 4) :=
    preserve (l.decoded j) (Or.inl (Or.inr ⟨j, rfl⟩))
      (fun h => l.splitterGuessFrame j ⟨0, h.symm⟩)
      (fun h => l.splitterGuessFrame j ⟨1, h.symm⟩) (fun h =>
        (l.readFrame _ (l.append.readFrame_of_mem_carry h)).2 ⟨j, rfl⟩)
  exact ⟨⟨fun j => (decoder j).1, fun j => (decoder j).2⟩,
    ⟨fun j => (fields j).1, fun j => (fields j).2⟩⟩

/-- Clearing a successful round on the standard layout restores the start of the scanner.
Embedding the next scanner configuration is therefore just viewing the existing tapes. -/
public theorem RoundRefreshTapes.refreshedCfg_guessReady (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (hscratch : ∀ i, i ∈ reset.scratch ↔ ¬ layout.Preserves i ∧ i ∉ retained timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) :
    let l := layout.read
    let after := reset.continuingCfg timed c d q reads start rows prior
    embed l.guess (guessReadCfg after.inputPos (2 * d.tapes) after.state 0 [])
      after.workTapes after.workTapePos = after := by
  intro l after
  let bits := tagCells (List.ofFn reads)
  let work := fun i : Fin d.tapes => (reads i).map eBit
  let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn work⟩)
  let decoder := decodedReadCfg l.guess l.decoded c (2 * d.tapes) bits
  let appended := lookupAppendCfg l.append decoder d q work start rows
  let advanced := (advanceControlCfg layout.advance appended response prior).withState
    (none : Option Unit)
  let endpoint := finishRoundClockOn timed.clock advanced
  let nextState := response.elim none Act.state
  let nextOutput := encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2)
  change embed l.guess (guessReadCfg after.inputPos (2 * d.tapes) after.state 0 [])
    after.workTapes after.workTapePos = reset.refreshedCfg endpoint nextState nextOutput
  have scannerReg (j : Fin 3) : l.guess j ∈ l.registers := Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
  have appendReg (i : Fin 6) : l.append.key i ∈ l.append.registers := by
    simp [LookupAppendTapes.registers]
  have readFresh (i) (hi : i ∈ l.registers) (j : Fin 3) :
      i ≠ timed.clock (Fin.natAdd 2 j) := fun h => (timed.fresh j).1 (h ▸ hi)
  have noAdvance (j : Fin 3) : l.guess j ∉ layout.advance.registers := by
    intro hi
    have hn : l.guess j ≠ layout.advance.pack 1 := fun h =>
      l.guess_not_mem_append j (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨2, layout.responseShared.symm.trans h.symm⟩))))
    exact layout.advanceSeparate _ hi hn (scannerReg j)
  have noPrior (j : Fin 3) : l.guess j ≠ layout.advance.pack 0 :=
    fun h => noAdvance j (Or.inl (Or.inr ⟨0, h.symm⟩))
  have noKey (j : Fin 3) (i : Fin 6) : l.guess j ≠ l.append.key i :=
    fun h => l.guess_not_mem_append j (h.symm ▸ appendReg i)
  have oldScanner (j : Fin 3) :
      endpoint.workTapes (l.guess j) = (guessReadReady c.inputPos (2 * d.tapes) bits).workTapes j ∧
        endpoint.workTapePos (l.guess j) = 0 := by
    let i := l.guess j
    have h₁ := decodedReadCfg_guess l.guess l.decoded c (2 * d.tapes) bits l.splitterGuessFrame j
    have h₂ := lookupAppendCfg_frame l.append decoder d q work start rows i
      (fun hi => l.guess_not_mem_append j (l.append.writes_subset_registers i hi))
    have h₃ := advanceControlCfg_frame layout.advance appended response prior i
      (fun hi => noAdvance j (layout.advance.writes_subset_registers i hi))
    exact ⟨(finishRoundClockOn_workTape timed.clock advanced i
      (readFresh i (scannerReg j) 1) (readFresh i (scannerReg j) 2)).trans
        (h₃.1.trans (h₂.1.trans h₁.1)),
      (finishRoundClockOn_workTapePos timed.clock advanced i
        (readFresh i (scannerReg j) 0)).trans (h₃.2.trans (h₂.2.trans h₁.2))⟩
  have hclear : l.guess 2 ∈ reset.scratch := by
    apply (hscratch _).mpr
    refine ⟨fun h => h.1.1 ⟨2, rfl⟩, ?_⟩
    have noAppend (i : Fin K) (hi : i ∈ l.append.registers) : l.guess 2 ≠ i :=
      fun h => l.guess_not_mem_append 2 (h.symm ▸ hi)
    have h0 := l.guess.injective.ne (by decide : (2 : Fin 3) ≠ 0)
    have h1 := l.guess.injective.ne (by decide : (2 : Fin 3) ≠ 1)
    have hkey0 := noKey 2 0
    have hkey1 := noKey 2 1
    have hsample := noAppend (l.append.sample 1) (by simp [LookupAppendTapes.registers])
    have hwidth := noAppend (l.append.request 0) (by simp [LookupAppendTapes.registers])
    have hwriter := noAppend (l.append.writer 1) (by simp [LookupAppendTapes.registers])
    simpa only [retained, LookupAppendTapes.carryRegisters, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, not_or] using
      And.intro h0 ⟨h1, hkey0, hkey1, hsample, hwidth, hwriter, noPrior 2,
        readFresh _ (scannerReg 2) 0, readFresh _ (scannerReg 2) 1, readFresh _ (scannerReg 2) 2⟩
  have hview : viewCfg l.guess after =
      guessReadCfg after.inputPos (2 * d.tapes) after.state 0 [] := by
    refine Cfg.ext rfl rfl ?_ ?_ ?_
    · funext j
      have hw := (oldScanner j).1
      have hk (i : Fin 3) (hi : l.guess i ∈ retained timed) :
          after.workTapes (l.guess i) = endpoint.workTapes (l.guess i) := by
        have hn : l.guess i ∉ reset.scratch := fun h => ((hscratch _).mp h).2 hi
        have hkey : l.guess i ≠ layout.read.append.key 1 := noKey i 1
        change (reset.refreshedCfg endpoint nextState nextOutput).workTapes (l.guess i) =
          endpoint.workTapes (l.guess i)
        simp only [refreshedCfg, ite_eq_right hn, Function.update_of_ne hkey,
          Function.update_of_ne (noPrior i)]
      fin_cases j
      · exact (hk 0 (by simp [retained, LookupAppendTapes.carryRegisters, l])).trans hw
      · exact (hk 1 (by simp [retained, LookupAppendTapes.carryRegisters, l])).trans hw
      · exact (reset.refreshedCfg_cleared endpoint nextState nextOutput hclear).1
    · funext j
      have hk (i : Fin 3) (hi : l.guess i ∈ retained timed) :
          after.workTapePos (l.guess i) = 0 := by
        have hn : l.guess i ∉ reset.scratch := fun h => ((hscratch _).mp h).2 hi
        simpa [after, continuingCfg, refreshedCfg, hn] using (oldScanner i).2
      fin_cases j
      · exact hk 0 (by simp [retained, LookupAppendTapes.carryRegisters, l])
      · exact hk 1 (by simp [retained, LookupAppendTapes.carryRegisters, l])
      · exact (reset.refreshedCfg_cleared endpoint nextState nextOutput hclear).2
    · change after.output = []
      have hout : appended.output = [] := by
        simp only [appended, lookupAppendCfg, rowWriteCfg]
        split <;> rfl
      exact (finishRoundClockOn_io timed.clock advanced).2.trans hout
  rw [← hview]
  exact embed_viewCfg l.guess after

/-- Once a real row has been appended, refresh the exact timed endpoint in time bounded
by the description. This carries the state and output prefix forward and clears every
selected scratch tape without traversing the transcript or the remaining unary fuel. -/
public theorem runsBetween_refreshSuccessfulTimedRound (timed : TimedRoundTapes layout)
    (reset : RoundRefreshTapes timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ)
    (hq : q ≤ descLen d) (hlen : prior.length ≤ 2) (hprior : ∀ x ∈ prior, x ≤ descLen d)
    (h : BoundedWorkWords reset.localRegisters (roundWordLimit d) c.workTapes)
    (hpark : ∀ i ∈ reset.localRegisters, c.workTapePos i = 0)
    (hmarkState : c.workTapes (reset.state 2) = tapeOfList [])
    (hmarkOut : c.workTapes (reset.output 2) = tapeOfList []) :
    let bits := tagCells (List.ofFn reads)
    let work := fun i => (reads i).map eBit
    let key : Key := ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn work⟩
    let response := lookupAction (d, key)
    let decoder := decodedReadCfg layout.read.guess layout.read.decoded c (2 * d.tapes) bits
    let append := lookupAppendCfg layout.read.append decoder d q work start rows
    let advanced :=
      (advanceControlCfg layout.advance append response prior).withState (none : Option Unit)
    let endpoint := finishRoundClockOn timed.clock advanced
    let nextState := response.elim none Act.state
    let nextOutput := encList encUnary ((prior ++ (response.elim none Act.output).toList).take 2)
    let limit := 4 * roundWordLimit d
    let clearTime := reset.scratch.length * (4 * limit + 5) + 1
    (rowFromResponse work response).isSome →
    RunsBetween (refreshAndClearControl reset.state reset.output reset.scratch) endpoint
      (reset.refreshedCfg endpoint nextState nextOutput)
      (5 * limit + 36 + clearTime)
      (K * (3 * limit + 26) + 4 * limit + 18 + K * (clearTime + 1)) := by
  intro bits work key response decoder append advanced endpoint nextState nextOutput limit
    clearTime hvalid
  have off (i) (hi : i ∈ reset.localRegisters) := reset.protects i hi
  have hmarker : layout.read.guess 1 ∉ reset.localRegisters :=
    fun hh => (off _ hh).1 rfl
  have hlog : layout.read.append.writer 1 ∉ reset.localRegisters :=
    fun hh => (off _ hh).2.1 rfl
  have hfuel : timed.clock 2 ∉ reset.localRegisters := fun hh => (off _ hh).2.2.1 rfl
  have hgo : timed.clock 3 ∉ reset.localRegisters := fun hh => (off _ hh).2.2.2.1 rfl
  have hdone : timed.clock 4 ∉ reset.localRegisters := fun hh => (off _ hh).2.2.2.2 rfl
  obtain ⟨clearable, parked⟩ :=
    timedRound_clearableWorkWords layout timed c d q reads start rows prior hq hlen hprior
      hmarker hlog hfuel hgo hdone h hpark hvalid
  obtain ⟨oldState, _, hs, _, _, hsl⟩ := clearable (reset.state 0) (stateReg reset 0)
  obtain ⟨oldOutput, _, ho, _, _, hol⟩ := clearable (reset.output 0) (outputReg reset 0)
  have cut (i) (hi : i ∈ reset.localRegisters) :
      endpoint.workTapes i = advanced.workTapes i :=
    finishRoundClockOn_workTape timed.clock advanced i
      (fun he => hgo (he ▸ hi)) (fun he => hdone (he ▸ hi))
  have hsNext : endpoint.workTapes (reset.state 1) = tapeOfList (eSym nextState) := by
    rw [cut _ (stateReg reset 1), reset.stateSource, timed.next]
    exact advanceControlCfg_state_word _ _ _ _
  have hoNext : endpoint.workTapes (reset.output 1) = tapeOfList nextOutput := by
    rw [cut _ (outputReg reset 1), reset.outputSource]
    exact advanceControlCfg_output_word _ _ _ _
  have marker (i) (hi : i ∈ reset.localRegisters) (hkeep : layout.Preserves i) :
      endpoint.workTapes i = c.workTapes i :=
    (timedRound_frame timed c d q reads start rows prior i hkeep
      (fun he => hgo (he ▸ hi)) (fun he => hdone (he ▸ hi))).1
  have hsWords (i) :
      endpoint.workTapes (reset.state i) = tapeOfList (![oldState, eSym nextState, []] i) := by
    fin_cases i
    · exact hs
    · exact hsNext
    · exact (marker _ (stateReg reset 2) reset.stateMarker).trans hmarkState
  have hoWords (i) :
      endpoint.workTapes (reset.output i) = tapeOfList (![oldOutput, nextOutput, []] i) := by
    fin_cases i
    · exact ho
    · exact hoNext
    · exact (marker _ (outputReg reset 2) reset.outputMarker).trans hmarkOut
  have hsHead (i) : endpoint.workTapePos (reset.state i) = 0 :=
    parked _ (stateReg reset i) (fun he => reset.tagFrame (Or.inl ⟨i, he⟩))
  have hoHead (i) : endpoint.workTapePos (reset.output i) = 0 :=
    parked _ (outputReg reset i) (fun he => reset.tagFrame (Or.inr ⟨i, he⟩))
  have hscratch : ClearableWorkWords {i | i ∈ reset.scratch} limit endpoint := by
    intro i hi
    obtain ⟨word, offset, hw, hp, hoff, hb⟩ := clearable i (Or.inr hi)
    exact ⟨word, offset, hw, hp, hoff, hb.trans (by dsimp only [limit]; omega)⟩
  obtain ⟨_, hnextState, _, hnextOutput⟩ := responseLengths_le d key prior hlen hprior
  have hb : 12 * (descLen d + 1) ≤ roundWordLimit d := by
    simp only [roundWordLimit, pow_two]
    have := Nat.zero_le (descLen d)
    nlinarith
  have hsLen : (eSym nextState).length ≤ roundWordLimit d := hnextState.trans hb
  have hoLen : nextOutput.length ≤ roundWordLimit d := hnextOutput.trans hb
  have hsize : oldState.length + oldOutput.length + (eSym nextState).length +
      nextOutput.length ≤ limit := by
    dsimp only [limit]
    omega
  have hr := runsBetween_refreshAndClearControl reset.state reset.output reset.scratch
    reset.nodup reset.keepState reset.keepOutput reset.copyFrame endpoint oldState oldOutput
    nextOutput nextState hsWords hsHead hoWords hoHead limit hsize hscratch
  simpa only [RoundRefreshTapes.refreshedCfg, reset.stateTarget, reset.outputTarget] using hr

/-- The guarded round maps each raw read guess to one native occurrence. It leaves
the final row and output in place on stopping branches and refreshes the continuing branches. -/
@[expose] public def RoundRefreshTapes.Executes {timed : TimedRoundTapes layout}
    (reset : RoundRefreshTapes timed) {State : Type} (tm : MultiTapeCTM K Bool State)
    (clock : Desc → ℕ) : Prop :=
  ∀ {input : List Bool} (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ)
    (saved : List Bool) (start : ℤ) (rows : List (WorkTranscriptRow d.tapes))
    (prior : List ℕ) (consumed fuel : ℕ),
    LookupAppendReady layout.read.append d q saved c →
    HoldsRegisterWords layout.read.decoder c (fun _ => []) →
    HoldsRegisterWords layout.read.decoded c (fun _ => []) →
    RowsAt (descLen d + 2) (c.workTapes (layout.read.append.writer 1)) start rows →
    c.workTapePos (layout.read.append.writer 1) =
      entryPos (descLen d + 2) 0 (rows.length * d.tapes) start →
    ResponseControlReady layout.advance d none prior c →
    c.workTapes (timed.clock 2) = tapeOfList (encUnary fuel) →
    c.workTapePos (timed.clock 2) = (consumed : ℤ) →
    BoundedWorkWords reset.localRegisters (roundWordLimit d) c.workTapes →
    (∀ i ∈ reset.localRegisters, c.workTapePos i = 0) →
    c.workTapes (reset.state 2) = tapeOfList [] →
    c.workTapes (reset.output 2) = tapeOfList [] →
    let n := 2 * d.tapes
    let before := embed layout.read.guess (guessReadCfg c.inputPos n (some ()) 0 [])
      c.workTapes c.workTapePos
    let decoded := decodedReadCfg layout.read.guess layout.read.decoded c n
    ∃ staged finish : List Bool → Cfg K Bool Unit input,
      let endpoint := fun bits =>
        finishRoundClockOn timed.clock ((staged bits).withState (none : Option Unit))
      HaltsWithin tm (clock d) (before.withState (some tm.initial)) ∧
      (runList tm (clock d) (before.withState (some tm.initial))).Perm
        ((BitString.enumList n).map fun bits => (finish bits).withState none) ∧
      (∀ bits ∈ BitString.enumList n, (finish bits).workTapePos (timed.clock 2) =
        ((consumed + 1 : ℕ) : ℤ)) ∧
      (∀ bits ∈ BitString.enumList n, (finish bits).output = []) ∧
      (∀ bits ∈ BitString.enumList n, ∀ tape, layout.Preserves tape →
        tape ∉ reset.localRegisters → tape ∉ Set.range timed.clock →
        (finish bits).workTapes tape = c.workTapes tape ∧
          (finish bits).workTapePos tape = c.workTapePos tape) ∧
      (∀ bits ∈ BitString.enumList n, (encodeReadWord bits).getLast? ≠ some true →
        finish bits = endpoint bits ∧ staged bits = decoded bits ∧
          (finish bits).workTapeSymbols (timed.clock 3) = none ∧
          (finish bits).workTapeSymbols (timed.clock 4) = none) ∧
      (∀ reads : Fin d.tapes → Option Bool,
        let bits := tagCells (List.ofFn reads)
        let work := fun i => (reads i).map eBit
        let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit,
          List.ofFn work⟩)
        let row := rowFromResponse work response
        let nextState := response.elim none Act.state
        let nextPrior := ((prior ++ (response.elim none Act.output).toList).take 2)
        let appended := (lookupAppendCfg layout.read.append (decoded bits) d q work start
          rows).withState (none : Option Unit)
        let nextRows := rows ++ row.toList
        let continuing := row.isSome ∧ nextState.isSome ∧ consumed + 1 < fuel
        (staged bits = if row.isSome then
          (advanceControlCfg layout.advance appended response prior).withState none
          else appended) ∧
        RowsAt (descLen d + 2)
          ((finish bits).workTapes (layout.read.append.writer 1)) start nextRows ∧
        (finish bits).workTapePos (layout.read.append.writer 1) =
          entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start ∧
        (∀ z < start, (finish bits).workTapes (layout.read.append.writer 1) z =
          c.workTapes (layout.read.append.writer 1) z) ∧
        ((finish bits).workTapeSymbols (timed.clock 3) ≠ none ↔ continuing) ∧
        ((finish bits).workTapeSymbols (timed.clock 4) ≠ none ↔
          row.isSome ∧ ¬nextState.isSome) ∧
        (finish bits = if continuing then
          reset.refreshedCfg (endpoint bits) nextState (encList encUnary nextPrior)
          else endpoint bits) ∧
        (row.isSome → ¬ nextState.isSome →
          (finish bits).workTapes (reset.output 1) = tapeOfList (encList encUnary nextPrior) ∧
          (finish bits).workTapePos (reset.output 1) = 0))

/-- The guarded refresh adds no nondeterministic choices. A halted or rejected round
keeps its final row and output, while a continuing one carries control into the next round. -/
public theorem exists_refreshingTimedTranscriptRound :
    ∃ (g s f r a m o : ℕ), ∀ {K : ℕ} (layout : TranscriptRoundTapes K g s f r a m o)
      (timed : TimedRoundTapes layout) (reset : RoundRefreshTapes timed),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeCTM K Bool State)
        (clock : Desc → ℕ) (bound : ℕ → ℕ), tm.Nonblocking ∧ PolynomiallyBounded bound ∧
        (∀ d, clock d ≤ bound (descLen d)) ∧
        reset.Executes tm clock := by
  classical
  obtain ⟨g, s, f, r, a, m, o, hround⟩ := exists_timedTranscriptRound
  refine ⟨g, s, f, r, a, m, o, fun {K} layout timed reset => ?_⟩
  obtain ⟨Q, hQ, round, T, B, hnon, hB, hT, hround⟩ := hround layout timed
  let clear := refreshAndClearControl reset.state reset.output reset.scratch
  let guard := branch (timed.clock 3) clear (nop K Bool)
  let extra (x : ℕ) :=
    let limit := 4 * (64 * (x + 1) ^ 2)
    5 * limit + 36 + (reset.scratch.length * (4 * limit + 5) + 1)
  have he (d : Desc) : 1 ≤ extra (descLen d) := by dsimp only [extra]; omega
  refine ⟨_, inferInstance, round.seq (ofDeterministic guard),
    fun d => T d + (1 + extra (descLen d)), fun x => B x + (1 + extra x),
    hnon.seq (nonblocking_ofDeterministic guard), ?_,
    fun d => Nat.add_le_add_right (hT d) _, ?_⟩
  · have hsize : PolynomiallyBounded extra := by dsimp only [extra]; fun_prop
    fun_prop
  intro input c d q saved start rows prior consumed fuel hread hdecoder hfields hrows hpos
    hready hword hhead hbounded hpark hmarkState hmarkOut n before decoded
  obtain ⟨staged, hhalt, hperm, hfuel, hinvalid, hcanon⟩ :=
    hround c d q saved start rows prior consumed fuel hread hdecoder hfields hrows hpos
      hready hword hhead
  let endpoint (bits : List Bool) :=
    finishRoundClockOn timed.clock ((staged bits).withState (none : Option Unit))
  have stoppedEndpoint (bits : List Bool) : (endpoint bits).state = none :=
    finishRoundClockOn_state _ _
  let run (p : Cfg K Bool Unit input) :=
    guard.runFrom (p.withState (some guard.q₀)) (1 + extra (descLen d))
  let finish (bits : List Bool) : Cfg K Bool Unit input := (run (endpoint bits)).withState none
  have idle (p : Cfg K Bool Unit input) (hblank : p.workTapeSymbols (timed.clock 3) = none) :
      run p = p.withState none :=
    runFrom_branch_nop (timed.clock 3) clear p (he d) hblank
  have hstep (reads : Fin d.tapes → Option Bool) :
      let bits := tagCells (List.ofFn reads)
      let work := fun i => (reads i).map eBit
      let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit,
        List.ofFn work⟩)
      let row := rowFromResponse work response
      let nextState := response.elim none Act.state
      let nextPrior := ((prior ++ (response.elim none Act.output).toList).take 2)
      run (endpoint bits) =
        (if row.isSome ∧ nextState.isSome ∧ consumed + 1 < fuel then
          reset.refreshedCfg (endpoint bits) nextState (encList encUnary nextPrior)
          else endpoint bits).withState none := by
    intro bits work response row nextState nextPrior
    obtain ⟨hstaged, _, _, hgo, _⟩ := hcanon reads
    change (endpoint bits).workTapeSymbols (timed.clock 3) ≠ none ↔
      row.isSome ∧ nextState.isSome ∧ consumed + 1 < fuel at hgo
    by_cases h : row.isSome ∧ nextState.isSome ∧ consumed + 1 < fuel
    · have hrefresh := runsBetween_refreshSuccessfulTimedRound timed reset c d q reads
        start rows prior hread.stateBound hready.prefixLength hready.prefixBound
        hbounded hpark hmarkState hmarkOut h.1
      rw [ite_eq_left h.1] at hstaged
      dsimp only [run, guard]
      rw [runFrom_branch, ite_eq_right (hgo.mpr h), ite_eq_left h]
      have hrun : clear.runFrom ((endpoint bits).withState (some clear.q₀)) (extra (descLen d)) =
          (reset.refreshedCfg (endpoint bits) nextState (encList encUnary nextPrior)).withState
            none := by
        dsimp only [endpoint]
        rw [hstaged]
        exact hrefresh.1
      rw [hrun]
      rfl
    · rw [ite_eq_right h]
      exact idle _ (not_not.mp (fun hn => h (hgo.mp hn)))
  have finishSpec (bits : List Bool) (hb : bits ∈ BitString.enumList n) :
      (run (endpoint bits)).Halted ∧ (finish bits).output = (endpoint bits).output ∧
        ∀ i ∉ reset.localRegisters, (finish bits).workTapes i = (endpoint bits).workTapes i ∧
          (finish bits).workTapePos i = (endpoint bits).workTapePos i := by
    dsimp only [finish]
    by_cases hv : (encodeReadWord bits).getLast? = some true
    · obtain ⟨reads, rfl⟩ :=
        (encodeReadWord_valid_iff_vector (BitString.length_of_mem_enumList hb)).mp hv
      rw [hstep reads]
      split
      · exact ⟨rfl, rfl, fun i hi => reset.refreshedCfg_frame _ _ _ hi⟩
      · exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    · rw [idle _ (hinvalid bits hb hv).2.1]
      exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  have stagedSpec (bits : List Bool) (hb : bits ∈ BitString.enumList n) :
      (staged bits).output = [] ∧ ∀ tape, layout.Preserves tape →
        (staged bits).workTapes tape = c.workTapes tape ∧
          (staged bits).workTapePos tape = c.workTapePos tape := by
    by_cases hv : (encodeReadWord bits).getLast? = some true
    · obtain ⟨reads, rfl⟩ :=
        (encodeReadWord_valid_iff_vector (BitString.length_of_mem_enumList hb)).mp hv
      let bits := tagCells (List.ofFn reads)
      let work := fun i : Fin d.tapes => (reads i).map eBit
      let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit,
        List.ofFn work⟩)
      let appended := (lookupAppendCfg layout.read.append (decoded bits) d q work start
        rows).withState (none : Option Unit)
      rw [(hcanon reads).1]
      constructor
      · split <;> simp only [advanceControlCfg, Cfg.withState, lookupAppendCfg, rowWriteCfg] <;>
          split <;> rfl
      · intro tape hp
        obtain ⟨hw, hh⟩ := appendPreserves (layout := layout) c d q bits work start rows tape hp.1
        split
        · obtain ⟨ha, hp'⟩ :=
            advanceControlCfg_frame layout.advance appended response prior tape hp.2
          exact ⟨ha.trans hw, hp'.trans hh⟩
        · exact ⟨hw, hh⟩
    · rw [(hinvalid bits hb hv).1]
      exact ⟨rfl, fun tape hp => decodedReadCfg_frame _ _ _ _ _ _ hp.1.1 hp.1.2.1⟩
  let source := Config.emptyOracleEquiv.symm (before.withState (some round.initial))
  let post (p : Cfg K Bool Q input) := (run (p.withState (none : Option Unit))).withState
    (none : Option Unit)
  have hpost (p : Cfg K Bool Q input) (hp : p ∈ round.runList (T d) source.tapes) :
      guard.runFrom (p.withState (some guard.q₀)) (1 + extra (descLen d)) =
        (post p).withState none := by
    obtain ⟨bits, hb, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hp)
    change run (endpoint bits) = (finish bits).withState none
    exact Cfg.ext (finishSpec bits hb).1 rfl rfl rfl rfl
  have hseq := haltsWithin_runList_seq_ofDeterministic guard source hnon hhalt post hpost
  refine ⟨staged, finish, hseq.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (runList _ _ (Sequential.left (ofDeterministic guard) source).tapes).Perm _
    rw [hseq.2]
    exact (hperm.map _).trans (by rw [List.map_map]; rfl)
  · intro bits hb
    exact ((finishSpec bits hb).2.2 _ (fun h => (reset.protects _ h).2.2.1 rfl)).2.trans
      (hfuel bits hb)
  · intro bits hb
    exact (finishSpec bits hb).2.1.trans
      ((finishRoundClockOn_io timed.clock _).2.trans (stagedSpec bits hb).1)
  · intro bits hb tape hpreserve hlocal hclock
    have hne (j : Fin 5) : tape ≠ timed.clock j := fun h => hclock ⟨j, h.symm⟩
    obtain ⟨hw, hp⟩ := (finishSpec bits hb).2.2 tape hlocal
    rw [hw, hp]
    obtain ⟨hw, hp⟩ := (stagedSpec bits hb).2 tape hpreserve
    have hframe := clockPreserves timed c ((staged bits).withState (none : Option Unit)) tape
      (hne 3) (hne 4) hw hp
    exact ⟨hframe.1, hframe.2 (hne 2)⟩
  · intro bits hb hv
    obtain ⟨hs, hg, hd⟩ := hinvalid bits hb hv
    have hfinish : finish bits = endpoint bits := by
      dsimp only [finish]
      rw [idle _ hg]
      exact Cfg.ext (stoppedEndpoint bits).symm rfl rfl rfl rfl
    exact ⟨hfinish, hs, hfinish.symm ▸ hg, hfinish.symm ▸ hd⟩
  · intro reads bits work response row nextState nextPrior appended nextRows continuing
    obtain ⟨hs, hr, hp, hg, hd⟩ := hcanon reads
    have hfinish : finish bits = if continuing then
          reset.refreshedCfg (endpoint bits) nextState (encList encUnary nextPrior)
          else endpoint bits := by
      dsimp only [finish, bits]
      rw [hstep reads]
      split <;> exact Cfg.ext (stoppedEndpoint _).symm rfl rfl rfl rfl
    have hm : bits ∈ BitString.enumList n := BitString.mem_enumList.mpr (by simp [bits, n])
    have logFrame := (finishSpec bits hm).2.2 _ (fun h => (reset.protects _ h).2.1 rfl)
    have ht (i : Fin K) (hx : i ∉ reset.localRegisters) :
        (finish bits).workTapeSymbols i = (endpoint bits).workTapeSymbols i := by
      obtain ⟨hw, hh⟩ := (finishSpec bits hm).2.2 i hx
      simp only [Cfg.workTapeSymbols, hw, hh]
    have writerNe (j : Fin 3) : layout.read.append.writer 1 ≠ timed.clock (Fin.natAdd 2 j) :=
      fun h => (timed.fresh j).1 (h ▸ Or.inr (Or.inr ⟨1, rfl⟩))
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_, hfinish, ?_⟩
    · rw [logFrame.1, finishRoundClockOn_workTape _ _ _ (writerNe 1) (writerNe 2)]
      exact hr
    · rw [logFrame.2, finishRoundClockOn_workTapePos _ _ _ (writerNe 0)]
      exact hp
    · intro z hz
      let l := layout.read.append
      let tape := l.writer 1
      have readFrame : l.ReadFrame tape :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      obtain ⟨hguess, hfields⟩ := layout.read.readFrame tape readFrame
      obtain ⟨hv, hh⟩ := decodedReadCfg_frame layout.read.guess layout.read.decoded c
        n bits tape hguess hfields
      have hstart : z < (decoded bits).workTapePos tape := by
        change z < (decodedReadCfg layout.read.guess layout.read.decoded c n bits).workTapePos tape
        rw [hh]
        have hfront :
            c.workTapePos tape = entryPos (descLen d + 2) 0 (rows.length * d.tapes) start := hpos
        rw [hfront]
        have hh : 0 ≤ (↑(rows.length * d.tapes) : ℤ) * (2 + 2 * ↑(descLen d + 2) + 0) :=
          by positivity
        exact hz.trans_le (le_add_of_nonneg_right hh)
      have hwrite := lookupAppendCfg_before l (decoded bits) d q work start rows z hstart
      have hn : tape ≠ layout.advance.pack 1 := fun he =>
        layout.repeatSeparate.response ((he.trans layout.responseShared) ▸
          (show tape ∈ l.carryRegisters by simp [tape, LookupAppendTapes.carryRegisters]))
      have ha := advanceControlCfg_frame_append layout appended response prior tape
        (by simp [tape, l, LookupAppendTapes.writes]) hn
      have hstaged : (staged bits).workTapes tape = appended.workTapes tape := by
        change staged bits = (if row.isSome then _ else _) at hs
        rw [hs]
        split
        · exact ha.1
        · rfl
      calc
        _ = (endpoint bits).workTapes tape z := congrFun logFrame.1 z
        _ = (staged bits).workTapes tape z := congrFun
          (finishRoundClockOn_workTape timed.clock _ tape (writerNe 1) (writerNe 2)) z
        _ = appended.workTapes tape z := congrFun hstaged z
        _ = (decoded bits).workTapes tape z := hwrite
        _ = c.workTapes tape z := congrFun hv z
    · rw [ht _ (fun h => (reset.protects _ h).2.2.2.1 rfl)]
      exact hg
    · rw [ht _ (fun h => (reset.protects _ h).2.2.2.2 rfl)]
      exact hd
    · intro hrow hhalted
      have hkeep (j : Fin 3) : reset.output 1 ≠ timed.clock (Fin.natAdd 2 j) := by
        intro he
        apply (timed.fresh j).2
        rw [← he, reset.outputSource]
        exact Or.inr ⟨_, rfl⟩
      have hstop : ¬ continuing := fun h => hhalted h.2.1
      rw [hfinish, ite_eq_right hstop]
      have hreg : reset.output 1 ∈ layout.advance.registers := by
        rw [reset.outputSource]
        exact Or.inr ⟨_, rfl⟩
      have hseparate : reset.output 1 ≠ layout.advance.pack 1 := by
        rw [reset.outputSource]
        exact fun h => layout.outputResponse ⟨_, h⟩
      have happend := (appendPreserves (layout := layout) c d q bits work start rows _
        (layout.advanceFrame _ hreg hseparate)).2
      constructor
      · rw [show (endpoint bits).workTapes (reset.output 1) =
            (staged bits).workTapes (reset.output 1) from
          finishRoundClockOn_workTape _ _ _ (hkeep 1) (hkeep 2), hs, ite_eq_left hrow,
          reset.outputSource]
        exact advanceControlCfg_output_word _ _ _ _
      · rw [show (endpoint bits).workTapePos (reset.output 1) =
            (staged bits).workTapePos (reset.output 1) from
          finishRoundClockOn_workTapePos _ _ _ (hkeep 0), hs, ite_eq_left hrow]
        exact happend.trans (hpark _ (outputReg reset 1))

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
