/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.CountedController
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Advance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Branch
import Mathlib.Tactic.FinCases

/-!
# One counted transcript round

A round guesses the read vector, looks up the selected transition and appends its row.
Only a valid row reaches the deterministic cursor, state and output update. The round keeps
exactly one endpoint occurrence per raw guess and uses a description-bounded clock.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib Cslib.Encoding MultiTapeCTM MultiTapeMachine

/-- The append and advance phases share a response word. Other advance registers survive
the read, lookup and append phases. -/
public structure TranscriptRoundTapes (K g s f r a m o : ℕ) where
  /-- Read guesses, decoder, lookup and row append. -/
  read : ReadLookupAppendTapes K g s f r
  /-- Input cursor, next state and output update. -/
  advance : ResponseControlTapes K a m o
  /-- Only one response word is stored. -/
  responseShared : advance.pack 1 = read.append.request 2
  /-- The output projector does not use the unframed response tape as scratch. -/
  outputResponse : advance.pack 1 ∉ Set.range advance.outputRegs
  /-- Only the response tape belongs to both phases. -/
  advanceSeparate : ∀ i ∈ advance.registers, i ≠ advance.pack 1 → i ∉ read.registers
  /-- The lookup's recurring registers permit a disjoint refresh. -/
  repeatSeparate : read.append.RepeatSeparate

/-- Only the shared response can change before the advance phase. -/
public theorem TranscriptRoundTapes.advanceFrame {K g s f r a m o : ℕ}
    (layout : TranscriptRoundTapes K g s f r a m o) (i : Fin K)
    (hi : i ∈ layout.advance.registers) (hne : i ≠ layout.advance.pack 1) :
    layout.read.Preserves i :=
  layout.read.preserves_of_not_mem_registers (layout.advanceSeparate i hi hne)

/-- Tapes left unchanged by the entire counted round. -/
@[expose] public def TranscriptRoundTapes.Preserves {K g s f r a m o : ℕ}
    (layout : TranscriptRoundTapes K g s f r a m o) (tape : Fin K) : Prop :=
  layout.read.Preserves tape ∧ tape ∉ layout.advance.writes

/-- Additional tapes outside every register of the counted round can hold the clock
or cleanup markers without aliasing the round's input and output words. -/
@[expose] public def TranscriptRoundTapes.FreshTape {K g s f r a m o : ℕ}
    (layout : TranscriptRoundTapes K g s f r a m o) (tape : Fin K) : Prop :=
  tape ∉ layout.read.registers ∧
    tape ∉ layout.advance.registers

/-- The two phases share one layout. Any additional reserved tapes survive the whole round. -/
public theorem TranscriptRoundTapes.exists_standard (g s f r a m o extra : ℕ) :
    ∃ (K : ℕ) (layout : TranscriptRoundTapes K g s f r a m o) (fresh : Fin extra ↪ Fin K),
      ∀ i, layout.Preserves (fresh i) ∧ layout.FreshTape (fresh i) := by
  let size := (s + f + r + 18) + (g + 7)
  let n := a + m + o
  let lookup := ReadLookupAppendTapes.standard g s f r
  let reserve : Fin (extra + 1) ↪ Fin (size + (extra + 1)) := Fin.natAddEmb size
  let existing : Fin size ↪ Fin (size + (extra + 1)) := Fin.castAddEmb (extra + 1)
  let prior := reserve 0
  let response := existing (lookup.append.request 2)
  have separate (i : Fin size) (j : Fin (extra + 1)) : existing i ≠ reserve j :=
    Fin.castAdd_ne_natAdd i j
  have hsep : prior ≠ response := (separate _ _).symm
  obtain ⟨advance, _, hresponse, houtput, hframe⟩ :=
    ResponseControlTapes.exists_standard prior response hsep a m o
  let base : Fin (size + (extra + 1)) ↪ Fin (n + (size + (extra + 1) + 8)) :=
    (Fin.castAddEmb 8).trans (Fin.natAddEmb n)
  let carry := existing.trans base
  let fresh := ((Fin.succEmb extra).trans reserve).trans base
  let layout : TranscriptRoundTapes _ g s f r a m o := {
    read := lookup.extendTapes carry
    advance := advance
    responseShared := hresponse
    outputResponse := houtput
    advanceSeparate := by
      intro i hi hne hread
      obtain ⟨j, hj⟩ := lookup.registers_extendTapes carry hread
      rcases hframe i hi (existing j) hj.symm with hp | hr
      · exact separate j 0 hp
      · exact hne ((hj.symm.trans (congrArg base hr)).trans hresponse.symm)
    repeatSeparate :=
      (ReadLookupAppendTapes.standard_repeatSeparate g s f r).extendTapes carry }
  have outside (i : Fin extra) : fresh i ∉ Set.range carry := by
    rintro ⟨j, hj⟩
    exact separate j i.succ (base.injective hj)
  have noAdvance (i : Fin extra) : fresh i ∉ advance.registers := by
    intro hi
    rcases hframe _ hi (reserve i.succ) rfl with hp | hr
    · exact Fin.succ_ne_zero i (reserve.injective hp)
    · exact separate _ _ hr.symm
  refine ⟨_, layout, fresh, fun i => ⟨⟨lookup.extendTapes_preserves carry (outside i), ?_⟩,
    ⟨fun h => outside i (lookup.registers_extendTapes carry h), noAdvance i⟩⟩⟩
  exact fun hm => noAdvance i (advance.writes_subset_registers _ hm)


variable {K g s f r a m o : ℕ} {input : List Bool}

private theorem advanceReady_of_frame (layout : TranscriptRoundTapes K g s f r a m o)
    (c after : Cfg K Bool Unit input) (d : Desc) (prior : List ℕ) (response : Option Act)
    (ready : ResponseControlReady layout.advance d none prior c)
    (frame : ∀ i, layout.read.Preserves i →
      after.workTapes i = c.workTapes i ∧ after.workTapePos i = c.workTapePos i)
    (hword : after.workTapes (layout.advance.pack 1) = tapeOfList (encOption eAct response))
    (hhead : after.workTapePos (layout.advance.pack 1) = 0) :
    ResponseControlReady layout.advance d response prior after := by
  let l := layout.advance
  let source := l.pack 1
  have preserve (i) (hi : i ∈ Set.range l.stateRegs ∪ Set.range l.moveRegs ∪
      Set.range l.pack ∪ Set.range l.outputRegs) (hn : i ≠ source) :=
    frame i (layout.advanceFrame i hi hn)
  have parked (i) (hi : i ∈ Set.range l.stateRegs ∪ Set.range l.moveRegs ∪
      Set.range l.pack ∪ Set.range l.outputRegs) (h : c.workTapePos i = 0) :
      after.workTapePos i = 0 := by
    by_cases hn : i = source
    · exact hn ▸ hhead
    · exact (preserve i hi hn).2.trans h
  refine {
    prefixLength := ready.prefixLength
    prefixBound := ready.prefixBound
    stateBlank := ?_
    stateHeads := ?_
    moveBlank := ?_
    moveHeads := ?_
    packWords := ?_
    packHeads := ?_
    outputBlank := ?_
    outputHeads := ?_ }
  · intro j hj
    exact (preserve (l.stateRegs j) (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))
      (fun he => hj (l.stateRegs.injective (he.trans l.stateSource.symm)))).1.trans
      (ready.stateBlank j hj)
  · intro j
    exact parked _ (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))) (ready.stateHeads j)
  · intro j hj
    exact (preserve (l.moveRegs j) (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
      (fun he => hj (l.moveRegs.injective (he.trans l.moveSource.symm)))).1.trans
      (ready.moveBlank j hj)
  · intro j
    exact parked _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))) (ready.moveHeads j)
  · intro j
    by_cases hj : j = 1
    · subst j
      exact hword
    · refine (preserve (l.pack j) (Or.inl (Or.inr ⟨j, rfl⟩)) (l.pack.injective.ne hj)).1.trans
        ((ready.packWords j).trans ?_)
      fin_cases j <;> first | exact (hj rfl).elim | rfl
  · intro j
    exact parked _ (Or.inl (Or.inr ⟨j, rfl⟩)) (ready.packHeads j)
  · intro j
    exact (preserve (l.outputRegs j) (Or.inr ⟨j, rfl⟩)
      (fun he => layout.outputResponse ⟨j, he⟩)).1.trans (ready.outputBlank j)
  · intro j
    exact parked _ (Or.inr ⟨j, rfl⟩) (ready.outputHeads j)

/-- The advance phase preserves the writer's updated tapes outside the shared response. -/
public theorem advanceControlCfg_frame_append (layout : TranscriptRoundTapes K g s f r a m o)
    (c : Cfg K Bool Unit input) (response : Option Act) (prior : List ℕ)
    (tape : Fin K) (hwritten : tape ∈ layout.read.append.writes)
    (hsource : tape ≠ layout.advance.pack 1) :
    let after := advanceControlCfg layout.advance c response prior
    after.workTapes tape = c.workTapes tape ∧ after.workTapePos tape = c.workTapePos tape := by
  intro after
  have notAdvance (h : tape ∈ Set.range layout.advance.stateRegs ∪
      Set.range layout.advance.moveRegs ∪ Set.range layout.advance.pack ∪
      Set.range layout.advance.outputRegs) : False :=
    (layout.advanceFrame tape h hsource).2.2 hwritten
  exact advanceControlCfg_frame _ _ _ _ _ fun h =>
    notAdvance (layout.advance.writes_subset_registers tape h)

private theorem readWrite_ne_response (layout : TranscriptRoundTapes K g s f r a m o)
    (tape : Fin K) (h : (∃ i, layout.read.append.flag i = tape) ∨
      tape = layout.read.append.writer 1) :
    tape ≠ layout.advance.pack 1 := by
  intro he
  have hm := layout.read.append.lookupFrame tape
    (Or.inr (h.imp id Or.inr))
  have hr : tape = layout.read.append.lookup ((Fin.last s).castAdd 2) :=
    (he.trans layout.responseShared).trans layout.read.append.responseShared
  exact hm (by rw [hr]; simp)

/-- Run a complete counted control round. Invalid tags and missing or wrong-arity actions
add no rows and do not advance control. Each valid row advances the physical input cursor
and updates the next-state and output-prefix registers from the same lookup response.
The prepared start has empty external output. The round writes the simulated output to its
work registers and leaves the external output empty. -/
public theorem exists_transcriptRound :
    ∃ (g s f r a m o : ℕ), ∀ {K : ℕ} (layout : TranscriptRoundTapes K g s f r a m o),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeCTM K Bool State)
        (clock : Desc → ℕ) (bound : ℕ → ℕ), tm.Nonblocking ∧ PolynomiallyBounded bound ∧
        (∀ d, clock d ≤ bound (descLen d)) ∧
        ∀ {input : List Bool} (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ)
          (saved : List Bool) (start : ℤ) (rows : List (WorkTranscriptRow d.tapes))
          (prior : List ℕ),
          LookupAppendReady layout.read.append d q saved c →
          HoldsRegisterWords layout.read.decoder c (fun _ => []) →
          HoldsRegisterWords layout.read.decoded c (fun _ => []) →
          RowsAt (descLen d + 2) (c.workTapes (layout.read.append.writer 1)) start rows →
          c.workTapePos (layout.read.append.writer 1) =
            entryPos (descLen d + 2) 0 (rows.length * d.tapes) start →
          ResponseControlReady layout.advance d none prior c →
          let n := 2 * d.tapes
          let before := embed layout.read.guess (guessReadCfg c.inputPos n (some ()) 0 [])
            c.workTapes c.workTapePos
          let decoded := decodedReadCfg layout.read.guess layout.read.decoded c n
          ∃ finish : List Bool → Cfg K Bool Unit input,
            HaltsWithin tm (clock d) (before.withState (some tm.initial)) ∧
            (runList tm (clock d) (before.withState (some tm.initial))).Perm
              ((BitString.enumList n).map fun bits => (finish bits).withState none) ∧
            (∀ bits ∈ BitString.enumList n, (finish bits).output = [] ∧
              ∀ tape, layout.Preserves tape →
                (finish bits).workTapes tape = c.workTapes tape ∧
                  (finish bits).workTapePos tape = c.workTapePos tape) ∧
            (∀ bits, (encodeReadWord bits).getLast? ≠ some true →
              finish bits = decoded bits ∧
              (finish bits).workTapeSymbols
                (layout.read.append.flag ((Fin.last f).castAdd 2)) = none) ∧
            (∀ reads : Fin d.tapes → Option Bool,
              let bits := tagCells (List.ofFn reads)
              let work := fun i => (reads i).map eBit
              let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit,
                List.ofFn work⟩)
              let appended := (lookupAppendCfg layout.read.append (decoded bits) d q work start
                rows).withState (none : Option Unit)
              let nextRows := rows ++ (rowFromResponse work response).toList
              (finish bits = if (rowFromResponse work response).isSome then
                (advanceControlCfg layout.advance appended response prior).withState none
                else appended) ∧
              (finish bits).workTapeSymbols (layout.read.append.flag ((Fin.last f).castAdd 2)) =
                (if (rowFromResponse work response).isSome then some true else none) ∧
              ((rowFromResponse work response).isSome →
                (finish bits).workTapeSymbols (layout.advance.stateRegs ((Fin.last a).castAdd 2)) =
                  (response.elim none Act.state).map (fun _ => true)) ∧
              RowsAt (descLen d + 2)
                ((finish bits).workTapes (layout.read.append.writer 1)) start nextRows ∧
              (finish bits).workTapePos (layout.read.append.writer 1) =
                entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start) := by
  obtain ⟨g, s, f, r, hread⟩ := exists_countedLookupAndAppend
  obtain ⟨a, m, o, hadvance⟩ := exists_advanceControl
  refine ⟨g, s, f, r, a, m, o, fun {K} layout => ?_⟩
  obtain ⟨G, hG, guess, T, B, hnon, hB, hT, hguess⟩ := hread layout.read
  obtain ⟨Q, hQ, advance, U, V, hU, _, hr⟩ := hadvance layout.advance
  let signal := layout.read.append.flag ((Fin.last f).castAdd 2)
  let guard := branch signal advance (nop K Bool)
  let cap (d : Desc) := max (U (descLen d)) 1
  let clock (d : Desc) := T d + (1 + cap d)
  let bound (n : ℕ) := B n + U n + 2
  refine ⟨_, inferInstance, guess.seq (ofDeterministic guard), clock, bound,
    hnon.seq (nonblocking_ofDeterministic guard), ?_, ?_, ?_⟩
  · dsimp only [bound]
    fun_prop
  · intro d
    have := hT d
    dsimp only [clock, cap, bound]
    omega
  intro input c d q saved start rows prior ready hdecoder hfields hrows hpos hready n before decoded
  obtain ⟨out, hhalt, hperm, hframe, hinvalid, hcanonical⟩ :=
    hguess c d q saved start rows ready hdecoder hfields hrows hpos
  let run (p : Cfg K Bool Unit input) := guard.runFrom (p.withState (some guard.q₀)) (1 + cap d)
  let finish (bits : List Bool) : Cfg K Bool Unit input := (run (out bits)).withState none
  have idle (p : Cfg K Bool Unit input) (hblank : p.workTapeSymbols signal = none) :
      run p = p.withState none :=
    runFrom_branch_nop signal advance p (le_max_right _ _) hblank
  have hstep (reads : Fin d.tapes → Option Bool) :
      let bits := tagCells (List.ofFn reads)
      let work := fun i => (reads i).map eBit
      let key : Key := ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn work⟩
      let response := lookupAction (d, key)
      run (out bits) = if (rowFromResponse work response).isSome then
        (advanceControlCfg layout.advance (out bits) response prior).withState none
        else (out bits).withState none := by
    intro bits work key response
    have hmem : bits ∈ BitString.enumList n := BitString.mem_enumList.mpr (by simp [bits, n])
    obtain ⟨_, hword, hhead, hflag, _⟩ := hcanonical reads
    change (out bits).workTapeSymbols signal =
      (if (rowFromResponse work response).isSome then some true else none) at hflag
    by_cases hv : (rowFromResponse work response).isSome
    · rw [ite_eq_left hv] at hflag ⊢
      have ha := advanceReady_of_frame layout c (out bits) d prior response hready
        (hframe bits hmem).2 (layout.responseShared ▸ hword) (layout.responseShared ▸ hhead)
      have hm := (hr (out bits) d key prior ha).mono
        (show U (descLen d) ≤ cap d from le_max_left _ _) le_rfl
      have hnonempty : (out bits).workTapeSymbols signal ≠ none := hflag ▸ Option.some_ne_none _
      dsimp only [run, guard]
      rw [runFrom_branch, ite_eq_right hnonempty, hm.1]
      rfl
    · rw [ite_eq_right hv] at hflag ⊢
      exact idle _ hflag
  have outcome (bits : List Bool) (hb : bits ∈ BitString.enumList n) :
      (run (out bits)).Halted ∧ (run (out bits)).output = [] ∧
        ∀ tape, layout.Preserves tape →
          (run (out bits)).workTapes tape = c.workTapes tape ∧
            (run (out bits)).workTapePos tape = c.workTapePos tape := by
    by_cases hv : (encodeReadWord bits).getLast? = some true
    · obtain ⟨reads, rfl⟩ :=
        (encodeReadWord_valid_iff_vector (BitString.length_of_mem_enumList hb)).mp hv
      let raw := tagCells (List.ofFn reads)
      let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit,
        List.ofFn (fun i => (reads i).map eBit)⟩)
      have silent : (out raw).output = [] := by
        rw [(hcanonical reads).1]
        simp only [lookupAppendCfg, rowWriteCfg, Cfg.withState]
        rw [apply_ite Cfg.output, ite_self]
        rfl
      rw [hstep reads]
      split
      · refine ⟨rfl, silent, fun tape ht => ?_⟩
        obtain ⟨hw, hp⟩ := advanceControlCfg_frame layout.advance (out raw) response prior tape ht.2
        obtain ⟨hw', hp'⟩ := (hframe raw hb).2 tape ht.1
        exact ⟨hw.trans hw', hp.trans hp'⟩
      · exact ⟨rfl, silent, fun tape ht => (hframe raw hb).2 tape ht.1⟩
    · obtain ⟨hs, hflag⟩ := hinvalid bits hv
      rw [idle _ hflag]
      exact ⟨rfl, congrArg Cfg.output hs, fun tape ht => (hframe bits hb).2 tape ht.1⟩
  let post (p : Cfg K Bool G input) := (run (p.withState (none : Option Unit))).withState
    (none : Option Unit)
  let source := Config.emptyOracleEquiv.symm (before.withState (some guess.initial))
  have hpost (p : Cfg K Bool G input) (hp : p ∈ guess.runList (T d) source.tapes) :
      guard.runFrom (p.withState (some guard.q₀)) (1 + cap d) = (post p).withState none := by
    obtain ⟨bits, hb, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hp)
    exact Cfg.ext (outcome bits hb).1 rfl rfl rfl rfl
  have hseq := haltsWithin_runList_seq_ofDeterministic guard source hnon hhalt post hpost
  refine ⟨finish, hseq.1, ?_, fun bits hb => (outcome bits hb).2, ?_, ?_⟩
  · change (runList _ _ (Sequential.left (ofDeterministic guard) source).tapes).Perm _
    rw [hseq.2]
    exact (hperm.map _).trans (by rw [List.map_map]; rfl)
  · intro bits hv
    obtain ⟨he, hflag⟩ := hinvalid bits hv
    have same : finish bits = out bits := by
      change (run (out bits)).withState (none : Option Unit) = _
      rw [idle _ hflag, he]
      rfl
    exact ⟨same.trans he, same.symm ▸ hflag⟩
  · intro reads bits work response appended nextRows
    obtain ⟨he, _, _, hflag, hrows', hpos'⟩ := hcanonical reads
    change out bits = appended at he
    have hend : finish bits = if (rowFromResponse work response).isSome then
        (advanceControlCfg layout.advance appended response prior).withState none
        else appended := by
      change (run (out bits)).withState (none : Option Unit) = _
      rw [hstep reads, he]
      split <;> rfl
    refine ⟨hend, ?_⟩
    rw [hend]
    by_cases h : (rowFromResponse work response).isSome
    · rw [ite_eq_left h]
      let tape := layout.read.append.writer 1
      have hframe' := advanceControlCfg_frame_append layout appended response prior tape
        (by simp [tape, LookupAppendTapes.writes]) (readWrite_ne_response layout tape (Or.inr rfl))
      have hflagFrame := advanceControlCfg_frame_append layout appended response prior signal
        (by simp [signal, LookupAppendTapes.writes])
        (readWrite_ne_response layout signal (Or.inl ⟨_, rfl⟩))
      have hsignal :
          (advanceControlCfg layout.advance appended response prior).workTapeSymbols signal =
            appended.workTapeSymbols signal :=
        congrFun hflagFrame.1 _ |>.trans (congrArg (appended.workTapes signal) hflagFrame.2)
      refine ⟨hsignal.trans (he ▸ ite_eq_left h ▸ hflag), fun _ => ?_,
        hframe'.1.symm ▸ (he ▸ hrows'), hframe'.2.trans (he ▸ hpos')⟩
      let stateTape := layout.advance.stateRegs ((Fin.last a).castAdd 2)
      have hne : stateTape ≠ layout.advance.pack 1 := by
        intro hv
        have hbad := layout.advance.stateRegs.injective (hv.trans layout.advance.stateSource.symm)
        exact Fin.castAdd_ne_natAdd (Fin.last a) (0 : Fin 2) hbad
      have hmem : bits ∈ BitString.enumList n := BitString.mem_enumList.mpr (by simp [bits, n])
      have hstate := (hframe bits hmem).2 stateTape
        (layout.advanceFrame _ (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))) hne)
      exact advanceControlCfg_state_flag _ _ _ _
        (he ▸ hstate.2.trans (hready.stateHeads _))
    · rw [ite_eq_right h]
      exact ⟨he ▸ ite_eq_right h ▸ hflag, fun hv => (h hv).elim, he ▸ hrows', he ▸ hpos'⟩

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
