/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Round
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.RoundClock
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Tactic.FinCases

/-!
# A counted round with a unary budget

After one counted round, advance a cursor on the shared unary clock and set the
continuation and completion flags deterministically. This preserves the occurrence
list, including rejected raw guesses, while stopping them from starting another round.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib Cslib.Encoding MultiTapeCTM MultiTapeMachine

variable {K g s f r a m o : ℕ} {input : List Bool}

/-- The clock and flags of a round. The validity and next-state cells come from the
controller, and the unary budget tape survives the controller. -/
public structure TimedRoundTapes (layout : TranscriptRoundTapes K g s f r a m o) where
  /-- The validity, next state, fuel, continuation and completion tapes. -/
  clock : Fin 5 ↪ Fin K
  /-- Read the arity flag of the appended row. -/
  valid : clock 0 = layout.read.append.flag ((Fin.last f).castAdd 2)
  /-- Read the optional state produced by the control update. -/
  next : clock 1 = layout.advance.stateRegs ((Fin.last a).castAdd 2)
  /-- Clock writes never alias controller registers. -/
  fresh : ∀ i : Fin 3, layout.FreshTape (clock (Fin.natAdd 2 i))

/-- The fresh fuel tape survives every phase before the two-step clock. -/
public theorem TimedRoundTapes.fuel {layout : TranscriptRoundTapes K g s f r a m o}
    (timed : TimedRoundTapes layout) : layout.Preserves (timed.clock 2) := by
  obtain ⟨hr, ha⟩ := timed.fresh 0
  exact ⟨layout.read.preserves_of_not_mem_registers hr,
    fun h => ha (layout.advance.writes_subset_registers _ h)⟩

/-- Use three reserved tapes to add a budget cursor and the two clock flags. -/
public theorem TimedRoundTapes.exists_standard (g s f r a m o reserve : ℕ) :
    ∃ (K : ℕ) (layout : TranscriptRoundTapes K g s f r a m o)
      (timed : TimedRoundTapes layout) (remaining : Fin reserve ↪ Fin K),
      ∀ i, layout.Preserves (remaining i) ∧ layout.FreshTape (remaining i) ∧
        remaining i ∉ Set.range timed.clock := by
  obtain ⟨K, layout, fresh, hframe⟩ :=
    TranscriptRoundTapes.exists_standard g s f r a m o (reserve + 3)
  let flags := (Fin.natAddEmb (m := 3) reserve).trans fresh
  let remaining := (Fin.castAddEmb (n := reserve) 3).trans fresh
  let signal := layout.read.append.flag ((Fin.last f).castAdd 2)
  let state := layout.advance.stateRegs ((Fin.last a).castAdd 2)
  have hsignal : signal ∈ layout.read.append.writes := by simp [signal, LookupAppendTapes.writes]
  have hstate : state ∈ layout.advance.writes := by simp [state, ResponseControlTapes.writes]
  have hne : signal ≠ state := by
    have hresponse : state ≠ layout.advance.pack 1 := by
      intro hv
      have hbad := layout.advance.stateRegs.injective (hv.trans layout.advance.stateSource.symm)
      exact Fin.castAdd_ne_natAdd (Fin.last a) (0 : Fin 2) hbad
    have hpres := layout.advanceFrame state (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))) hresponse
    exact fun h => hpres.2.2 (h ▸ hsignal)
  let original := Function.Embedding.embFinTwo hne
  let clock := Fin.Embedding.append (x := original) (y := flags) (by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    fin_cases i
    · exact (hframe (Fin.natAdd reserve j)).1.1.2.2 (hj.symm ▸ hsignal)
    · exact (hframe (Fin.natAdd reserve j)).1.2 (hj.symm ▸ hstate))
  have hflags (j : Fin 3) : clock (Fin.natAdd 2 j) = flags j := by
    simp only [clock, Fin.Embedding.coe_append, Fin.append_right]
  let timed : TimedRoundTapes layout := {
    clock := clock
    valid := rfl
    next := rfl
    fresh := fun j => (hflags j).symm ▸ (hframe (Fin.natAdd reserve j)).2 }
  refine ⟨K, layout, timed, remaining, fun i => ⟨(hframe (i.castAdd 3)).1,
    (hframe (i.castAdd 3)).2, ?_⟩⟩
  rintro ⟨j, hj⟩
  induction j using Fin.addCases (m := 2) (n := 3) with
  | left j =>
    simp only [timed, clock] at hj
    fin_cases j
    · exact (hframe (i.castAdd 3)).1.1.2.2 (hj ▸ hsignal)
    · exact (hframe (i.castAdd 3)).1.2 (hj ▸ hstate)
  | right j =>
    have he : flags j = remaining i := (hflags j).symm.trans hj
    exact Fin.castAdd_ne_natAdd i j (fresh.injective he.symm)

/-- Count a full round with empty external output and move the fuel head one cell right.
The round does not check the starting fuel cell. A bounded driver enters it only when
`consumed < fuel`. Continuation requires a valid row, a live successor and fuel for the
next round. Completion requires a valid row with a halted successor, including on the
last fuel cell. The clock writes only the continuation and completion flags and moves
only the fuel head. -/
public theorem exists_timedTranscriptRound :
    ∃ (g s f r a m o : ℕ), ∀ {K : ℕ} (layout : TranscriptRoundTapes K g s f r a m o)
      (timed : TimedRoundTapes layout),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeCTM K Bool State)
        (clock : Desc → ℕ) (bound : ℕ → ℕ), tm.Nonblocking ∧ PolynomiallyBounded bound ∧
        (∀ d, clock d ≤ bound (descLen d)) ∧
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
          let n := 2 * d.tapes
          let before := embed layout.read.guess (guessReadCfg c.inputPos n (some ()) 0 [])
            c.workTapes c.workTapePos
          let decoded := decodedReadCfg layout.read.guess layout.read.decoded c n
          ∃ staged : List Bool → Cfg K Bool Unit input,
            let finish := fun bits =>
              finishRoundClockOn timed.clock ((staged bits).withState (none : Option Unit))
            HaltsWithin tm (clock d) (before.withState (some tm.initial)) ∧
            (runList tm (clock d) (before.withState (some tm.initial))).Perm
              ((BitString.enumList n).map fun bits => (finish bits).withState none) ∧
            (∀ bits ∈ BitString.enumList n,
              (finish bits).workTapePos (timed.clock 2) = ((consumed + 1 : ℕ) : ℤ)) ∧
            (∀ bits ∈ BitString.enumList n, (staged bits).output = [] ∧
              ∀ tape, layout.Preserves tape →
                (staged bits).workTapes tape = c.workTapes tape ∧
                  (staged bits).workTapePos tape = c.workTapePos tape) ∧
            (∀ bits ∈ BitString.enumList n, (finish bits).output = [] ∧
              ∀ tape, layout.Preserves tape →
                (tape ≠ timed.clock 3 → tape ≠ timed.clock 4 →
                  (finish bits).workTapes tape = c.workTapes tape) ∧
                (tape ≠ timed.clock 2 → (finish bits).workTapePos tape = c.workTapePos tape)) ∧
            (∀ bits ∈ BitString.enumList n, (encodeReadWord bits).getLast? ≠ some true →
              staged bits = decoded bits ∧ (finish bits).workTapeSymbols (timed.clock 3) = none ∧
                (finish bits).workTapeSymbols (timed.clock 4) = none) ∧
            (∀ reads : Fin d.tapes → Option Bool,
              let bits := tagCells (List.ofFn reads)
              let work := fun i => (reads i).map eBit
              let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit,
                List.ofFn work⟩)
              let row := rowFromResponse work response
              let live := (response.elim none Act.state).isSome
              let appended := (lookupAppendCfg layout.read.append (decoded bits) d q work start
                rows).withState (none : Option Unit)
              let nextRows := rows ++ row.toList
              (staged bits = if row.isSome then
                (advanceControlCfg layout.advance appended response prior).withState none
                else appended) ∧
              RowsAt (descLen d + 2)
                ((staged bits).workTapes (layout.read.append.writer 1)) start nextRows ∧
              (staged bits).workTapePos (layout.read.append.writer 1) =
                entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start ∧
              ((finish bits).workTapeSymbols (timed.clock 3) ≠ none ↔
                row.isSome ∧ live ∧ consumed + 1 < fuel) ∧
              ((finish bits).workTapeSymbols (timed.clock 4) ≠ none ↔ row.isSome ∧ ¬live)) := by
  obtain ⟨g, s, f, r, a, m, o, hround⟩ := exists_transcriptRound
  refine ⟨g, s, f, r, a, m, o, fun {K} layout timed => ?_⟩
  obtain ⟨Q, hQ, round, T, B, hnon, hB, hT, hround⟩ := hround layout
  let clocks := finishRoundClock.extendTapes timed.clock
  refine ⟨_, inferInstance, round.seq (ofDeterministic clocks), fun d => T d + 2,
    fun n => B n + 2, hnon.seq (nonblocking_ofDeterministic clocks), ?_,
    fun d => Nat.add_le_add_right (hT d) 2, ?_⟩
  · fun_prop
  intro input c d q saved start rows prior consumed fuel hread hdecoder hfields hrows hpos
    hready hword hhead n before decoded
  obtain ⟨staged, hhalt, hperm, hframe, hinvalid, hcanon⟩ :=
    hround c d q saved start rows prior hread hdecoder hfields hrows hpos hready
  let finish (bits : List Bool) :=
    finishRoundClockOn timed.clock ((staged bits).withState (none : Option Unit))
  let post (p : Cfg K Bool Q input) :=
    finishRoundClockOn timed.clock (p.withState (none : Option Unit))
  let source := Config.emptyOracleEquiv.symm (before.withState (some round.initial))
  have hseq := haltsWithin_runList_seq_ofDeterministic clocks source hnon hhalt post fun p _ =>
    let v := viewCfg timed.clock (p.withState (none : Option Unit))
    ((runsBetween_finishRoundClock v).extendTapes timed.clock).1
  have flags (bits) (hb : bits ∈ BitString.enumList n) :
      (finish bits).workTapePos (timed.clock 2) = ((consumed + 1 : ℕ) : ℤ) ∧
      ((finish bits).workTapeSymbols (timed.clock 3) ≠ none ↔
        (staged bits).workTapeSymbols (timed.clock 0) ≠ none ∧
          (staged bits).workTapeSymbols (timed.clock 1) ≠ none ∧ consumed + 1 < fuel) ∧
      ((finish bits).workTapeSymbols (timed.clock 4) ≠ none ↔
        (staged bits).workTapeSymbols (timed.clock 0) ≠ none ∧
          (staged bits).workTapeSymbols (timed.clock 1) = none) := by
    obtain ⟨hword', hhead'⟩ := (hframe bits hb).2 (timed.clock 2) timed.fuel
    have hc := finishRoundClockCfg_flags
      (viewCfg timed.clock ((staged bits).withState (none : Option Unit))) consumed fuel
      (hword'.trans hword) (hhead'.trans hhead)
    simpa only [finish, finishRoundClockOn, embed_workTapePos_embed, embed_workTapeSymbols_embed,
      Cfg.workTapeSymbols, viewCfg, Cfg.withState, embed_workTapes_embed] using hc
  refine ⟨staged, hseq.1, ?_, fun bits hb => (flags bits hb).1, hframe, ?_, ?_, ?_⟩
  · change (runList _ _ (Sequential.left (ofDeterministic clocks) source).tapes).Perm _
    rw [hseq.2]
    have hm := hperm.map (fun p => (post p).withState (none : Option (Q ⊕ Bool)))
    rw [List.map_map] at hm
    exact hm
  · intro bits hb
    obtain ⟨houtput, preserved⟩ := hframe bits hb
    let start := (staged bits).withState (none : Option Unit)
    refine ⟨(finishRoundClockOn_io timed.clock start).2.trans houtput, fun tape hkeep => ?_⟩
    obtain ⟨hw, hp⟩ := preserved tape hkeep
    exact ⟨fun hgo hdone => (finishRoundClockOn_workTape timed.clock start tape hgo hdone).trans hw,
      fun hfuel => (finishRoundClockOn_workTapePos timed.clock start tape hfuel).trans hp⟩
  · intro bits hb hv
    obtain ⟨he, hflag⟩ := hinvalid bits hv
    have hf := (flags bits hb).2
    rw [timed.valid, hflag] at hf
    exact ⟨he, not_not.mp (fun h => (hf.1.mp h).1 rfl),
      not_not.mp (fun h => (hf.2.mp h).1 rfl)⟩
  · intro reads bits work response row live appended nextRows
    obtain ⟨he, hflag, hstate, hr, hp⟩ := hcanon reads
    have hb : bits ∈ BitString.enumList n := BitString.mem_enumList.mpr (by simp [bits, n])
    have hf := (flags bits hb).2
    refine ⟨he, hr, hp, ?_⟩
    by_cases h : row.isSome
    · have hnext : (staged bits).workTapeSymbols (timed.clock 1) =
          (response.elim none Act.state).map (fun _ => true) := by
        rw [timed.next]
        exact hstate h
      have hv : (staged bits).workTapeSymbols (timed.clock 0) = some true := by
        rw [timed.valid]
        exact hflag.trans (ite_eq_left h)
      rw [hv, hnext] at hf
      cases hq : response.elim none Act.state <;> simpa [live, h, hq] using hf
    · have hv : (staged bits).workTapeSymbols (timed.clock 0) = none := by
        rw [timed.valid]
        exact hflag.trans (ite_eq_right h)
      rw [hv] at hf
      exact ⟨hf.1.trans ⟨fun hbad => (hbad.1 rfl).elim, fun hbad => (h hbad.1).elim⟩,
        hf.2.trans ⟨fun hbad => (hbad.1 rfl).elim, fun hbad => (h hbad.1).elim⟩⟩

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
