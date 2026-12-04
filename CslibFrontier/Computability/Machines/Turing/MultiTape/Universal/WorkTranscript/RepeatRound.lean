/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.RefreshRound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Loop
import Mathlib.Tactic.Linarith

/-!
# Repeating native work-transcript rounds

The counted controller consumes one cell of unary fuel per round. Each continuing branch restores
the same physical layout with the updated state, output prefix and transcript frontier.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib Cslib.Encoding MultiTapeCTM MultiTapeMachine MultiTapeMachine.RepeatUntilBlank

variable {K k g s f r a m o : ℕ} {input : List Bool}
variable {layout : TranscriptRoundTapes K g s f r a m o}
variable {timed : TimedRoundTapes layout}

/-- The registers needed by the repeated controller and its refresh. -/
@[expose] public def RoundRefreshTapes.roundRegisters (reset : RoundRefreshTapes timed) :
    Set (Fin K) :=
  layout.read.registers ∪ layout.advance.registers ∪ reset.localRegisters

/-- All temporary data is blank at the start of a round. -/
@[expose] public def RoundRefreshTapes.BlankScratch (reset : RoundRefreshTapes timed)
    (c : Cfg K Bool Unit input) : Prop :=
  ∀ i ∈ reset.roundRegisters, i ∉ RoundRefreshTapes.retained timed →
    c.workTapes i = tapeOfList [] ∧ c.workTapePos i = 0

/-- The physical append frontier and the semantic symbol bounds needed for replay. -/
public structure StoredRows (writer : Fin K) (d : Desc) (start : ℤ)
    (rows : List (WorkTranscriptRow d.tapes)) (c : Cfg K Bool Unit input) : Prop where
  /-- All accumulated rows are stored at the current transcript origin. -/
  transcript : RowsAt (descLen d + 2) (c.workTapes writer) start rows
  /-- The writer is parked immediately after the accumulated rows. -/
  frontier : c.workTapePos writer = entryPos (descLen d + 2) 0 (rows.length * d.tapes) start
  /-- The transcript preserves a blank prefix for the replay rewind. -/
  logBefore : ∀ z < start, c.workTapes writer z = none
  /-- Every stored read fits the reserved symbol field. -/
  readFits : ∀ i, ∀ row ∈ rows, (eSym (row.read i)).length ≤ descLen d + 2
  /-- Every stored write fits the reserved symbol field. -/
  writeFits : ∀ i, ∀ row ∈ rows, ∀ v, (row.action i).1 = some v →
    (eSym v).length ≤ descLen d + 2
  /-- Each logged observation is blank or a bit symbol. -/
  binaryReads : BinaryReads rows

/-- The buffered words needed to start a round, together with the fuel cursor and frontier. -/
public structure RoundRefreshTapes.Ready (reset : RoundRefreshTapes timed)
    (d : Desc) (q : ℕ) (saved : List Bool) (start : ℤ)
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (consumed fuel : ℕ)
    (c : Cfg K Bool Unit input) : Prop where
  /-- All temporary words for the next round are blank and parked. -/
  blank : reset.BlankScratch c
  /-- The lookup's key, width and saved observation are available. -/
  lookup : LookupAppendReady layout.read.append d q saved c
  /-- The read decoder starts with no residual data. -/
  decoder : HoldsRegisterWords layout.read.decoder c (fun _ => [])
  /-- Its split read fields also start blank. -/
  fields : HoldsRegisterWords layout.read.decoded c (fun _ => [])
  /-- The continuation's prefix and scratch satisfy its preconditions. -/
  advance : ResponseControlReady layout.advance d none prior c
  /-- The upstream scanner sees its initial words and parked heads. -/
  scanner : embed layout.read.guess
    (guessReadCfg c.inputPos (2 * d.tapes) c.state 0 []) c.workTapes c.workTapePos = c
  /-- The transcript is ready for either another append or the replay pass. -/
  stored : StoredRows (layout.read.append.writer 1) d start rows c
  /-- Fixed unary fuel, read by moving the head without erasing any of the word. -/
  fuelWord : c.workTapes (timed.clock 2) = tapeOfList (encUnary fuel)
  /-- Exactly one cell has been passed for each round already run. -/
  fuelHead : c.workTapePos (timed.clock 2) = (consumed : ℤ)

private theorem localReady {reset : RoundRefreshTapes timed}
    {d : Desc} {q : ℕ} {saved : List Bool} {start : ℤ} {rows : List (WorkTranscriptRow d.tapes)}
    {prior : List ℕ} {consumed fuel : ℕ} {c : Cfg K Bool Unit input}
    (h : reset.Ready d q saved start rows prior consumed fuel c) :
    BoundedWorkWords reset.localRegisters (roundWordLimit d) c.workTapes ∧
      (∀ i ∈ reset.localRegisters, c.workTapePos i = 0) ∧
      c.workTapes (reset.state 2) = tapeOfList [] ∧
        c.workTapes (reset.output 2) = tapeOfList [] := by
  have limit : 4 * descLen d + 3 ≤ roundWordLimit d := by
    simp only [roundWordLimit, pow_two]
    nlinarith [Nat.zero_le (descLen d)]
  have keyLength : (encUnary q).length ≤ roundWordLimit d := by
    simpa only [encUnary_apply, List.length_replicate] using h.lookup.stateBound.trans
      (show descLen d ≤ roundWordLimit d by omega)
  have prefixLength : (encList encUnary prior).length ≤ roundWordLimit d := by
    have hh := length_encList_le encUnary prior (b := descLen d) fun j hj => by
      simpa only [encUnary_apply, List.length_replicate] using h.advance.prefixBound j hj
    have hh' := Nat.mul_le_mul_right (2 * descLen d + 1) h.advance.prefixLength
    exact hh.trans (by omega)
  have ready (i) (hi : i ∈ reset.localRegisters) :
      (∃ word : List Bool, c.workTapes i = tapeOfList word ∧ word.length ≤ roundWordLimit d) ∧
        c.workTapePos i = 0 := by
    classical
    by_cases hr : i ∈ RoundRefreshTapes.retained timed
    · rcases reset.localCarry i hi hr with hs | ho
      · rw [hs, reset.stateTarget]
        exact ⟨⟨_, h.lookup.key 1 (by decide), keyLength⟩, h.lookup.keyHeads 1⟩
      · rw [ho, reset.outputTarget]
        exact ⟨⟨_, h.advance.packWords 0, prefixLength⟩, h.advance.packHeads 0⟩
    · obtain ⟨hw, hp⟩ := h.blank i (Or.inr hi) hr
      exact ⟨⟨[], hw, Nat.zero_le _⟩, hp⟩
  have hs := h.blank (reset.state 2) (Or.inr (Or.inl (Or.inl ⟨2, rfl⟩))) reset.markerTemp.1
  have ho := h.blank (reset.output 2) (Or.inr (Or.inl (Or.inr ⟨2, rfl⟩))) reset.markerTemp.2
  exact ⟨fun i hi => (ready i hi).1, fun i hi => (ready i hi).2, hs.1, ho.1⟩

private theorem storedAppend {d : Desc} {q : ℕ} {start : ℤ}
    {rows : List (WorkTranscriptRow d.tapes)} {c after : Cfg K Bool Unit input}
    (h : StoredRows (layout.read.append.writer 1) d start rows c)
    (reads : Fin d.tapes → Option Bool) :
    let k : Key :=
      ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn fun i => (reads i).map eBit⟩
    let response := lookupAction (d, k)
    let nextRows := rows ++ (rowFromResponse (fun i => (reads i).map eBit) response).toList
    RowsAt (descLen d + 2) (after.workTapes (layout.read.append.writer 1)) start nextRows →
    after.workTapePos (layout.read.append.writer 1) =
      entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start →
    (∀ z < start, after.workTapes (layout.read.append.writer 1) z =
      c.workTapes (layout.read.append.writer 1) z) →
    StoredRows (layout.read.append.writer 1) d start nextRows after := by
  intro k response nextRows hrows hlog hbefore
  refine ⟨hrows, hlog, fun z hz => (hbefore z hz).trans (h.logBefore z hz), ?_, ?_, ?_⟩
  · intro i row hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.readFits i row hr
    · obtain ⟨_, _, hread, _⟩ := rowFromResponse_some (Option.mem_toList.mp hr)
      rw [hread]
      exact length_eSym_le ((getD_map_eBit_le (reads i)).trans (Nat.le_add_left _ _))
  · intro i row hr v hv
    rcases List.mem_append.mp hr with hr | hr
    · exact h.writeFits i row hr v hv
    · exact rowFromLookup_write_fits d k _ row (Option.mem_toList.mp hr) i v hv
  · intro row hr i
    rcases List.mem_append.mp hr with hr | hr
    · exact h.binaryReads row hr i
    · obtain ⟨_, _, hread, _⟩ := rowFromResponse_some (Option.mem_toList.mp hr)
      exact ⟨reads i, congrFun hread.symm i⟩

private theorem nextReady {reset : RoundRefreshTapes timed}
    (hscratch : ∀ i, i ∈ reset.scratch ↔
      ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed)
    {d : Desc} {q : ℕ} {saved : List Bool} {start : ℤ} {rows : List (WorkTranscriptRow d.tapes)}
    {prior : List ℕ} {consumed fuel : ℕ} {c : Cfg K Bool Unit input}
    (h : reset.Ready d q saved start rows prior consumed fuel c)
    (reads : Fin d.tapes → Option Bool) :
    let k : Key :=
      ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn fun i => (reads i).map eBit⟩
    let response := lookupAction (d, k)
    let nextState := response.elim none Act.state
    let nextPrior := (prior ++ (response.elim none Act.output).toList).take 2
    let nextRows := rows ++ (rowFromResponse (fun i => (reads i).map eBit) response).toList
    let after := reset.continuingCfg timed c d q reads start rows prior
    RowsAt (descLen d + 2) (after.workTapes (layout.read.append.writer 1)) start nextRows →
    after.workTapePos (layout.read.append.writer 1) =
      entryPos (descLen d + 2) 0 (nextRows.length * d.tapes) start →
    (∀ z < start, after.workTapes (layout.read.append.writer 1) z =
      c.workTapes (layout.read.append.writer 1) z) →
    after.workTapePos (timed.clock 2) = ((consumed + 1 : ℕ) : ℤ) →
    reset.Ready d (nextState.getD 0) (peekWord (inputSymbolAt input c.inputPos))
      start nextRows nextPrior (consumed + 1) fuel after := by
  intro k response nextState nextPrior nextRows after hrows hlog hbefore hfuel
  have blank : reset.BlankScratch after := by
    intro i hi hn
    obtain ⟨hw, hh⟩ := h.blank i hi hn
    exact reset.refreshedCfg_blank timed hscratch c d q reads start rows prior i hn hw hh
  have look := reset.continuingCfg_lookupReady timed hscratch c d q reads start rows prior saved
    h.lookup fun i hi hn =>
      h.blank i (Or.inl (Or.inl (Or.inr
        (layout.read.append.blankRegisters_subset_registers hi)))) hn
  have ha := reset.continuingCfg_advanceReady timed hscratch c d q reads start rows prior
    h.advance.prefixBound (h.advance.packHeads 0)
    (fun i hi hn => h.blank i (Or.inl (Or.inr hi)) hn)
  obtain ⟨hd, hf⟩ := reset.continuingCfg_decoderReady timed hscratch c d q reads start rows prior
    (fun i hi hn => h.blank i (Or.inl (Or.inl hi)) hn)
  exact ⟨blank, look, hd, hf, ha,
    reset.refreshedCfg_guessReady timed hscratch c d q reads start rows prior,
    storedAppend (layout := layout) (q := q) h.stored reads hrows hlog hbefore,
    (reset.continuingCfg_fuelWord timed c d q reads start rows prior).trans h.fuelWord, hfuel⟩

private theorem continuingInputPos (reset : RoundRefreshTapes timed)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) :
    let work := fun i => (reads i).map eBit
    let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn work⟩)
    (reset.continuingCfg timed c d q reads start rows prior).inputPos =
      moveInputPos c.inputPos (response.elim 0 Act.inputTape) := by
  intro work response
  let decoded := decodedReadCfg layout.read.guess layout.read.decoded c
    (2 * d.tapes) (tagCells (List.ofFn reads))
  let appended := lookupAppendCfg layout.read.append decoded d q work start rows
  let advanced :=
    (advanceControlCfg layout.advance appended response prior).withState (none : Option Unit)
  change (finishRoundClockOn timed.clock advanced).inputPos = _
  rw [(finishRoundClockOn_io timed.clock advanced).1]
  change moveInputPos appended.inputPos (response.elim 0 Act.inputTape) = _
  rw [show appended.inputPos = decoded.inputPos from lookupAppendCfg_inputPos ..]
  rfl

private theorem preparedRound {reset : RoundRefreshTapes timed} {Q : Type}
    {body : MultiTapeCTM K Bool Q} {clock : Desc → ℕ}
    (executes : reset.Executes body clock)
    (hscratch : ∀ i, i ∈ reset.scratch ↔
      ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed)
    {d : Desc} {q : ℕ} {saved : List Bool} {start : ℤ} {rows : List (WorkTranscriptRow d.tapes)}
    {prior : List ℕ} {consumed fuel : ℕ} {c : Cfg K Bool Unit input}
    (ready : reset.Ready d q saved start rows prior consumed fuel c) :
    ∃ finish : List Bool → Cfg K Bool Unit input,
      body.HaltsWithin (clock d) (c.withState (some body.initial)) ∧
      (body.runList (clock d) (c.withState (some body.initial))).Perm
        ((BitString.enumList (2 * d.tapes)).map fun bits => (finish bits).withState none) ∧
      (∀ bits ∈ BitString.enumList (2 * d.tapes), (finish bits).state = none ∧
        (finish bits).output = [] ∧ ∀ tape, layout.Preserves tape → tape ∉ reset.localRegisters →
          tape ∉ Set.range timed.clock →
          (finish bits).workTapes tape = c.workTapes tape ∧
            (finish bits).workTapePos tape = c.workTapePos tape) ∧
      (∀ bits ∈ BitString.enumList (2 * d.tapes), (encodeReadWord bits).getLast? ≠ some true →
        (finish bits).workTapeSymbols (timed.clock 3) = none ∧
        (finish bits).workTapeSymbols (timed.clock 4) = none) ∧
      (∀ reads : Fin d.tapes → Option Bool,
        let bits := tagCells (List.ofFn reads)
        let work := fun i => (reads i).map eBit
        let response := lookupAction (d, ⟨q, (inputSymbolAt input c.inputPos).map eBit,
          List.ofFn work⟩)
        let row := rowFromResponse work response
        let nextState := response.elim none Act.state
        let nextPrior := (prior ++ (response.elim none Act.output).toList).take 2
        let nextRows := rows ++ row.toList
        let go := row.isSome ∧ nextState.isSome ∧ consumed + 1 < fuel
        let done := row.isSome ∧ ¬ nextState.isSome
        let out := finish bits
        ((out.workTapeSymbols (timed.clock 3) ≠ none) ↔ go) ∧
        ((out.workTapeSymbols (timed.clock 4) ≠ none) ↔ done) ∧
        StoredRows (layout.read.append.writer 1) d start nextRows out ∧
        (go → reset.Ready d (nextState.getD 0) (peekWord (inputSymbolAt input c.inputPos))
          start nextRows nextPrior (consumed + 1) fuel out ∧
          out.inputPos = moveInputPos c.inputPos (response.elim 0 Act.inputTape)) ∧
        (done → out.workTapes (reset.output 1) = tapeOfList (encList encUnary nextPrior) ∧
          out.workTapePos (reset.output 1) = 0)) := by
  obtain ⟨hb, hp, hs, ho⟩ := localReady ready
  obtain ⟨staged, actual, hhalt, hperm, hfuel, hsilent, hframe, hbad, hgood⟩ :=
    executes c d q saved start rows prior consumed fuel ready.lookup ready.decoder ready.fields
      ready.stored.transcript ready.stored.frontier ready.advance ready.fuelWord ready.fuelHead
      hb hp hs ho
  let before := embed layout.read.guess
    (guessReadCfg c.inputPos (2 * d.tapes) (some ()) 0 []) c.workTapes c.workTapePos
  have eqStart : before.withState (some body.initial) = c.withState (some body.initial) := by
    have hh := congrArg (fun cfg : Cfg K Bool Unit input => cfg.withState (some body.initial))
      ready.scanner
    simpa only [before, Cfg.withState, embed, guessReadCfg] using hh
  change body.HaltsWithin (clock d) (before.withState (some body.initial)) at hhalt
  change (body.runList (clock d) (before.withState (some body.initial))).Perm _ at hperm
  rw [eqStart] at hhalt hperm
  refine ⟨fun bits => (actual bits).withState (none : Option Unit), hhalt, hperm,
    fun bits hb => ⟨rfl, hsilent bits hb, hframe bits hb⟩,
    fun bits hb htag => (hbad bits hb htag).2.2, ?_⟩
  intro reads bits work response row nextState nextPrior nextRows go done out
  obtain ⟨hstaged, hrows, hfront, hbefore, hgo, hdone, hfinish, houtput⟩ := hgood reads
  refine ⟨hgo, hdone, storedAppend (layout := layout) (q := q) ready.stored reads
    hrows hfront hbefore, ?_, fun h => houtput h.1 h.2⟩
  intro cont
  change (staged bits = if row.isSome then _ else _) at hstaged
  rw [ite_eq_left cont.1] at hstaged
  change actual bits = if go then _ else _ at hfinish
  rw [ite_eq_left cont] at hfinish
  change actual bits = reset.refreshedCfg
    (finishRoundClockOn timed.clock ((staged bits).withState (none : Option Unit)))
    nextState (encList encUnary nextPrior) at hfinish
  rw [hstaged] at hfinish
  have hfinal : actual bits = reset.continuingCfg timed c d q reads start rows prior := hfinish
  have hstate : (reset.continuingCfg timed c d q reads start rows prior).state = none :=
    finishRoundClockOn_state _ _
  have hresult : out = reset.continuingCfg timed c d q reads start rows prior := by
    dsimp only [out]
    rw [hfinal]
    exact Cfg.ext hstate.symm rfl rfl rfl rfl
  have hbits : bits ∈ BitString.enumList (2 * d.tapes) :=
    BitString.mem_enumList.mpr (by simp [bits])
  have hfp := hfuel bits hbits
  rw [hfinal] at hrows hfront hbefore hfp
  rw [hresult]
  exact ⟨nextReady hscratch ready reads hrows hfront hbefore hfp,
    continuingInputPos reset c d q reads start rows prior⟩

private theorem inputSymbol_bits (p : Fin (input.length + 2)) :
    inputSymbol (input.map eBit) p.val = (inputSymbolAt input p).map eBit := by
  by_cases hz : p.val = 0 <;>
    simp [inputSymbol, inputSymbolAt, hz, List.head?_drop]

private theorem checkControl_cons_lookup (d : Desc) (q : ℕ) (p : Fin (input.length + 2))
    (reads : Fin d.tapes → Option Bool) (row : WorkTranscriptRow d.tapes)
    (tail : List (WorkTranscriptRow d.tapes)) :
    let work := fun i => (reads i).map eBit
    let response := lookupAction (d, ⟨q, (inputSymbolAt input p).map eBit, List.ofFn work⟩)
    rowFromResponse work response = some row →
    let m := response.elim 0 Act.inputTape
    checkControl d (input.map eBit) (some q) p.val (row :: tail) =
      (checkControl d (input.map eBit) (response.elim none Act.state)
        (moveInputPos p m).val tail).map
        (fun out => (response.elim none Act.output).toList ++ out) := by
  intro work response hrow m
  obtain ⟨act, found, hr, ha⟩ := rowFromResponse_some hrow
  have found' := found
  change lookupAction (d, ⟨q, (inputSymbolAt input p).map eBit, List.ofFn work⟩) = _ at found'
  obtain ⟨entry, hentry, hact⟩ := Option.map_eq_some_iff.mp found'
  let p' : Fin ((input.map eBit).length + 2) := Fin.cast (by simp) p
  have hm := moveInput_val (x := input.map eBit) p' act.inputTape
  have he (m : SignType) : (moveInputPos p' m).val = (moveInputPos p m).val := by
    exact_mod_cast (show ((moveInputPos p' m).val : ℤ) = ↑(moveInputPos p m).val by
      simp only [val_moveInputPos_eq, List.length_map, p', Fin.val_cast])
  have hv : moveInput p.val (inputSymbol (input.map eBit) p.val) act.inputTape =
      (moveInputPos p act.inputTape).val := hm.trans (he _)
  have he' : d.table.find? (·.1 =
      ⟨q, inputSymbol (input.map eBit) p.val, List.ofFn row.read⟩) = some entry := by
    rw [hr, inputSymbol_bits]
    exact hentry
  have haction : entry.2.workTapes = List.ofFn row.action := by
    rw [show entry.2 = act from hact, ha]
  dsimp only [m]
  rw [found]
  simp only [checkControl, Option.bind_eq_bind, Option.bind_some, he', haction, ↓reduceIte]
  change ((checkControl d (input.map eBit) entry.2.state
    (moveInput p.val (inputSymbol (input.map eBit) p.val) entry.2.inputTape) tail).bind
    (fun out => some (entry.2.output.toList ++ out))) = _
  rw [show entry.2 = act from hact, hv, Option.map_eq_bind]
  rfl

private theorem extendOutputPrefix (xs ys : List ℕ) :
    ((xs.take 2) ++ ys).take 2 = (xs ++ ys).take 2 := by
  by_cases h : 2 ≤ xs.length
  · have hlen : (xs.take 2).length = 2 := by simp [Nat.min_eq_left h]
    rw [List.take_append_of_le_length hlen.ge, List.take_take, Nat.min_self,
      List.take_append_of_le_length h]
  · rw [List.take_of_length_le (by omega : xs.length ≤ 2)]

private def AcceptedSuffix (d : Desc) (state : Option ℕ) (p : Fin (input.length + 2))
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (fuel : ℕ) : Prop :=
  ∃ (suffix : List (WorkTranscriptRow d.tapes)) (out : List ℕ),
    suffix.length ≤ fuel ∧ BinaryReads suffix ∧
    checkControl d (input.map eBit) state p.val suffix = some out ∧
    (∀ i, checkTape i Tape.blank (rows ++ suffix) = true) ∧
    (prior ++ out).take 2 = [eBit true]

private def responseForReads (d : Desc) (q : ℕ) (p : Fin (input.length + 2))
    (reads : Fin d.tapes → Option Bool) : Option Act :=
  lookupAction (d, ⟨q, (inputSymbolAt input p).map eBit, List.ofFn fun i => (reads i).map eBit⟩)

private def AcceptsAfterRead (d : Desc) (q : ℕ) (p : Fin (input.length + 2))
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (fuel : ℕ)
    (reads : Fin d.tapes → Option Bool) : Prop :=
  let response := responseForReads d q p reads
  ∃ row, rowFromResponse (fun i => (reads i).map eBit) response = some row ∧
    AcceptedSuffix d (response.elim none Act.state)
      (moveInputPos p (response.elim 0 Act.inputTape)) (rows ++ [row])
      ((prior ++ (response.elim none Act.output).toList).take 2) fuel

private theorem acceptedSuffix_halt (d : Desc) (p : Fin (input.length + 2))
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (fuel : ℕ) :
    AcceptedSuffix d none p rows prior fuel ↔
      (∀ i, checkTape i Tape.blank rows = true) ∧ prior.take 2 = [eBit true] := by
  constructor
  · rintro ⟨_ | ⟨row, tail⟩, out, _, _, hctrl, htapes, hword⟩
    · have hnil : [] = out := Option.some.inj hctrl
      subst out
      simpa using And.intro htapes hword
    · simp [checkControl, Option.bind_eq_bind] at hctrl
  · rintro ⟨htapes, hword⟩
    exact ⟨[], [], by simp, by simp [BinaryReads], rfl,
      by simpa using htapes, by simpa using hword⟩

private theorem acceptedSuffix_zero (d : Desc) (q : ℕ) (p : Fin (input.length + 2))
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) :
    ¬ AcceptedSuffix d (some q) p rows prior 0 := by
  rintro ⟨suffix, out, hlen, _, hctrl, _⟩
  have hn : suffix = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
  simp [hn, checkControl] at hctrl

private theorem rowFromResponse_eq_some {reads : Fin k → Option ℕ}
    (act : Act) (row : WorkTranscriptRow k) (hr : row.read = reads)
    (ha : act.workTapes = List.ofFn row.action) :
    rowFromResponse reads (some act) = some row := by
  simp only [rowFromResponse, Option.bind_some, ha, List.length_ofFn, ↓reduceDIte]
  cases row
  simp_all

private theorem acceptedSuffix_step (d : Desc) (q : ℕ) (p : Fin (input.length + 2))
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (n : ℕ) :
    AcceptedSuffix d (some q) p rows prior (n + 1) ↔
      ∃ reads, AcceptsAfterRead d q p rows prior n reads := by
  constructor
  · rintro ⟨_ | ⟨row, tail⟩, out, hlen, binary, hctrl, htape, hpref⟩
    · simp [checkControl] at hctrl
    obtain ⟨q', hq, entry, he, ha, _, _, _⟩ := checkControl_cons hctrl
    obtain rfl := Option.some.inj hq
    have hb (i : Fin d.tapes) := binary row (List.mem_cons_self ..) i
    choose reads hreads using hb
    have hread : row.read = fun i => (reads i).map eBit := funext fun i => (hreads i).symm
    have hresponse : responseForReads d q p reads = some entry.2 := by
      unfold responseForReads lookupAction
      rw [← inputSymbol_bits, ← hread, he]
      rfl
    have hr : rowFromResponse (fun i => (reads i).map eBit) (responseForReads d q p reads) =
        some row := hresponse ▸ rowFromResponse_eq_some entry.2 row hread ha
    have move := checkControl_cons_lookup d q p reads row tail hr
    rw [hctrl] at move
    obtain ⟨remaining, hrem, hout⟩ := Option.map_eq_some_iff.mp move.symm
    refine ⟨reads, row, hr, tail, remaining, Nat.le_of_succ_le_succ hlen,
      fun r hm => binary r (List.mem_cons_of_mem _ hm), hrem, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using htape
    · rw [extendOutputPrefix, List.append_assoc]
      change (prior ++ (((lookupAction (d, ⟨q, (inputSymbolAt input p).map eBit,
        List.ofFn fun i => (reads i).map eBit⟩)).elim none Act.output).toList ++
          remaining)).take 2 = [eBit true]
      rw [hout]
      exact hpref
  · rintro ⟨reads, row, hrow, tail, out, hlen, hbinary, hctrl, htapes, hword⟩
    let response := responseForReads d q p reads
    refine ⟨row :: tail, (response.elim none Act.output).toList ++ out, Nat.succ_le_succ hlen,
      ?_, ?_, ?_, ?_⟩
    · obtain ⟨_, _, hread, _⟩ := rowFromResponse_some hrow
      intro r hm i
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨reads i, congrFun hread.symm i⟩
      · exact hbinary r hm i
    · rw [checkControl_cons_lookup d q p reads row tail hrow]
      change Option.map (fun xs => (response.elim none Act.output).toList ++ xs)
        (checkControl d (input.map eBit) (response.elim none Act.state)
          (moveInputPos p (response.elim 0 Act.inputTape)).val tail) = _
      rw [hctrl]
      rfl
    · simpa only [List.append_assoc, List.singleton_append] using htapes
    · rw [extendOutputPrefix, List.append_assoc] at hword
      exact hword

private theorem read_eq_of_checks (i : Fin k) (tape : Tape)
    (rows : List (WorkTranscriptRow k)) {a b : WorkTranscriptRow k}
    {as bs : List (WorkTranscriptRow k)}
    (ha : checkTape i tape (rows ++ a :: as) = true)
    (hb : checkTape i tape (rows ++ b :: bs) = true) : a.read i = b.read i := by
  induction rows generalizing tape with
  | nil =>
    simp only [List.nil_append, checkTape, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    exact ha.1.trans hb.1.symm
  | cons row rest ih =>
    simp only [List.cons_append, checkTape, Bool.and_eq_true] at ha hb
    exact ih _ ha.2 hb.2

private theorem acceptsAfterRead_unique (d : Desc) (q : ℕ) (p : Fin (input.length + 2))
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (fuel : ℕ)
    {reads other : Fin d.tapes → Option Bool}
    (h : AcceptsAfterRead d q p rows prior fuel reads)
    (h' : AcceptsAfterRead d q p rows prior fuel other) : reads = other := by
  obtain ⟨row, hr, _, _, _, _, _, htapes, _⟩ := h
  obtain ⟨row', hr', _, _, _, _, _, htapes', _⟩ := h'
  obtain ⟨_, _, hread, _⟩ := rowFromResponse_some hr
  obtain ⟨_, _, hread', _⟩ := rowFromResponse_some hr'
  funext i
  apply Option.map_injective eBit.injective
  rw [← congrFun hread i, ← congrFun hread' i]
  exact read_eq_of_checks i Tape.blank rows
    (by simpa only [List.append_assoc, List.singleton_append] using htapes i)
    (by simpa only [List.append_assoc, List.singleton_append] using htapes' i)

private theorem rawGuess_sum (w : ℕ) (cost : List Bool → ℕ)
    (accepts : (Fin w → Option Bool) → Prop) [DecidablePred accepts]
    (reject : ∀ bits ∈ BitString.enumList (2 * w),
      (encodeReadWord bits).getLast? ≠ some true → cost bits = 0)
    (canonical : ∀ reads, cost (tagCells (List.ofFn reads)) = if accepts reads then 1 else 0)
    (unique : ∀ {reads other}, accepts reads → accepts other → reads = other) :
    ((BitString.enumList (2 * w)).map cost).sum = if ∃ reads, accepts reads then 1 else 0 := by
  classical
  let raw := BitString.enumList (2 * w)
  let yes (bits : List Bool) := decide (cost bits = 1)
  have sumCount (xs : List (List Bool))
      (h : ∀ bits ∈ xs, cost bits = 0 ∨ cost bits = 1) :
      (xs.map cost).sum = xs.countP yes := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.countP_cons, ih (fun y hy => h y (by simp [hy]))]
      rcases h x (List.mem_cons_self ..) with hx | hx <;> simp [yes, hx, Nat.add_comm]
  have count : (raw.map cost).sum = raw.countP yes := by
    apply sumCount
    intro bits hm
    by_cases h : (encodeReadWord bits).getLast? = some true
    · obtain ⟨reads, rfl⟩ :=
        (encodeReadWord_valid_iff_vector (BitString.length_of_mem_enumList hm)).mp h
      rw [canonical]
      split <;> simp
    · exact Or.inl (reject bits hm h)
  rw [count]
  have restrict : raw.countP yes = raw.countP (fun bits =>
      decide ((encodeReadWord bits).getLast? = some true) && yes bits) := by
    apply List.countP_congr
    intro bits hm
    by_cases h : (encodeReadWord bits).getLast? = some true
    · simp [h]
    · simp [yes, reject bits hm h, h]
  rw [restrict, countP_validReadWords]
  have canonBool (reads : Fin w → Option Bool) :
      yes (tagCells (List.ofFn reads)) = decide (accepts reads) := by
    by_cases h : accepts reads <;> simp [yes, canonical, h]
  simp only [canonBool, decide_eq_true_eq]
  by_cases hex : ∃ reads, accepts reads
  · obtain ⟨reads, ha⟩ := hex
    have hs : (Finset.univ.filter accepts) = {reads} := by
      ext other
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => unique h ha, fun he => he.symm ▸ ha⟩
    rw [hs, Finset.card_singleton, ite_eq_left ⟨reads, ha⟩]
  · have hs : (Finset.univ.filter accepts) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hm
      exact hex ⟨r, (Finset.mem_filter.mp hm).2⟩
    rw [hs, Finset.card_empty, ite_eq_right hex]

/-- Every reserved tape still has its original word and head position, and the
writer has emitted no external symbols. -/
@[expose] public def RoundRefreshTapes.PreservesAux (reset : RoundRefreshTapes timed)
    (initial current : Cfg K Bool Unit input) : Prop :=
  current.output = [] ∧
  ∀ tape, layout.Preserves tape → tape ∉ reset.localRegisters → tape ∉ Set.range timed.clock →
    current.workTapes tape = initial.workTapes tape ∧
      current.workTapePos tape = initial.workTapePos tape

/-- Acceptance occurs once when the stored writer state has an accepting suffix.
The verdict is a deterministic check of the completion flag, tape replay, and output. -/
private theorem countP_preparedRounds {reset : RoundRefreshTapes timed} {Q : Type}
    {body : MultiTapeCTM K Bool Q} {clock : Desc → ℕ}
    (executes : reset.Executes body clock)
    (hscratch : ∀ i, i ∈ reset.scratch ↔
      ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed)
    (initial : Cfg K Bool Unit input) (d : Desc) (start : ℤ) (fuel : ℕ)
    (verdict : Cfg K Bool Unit input → Bool)
    (reject : ∀ out, reset.PreservesAux initial out →
      out.workTapeSymbols (timed.clock 4) = none → verdict out = false)
    (compare : ∀ out rows prefixWord, reset.PreservesAux initial out →
      out.workTapeSymbols (timed.clock 4) ≠ none → rows.length ≤ fuel →
      StoredRows (layout.read.append.writer 1) d start rows out →
      out.workTapes (reset.output 1) = tapeOfList (encList encUnary prefixWord) →
      out.workTapePos (reset.output 1) = 0 →
      (verdict out = true ↔ (∀ i, checkTape i Tape.blank rows = true) ∧ prefixWord = [eBit true]))
    (n : ℕ) (c : Cfg K Bool Unit input) (q : ℕ) (saved : List Bool)
    (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ) (consumed : ℕ)
    (remaining : consumed + n = fuel) (hlen : rows.length ≤ consumed)
    (ready : reset.Ready d q saved start rows prior consumed fuel c)
    (frame : reset.PreservesAux initial c)
    (live : c.workTapeSymbols (timed.clock 3) ≠ none)
    (doneBlank : c.workTapeSymbols (timed.clock 4) = none) :
    (runRounds (timed.clock 3) body (clock d) n c).countP verdict =
      @ite ℕ (AcceptedSuffix d (some q) c.inputPos rows prior n)
        (Classical.propDecidable _) 1 0 := by
  classical
  let goTape := timed.clock 3
  let doneTape := timed.clock 4
  let run : ℕ → Cfg K Bool Unit input → List (Cfg K Bool Unit input) :=
    runRounds goTape body (clock d)
  have frozen {p : Cfg K Bool Unit input} (hg : p.workTapeSymbols goTape = none) (m : ℕ) :
      run m p = [p] := by
    cases m <;> simp [run, runRounds, hg]
  induction n generalizing c q saved rows prior consumed with
  | zero =>
    simp [runRounds, reject c frame doneBlank, acceptedSuffix_zero]
  | succ n ih =>
    obtain ⟨finish, _, hperm, hframe, hbad, hgood⟩ := preparedRound executes hscratch ready
    let cost (bits : List Bool) := (run n (finish bits)).countP verdict
    let viable (reads : Fin d.tapes → Option Bool) :=
      AcceptsAfterRead d q c.inputPos rows prior n reads
    have aux (bits : List Bool) (hb : bits ∈ BitString.enumList (2 * d.tapes)) :
        reset.PreservesAux initial (finish bits) := by
      refine ⟨(hframe bits hb).2.1, ?_⟩
      intro tape hpreserve hlocal hclock
      obtain ⟨hw, hh⟩ := (hframe bits hb).2.2 tape hpreserve hlocal hclock
      obtain ⟨hw', hh'⟩ := frame.2 tape hpreserve hlocal hclock
      exact ⟨hw.trans hw', hh.trans hh'⟩
    have rejected (bits : List Bool) (hb : bits ∈ BitString.enumList (2 * d.tapes))
        (hg : (finish bits).workTapeSymbols goTape = none)
        (hd : (finish bits).workTapeSymbols doneTape = none) : cost bits = 0 := by
      simp [cost, frozen hg, reject _ (aux bits hb) hd]
    have bad (bits : List Bool) (hb : bits ∈ BitString.enumList (2 * d.tapes))
        (hv : (encodeReadWord bits).getLast? ≠ some true) : cost bits = 0 :=
      rejected bits hb (hbad bits hb hv).1 (hbad bits hb hv).2
    have canonical (reads : Fin d.tapes → Option Bool) :
        cost (tagCells (List.ofFn reads)) = if viable reads then 1 else 0 := by
      let bits := tagCells (List.ofFn reads)
      let response := responseForReads d q c.inputPos reads
      let row := rowFromResponse (fun i => (reads i).map eBit) response
      let next := response.elim none Act.state
      let pref := (prior ++ (response.elim none Act.output).toList).take 2
      let pos := moveInputPos c.inputPos (response.elim 0 Act.inputTape)
      have hb : bits ∈ BitString.enumList (2 * d.tapes) :=
        BitString.mem_enumList.mpr (by simp [bits])
      obtain ⟨hg, hd, hstored, hnext, hword⟩ := hgood reads
      change ((finish bits).workTapeSymbols goTape ≠ none ↔
        row.isSome ∧ next.isSome ∧ consumed + 1 < fuel) at hg
      change ((finish bits).workTapeSymbols doneTape ≠ none ↔
        row.isSome ∧ ¬ next.isSome) at hd
      change StoredRows (layout.read.append.writer 1) d start (rows ++ row.toList)
        (finish bits) at hstored
      cases hrow : row with
      | none =>
        have hg' := not_not.mp fun h => by simpa [hrow] using (hg.mp h).1
        have hd' := not_not.mp fun h => by simpa [hrow] using (hd.mp h).1
        have hno : ¬ viable reads := by
          change ¬ ∃ r, row = some r ∧ _
          simp [hrow]
        rw [ite_eq_right hno]
        exact rejected bits hb hg' hd'
      | some r =>
        have hs : row.isSome := by simp [hrow]
        have hQ : viable reads ↔ AcceptedSuffix d next pos (rows ++ [r]) pref n := by
          change (∃ row', row = some row' ∧ _) ↔ _
          constructor
          · rintro ⟨r', he, hh⟩
            rw [hrow] at he
            obtain rfl := Option.some.inj he
            exact hh
          · exact fun h => ⟨r, hrow, h⟩
        have hlen' : (rows ++ [r]).length ≤ consumed + 1 := by
          simpa using Nat.succ_le_succ hlen
        rw [hrow] at hstored
        by_cases running : next.isSome
        · have hd' := not_not.mp fun h => (hd.mp h).2 running
          by_cases enough : consumed + 1 < fuel
          · have go : row.isSome ∧ next.isSome ∧ consumed + 1 < fuel :=
              ⟨hs, running, enough⟩
            obtain ⟨ready', hpos⟩ := hnext go
            change reset.Ready d (next.getD 0) _ start (rows ++ row.toList) pref
              (consumed + 1) fuel (finish bits) at ready'
            change (finish bits).inputPos = pos at hpos
            rw [hrow] at ready'
            have he := ih (finish bits) (next.getD 0) _ (rows ++ [r]) pref (consumed + 1)
              (by omega) hlen' ready' (aux bits hb) (hg.mpr go) hd'
            have hst : some (next.getD 0) = next :=
              Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp running) 0
            change (runRounds (timed.clock 3) body (clock d) n (finish bits)).countP verdict = _
            rw [he, hpos, hst]
            simp only [hQ]
          · have hg' := not_not.mp fun h => enough (hg.mp h).2.2
            have hz : n = 0 := by omega
            have hst : some (next.getD 0) = next :=
              Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp running) 0
            have hno : ¬ viable reads := fun h =>
              acceptedSuffix_zero d (next.getD 0) pos (rows ++ [r]) pref
                (by simpa only [hz, hst] using hQ.mp h)
            rw [ite_eq_right hno]
            exact rejected bits hb hg' hd'
        · have hg' := not_not.mp fun h => running (hg.mp h).2.1
          have hd' := hd.mpr ⟨hs, running⟩
          have hn : next = none := Option.not_isSome_iff_eq_none.mp running
          obtain ⟨hw, hp⟩ := hword ⟨hs, running⟩
          have out := compare (finish bits) (rows ++ [r]) pref (aux bits hb) hd'
            (hlen'.trans (by omega)) hstored hw hp
          have exactRead : viable reads ↔ verdict (finish bits) = true := by
            rw [hQ, hn, acceptedSuffix_halt, out]
            simp only [pref, List.take_take, Nat.min_self]
          change (run n (finish bits)).countP verdict = _
          rw [frozen hg', List.countP_singleton]
          simp [exactRead]
    have countSum : (run (n + 1) c).countP verdict =
        ((BitString.enumList (2 * d.tapes)).map cost).sum := by
      change (runRounds goTape body (clock d) (n + 1) c).countP verdict = _
      rw [runRounds, ite_eq_right live, List.countP_flatMap]
      let f (out : Cfg K Bool Q input) :=
        (run n (out.withState (none : Option Unit))).countP verdict
      change ((body.runList (clock d) (c.withState (some body.initial))).map f).sum = _
      rw [(hperm.map f).sum_eq, List.map_map]
      congr 1
      apply List.map_congr_left
      intro bits hb
      have he : (((finish bits).withState (none : Option Q)).withState
          (none : Option Unit)) = finish bits := Cfg.ext (hframe bits hb).1.symm rfl rfl rfl rfl
      simp only [Function.comp_apply, f, he, cost]
    change (run (n + 1) c).countP verdict = _
    rw [countSum, rawGuess_sum d.tapes cost viable bad canonical
      (acceptsAfterRead_unique d q c.inputPos rows prior n)]
    simp only [acceptedSuffix_step, viable]

/-- For a prepared initial state, counting the guarded writer endpoints with a
correct replay verdict returns exactly the Boolean value of transcript acceptance. -/
public theorem countP_runRounds_transcript {reset : RoundRefreshTapes timed} {Q : Type}
    {body : MultiTapeCTM K Bool Q} {clock : Desc → ℕ}
    (executes : reset.Executes body clock)
    (hscratch : ∀ i, i ∈ reset.scratch ↔
      ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed)
    (c : Cfg K Bool Unit input) (d : Desc) (start : ℤ) (fuel : ℕ) (saved : List Bool)
    (ready : reset.Ready d d.q₀ saved start [] [] 0 fuel c) (head : c.inputPos.val = 1)
    (live : c.workTapeSymbols (timed.clock 3) ≠ none)
    (doneBlank : c.workTapeSymbols (timed.clock 4) = none)
    (verdict : Cfg K Bool Unit input → Bool)
    (reject : ∀ out, reset.PreservesAux c out →
      out.workTapeSymbols (timed.clock 4) = none → verdict out = false)
    (compare : ∀ out rows prefixWord, reset.PreservesAux c out →
      out.workTapeSymbols (timed.clock 4) ≠ none → rows.length ≤ fuel →
      StoredRows (layout.read.append.writer 1) d start rows out →
      out.workTapes (reset.output 1) = tapeOfList (encList encUnary prefixWord) →
      out.workTapePos (reset.output 1) = 0 →
      (verdict out = true ↔ (∀ i, checkTape i Tape.blank rows = true) ∧ prefixWord = [eBit true])) :
    (runRounds (timed.clock 3) body (clock d) fuel c).countP verdict =
      @ite ℕ (AcceptsBinaryTranscript d input fuel) (Classical.propDecidable _) 1 0 := by
  classical
  have silent : c.output = [] := (congrArg Cfg.output ready.scanner).symm
  have frame : reset.PreservesAux c c := ⟨silent, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  have he := countP_preparedRounds executes hscratch c d start fuel verdict reject compare
    fuel c d.q₀ saved [] [] 0 (Nat.zero_add _) (by simp) ready frame live doneBlank
  rw [he]
  have spec : AcceptedSuffix d (some d.q₀) c.inputPos [] [] fuel ↔
      AcceptsBinaryTranscript d input fuel := by
    constructor
    · rintro ⟨rows, out, hlen, hb, hc, hcheck, hprefix⟩
      simp only [List.nil_append] at hcheck hprefix
      have ho : out = [eBit true] := by
        cases out with
        | nil => simp at hprefix
        | cons a rest => cases rest <;> simp_all
      exact ⟨rows, hlen, hb, by simpa [check, hcheck, ← head, ho] using hc⟩
    · rintro ⟨rows, hlen, hb, hc⟩
      unfold check at hc
      split at hc
      · exact ⟨rows, [eBit true], hlen, hb, head.symm ▸ hc, by simpa, by simp⟩
      · contradiction
  simp only [spec]

/-- The guarded native loop runs at most one round per remaining fuel cell.
Its clock is linear in that fuel, with a description-polynomial coefficient.
Each completed branch stores the rows accepted by the control check and the first two
output symbols for that run, including any prefix supplied at the start. -/
public theorem exists_repeatingTranscript :
    ∃ (g s f r a m o : ℕ), ∀ {K : ℕ} (layout : TranscriptRoundTapes K g s f r a m o)
      (timed : TimedRoundTapes layout) (reset : RoundRefreshTapes timed)
      (_hscratch : ∀ i, i ∈ reset.scratch ↔
        ¬ layout.Preserves i ∧ i ∉ RoundRefreshTapes.retained timed),
      ∃ (State : Type) (_ : Finite State) (body : MultiTapeCTM K Bool State)
        (clock : Desc → ℕ) (bound : ℕ → ℕ), body.Nonblocking ∧ PolynomiallyBounded bound ∧
        (∀ d, clock d ≤ bound (descLen d)) ∧ reset.Executes body clock ∧
        ∀ {input : List Bool} (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ)
          (saved : List Bool) (start : ℤ) (rows : List (WorkTranscriptRow d.tapes))
          (prior : List ℕ) (consumed fuel : ℕ),
          reset.Ready d q saved start rows prior consumed fuel c → consumed < fuel →
          c.workTapeSymbols (timed.clock 4) = none →
          let flag := timed.clock 3
          let tm := startAtCheck flag body
          let cap := (fuel - consumed) * (clock d + 1) + 1
          HaltsWithin tm cap (c.withState (some tm.initial)) ∧
            runList tm cap (c.withState (some tm.initial)) =
              (runRounds flag body (clock d) (fuel - consumed) c).map
                (fun c' => c'.withState none) ∧
            ∀ out ∈ runList tm cap (c.withState (some tm.initial)),
              out.workTapeSymbols flag = none ∧
              reset.PreservesAux c (out.withState (none : Option Unit)) ∧
              (out.workTapeSymbols (timed.clock 4) ≠ none →
                ∃ (added : List (WorkTranscriptRow d.tapes)) (emitted : List ℕ),
                  added.length ≤ fuel - consumed ∧
                  checkControl d (input.map eBit) (some q) c.inputPos.val added = some emitted ∧
                  StoredRows (layout.read.append.writer 1) d start (rows ++ added)
                    (out.withState (none : Option Unit)) ∧
                  out.workTapes (reset.output 1) =
                    tapeOfList (encList encUnary ((prior ++ emitted).take 2)) ∧
                  out.workTapePos (reset.output 1) = 0) := by
  obtain ⟨g, s, f, r, a, m, o, hbody⟩ := exists_refreshingTimedTranscriptRound
  refine ⟨g, s, f, r, a, m, o, fun {K} layout timed reset hscratch => ?_⟩
  obtain ⟨Q, hQ, body, T, B, hnon, hB, hT, hbody⟩ := hbody layout timed reset
  refine ⟨Q, hQ, body, T, B, hnon, hB, hT, hbody, ?_⟩
  intro input c d q saved start rows prior consumed fuel hready haveFuel doneBlank flag tm cap
  let Control (p : Fin (input.length + 2)) (st : Option ℕ)
      (added : List (WorkTranscriptRow d.tapes)) (emitted : List ℕ) :=
    ∀ tail, checkControl d (input.map eBit) (some q) c.inputPos.val (added ++ tail) =
      (checkControl d (input.map eBit) st p.val tail).map (fun out => emitted ++ out)
  let Completed (p : Cfg K Bool Unit input) :=
    p.workTapeSymbols (timed.clock 4) ≠ none →
      ∃ (added : List (WorkTranscriptRow d.tapes)) (emitted : List ℕ),
        added.length ≤ fuel - consumed ∧
        checkControl d (input.map eBit) (some q) c.inputPos.val added = some emitted ∧
        StoredRows (layout.read.append.writer 1) d start (rows ++ added) p ∧
        p.workTapes (reset.output 1) = tapeOfList (encList encUnary ((prior ++ emitted).take 2)) ∧
        p.workTapePos (reset.output 1) = 0
  let I (remaining : ℕ) (p : Cfg K Bool Unit input) :=
    reset.PreservesAux c p ∧
      (p.workTapeSymbols flag = none ∧ Completed p ∨
        ∃ st obs added emitted done, consumed ≤ done ∧ done < fuel ∧ done + remaining = fuel ∧
          added.length ≤ done - consumed ∧ p.workTapeSymbols (timed.clock 4) = none ∧
          Control p.inputPos (some st) added emitted ∧
          reset.Ready d st obs start (rows ++ added) ((prior ++ emitted).take 2) done fuel p)
  have zero (p : Cfg K Bool Unit input) (h : I 0 p) : p.workTapeSymbols flag = none := by
    rcases h.2 with stopped | ⟨_, _, _, _, done, _, hdone, he, _⟩
    · exact stopped.1
    · omega
  have step (n) (p : Cfg K Bool Unit input) (h : I (n + 1) p)
      (live : p.workTapeSymbols flag ≠ none) :
      body.HaltsWithin (T d) (p.withState (some body.initial)) ∧
        ∀ next ∈ body.runList (T d) (p.withState (some body.initial)),
          I n (next.withState none) := by
    obtain ⟨frame, running⟩ := h
    rcases running with stopped |
      ⟨st, obs, added, emitted, done, hcons, hdone, he, hadded, _, hcontrol, ready⟩
    · exact (live stopped.1).elim
    let log := rows ++ added
    let priorOut := (prior ++ emitted).take 2
    obtain ⟨finish, hhalt, hperm, hframe, hbad, hgood⟩ := preparedRound hbody hscratch ready
    refine ⟨hhalt, ?_⟩
    intro next hn
    obtain ⟨bits, hbits, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hn)
    refine ⟨⟨(hframe bits hbits).2.1, ?_⟩, ?_⟩
    · intro tape hpreserve hlocal hclock
      obtain ⟨hw, hh⟩ := (hframe bits hbits).2.2 tape hpreserve hlocal hclock
      obtain ⟨hw', hh'⟩ := frame.2 tape hpreserve hlocal hclock
      exact ⟨hw.trans hw', hh.trans hh'⟩
    by_cases htag : (encodeReadWord bits).getLast? = some true
    · obtain ⟨reads, rfl⟩ :=
        (encodeReadWord_valid_iff_vector (BitString.length_of_mem_enumList hbits)).mp htag
      obtain ⟨hgo, hcompleted, hstored, hnext, houtput⟩ := hgood reads
      let bits := tagCells (List.ofFn reads)
      let work := fun i : Fin d.tapes => (reads i).map eBit
      let response := lookupAction (d, ⟨st, (inputSymbolAt input p.inputPos).map eBit,
        List.ofFn work⟩)
      let row := rowFromResponse work response
      let nextState := response.elim none Act.state
      let nextPrior := (priorOut ++ (response.elim none Act.output).toList).take 2
      let go : Prop := row.isSome ∧ nextState.isSome ∧ done + 1 < fuel
      change (finish bits).workTapeSymbols flag ≠ none ↔ go at hgo
      let nextAdded := added ++ row.toList
      let emittedNow := (response.elim none Act.output).toList
      let nextEmitted := emitted ++ emittedNow
      let nextPos := moveInputPos p.inputPos (response.elim 0 Act.inputTape)
      have nextLog : log ++ row.toList = rows ++ nextAdded := List.append_assoc ..
      have nextPrefix : nextPrior = (prior ++ nextEmitted).take 2 :=
        (extendOutputPrefix (prior ++ emitted) emittedNow).trans
          (congrArg (List.take 2) (List.append_assoc ..))
      have hlen : nextAdded.length ≤ done + 1 - consumed := by
        have hrow : row.toList.length ≤ 1 := by cases row <;> simp
        change (added ++ row.toList).length ≤ _
        rw [List.length_append]
        omega
      have controlNext (valid : row.isSome) : Control nextPos nextState nextAdded nextEmitted := by
        intro tail
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp valid
        change checkControl d (input.map eBit) (some q) c.inputPos.val
          ((added ++ row.toList) ++ tail) = _
        rw [List.append_assoc, hr]
        change checkControl d (input.map eBit) (some q) c.inputPos.val (added ++ r :: tail) = _
        rw [hcontrol, checkControl_cons_lookup d st p.inputPos reads r tail hr, Option.map_map]
        congr 1
        funext out
        exact (List.append_assoc ..).symm
      have hresult : ((finish bits).withState (none : Option Q)).withState
          (none : Option Unit) = finish bits :=
        Cfg.ext (hframe bits hbits).1.symm rfl rfl rfl rfl
      by_cases cont : go
      · have hc := controlNext cont.1
        have hs : some (nextState.getD 0) = nextState :=
          Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp cont.2.1) 0
        have hdblank : (finish bits).workTapeSymbols (timed.clock 4) = none :=
          not_not.mp fun hd => ((hcompleted.mp hd).2 cont.2.1)
        rw [hresult]
        obtain ⟨next, hpos⟩ := hnext cont
        change (finish bits).inputPos = nextPos at hpos
        change reset.Ready d (nextState.getD 0) _ start (log ++ row.toList) nextPrior
          (done + 1) fuel (finish bits) at next
        rw [nextLog, nextPrefix] at next
        exact Or.inr ⟨nextState.getD 0, peekWord (inputSymbolAt input p.inputPos),
          nextAdded, nextEmitted, done + 1, by omega, cont.2.2, by omega, hlen, hdblank,
          by rw [hpos, hs]; exact hc, next⟩
      · refine Or.inl ⟨not_not.mp (fun h => cont (hgo.mp h)), fun hd => ?_⟩
        obtain ⟨hrow, hhalt⟩ := hcompleted.mp hd
        have hnone : nextState = none := Option.not_isSome_iff_eq_none.mp hhalt
        have hcheck := controlNext hrow []
        simp only [List.append_nil, hnone, checkControl, Option.isNone, ↓reduceIte,
          Option.map_some] at hcheck
        obtain ⟨hw, hh⟩ := houtput ⟨hrow, hhalt⟩
        change (finish bits).workTapes (reset.output 1) =
          tapeOfList (encList encUnary nextPrior) at hw
        rw [nextPrefix] at hw
        refine ⟨nextAdded, nextEmitted, hlen.trans (by omega), hcheck, ?_, hw, hh⟩
        rw [← nextLog, hresult]
        exact hstored
    · obtain ⟨hg, hd⟩ := hbad bits hbits htag
      exact Or.inl ⟨hg, fun hn => (hn hd).elim⟩
  have initControl : Control c.inputPos (some q) [] [] := by simp [Control]
  have initReady :
      reset.Ready d q saved start (rows ++ []) ((prior ++ []).take 2) consumed fuel c := by
    simpa only [List.append_nil, List.take_of_length_le hready.advance.prefixLength] using hready
  have silent : c.output = [] := (congrArg Cfg.output hready.scanner).symm
  have hi : I (fuel - consumed) c :=
    ⟨⟨silent, fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
      Or.inr ⟨q, saved, [], [], consumed, le_rfl, haveFuel, by omega,
        by simp, doneBlank, initControl, initReady⟩⟩
  obtain ⟨halt, exactRuns⟩ :=
    haltsWithin_runList_repeatUntilBlank flag body hnon (T d) I zero step _ c hi
  refine ⟨halt, exactRuns, ?_⟩
  intro out hout
  rw [exactRuns] at hout
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hout
  obtain ⟨⟨remaining, frame, found⟩, blank⟩ :=
    runRounds_terminal flag body (T d) I zero (fun n p h hl => (step n p h hl).2) hi hp
  refine ⟨blank, frame, ?_⟩
  intro hd
  rcases found with stopped | ⟨_, _, _, _, _, _, _, _, _, hblank, _⟩
  · obtain ⟨log, output, hlen, hprefix, hstored, hword, hpos⟩ := stopped.2 hd
    exact ⟨log, output, hlen, hprefix,
      ⟨hstored.transcript, hstored.frontier, hstored.logBefore, hstored.readFits,
        hstored.writeFits, hstored.binaryReads⟩, hword, hpos⟩
  · exact (hd hblank).elim

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
