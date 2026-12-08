/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.TimedRound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Refresh
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Bounded words in a transcript round

A controller clears its local registers between rounds. The lengths of their words depend
on the description, even when the transcript and the unary clock are long. The scanner's
left boundary marker and the transcript itself can be kept outside the selected registers.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib.Encoding

variable {K : ℕ} {input : List Bool}

/-- Every selected tape is a contiguous word of the given length bound at origin zero. -/
@[expose] public def BoundedWorkWords (selected : Set (Fin K)) (limit : ℕ)
    (tapes : Fin K → ℤ → Option Bool) : Prop :=
  ∀ i ∈ selected, ∃ word : List Bool, tapes i = tapeOfList word ∧ word.length ≤ limit

private theorem BoundedWorkWords.update {selected : Set (Fin K)} {limit : ℕ}
    {tapes : Fin K → ℤ → Option Bool} (h : BoundedWorkWords selected limit tapes)
    (i : Fin K) (word : List Bool) (hw : word.length ≤ limit) :
    BoundedWorkWords selected limit (Function.update tapes i (tapeOfList word)) := by
  intro j hj
  by_cases he : j = i
  · subst j
    exact ⟨word, Function.update_self _ _ _, hw⟩
  · simpa only [Function.update_of_ne he] using h j hj

private theorem BoundedWorkWords.update_unselected {selected : Set (Fin K)} {limit : ℕ}
    {tapes : Fin K → ℤ → Option Bool} (h : BoundedWorkWords selected limit tapes)
    (i : Fin K) (contents : ℤ → Option Bool) (hi : i ∉ selected) :
    BoundedWorkWords selected limit (Function.update tapes i contents) := by
  intro j hj
  simpa only [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))] using h j hj

/-- A common quadratic bound for the encoded local words of one round. -/
@[expose] public def roundWordLimit (d : Desc) : ℕ := 64 * (descLen d + 1) ^ 2

private theorem small_le_roundWordLimit (d : Desc) : 40 * descLen d + 41 ≤ roundWordLimit d := by
  simp only [roundWordLimit, pow_two]
  nlinarith [Nat.zero_le (descLen d)]

/-- The read phase writes only bounded words on selected local tapes. Its left boundary
marker is kept separate. -/
private theorem decodedReadCfg_boundedWorkWords {g s f r : ℕ}
    (layout : ReadLookupAppendTapes K g s f r) (d : Desc)
    (c : Cfg K Bool Unit input) (bits : List Bool) (hbits : bits.length = 2 * d.tapes)
    {selected : Set (Fin K)} (hmarker : layout.guess 1 ∉ selected)
    (h : BoundedWorkWords selected (roundWordLimit d) c.workTapes) :
    BoundedWorkWords selected (roundWordLimit d)
      (decodedReadCfg layout.guess layout.decoded c (2 * d.tapes) bits).workTapes := by
  have ht := tapes_le d
  have hb := small_le_roundWordLimit d
  have hwidth : (encUnary (2 * d.tapes)).length ≤ roundWordLimit d := by
    simp only [encUnary_apply, List.length_replicate]
    omega
  have hraw : bits.length ≤ roundWordLimit d := by omega
  obtain ⟨_, hcompute⟩ := encodeReadWord_computable
  have hflagged : (encodeReadWord bits).length ≤ roundWordLimit d := by
    have hl := hcompute.length_le bits
    rw [hbits] at hl
    exact hl.trans (by omega)
  have hp : (encodeReadWord bits).dropLast.length ≤ roundWordLimit d :=
    (show (encodeReadWord bits).dropLast.length ≤ (encodeReadWord bits).length by simp).trans
      hflagged
  have hv : (if (encodeReadWord bits).getLast? = some true then [true] else []).length ≤
      roundWordLimit d := by split <;> simp only [List.length_singleton, List.length_nil] <;> omega
  have embedded : BoundedWorkWords selected (roundWordLimit d)
      (embed layout.guess (guessReadReady c.inputPos (2 * d.tapes) bits)
        c.workTapes c.workTapePos).workTapes := by
    intro i hi
    by_cases hguess : i ∈ Set.range layout.guess
    · obtain ⟨j, rfl⟩ := hguess
      rw [embed_workTapes_embed]
      fin_cases j
      · exact ⟨_, rfl, hwidth⟩
      · exact (hmarker hi).elim
      · exact ⟨bits, rfl, hraw⟩
    · simpa only [embed, partialInv_eq_none _ hguess] using h i hi
  change BoundedWorkWords selected (roundWordLimit d) (preparedReadTapes _ _ _)
  exact ((embedded.update _ _ hflagged).update _ _ hp).update _ _ hv

/-- The lookup and writer leave bounded local words even when the transition is absent
or has the wrong arity. The accumulated transcript is on an unselected tape. -/
private theorem lookupAppendCfg_boundedWorkWords {s f r : ℕ}
    (layout : LookupAppendTapes K s f r) (c : Cfg K Bool Unit input) (d : Desc)
    (q : ℕ) (reads : Fin d.tapes → Option ℕ) (start : ℤ)
    (rows : List (WorkTranscriptRow d.tapes)) (hq : q ≤ descLen d)
    (hreads : ∀ a ∈ List.ofFn reads, a.getD 0 ≤ descLen d + 1)
    {selected : Set (Fin K)} (hlog : layout.writer 1 ∉ selected)
    (h : BoundedWorkWords selected (roundWordLimit d) c.workTapes) :
    BoundedWorkWords selected (roundWordLimit d)
      (lookupAppendCfg layout c d q reads start rows).workTapes := by
  let D := descLen d
  let symbol := inputSymbolAt input c.inputPos
  let key : Desc × Key := (d, ⟨q, symbol.map eBit, List.ofFn reads⟩)
  let response := lookupAction key
  let request : RowRequest := ⟨D + 2, List.ofFn reads, response⟩
  let next := rowFromResponse reads response
  let tagged := tagCells (next.elim [] (rowCells request.width))
  let limit := roundWordLimit d
  have hquad : ∀ k ≤ 64, k * (D + 1) ^ 2 ≤ limit :=
    fun k hk => Nat.mul_le_mul_right _ hk
  have hsmall := small_le_roundWordLimit d
  have hinput : (symbol.map eBit).getD 0 ≤ D + 1 := (getD_map_eBit_le symbol).trans (by omega)
  have hsymbol : (eSym key.2.input).length ≤ limit :=
    (length_eSym_le hinput).trans (by omega)
  have hsample : (peekWord symbol).length ≤ limit := by
    have hl : (peekWord symbol).length = 2 := by
      rcases symbol with _ | b <;> rfl
    omega
  have hkey : (eLookupRequest key).length ≤ limit :=
    (Nat.le_succ _).trans ((length_lookupRequest_le d q _ _ hq hinput (by simp) hreads).trans
      (hquad 8 (by decide)))
  have hentry (a : Act) (ha : response = some a) : ∃ e ∈ d.table, e.2 = a :=
    exists_entry_of_lookupAction ha
  have hresponse : (encOption eAct response).length ≤ limit := by
    cases he : response with
    | none => exact Nat.zero_le _
    | some a =>
      obtain ⟨e, he', rfl⟩ := hentry a he
      exact (Nat.add_le_add_right (length_act_le he') 1).trans (by omega)
  have hrequest : (eRowRequest request).length ≤ limit :=
    (Nat.le_succ _).trans ((length_rowRequest_le d request le_rfl (by simp [request])
      hreads hentry).trans (hquad 12 (by decide)))
  have hflag : (rowActionFlag request).length ≤ limit := by
    rw [flag_rowFromResponse]
    change (flagWord next.isSome).length ≤ limit
    cases next <;> first | exact Nat.zero_le _ | exact
      (show 1 ≤ limit by omega)
  have htagged : tagged.length ≤ limit := by
    rw [show tagged = tagCells (next.elim [] (rowCells (D + 2))) from rfl, length_tagCells]
    cases next with
    | none => simp
    | some row =>
      rw [Option.elim_some, length_rowCells]
      have ht : d.tapes ≤ D := tapes_le d
      have hm := Nat.mul_le_mul_right (2 + 2 * (D + 2)) ht
      dsimp only [limit, roundWordLimit, D] at *
      nlinarith [Nat.zero_le (descLen d)]
  have hw : BoundedWorkWords selected limit
      (lookupResultTapes layout.sample (layout.key 5) (layout.lookup ((Fin.last s).castAdd 2))
        c.workTapes symbol key) :=
    (((h.update _ _ hsymbol).update _ _ hsample).update _ _ hkey).update _ _ hresponse
  have hp := (hw.update (layout.request 4) _ hrequest).update
    (layout.flag ((Fin.last f).castAdd 2)) _ hflag
  simp only [lookupAppendCfg, rowWriteCfg]
  split
  · exact (hp.update _ _ htagged).update_unselected _ _ hlog
  · exact hp

/-- The state, movement and output projections also use bounded local words. -/
private theorem advanceControlCfg_boundedWorkWords {s m o : ℕ}
    (layout : ResponseControlTapes K s m o) (c : Cfg K Bool Unit input)
    (d : Desc) (key : Key) (prior : List ℕ)
    (hlen : prior.length ≤ 2) (hprior : ∀ a ∈ prior, a ≤ descLen d)
    {selected : Set (Fin K)} (h : BoundedWorkWords selected (roundWordLimit d) c.workTapes) :
    BoundedWorkWords selected (roundWordLimit d)
      (advanceControlCfg layout c (lookupAction (d, key)) prior).workTapes := by
  obtain ⟨_, hq, hp, ho⟩ := responseLengths_le d key prior hlen hprior
  have hb := small_le_roundWordLimit d
  have hm : 12 * (descLen d + 1) ≤ roundWordLimit d := by omega
  have hdir : (encSign ((lookupAction (d, key)).elim 0 Act.inputTape)).length ≤ roundWordLimit d :=
    (show (encSign ((lookupAction (d, key)).elim 0 Act.inputTape)).length ≤ 1 by
      cases (lookupAction (d, key)).elim 0 Act.inputTape <;> decide).trans (by omega)
  exact (((h.update _ _ (hq.trans hm)).update _ _ hdir).update _ _ (hp.trans hm)).update _ _
    (ho.trans hm)

private theorem decodedReadCfg_parked {g s f r : ℕ}
    (layout : ReadLookupAppendTapes K g s f r) (c : Cfg K Bool Unit input)
    (n : ℕ) (bits : List Bool) (i : Fin K) (hp : c.workTapePos i = 0) :
    (decodedReadCfg layout.guess layout.decoded c n bits).workTapePos i = 0 := by
  by_cases hi : i ∈ Set.range layout.guess
  · obtain ⟨j, rfl⟩ := hi
    simp only [decodedReadCfg, embed_workTapePos_embed, guessReadReady]
  · simp only [decodedReadCfg, embed, partialInv_eq_none _ hi, hp]

/-- On a successful read vector, the entire local word state of the timed round can
be cleared by sweeping the selected registers. The tag register's head is at its
right frontier. The other selected heads stay parked. -/
public theorem timedRound_clearableWorkWords {g s f r a m o : ℕ}
    (layout : TranscriptRoundTapes K g s f r a m o) (timed : TimedRoundTapes layout)
    (c : Cfg K Bool Unit input) (d : Desc) (q : ℕ) (reads : Fin d.tapes → Option Bool)
    (start : ℤ) (rows : List (WorkTranscriptRow d.tapes)) (prior : List ℕ)
    (hq : q ≤ descLen d) (hlen : prior.length ≤ 2) (hprior : ∀ x ∈ prior, x ≤ descLen d)
    {selected : Set (Fin K)} (hmarker : layout.read.guess 1 ∉ selected)
    (hlog : layout.read.append.writer 1 ∉ selected)
    (hfuel : timed.clock 2 ∉ selected) (hgo : timed.clock 3 ∉ selected)
    (hdone : timed.clock 4 ∉ selected)
    (h : BoundedWorkWords selected (roundWordLimit d) c.workTapes)
    (hpark : ∀ i ∈ selected, c.workTapePos i = 0) :
    let bits := tagCells (List.ofFn reads)
    let work := fun i => (reads i).map eBit
    let key : Key := ⟨q, (inputSymbolAt input c.inputPos).map eBit, List.ofFn work⟩
    let response := lookupAction (d, key)
    let decoder := decodedReadCfg layout.read.guess layout.read.decoded c (2 * d.tapes) bits
    let append := lookupAppendCfg layout.read.append decoder d q work start rows
    let advanced := (advanceControlCfg layout.advance append response prior).withState none
    (rowFromResponse work response).isSome →
    ClearableWorkWords selected (roundWordLimit d)
      (finishRoundClockOn timed.clock advanced) ∧
    ∀ i ∈ selected, i ≠ layout.read.append.writer 0 →
      (finishRoundClockOn timed.clock advanced).workTapePos i = 0 := by
  intro bits work key response decoder append advanced hvalid
  let writer := layout.read.append.writer
  have hread (b) (hb : b ∈ List.ofFn work) : b.getD 0 ≤ descLen d + 1 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact (getD_map_eBit_le (reads i)).trans (Nat.le_add_left _ _)
  have hdecoded : BoundedWorkWords selected (roundWordLimit d) decoder.workTapes :=
    decodedReadCfg_boundedWorkWords layout.read d c bits (by simp [bits]) hmarker h
  have happended :=
    lookupAppendCfg_boundedWorkWords layout.read.append decoder d q work start rows hq hread
      hlog hdecoded
  have hadvanced :=
    advanceControlCfg_boundedWorkWords layout.advance append d key prior hlen hprior happended
  let row := rowFromResponse work response
  let tagged := tagCells (row.elim [] (rowCells (descLen d + 2)))
  have hp (i : Fin K) (hi : i ≠ writer 1) :
      append.workTapePos i =
        Function.update decoder.workTapePos (writer 0) (tagged.length : ℤ) i := by
    simp only [append, lookupAppendCfg, rowWriteCfg]
    have hh : (rowFromResponse work (lookupAction
        (d, ⟨q, (inputSymbolAt input decoder.inputPos).map eBit, List.ofFn work⟩))).isSome = true :=
      hvalid
    have hi' : i ≠ layout.read.append.writer 1 := hi
    simp only [ite_eq_left hh, Function.update_of_ne hi', tagged, length_tagCells,
      Nat.cast_mul, Nat.cast_ofNat]
    rfl
  have htw : append.workTapes (writer 0) = tapeOfList tagged := by
    simp only [append, lookupAppendCfg, rowWriteCfg]
    have hh : (rowFromResponse work (lookupAction
        (d, ⟨q, (inputSymbolAt input decoder.inputPos).map eBit, List.ofFn work⟩))).isSome = true :=
      hvalid
    have hn : layout.read.append.writer 0 ≠ layout.read.append.writer 1 :=
      writer.injective.ne (by decide)
    simp only [ite_eq_left hh, writer, Function.update_of_ne hn, Function.update_self]
    rfl
  have hwriter : writer 0 ≠ layout.advance.pack 1 := by
    intro he
    have hm := layout.read.append.lookupFrame (writer 0)
      (Or.inr (Or.inr (Or.inl ⟨(Fin.last r).castAdd 2, layout.read.append.writerSource.symm⟩)))
    have hr := he.trans (layout.responseShared.trans layout.read.append.responseShared)
    exact hm (by rw [hr]; simp)
  have hpres := advanceControlCfg_frame_append layout append response prior (writer 0)
    (by simp [writer, LookupAppendTapes.writes]) hwriter
  have endHead (i) (hi : i ∈ selected) :
      (finishRoundClockOn timed.clock advanced).workTapePos i =
        Function.update decoder.workTapePos (writer 0) (tagged.length : ℤ) i := by
    have hc := finishRoundClockOn_workTapePos timed.clock advanced i (fun he => hfuel (he ▸ hi))
    exact hc.trans (hp i (fun he => hlog (he ▸ hi)))
  have parked (i) (hi : i ∈ selected) (hne : i ≠ writer 0) :
      (finishRoundClockOn timed.clock advanced).workTapePos i = 0 := by
    rw [endHead i hi, Function.update_of_ne hne]
    exact decodedReadCfg_parked layout.read c _ _ i (hpark i hi)
  refine ⟨?_, parked⟩
  intro i hi
  have htape := finishRoundClockOn_workTape timed.clock advanced i
    (fun he => hgo (he ▸ hi)) (fun he => hdone (he ▸ hi))
  obtain ⟨word, hword, hlimit⟩ := hadvanced i hi
  by_cases he : i = writer 0
  · subst i
    have hw : tapeOfList word = tapeOfList tagged := hword.symm.trans (hpres.1.trans htw)
    have hlen : word = tagged := tapeOfList_injective hw
    have hhead := endHead (writer 0) hi
    rw [Function.update_self, ← hlen] at hhead
    exact ⟨word, word.length, htape.trans hword, hhead, le_rfl, hlimit⟩
  · exact ⟨word, 0, htape.trans hword, parked i hi he, Nat.zero_le _, hlimit⟩

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
