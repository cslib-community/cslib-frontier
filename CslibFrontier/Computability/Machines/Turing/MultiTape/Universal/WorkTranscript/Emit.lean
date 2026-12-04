/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.AppendOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Branch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WriteTaggedCells
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Column
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.MultiPass
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Tactic.FinCases

/-!
# Appending work-tape transcript rows

The row writer extends a valid time-ordered transcript from its current frontier. The same
physical layout is read by the native replay machine one selected column at a time.
A polynomial-time word routine encodes a row from its width, guessed reads, and matching
work actions. It runs only on the current row parameters.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib.Encoding ComputableInPolyTime

/-- The data needed to encode one physical transcript row. -/
public structure RowRequest where
  /-- The width in physical cells allotted to each symbol. -/
  width : ℕ
  /-- The guessed observations, in work-tape order. -/
  reads : List (Option ℕ)
  /-- The response from the transition lookup. -/
  response : Option Act

/-- The unary width, unary optional reads, and optional lookup response. -/
enc_structure eRowRequest : RowRequest where
  width : encUnary, reads : (encList eSym), response : (encSilentOption eAct)

private abbrev eSlotRequest : ℕ × Option ℕ ↪ List Bool := encProd encUnary eSym

private def taggedSlot (r : ℕ × Option ℕ) : List Bool :=
  (List.range r.1).flatMap fun j => peekWord ((eSym r.2)[j]?)

private theorem taggedSlot_eq (w : ℕ) (v : Option ℕ) :
    taggedSlot (w, v) = tagCells (List.ofFn (fun j : Fin w => (eSym v)[j.val]?)) := by
  simp only [taggedSlot, tagCells, List.ofFn_eq_map, List.flatMap_map]
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

private theorem taggedSlot_polyTime : ComputableInPolyTime taggedSlot eSlotRequest encBits := by
  have hw := range.comp (fst encUnary eSym)
  have hv : ComputableInPolyTime (fun v => eSym v) eSym encBits := of_eq fun _ => rfl
  have hword := (hv.comp (snd encUnary eSym)).comp (fst eSlotRequest encUnary)
  have hindex := snd eSlotRequest encUnary
  have hpeek : ComputableInPolyTime peekWord (encSilentOption encBool) encBits := of_finite _
  exact flatMapToBitsWithInput hw (hpeek.comp (bitsGetElem? hword hindex))

private abbrev eEntryArgs : Option ℕ × TapeAct ↪ List Bool := encProd eSym eTA
private abbrev eEntryRequest : ℕ × Option ℕ × TapeAct ↪ List Bool := encProd encUnary eEntryArgs

private def taggedEntry (width : ℕ) (entry : Option ℕ × TapeAct) : List Bool :=
  let (report, write, direction) := entry
  peekWord (some write.isSome) ++ peekWord ((encSign direction).head?) ++
    taggedSlot (width, report) ++ taggedSlot (width, write.getD none)

private theorem taggedEntry_eq (w : ℕ) (v : Option ℕ) (a : TapeAct) :
    taggedEntry w (v, a) = tagCells (entryCells w v a) := by
  cases a
  simp [taggedEntry, taggedSlot_eq, entryCells, tagCells, List.append_assoc]

private theorem taggedEntry_polyTime :
    ComputableInPolyTime (fun r : ℕ × (Option ℕ × TapeAct) => taggedEntry r.1 r.2)
      eEntryRequest encBits := by
  let width := fst encUnary eEntryArgs
  let fields := snd encUnary eEntryArgs
  have hreport := (fst eSym eTA).comp fields
  have haction := (snd eSym eTA).comp fields
  have hwrite := (fst (encSilentOption eSym) encSign).comp haction
  have hdir := (snd (encSilentOption eSym) encSign).comp haction
  have hflag : ComputableInPolyTime (fun b => peekWord (some b)) encBool encBits := of_finite _
  have hmove : ComputableInPolyTime (fun d => peekWord ((encSign d).head?)) encSign encBits :=
    of_finite _
  have hread := taggedSlot_polyTime.comp (width.prod hreport)
  have hvalue := taggedSlot_polyTime.comp (width.prod (optionGetDWithInput hwrite (const none)))
  exact bitsAppend (bitsAppend (bitsAppend (hflag.comp (optionIsSome hwrite)) (hmove.comp hdir))
    hread) hvalue

/-- Encode the matched read and action fields of a row in tape order. A controller checks
that both lists have the expected arity before storing the result. -/
public def taggedRowWord (r : RowRequest) : List Bool :=
  (r.reads.zip (r.response.elim [] Act.workTapes)).flatMap (taggedEntry r.width)

/-- The encoder is polynomial in the local request size, independent of the number of earlier
rows or the length of the simulated input. -/
public theorem taggedRowWord_polyTime : ComputableInPolyTime taggedRowWord eRowRequest encBits := by
  have hactions := optionElimWithInput (body := fun (_ : RowRequest) a => a.workTapes)
    eRowRequest_response_deg.computableInPolyTime (const [])
    (eAct_workTapes_deg.computableInPolyTime.comp (snd eRowRequest eAct))
  have hentries := (zip eSym eTA).comp (eRowRequest_reads_deg.computableInPolyTime.prod hactions)
  have hwidth := eRowRequest_width_deg.computableInPolyTime.comp (fst eRowRequest eEntryArgs)
  exact flatMapToBitsWithInput hentries
    (taggedEntry_polyTime.comp (hwidth.prod (snd eRowRequest eEntryArgs)))

/-- The nonblank flag for a lookup response whose work actions match the number of reads. -/
@[expose] public def rowActionFlag (r : RowRequest) : List Bool :=
  r.response.elim [] fun action =>
    flagWord (action.workTapes.length == r.reads.length)

/-- The flag is computed from the current row request. It distinguishes a valid action on
zero tapes from a missing response. -/
public theorem rowActionFlag_polyTime : ComputableInPolyTime rowActionFlag eRowRequest encBits := by
  have hreads := (length_list eSym).comp
    (eRowRequest_reads_deg.computableInPolyTime.comp (fst eRowRequest eAct))
  have hactions := (length_list eTA).comp
    (eAct_workTapes_deg.computableInPolyTime.comp (snd eRowRequest eAct))
  exact optionElimWithInput eRowRequest_response_deg.computableInPolyTime (const [])
    (linear_flagWord.computableInPolyTime.comp (beq hactions hreads))

/-- For a row of the expected arity, the word routine produces exactly the writer's
canonical encoding. -/
public theorem taggedRowWord_of_row {k : ℕ} (w : ℕ) (row : WorkTranscriptRow k) (action : Act)
    (ha : action.workTapes = List.ofFn row.action) :
    taggedRowWord ⟨w, List.ofFn row.read, some action⟩ = tagCells (rowCells w row) := by
  have hzip : (List.ofFn row.read).zip (List.ofFn row.action) =
      (List.finRange k).map (fun i => (row.read i, row.action i)) := by
    rw [← List.ofFn_eq_map]
    apply List.ext_getElem (by simp)
    intro j hj _
    simp [List.getElem_zip]
  simp only [taggedRowWord, Option.elim_some, ha, hzip, List.flatMap_map, rowCells,
    tagCells, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  exact taggedEntry_eq w (row.read i) (row.action i)

/-- A row request is bounded solely by the description when its width and reads fit the
description and any returned action comes from its transition table. -/
public theorem length_rowRequest_le (d : Desc) (r : RowRequest)
    (hw : r.width ≤ descLen d + 2) (hr : r.reads.length ≤ d.tapes)
    (hread : ∀ o ∈ r.reads, o.getD 0 ≤ descLen d + 1)
    (hresponse : ∀ action, r.response = some action → ∃ entry ∈ d.table, entry.2 = action) :
    (eRowRequest r).length + 1 ≤ 12 * (descLen d + 1) ^ 2 := by
  have ha : (encSilentOption eAct r.response).length ≤ descLen d + 1 := by
    cases h : r.response with
    | none => exact Nat.zero_le _
    | some action =>
      obtain ⟨entry, hentry, rfl⟩ := hresponse action h
      simpa only [encSilentOption_some, List.length_cons] using
        Nat.add_le_add_right (length_act_le hentry) 1
  have hreads := (length_cells_le hread).trans
    (Nat.mul_le_mul_right _ (hr.trans (tapes_le d)))
  simp only [eRowRequest_apply, length_encProd, encUnary_apply, List.length_replicate]
  nlinarith

private def packTapes (i : Fin 3) : Fin 3 ↪ Fin 5 :=
  threeTapes (Fin.castAdd 2 i) 3 4
    (fun h => by have he := congrArg Fin.val h; have hi := i.isLt; simp at he; omega)
    (fun h => by have he := congrArg Fin.val h; have hi := i.isLt; simp at he; omega)
    (by decide)

/-- Pack unary width, encoded reads, and the optional response into one request.
The last two registers are initially blank. -/
public noncomputable def prepareRowRequest :=
  (appendWorkField true (packTapes 0)).seq
    ((appendWorkField true (packTapes 1)).seq (appendWorkField false (packTapes 2)))

/-- The three local source words, the blank scratch tape, and the packed prefix. -/
@[expose] public def rowRequestWords (r : RowRequest) (packed : List Bool) : Fin 5 → List Bool :=
  ![encUnary r.width, encList eSym r.reads, encSilentOption eAct r.response, [], packed]

private theorem rowRequestWords_update (r : RowRequest) (v w : List Bool) :
    Function.update (rowRequestWords r v) 4 w = rowRequestWords r w := by
  funext j
  fin_cases j <;> simp [rowRequestWords]

private theorem prepareRowPart_run (r : RowRequest) (x v : List Bool) (p : ℕ)
    (framed : Bool) (i : Fin 3) :
    let field := rowRequestWords r [] (Fin.castAdd 2 i)
    let written := if framed then delimit field else field
    TransformsWordsAt (appendWorkField framed (packTapes i)) x p p (rowRequestWords r v)
      (rowRequestWords r (v ++ written)) []
      (4 * field.length + 2 * v.length + written.length + 15)
      (2 * field.length + 3 * v.length + 2 * written.length + 24) := by
  dsimp only
  let field := rowRequestWords r [] (Fin.castAdd 2 i)
  let written := if framed then delimit field else field
  have hpart : rowRequestWords r v (packTapes i 0) = field := by
    change rowRequestWords r v (Fin.castAdd 2 i) = _
    fin_cases i <;> rfl
  have h := appendWorkField_run framed (packTapes i) x p (rowRequestWords r v) rfl
  change TransformsWordsAt _ _ _ _ _ _ _
    (4 * (rowRequestWords r v (packTapes i 0)).length + 2 * v.length + _ + 15)
    (2 * (rowRequestWords r v (packTapes i 0)).length + 3 * v.length + 2 * _ + 24) at h
  rw [hpart] at h
  change TransformsWordsAt _ _ _ _ _ (Function.update (rowRequestWords r v) 4 (v ++ written))
    _ _ _ at h
  rwa [rowRequestWords_update] at h

/-- Packing costs linear time and workspace in the request, irrespective of how much of
the simulated computation has already been recorded. -/
public theorem prepareRowRequest_run (r : RowRequest) (x : List Bool) (p : ℕ) :
    let word := eRowRequest r
    TransformsWordsAt prepareRowRequest x p p (rowRequestWords r []) (rowRequestWords r word) []
      (100 * (word.length + 1)) (100 * (word.length + 1)) := by
  let width := encUnary r.width
  let reads := encList eSym r.reads
  let action := encSilentOption eAct r.response
  let p₀ := delimit width
  let p₁ := p₀ ++ delimit reads
  have hp : p₁ ++ action = eRowRequest r := by
    simp only [p₁, p₀, List.append_assoc]
    rfl
  have h₀ := prepareRowPart_run r x [] p true 0
  have h₁ := prepareRowPart_run r x p₀ p true 1
  have h₂ := prepareRowPart_run r x p₁ p false 2
  change TransformsWordsAt _ _ _ _ _ (rowRequestWords r (p₁ ++ action)) [] _ _ at h₂
  rw [hp] at h₂
  have hlen := congrArg List.length hp
  simp only [p₀, p₁, List.length_append, length_delimit] at hlen
  refine (h₀.seq (h₁.seq h₂)).mono ?_ ?_
  · change (4 * width.length + 2 * ([] : List Bool).length + p₀.length + 15) +
      ((4 * reads.length + 2 * p₀.length + (delimit reads).length + 15) +
        (4 * action.length + 2 * p₁.length + action.length + 15)) ≤ _
    simp only [p₀, p₁, List.length_nil, List.length_append, length_delimit]
    omega
  · change (2 * width.length + 3 * ([] : List Bool).length + 2 * p₀.length + 24) +
      ((2 * reads.length + 3 * p₀.length + 2 * (delimit reads).length + 24) +
        (2 * action.length + 3 * p₁.length + 2 * action.length + 24)) ≤ _
    simp only [p₀, p₁, List.length_nil, List.length_append, length_delimit]
    omega

/-- Interpret a lookup response as a transcript row only when it supplies an action for
exactly the tapes in the read vector. -/
@[expose] public def rowFromResponse {k : ℕ} (reads : Fin k → Option ℕ)
    (response : Option Act) : Option (WorkTranscriptRow k) :=
  response.bind fun action =>
    if h : action.workTapes.length = k then
      some ⟨reads, fun i => action.workTapes.get (Fin.cast h.symm i)⟩
    else none

/-- The native arity flag is present exactly when the same response supplies a row. -/
public theorem flag_rowFromResponse {k : ℕ} (w : ℕ) (reads : Fin k → Option ℕ)
    (response : Option Act) :
    rowActionFlag ⟨w, List.ofFn reads, response⟩ =
      flagWord (rowFromResponse reads response).isSome := by
  cases response with
  | none => rfl
  | some a =>
    by_cases h : a.workTapes.length = k <;>
      simp [rowActionFlag, rowFromResponse, flagWord, h]

/-- A successful response row has the supplied reads and the exact action vector. -/
public theorem rowFromResponse_some {k : ℕ} {reads : Fin k → Option ℕ}
    {response : Option Act} {row : WorkTranscriptRow k}
    (h : rowFromResponse reads response = some row) :
    ∃ action, response = some action ∧ row.read = reads ∧
      action.workTapes = List.ofFn row.action := by
  cases response with
  | none => simp [rowFromResponse] at h
  | some a =>
    simp only [rowFromResponse, Option.bind_some] at h
    split at h
    · rename_i hlen
      obtain rfl := Option.some.inj h
      refine ⟨a, rfl, rfl, ?_⟩
      rw [← List.ofFn_congr (h := hlen), List.ofFn_get]
    · cases h

/-- The guarded writer's final configuration, including its flag and the new transcript
frontier when the response supplied a row. -/
@[expose] public def rowWriteCfg {K k : ℕ} {input : List Bool} (pack signal : Fin K)
    (writer : Fin 2 ↪ Fin K) (c : Cfg K Bool Unit input) (request : RowRequest)
    (start : ℤ) (rows : List (WorkTranscriptRow k)) (next : Option (WorkTranscriptRow k)) :
    Cfg K Bool Unit input :=
  let packed := Function.update c.workTapes pack (tapeOfList (eRowRequest request))
  let checked := Function.update packed signal (tapeOfList (rowActionFlag request))
  let word := next.elim [] (rowCells request.width)
  if next.isSome then
    { c with
      workTapes := Function.update (Function.update checked (writer 0)
        (tapeOfList (tagCells word))) (writer 1)
        (CopyBlock.writeBlock (c.workTapes (writer 1)) (c.workTapePos (writer 1))
          (fun z => word[z.toNat]?.getD none) word.length)
      workTapePos := Function.update (Function.update c.workTapePos (writer 0)
        (2 * word.length : ℤ)) (writer 1)
        (entryPos request.width 0 ((rows ++ next.toList).length * k) start) }
  else { c with workTapes := checked }

/-- Appending a row preserves every transcript cell before the writer's frontier. -/
public theorem rowWriteCfg_before {K k : ℕ} {input : List Bool} (pack signal : Fin K)
    (writer : Fin 2 ↪ Fin K) (c : Cfg K Bool Unit input) (request : RowRequest)
    (start : ℤ) (rows : List (WorkTranscriptRow k)) (next : Option (WorkTranscriptRow k))
    (hpack : writer 1 ≠ pack) (hsignal : writer 1 ≠ signal)
    (z : ℤ) (hz : z < c.workTapePos (writer 1)) :
    (rowWriteCfg pack signal writer c request start rows next).workTapes (writer 1) z =
      c.workTapes (writer 1) z := by
  simp only [rowWriteCfg]
  split
  · simp only [Function.update_self]
    exact CopyBlock.writeBlock_apply_of_outside _ _ _ _ (Or.inl hz)
  · simp only [Function.update_of_ne hpack, Function.update_of_ne hsignal]

/-- The guarded writer packs the current request once and checks the response in a separate
flag register. A passing response appends its row at the current transcript frontier.
A missing or wrong-arity response leaves the transcript and its head in place.
The clock depends on the packed request and the cells in a single new row. -/
public theorem exists_encodeAndWriteRow :
    ∃ (flagScratch rowScratch flagFactor flagDegree rowFactor rowDegree : ℕ),
      ∀ {K : ℕ} (fields : Fin 5 ↪ Fin K) (flagRegisters : Fin (flagScratch + 3) ↪ Fin K)
        (rowRegisters : Fin (rowScratch + 3) ↪ Fin K) (writer : Fin 2 ↪ Fin K),
        let signal := flagRegisters ((Fin.last flagScratch).castAdd 2)
        flagRegisters (Fin.natAdd (flagScratch + 1) (0 : Fin 2)) = fields 4 →
        rowRegisters (Fin.natAdd (rowScratch + 1) (0 : Fin 2)) = fields 4 →
        (∀ i, rowRegisters i ≠ signal) →
        writer 0 = rowRegisters ((Fin.last rowScratch).castAdd 2) →
        writer 1 ≠ fields 4 → writer 1 ≠ signal →
        ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State),
          ∀ {k : ℕ} {input : List Bool} (c : Cfg K Bool Unit input)
            (w : ℕ) (start : ℤ) (rows : List (WorkTranscriptRow k))
            (reads : Fin k → Option ℕ) (response : Option Act),
            let request : RowRequest := ⟨w, List.ofFn reads, response⟩
            let encoded := eRowRequest request
            let next := rowFromResponse reads response
            let word := next.elim [] (rowCells w)
            let flagCost := flagFactor * (encoded.length + 1) ^ flagDegree
            let rowCost := rowFactor * (encoded.length + 1) ^ rowDegree
            (∀ i, c.workTapes (fields i) = tapeOfList (rowRequestWords request [] i)) →
            (∀ i, c.workTapePos (fields i) = 0) →
            (∀ i, c.workTapes (flagRegisters i) = tapeOfList []) →
            (∀ i, c.workTapePos (flagRegisters i) = 0) →
            (∀ i, c.workTapes (rowRegisters i) = tapeOfList []) →
            (∀ i, c.workTapePos (rowRegisters i) = 0) →
            RowsAt w (c.workTapes (writer 1)) start rows →
            c.workTapePos (writer 1) = entryPos w 0 (rows.length * k) start →
            let after := rowWriteCfg (fields 4) signal writer c request start rows next
            let time := 100 * (encoded.length + 1) + flagCost + rowCost + 4 * word.length + 15
            let space := 100 * (encoded.length + 1) + flagCost + rowCost + 4 * encoded.length +
              8 * word.length + 3 * (flagScratch + rowScratch) + 42 + 5 * K
            RunsBetween tm c after time space ∧
              RowsAt w (after.workTapes (writer 1)) start (rows ++ next.toList) := by
  obtain ⟨f, CF, DF, hFlag⟩ := rowActionFlag_polyTime.exists_runsBetween_onWords true
  obtain ⟨s, CR, DR, hRow⟩ := taggedRowWord_polyTime.exists_runsBetween_onWords true
  refine ⟨f, s, CF, DF, CR, DR, ?_⟩
  intro K fields flagRegisters rowRegisters writer signal hflagPack hrowPack hrowFlag hsource
    hdest hdestFlag
  obtain ⟨F, hF, flagger, hflag⟩ := hFlag flagRegisters
  obtain ⟨Q, hQ, encoder, hencode⟩ := hRow rowRegisters
  let emit := encoder.seq (writeTaggedCells.extendTapes writer)
  let guarded := branch signal emit (nop K Bool)
  refine ⟨_, inferInstance, ((prepareRowRequest.extendTapes fields).seq flagger).seq guarded, ?_⟩
  intro k input c w start rows reads response request encoded next word flagCost rowCost
    hfields hfieldHeads hflagBlank hflagHeads hrowBlank hrowHeads hrows hpos after time space
  let packed := Function.update c.workTapes (fields 4) (tapeOfList encoded)
  let checked := Function.update packed signal (tapeOfList (rowActionFlag request))
  let preparedCfg := { c with workTapes := packed }
  let checkedCfg := { c with workTapes := checked }
  have hp := prepareRowRequest_run request input c.inputPos.val
  dsimp only at hp
  rw [← rowRequestWords_update request [] encoded] at hp
  have hprepare := TransformsWordsAt.runsBetween_update fields c hp hfields hfieldHeads
  have hflagRun := hflag preparedCfg request
    (onWordsRegisters_update_source flagRegisters c.workTapes (fields 4) encoded
      hflagPack hflagBlank) hflagHeads
  have hprefix := hprepare.seq hflagRun
  have hflagWord : rowActionFlag request = flagWord next.isSome :=
    flag_rowFromResponse w reads response
  have hflagSize : (rowActionFlag request).length ≤ 1 := by
    rw [hflagWord]
    cases next.isSome <;> decide
  have hflagSym : checkedCfg.workTapeSymbols signal = (rowActionFlag request).head? := by
    change Function.update packed signal (tapeOfList (rowActionFlag request)) signal
      (c.workTapePos signal) = _
    rw [Function.update_self, hflagHeads _, tapeOfList_zero]
  have hchecked : checked (writer 1) = c.workTapes (writer 1) := by
    change Function.update (Function.update c.workTapes (fields 4) (tapeOfList encoded))
      signal (tapeOfList (rowActionFlag request)) (writer 1) = _
    rw [Function.update_of_ne hdestFlag, Function.update_of_ne hdest]
  let budget := rowCost + 4 * word.length + 7
  let rowSpace := rowCost + 2 * encoded.length + 8 * word.length + 3 * s + 22 + 2 * K
  have hfinish : RunsBetween guarded checkedCfg after (1 + budget) (K + rowSpace) := by
    have hchoose (h₁ : checkedCfg.workTapeSymbols signal ≠ none →
        RunsBetween emit checkedCfg after budget rowSpace)
        (h₂ : checkedCfg.workTapeSymbols signal = none →
          RunsBetween (nop K Bool) checkedCfg after budget (2 * K)) :
        RunsBetween guarded checkedCfg after (1 + budget) (K + rowSpace) :=
      (RunsBetween.branch signal h₁ h₂).mono le_rfl
        (by rw [max_eq_left (show 2 * K ≤ rowSpace by dsimp only [rowSpace]; omega)])
    cases hnext : next with
    | none =>
      have hblank : checkedCfg.workTapeSymbols signal = none := by
        rw [hflagSym, hflagWord, hnext]
        rfl
      refine hchoose (fun h => (h hblank).elim) fun _ => ?_
      simp only [after, rowWriteCfg, hnext, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact (RunsBetween.of_runFrom (runFrom_nop_withState checkedCfg)).mono
        (show 1 ≤ budget by dsimp only [budget]; omega) (by omega)
    | some row =>
      have hnonempty : checkedCfg.workTapeSymbols signal ≠ none := by
        rw [hflagSym, hflagWord, hnext]
        exact Option.some_ne_none _
      refine hchoose (fun _ => ?_) (fun h => (hnonempty h).elim)
      obtain ⟨action, hresp, hr, ha⟩ := rowFromResponse_some hnext
      have hword : word = rowCells w row := by simp only [word, hnext, Option.elim_some]
      let tagged := tagCells word
      let mid := { checkedCfg with
        workTapes := Function.update checked (writer 0) (tapeOfList tagged) }
      have hregistered (i : Fin (s + 3)) : checkedCfg.workTapes (rowRegisters i) =
          tapeOfList (onWordsRegisters s encoded i) := by
        change Function.update packed signal (tapeOfList (rowActionFlag request))
          (rowRegisters i) = _
        rw [Function.update_of_ne (hrowFlag i)]
        exact onWordsRegisters_update_source rowRegisters c.workTapes (fields 4) encoded hrowPack
          hrowBlank i
      have hencoded : encBits (taggedRowWord request) = tagged := by
        change taggedRowWord ⟨w, List.ofFn reads, response⟩ = tagCells word
        rw [hresp, hword, ← hr]
        exact taggedRowWord_of_row w row action ha
      have hr := hencode checkedCfg request hregistered hrowHeads
      rw [hencoded, ← hsource] at hr
      have hzero : c.workTapePos (writer 0) = 0 := hsource ▸ hrowHeads _
      have hsrc (j : ℕ) :
          mid.workTapes (writer 0) (mid.workTapePos (writer 0) + j) = tagged[j]? := by
        change Function.update checked (writer 0) (tapeOfList tagged) (writer 0)
          (c.workTapePos (writer 0) + j) = _
        rw [Function.update_self, hzero, zero_add, tapeOfList_ofNat]
      have hwrite := WriteTaggedCells.runsBetween_extendTapes writer mid word hsrc
      have hkeep : mid.workTapes (writer 1) = c.workTapes (writer 1) := by
        change Function.update checked (writer 0) (tapeOfList tagged) (writer 1) = _
        rw [Function.update_of_ne (writer.injective.ne (by decide : (1 : Fin 2) ≠ 0)), hchecked]
      have hhead : c.workTapePos (writer 1) + word.length =
          entryPos w 0 ((rows ++ [row]).length * k) start := by
        rw [hpos, hword, length_rowCells, List.length_append, List.length_singleton]
        simp only [entryPos, Nat.cast_zero, add_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.cast_ofNat]
        ring
      have hrun := hr.seq hwrite
      change RunsBetween emit checkedCfg { mid with
        workTapes := Function.update mid.workTapes (writer 1) (CopyBlock.writeBlock
          (mid.workTapes (writer 1)) (c.workTapePos (writer 1)) (fun z => word[z.toNat]?.getD none)
          word.length)
        workTapePos := Function.update (Function.update c.workTapePos (writer 0)
          (c.workTapePos (writer 0) + 2 * word.length)) (writer 1)
          (c.workTapePos (writer 1) + word.length) } _ _ at hrun
      rw [hkeep, hzero, zero_add, hhead] at hrun
      have htag : tagged.length = 2 * word.length := length_tagCells _
      have htime : rowCost + tagged.length + 6 + (2 * word.length + 1) = budget := by
        dsimp only [budget]
        omega
      have hemit := hrun.mono htime.le (show _ ≤ rowSpace by
        have hs : K - (s + 3) ≤ K := Nat.sub_le _ _
        have hw : K - 2 ≤ K := Nat.sub_le _ _
        change (rowCost + 2 * encoded.length + 2 * tagged.length + 3 * s + 18 +
          (K - (s + 3))) + (4 * word.length + 4 + (K - 2)) ≤ rowSpace
        dsimp only [rowSpace]
        omega)
      simpa only [after, rowWriteCfg, mid, checkedCfg, checked, packed, tagged, word, request,
        hnext, Option.elim_some, Option.toList_some, Option.isSome_some, ↓reduceIte] using hemit
  constructor
  · refine (hprefix.seq hfinish).mono ?_ ?_
    · change 100 * (encoded.length + 1) + (flagCost + (rowActionFlag request).length + 6) +
        (1 + budget) ≤ time
      dsimp only [budget, time]
      omega
    · have hp : K - 5 ≤ K := Nat.sub_le _ _
      have hf : K - (f + 3) ≤ K := Nat.sub_le _ _
      change (100 * (encoded.length + 1) + (K - 5)) +
        (flagCost + 2 * encoded.length + 2 * (rowActionFlag request).length + 3 * f + 18 +
          (K - (f + 3))) + (K + rowSpace) ≤ space
      dsimp only [rowSpace, space]
      omega
  · cases hnext : next with
    | none =>
      simp only [after, rowWriteCfg, hnext, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        Option.toList_none, List.append_nil]
      change RowsAt w (checked (writer 1)) start rows
      rw [hchecked]
      exact hrows
    | some row =>
      simp only [after, rowWriteCfg, hnext, Option.isSome_some, ↓reduceIte, Option.toList_some,
        Function.update_self, Option.elim_some, hpos]
      exact hrows.writeRow row

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
