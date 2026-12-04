/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.ReplayWindow
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.ReplayTraversal
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Branch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes
import Mathlib.Tactic.FinCases

/-!
# Consecutive native column checks

A check compares every claimed read in one column, rewinds the transcript header,
and advances to the next column and a fresh region of the simulation tape.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib WorkCell

variable {k : ℕ} {input : List Bool}

/-- Each backward row stride advances the simulated head by this many cells. -/
@[expose] public def scratchStride (w gap : ℕ) : ℕ := 4 * columnClock w gap 1

private def replayMount : Fin 5 ↪ Fin 8 := Fin.castAddEmb 3
private def rewindMount : Fin 4 ↪ Fin 8 := ⟨![1, 0, 5, 6], by decide⟩
private def nextMount : Fin 3 ↪ Fin 8 := ⟨![1, 0, 7], by decide⟩

/-- Run one column check, rewind the transcript and move to the next column.
The scratch window is advanced during the rewind. -/
public noncomputable def checkOneColumn :=
  (replayTapeFlag.extendTapes replayMount).seq
    ((rewindColumn.extendTapes rewindMount).seq ((shift 1).extendTapes nextMount))

/-- The clock of one complete pass and the moves needed before the next pass. -/
@[expose] public def checkOneColumnClock (w gap rows : ℕ) : ℕ :=
  columnClock w gap rows +
    (rewindColumnClock w gap (scratchStride w gap) rows + (2 * (2 + 2 * w) + 4))

/-- Tapes 0 and 1 are the simulation tape and transcript. Tapes 2 and 3 hold the
entry width and gap. Tape 4 holds the accumulated failure flag, and tapes 5, 6 and 7
hold the full row stride, scratch stride and single entry stride. -/
public structure ColumnReplayReady (w : ℕ) (rows : List (WorkTranscriptRow k)) (start : ℤ)
    (column : ℕ) (accepted : Bool) (c : Cfg 8 Bool Unit input) : Prop where
  /-- The complete time-ordered physical log. -/
  transcript : RowsAt w (c.workTapes 1) start rows
  /-- The cell used to stop the backward scan is in this blank prefix. -/
  blankBefore : ∀ z < start, c.workTapes 1 z = none
  /-- The transcript head is at the current column. -/
  cursor : c.workTapePos 1 = entryPos w 0 column start
  /-- The simulation can use the whole upcoming replay window without old data. -/
  scratch : FreshReplayWindow w (columnGap w k) rows.length (viewCfg (Fin.castAddEmb 3) c)
  /-- The template used to read and write a represented symbol. -/
  width : WidthAt (c.workTapes 2) (c.workTapePos 2) w
  /-- The template used to skip from one row to the next. -/
  gap : WidthAt (c.workTapes 3) (c.workTapePos 3) (columnGap w k)
  /-- The flag is blank if all columns so far have passed. -/
  flag : c.workTapes 4 =
    Function.update (fun _ => none) 0 (if accepted then none else some true)
  /-- The failure flag is a parked cell. -/
  flagPos : c.workTapePos 4 = 0
  /-- The template for rewinding through successive rows. -/
  rowStride : WidthAt (c.workTapes 5) (c.workTapePos 5) (2 + 2 * w + columnGap w k)
  /-- The template for moving the simulated head to the next rightward window. -/
  reserve : WidthAt (c.workTapes 6) (c.workTapePos 6) (scratchStride w (columnGap w k))
  /-- The template for moving to the next column. -/
  entryStride : WidthAt (c.workTapes 7) (c.workTapePos 7) (2 + 2 * w)
  /-- The native replay consumes its comparison bits internally. -/
  silent : c.output = []

private theorem mountRun {n m : ℕ} {Q : Type} (tm : MultiTapeTM n Bool Q)
    (e : Fin n ↪ Fin m) (c : Cfg m Bool Unit input) (dest : Cfg n Bool Unit input)
    (t : ℕ) (h : tm.runFrom ((viewCfg e c).withState (some tm.q₀)) t = dest.withState none) :
    RunsBetween (tm.extendTapes e) c (embed e dest c.workTapes c.workTapePos) t (m * (t + 1)) := by
  apply RunsBetween.of_runFrom
  rw [runFrom_extendTapes]
  change embed e (tm.runFrom ((viewCfg e c).withState (some tm.q₀)) t) c.workTapes c.workTapePos = _
  rw [h]
  rfl

private theorem embed_columnHeads {n : ℕ} (e : Fin 4 ↪ Fin n)
    (c : Cfg n Bool Unit input) (log scratch : ℤ) :
    embed e (columnHeads (viewCfg e c) log scratch) c.workTapes c.workTapePos =
      { c with workTapePos := (Function.update (Function.update c.workTapePos (e 0) log)
          (e 1) scratch) } := by
  refine Cfg.ext rfl rfl ?_ (funext fun j => ?_) rfl
  · change (embed e (viewCfg e c) c.workTapes c.workTapePos).workTapes = c.workTapes
    rw [embed_viewCfg]
  · by_cases hm : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hm
      rw [embed_workTapePos_embed]
      fin_cases i <;>
        simp [columnHeads, viewCfg, e.injective.eq_iff]
    · have h₀ : j ≠ e 0 := fun h => hm ⟨0, h.symm⟩
      have h₁ : j ≠ e 1 := fun h => hm ⟨1, h.symm⟩
      simp only [embed, partialInv_eq_none _ hm, Function.update_of_ne h₀, Function.update_of_ne h₁]

private theorem nextWindow (w gap rows : ℕ) (old last : ℤ) (cells : ℤ → Option Bool)
    (hpos : |last - old| ≤ (columnClock w gap rows : ℤ))
    (hblank : ∀ z > old + (columnClock w gap rows : ℤ), cells z = none) :
    ∀ z ≥ last + ((rows + 1 : ℕ) : ℤ) * (scratchStride w gap : ℤ) -
      (columnClock w gap rows : ℤ), cells z = none := by
  intro z hz
  have hm : 4 * columnClock w gap rows ≤ (rows + 1) * scratchStride w gap := by
    simp only [scratchStride, columnClock, one_mul]
    nlinarith
  have hmZ : (4 : ℤ) * columnClock w gap rows ≤ ↑(rows + 1) * ↑(scratchStride w gap) := by
    exact_mod_cast hm
  have hp := (abs_le.mp hpos).1
  have ht : (0 : ℤ) < columnClock w gap rows := by
    exact_mod_cast (show 0 < columnClock w gap rows from Nat.succ_pos _)
  exact hblank z (by omega)

/-- The native column check accumulates the semantic tape comparison and establishes
every register invariant for the next column. -/
public theorem checkOneColumn_run (c : Cfg 8 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (i : Fin k) (start : ℤ) (rows : List (WorkTranscriptRow k)) (accepted : Bool)
    (ready : ColumnReplayReady w rows start i accepted c)
    (hread : ∀ row ∈ rows, (eSym (row.read i)).length ≤ w)
    (hwrite : ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w) :
    ∃ after : Cfg 8 Bool Unit input,
      checkOneColumn.runFrom (c.withState (some checkOneColumn.q₀))
        (checkOneColumnClock w (columnGap w k) rows.length) = after.withState none ∧
      ColumnReplayReady w rows start (i.val + 1)
        (accepted && checkTape i Tape.blank rows) after ∧
      after.inputPos = c.inputPos ∧ after.workTapes 1 = c.workTapes 1 ∧
      (∀ j : Fin 8, 2 ≤ j.val → j ≠ 4 → after.workTapes j = c.workTapes j) ∧
      (∀ j : Fin 8, 2 ≤ j.val → after.workTapePos j = c.workTapePos j) := by
  let gap := columnGap w k
  let stride := 2 + 2 * w + gap
  let reserve := scratchStride w gap
  let t := columnClock w gap rows.length
  let tRewind := rewindColumnClock w gap reserve rows.length
  let src := viewCfg replayMount c
  have hc : ColumnAt w gap (src.workTapes 1) (src.workTapePos 1) i rows := by
    change ColumnAt w gap (c.workTapes 1) (c.workTapePos 1) i rows
    rw [ready.cursor]
    exact ready.transcript.column i
  have h := replayTapeFlag_run_fromWindow src hw i rows ready.width ready.gap hc hread hwrite
    ready.scratch accepted ready.flag ready.flagPos ready.silent
  let f := replayTapeFlag.runFrom (src.withState (some replayTapeFlag.q₀)) t
  change f.Halted ∧ f.inputPos = c.inputPos ∧ _ at h
  obtain ⟨halt, hin, hout, logWord, widthWord, gapWord, logHead, widthHead, gapHead, flagHead,
    flagWord, scratchHead, scratchTail⟩ := h
  let c₁ := embed replayMount (f.withState (none : Option Unit)) c.workTapes c.workTapePos
  have hReplay : RunsBetween (replayTapeFlag.extendTapes replayMount) c c₁ t (8 * (t + 1)) := by
    apply mountRun
    exact Cfg.ext halt rfl rfl rfl rfl
  have fWord (j : Fin 5) : c₁.workTapes (replayMount j) = f.workTapes j :=
    embed_workTapes_embed ..
  have fPos (j : Fin 5) : c₁.workTapePos (replayMount j) = f.workTapePos j :=
    embed_workTapePos_embed ..
  have extra (j : Fin 3) : c₁.workTapes (Fin.natAdd 5 j) = c.workTapes (Fin.natAdd 5 j) ∧
      c₁.workTapePos (Fin.natAdd 5 j) = c.workTapePos (Fin.natAdd 5 j) := by
    simp only [c₁, replayMount, embed_castAdd, Fin.append_right, and_self]
  have hw₁ : c₁.workTapes 1 = c.workTapes 1 := (fWord 1).trans logWord
  have extraWidth (j : Fin 3) (radius : ℕ)
      (hw : WidthAt (c.workTapes (Fin.natAdd 5 j)) (c.workTapePos (Fin.natAdd 5 j)) radius) :
      WidthAt (c₁.workTapes (Fin.natAdd 5 j)) (c₁.workTapePos (Fin.natAdd 5 j)) radius := by
    rwa [(extra j).1, (extra j).2]
  have hs₅ := extraWidth 0 _ ready.rowStride
  have hs₆ := extraWidth 1 _ ready.reserve
  have hs₇ := extraWidth 2 _ ready.entryStride
  let source := viewCfg rewindMount c₁
  let origin := entryPos w 0 i start
  have hcol : ColumnAt w gap (source.workTapes 0) origin i rows := by
    change ColumnAt w gap (c₁.workTapes 1) origin i rows
    rw [hw₁]
    exact ready.transcript.column i
  have hcur : source.workTapePos 0 = entryPos w gap rows.length origin := by
    change c₁.workTapePos 1 = _
    rw [show c₁.workTapePos 1 = f.workTapePos 1 from fPos 1, logHead]
    exact congrArg (entryPos w gap rows.length) ready.cursor
  have hsentinel : source.workTapes 0 (origin - (2 + 2 * (w : ℤ) + gap)) = none := by
    change c₁.workTapes 1 _ = _
    rw [hw₁]
    apply ready.blankBefore
    have hk : k - 1 + 1 = k := Nat.sub_add_cancel (by have := i.isLt; omega)
    have hkZ : ((k - 1 : ℕ) : ℤ) + 1 = k := by exact_mod_cast hk
    have hs : (i : ℤ) < k := by exact_mod_cast i.isLt
    have hx : 0 < (2 + 2 * (w : ℤ)) := by positivity
    have hprod := mul_lt_mul_of_pos_right hs hx
    dsimp only [origin, entryPos, gap, columnGap]
    push_cast
    nlinarith
  let scratchEnd := c₁.workTapePos 0 + ((rows.length + 1 : ℕ) : ℤ) * reserve
  let dest := columnHeads source origin scratchEnd
  let c₂ := embed rewindMount dest c₁.workTapes c₁.workTapePos
  have hRewind : RunsBetween (rewindColumn.extendTapes rewindMount) c₁ c₂
      tRewind (8 * (tRewind + 1)) := by
    apply mountRun
    exact rewindColumn_run source i origin rows hcol hcur hs₅ hs₆ hsentinel
  have hc₂ : c₂ = { c₁ with workTapePos :=
      (Function.update (Function.update c₁.workTapePos 1 origin) 0 scratchEnd) } :=
    embed_columnHeads rewindMount c₁ origin scratchEnd
  have wt₂ : c₂.workTapes = c₁.workTapes := by rw [hc₂]
  have pSim : c₂.workTapePos 0 = scratchEnd := by simp [hc₂]
  have pLog : c₂.workTapePos 1 = origin := by simp [hc₂]
  have pOther (j : Fin 8) (hj : 2 ≤ j.val) : c₂.workTapePos j = c₁.workTapePos j := by
    have h₀ : j ≠ 0 := fun h => by rw [h] at hj; contradiction
    have h₁ : j ≠ 1 := fun h => by rw [h] at hj; contradiction
    simp only [hc₂, Function.update_of_ne h₀, Function.update_of_ne h₁]
  let endPos := origin + (2 + 2 * (w : ℤ))
  let after := { c₂ with workTapePos := Function.update c₂.workTapePos 1 endPos }
  have hNext := shift_extendTapes_run nextMount c₂ (2 + 2 * w) 1 (by
    change WidthAt (c₂.workTapes 7) (c₂.workTapePos 7) _
    rw [wt₂, pOther 7 (by decide)]
    exact hs₇)
  have hMove : RunsBetween ((shift 1).extendTapes nextMount) c₂ after (2 * (2 + 2 * w) + 4)
      (8 * (2 * (2 + 2 * w) + 5)) := by
    apply RunsBetween.of_runFrom
    have he : nextMount 0 = 1 := rfl
    simp only [he, SignType.coe_one, mul_one, pLog, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      after, endPos] at hNext ⊢
    exact hNext
  have words (j : Fin 8) : after.workTapes j = c₁.workTapes j := congrFun wt₂ j
  have otherWord (j : Fin 8) (hj : 2 ≤ j.val) (hne : j ≠ 4) :
      after.workTapes j = c.workTapes j := by
    fin_cases j
    · exact ((by decide : ¬ 2 ≤ (0 : Fin 8).val) hj).elim
    · exact ((by decide : ¬ 2 ≤ (1 : Fin 8).val) hj).elim
    · exact (words 2).trans ((fWord 2).trans widthWord)
    · exact (words 3).trans ((fWord 3).trans gapWord)
    · exact (hne rfl).elim
    · exact (words 5).trans (extra 0).1
    · exact (words 6).trans (extra 1).1
    · exact (words 7).trans (extra 2).1
  have otherHead (j : Fin 8) (hj : 2 ≤ j.val) : after.workTapePos j = c.workTapePos j := by
    have hne : j ≠ 1 := fun h => by rw [h] at hj; contradiction
    change Function.update c₂.workTapePos 1 endPos j = _
    rw [Function.update_of_ne hne, pOther j hj]
    fin_cases j
    · exact ((by decide : ¬ 2 ≤ (0 : Fin 8).val) hj).elim
    · exact ((by decide : ¬ 2 ≤ (1 : Fin 8).val) hj).elim
    · exact (fPos 2).trans widthHead
    · exact (fPos 3).trans gapHead
    · exact (fPos 4).trans (flagHead.trans ready.flagPos.symm)
    · exact (extra 0).2
    · exact (extra 1).2
    · exact (extra 2).2
  have moveLog : after.workTapePos 1 = entryPos w 0 (i.val + 1) start := by
    simp only [after, Function.update_self, endPos, origin, entryPos]
    push_cast
    ring
  have moveScratch : after.workTapePos 0 = scratchEnd := by
    simp only [after, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1), pSim]
  have afterLog := (words 1).trans hw₁
  refine ⟨after, (hReplay.seq (hRewind.seq hMove)).1, ?_, hin, afterLog, otherWord, otherHead⟩
  refine ⟨?_, ?_, moveLog, ?_, ?_, ?_, (words 4).trans ((fWord 4).trans flagWord),
    (otherHead 4 (by decide)).trans ready.flagPos, ?_, ?_, ?_, hout⟩
  · rw [afterLog]
    exact ready.transcript
  · rw [afterLog]
    exact ready.blankBefore
  · change ∀ z ≥ after.workTapePos 0 - (columnClock w gap rows.length : ℤ),
      after.workTapes 0 z = none
    rw [moveScratch, words]
    exact nextWindow w gap rows.length (c.workTapePos 0) (c₁.workTapePos 0) _
      (by rw [show c₁.workTapePos 0 = f.workTapePos 0 from fPos 0]; exact scratchHead)
      (by rw [show c₁.workTapes 0 = f.workTapes 0 from fWord 0]; exact scratchTail)
  · rw [otherWord 2 (by decide) (by decide), otherHead 2 (by decide)]
    exact ready.width
  · rw [otherWord 3 (by decide) (by decide), otherHead 3 (by decide)]
    exact ready.gap
  · rw [otherWord 5 (by decide) (by decide), otherHead 5 (by decide)]
    exact ready.rowStride
  · rw [otherWord 6 (by decide) (by decide), otherHead 6 (by decide)]
    exact ready.reserve
  · rw [otherWord 7 (by decide) (by decide), otherHead 7 (by decide)]
    exact ready.entryStride

private def passMount : Fin 8 ↪ Fin 9 := Fin.castSuccEmb

private def bumpColumn : MultiTapeTM 9 Bool Unit :=
  ofTr () fun _ _ _ =>
    ⟨0, fun j => (none, if j = Fin.last 8 then 1 else 0), none, none⟩

private noncomputable def checkAndCount := (checkOneColumn.extendTapes passMount).seq bumpColumn

/-- Check each work tape in turn. Tape 8 holds a unary word giving the number of columns. -/
public noncomputable def checkColumns := whileCond (fun _ work => (work (Fin.last 8)).isSome)
  checkAndCount

private def bumpCfg (c : Cfg 9 Bool Unit input) : Cfg 9 Bool Unit input :=
  { c with workTapePos := (Function.update c.workTapePos (Fin.last 8)
      (c.workTapePos (Fin.last 8) + 1)) }

private theorem bumpColumn_run (c : Cfg 9 Bool Unit input) :
    RunsBetween bumpColumn c (bumpCfg c) 1 18 := by
  apply RunsBetween.of_runFrom
  rw [runFrom_one, step_of_state (q := ()) rfl, bumpColumn, tr_ofTr]
  refine Cfg.ext rfl (by simp [Action.apply, Cfg.withState, bumpCfg]) rfl (funext fun j => ?_)
    (by simp [Action.apply, Cfg.withState, bumpCfg])
  by_cases hj : j = Fin.last 8
  · subst j
    simp [Action.apply, bumpCfg, Cfg.withState]
  · have hn : j ≠ (8 : Fin 9) := hj
    simp [Action.apply, bumpCfg, Cfg.withState, hn]

private def countedReady (w : ℕ) (rows : List (WorkTranscriptRow k)) (start : ℤ)
    (column : ℕ) (accepted : Bool) (c : Cfg 9 Bool Unit input) : Prop :=
  ColumnReplayReady w rows start column accepted (viewCfg passMount c) ∧
    c.workTapes (Fin.last 8) = tapeOfList (encUnary k) ∧
    c.workTapePos (Fin.last 8) = (column : ℤ)

private theorem checkAndCount_run (c : Cfg 9 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (i : Fin k) (start : ℤ) (rows : List (WorkTranscriptRow k)) (accepted : Bool)
    (ready : countedReady w rows start i accepted c)
    (hread : ∀ row ∈ rows, (eSym (row.read i)).length ≤ w)
    (hwrite : ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w) :
    let t := checkOneColumnClock w (columnGap w k) rows.length + 1
    let final := (checkAndCount.runFrom (c.withState (some checkAndCount.q₀)) t).withState
      (none : Option Unit)
    RunsBetween checkAndCount c final t (9 * (t + 1) + 18) ∧
      countedReady w rows start (i.val + 1) (accepted && checkTape i Tape.blank rows) final := by
  intro t final
  obtain ⟨dest, hpass, hready, -, -, -, -⟩ :=
    checkOneColumn_run (viewCfg passMount c) hw i start rows accepted ready.1 hread hwrite
  let target := dest.withState (none : Option Unit)
  have htarget : ColumnReplayReady w rows start (i.val + 1)
      (accepted && checkTape i Tape.blank rows) target :=
    ⟨hready.transcript, hready.blankBefore, hready.cursor, hready.scratch, hready.width,
      hready.gap, hready.flag, hready.flagPos, hready.rowStride, hready.reserve,
      hready.entryStride, hready.silent⟩
  let mid := embed passMount target c.workTapes c.workTapePos
  have hm := mountRun checkOneColumn passMount c target _ hpass
  have hrun := hm.seq (bumpColumn_run mid)
  have he : final = bumpCfg mid := by
    change (checkAndCount.runFrom (c.withState (some checkAndCount.q₀)) t).withState
      (none : Option Unit) = _
    dsimp only [checkAndCount, t]
    rw [hrun.1]
    rfl
  have hl : Fin.last 8 ∉ Set.range passMount := by
    rintro ⟨j, hj⟩
    exact Fin.castSucc_ne_last j hj
  rw [he]
  refine ⟨hrun.mono le_rfl (by dsimp only [t]; omega), ?_, ?_, ?_⟩
  · have hc : viewCfg passMount (bumpCfg mid) = viewCfg passMount mid := by
      refine Cfg.ext rfl rfl rfl (funext fun j => ?_) rfl
      have hne : passMount j ≠ Fin.last 8 := fun h => hl ⟨j, h⟩
      simp only [viewCfg, bumpCfg, Function.update_of_ne hne]
    rw [hc, viewCfg_embed]
    exact htarget
  · simpa only [bumpCfg, mid, embed, partialInv_eq_none _ hl] using ready.2.1
  · simp only [bumpCfg, Function.update_self, mid, embed, partialInv_eq_none _ hl]
    exact (congrArg (· + 1) ready.2.2).trans (by push_cast; rfl)

private theorem counterSymbol (c : Cfg 9 Bool Unit input) {w column : ℕ}
    {start : ℤ} {rows : List (WorkTranscriptRow k)} {accepted : Bool}
    (ready : countedReady w rows start column accepted c) :
    (c.workTapeSymbols (Fin.last 8)).isSome = decide (column < k) := by
  simp only [Cfg.workTapeSymbols, ready.2.1, ready.2.2, encUnary_apply]
  by_cases h : column < k
  · simp [tapeOfList, h]
  · simp [tapeOfList, h]

/-- The clock for checking all work tapes, including each guard and counter step. -/
@[expose] public def checkColumnsClock (w k rows : ℕ) : ℕ :=
  k * (checkOneColumnClock w (columnGap w k) rows + 2) + 1

/-- The all-column clock has a uniform linear envelope in the row count,
with a coefficient that depends only on the entry width and number of columns. -/
private theorem checkColumnsClock_le (w k rows : ℕ) :
    checkColumnsClock w k rows ≤ (rows + 1) * checkColumnsClock w k 1 := by
  simp only [checkColumnsClock, checkOneColumnClock, rewindColumnClock, columnClock, one_mul]
  ring_nf
  omega

/-- A fixed native loop checks all columns. It records their conjunction in the work flag,
including the empty-column case, within a clock linear in the transcript's row count. -/
public theorem checkColumns_run (c : Cfg 9 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (start : ℤ) (rows : List (WorkTranscriptRow k))
    (ready : ColumnReplayReady w rows start 0 true (viewCfg (Fin.castSuccEmb : Fin 8 ↪ Fin 9) c))
    (counter : c.workTapes (Fin.last 8) = tapeOfList (encUnary k))
    (counterPos : c.workTapePos (Fin.last 8) = 0)
    (hread : ∀ i : Fin k, ∀ row ∈ rows, (eSym (row.read i)).length ≤ w)
    (hwrite : ∀ i : Fin k, ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w) :
    let clock := checkColumnsClock w k rows.length
    let result := checkColumns.runFrom (c.withState (some checkColumns.q₀)) clock
    result.Halted ∧ result.output = [] ∧ result.workTapePos 4 = 0 ∧
      (result.workTapeSymbols 4 = none ↔ ∀ i : Fin k, checkTape i Tape.blank rows = true) := by
  intro clock result
  let body := checkOneColumnClock w (columnGap w k) rows.length + 1
  let cfg (n : ℕ) := Nat.rec (motive := fun _ => Cfg 9 Bool Unit input) c (fun _ p =>
    (checkAndCount.runFrom (p.withState (some checkAndCount.q₀)) body).withState
      (none : Option Unit)) n
  let accepted (n : ℕ) := ((List.finRange k).take n).all (fun i => checkTape i Tape.blank rows)
  have init : countedReady w rows start 0 (accepted 0) (cfg 0) :=
    ⟨ready, counter, counterPos⟩
  have next (n : ℕ) (hn : n < k) :
      accepted (n + 1) = (accepted n && checkTape (⟨n, hn⟩ : Fin k) Tape.blank rows) := by
    have hm : n < (List.finRange k).length := by simpa using hn
    simp only [accepted, List.take_succ_eq_append_getElem hm, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, List.getElem_finRange]
    rfl
  have bounded (n : ℕ) (hn : n ≤ k) : countedReady w rows start n (accepted n) (cfg n) := by
    induction n with
    | zero => exact init
    | succ n ih =>
      have hn' : n < k := Nat.lt_of_succ_le hn
      let i : Fin k := ⟨n, hn'⟩
      rw [next n hn']
      exact (checkAndCount_run (cfg n) hw i start rows (accepted n) (ih hn'.le)
        (hread i) (hwrite i)).2
  have run (n : ℕ) (hn : n < k) :
      ((cfg n).workTapeSymbols (Fin.last 8)).isSome ∧
        RunsBetween checkAndCount (cfg n) (cfg (n + 1)) body (9 * (body + 1) + 18) := by
    let i : Fin k := ⟨n, hn⟩
    have hz := bounded n hn.le
    exact ⟨(counterSymbol (cfg n) hz).trans (decide_eq_true hn),
      (checkAndCount_run (cfg n) hw i start rows (accepted n) hz (hread i) (hwrite i)).1⟩
  have hr := bounded k le_rfl
  have done : ((cfg k).workTapeSymbols (Fin.last 8)).isSome = false :=
    (counterSymbol (cfg k) hr).trans (decide_eq_false (lt_irrefl k))
  have hs := runsBetween_whileCond (c := fun _ work => (work (Fin.last 8)).isSome) cfg k
      (fun _ => body) (fun _ => 9 * (body + 1) + 18) run done
  have he : result = (cfg k).withState none := by
    change checkColumns.runFrom (c.withState (some checkColumns.q₀)) clock = _
    have hlen : body + 1 = checkOneColumnClock w (columnGap w k) rows.length + 2 := rfl
    have hzero : cfg 0 = c := rfl
    simpa only [checkColumns, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id,
      hlen, hzero, clock, checkColumnsClock] using hs.1
  have hhead : (cfg k).workTapePos 4 = 0 := hr.1.flagPos
  have hflag : (cfg k).workTapes 4 0 = if accepted k then none else some true := by
    change (viewCfg passMount (cfg k)).workTapes 4 0 = _
    rw [hr.1.flag, Function.update_self]
  rw [he]
  refine ⟨rfl, hr.1.silent, hhead, ?_⟩
  change (cfg k).workTapes 4 ((cfg k).workTapePos 4) = none ↔ _
  rw [hhead, hflag]
  have hall : accepted k = true ↔ ∀ i : Fin k, checkTape i Tape.blank rows = true := by
    have htake : (List.finRange k).take k = List.finRange k :=
      List.take_of_length_le (by simp)
    simp [accepted, htake, List.all_eq_true]
  cases ha : accepted k <;> simp [ha, ← hall]

private def frontierMount : Fin 4 ↪ Fin 9 := rewindMount.trans passMount

private noncomputable def prepareReplay :=
  branch (Fin.last 8) (rewindColumn.extendTapes frontierMount) (nop 9 Bool)

/-- Check the work tapes starting at the append frontier of a completed transcript.
An empty list of columns needs no initial rewind. -/
public noncomputable def checkColumnsFromFrontier := prepareReplay.seq checkColumns

/-- The clock for the initial rewind and the subsequent column checks. -/
@[expose] public def checkColumnsFromFrontierClock (w k rows : ℕ) : ℕ :=
  1 + rewindColumnClock w (columnGap w k) (scratchStride w (columnGap w k)) rows +
    checkColumnsClock w k rows

/-- Replaying from the append frontier has a clock linear in the row count. -/
public theorem checkColumnsFromFrontierClock_le (w k rows : ℕ) :
    checkColumnsFromFrontierClock w k rows ≤
      (rows + 1) * checkColumnsFromFrontierClock w k 1 := by
  let gap := columnGap w k
  let stride := scratchStride w gap
  have rewind : rewindColumnClock w gap stride rows ≤
      (rows + 1) * rewindColumnClock w gap stride 1 := by
    simp only [rewindColumnClock]
    nlinarith
  have traversal := checkColumnsClock_le w k rows
  simp only [checkColumnsFromFrontierClock, Nat.mul_add, Nat.mul_one]
  change 1 + rewindColumnClock w gap stride rows + checkColumnsClock w k rows ≤
    rows + 1 + (rows + 1) * rewindColumnClock w gap stride 1 +
      (rows + 1) * checkColumnsClock w k 1
  omega

/-- Replay starting at the append frontier. On termination the work flag is blank exactly
when every column agrees with the tape semantics on a blank simulated work tape. -/
public theorem checkColumnsFromFrontier_run (c : Cfg 9 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (start : ℤ) (rows : List (WorkTranscriptRow k))
    (ready : ColumnReplayReady w rows start (rows.length * k) true
      (viewCfg (Fin.castSuccEmb : Fin 8 ↪ Fin 9) c))
    (counter : c.workTapes (Fin.last 8) = tapeOfList (encUnary k))
    (counterPos : c.workTapePos (Fin.last 8) = 0)
    (hread : ∀ i : Fin k, ∀ row ∈ rows, (eSym (row.read i)).length ≤ w)
    (hwrite : ∀ i : Fin k, ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w) :
    let result := checkColumnsFromFrontier.runFrom
      (c.withState (some checkColumnsFromFrontier.q₀))
      (checkColumnsFromFrontierClock w k rows.length)
    result.Halted ∧ result.output = [] ∧ result.workTapePos 4 = 0 ∧
      (result.workTapeSymbols 4 = none ↔ ∀ i : Fin k, checkTape i Tape.blank rows = true) := by
  intro result
  let gap := columnGap w k
  let stride := scratchStride w gap
  let t := rewindColumnClock w gap stride rows.length
  have guard : c.workTapeSymbols (Fin.last 8) = none ↔ k = 0 := by
    simp only [Cfg.workTapeSymbols, counter, counterPos, encUnary_apply]
    by_cases hz : 0 < k
    · simp [tapeOfList, hz, Nat.ne_of_gt hz]
    · simp [tapeOfList, Nat.eq_zero_of_not_pos hz]
  obtain ⟨mid, prep, midReady, midCounter, midCounterPos⟩ :
      ∃ mid : Cfg 9 Bool Unit input,
        RunsBetween prepareReplay c mid (1 + t) (9 + max (9 * (t + 1)) 18) ∧
        ColumnReplayReady w rows start 0 true (viewCfg passMount mid) ∧
        mid.workTapes (Fin.last 8) = tapeOfList (encUnary k) ∧
        mid.workTapePos (Fin.last 8) = 0 := by
    by_cases hk : 0 < k
    · let scratch := c.workTapePos 0 + ((rows.length + 1 : ℕ) : ℤ) * stride
      let dest := columnHeads (viewCfg frontierMount c) start scratch
      let mid := embed frontierMount dest c.workTapes c.workTapePos
      have hmid : mid = { c with workTapePos :=
          (Function.update (Function.update c.workTapePos 1 start) 0 scratch) } :=
        embed_columnHeads frontierMount c start scratch
      have hrewind : RunsBetween (rewindColumn.extendTapes frontierMount) c mid t
          (9 * (t + 1)) := by
        apply mountRun
        exact rewindColumn_run_fromFrontier (viewCfg frontierMount c) hk start rows
          ready.transcript ready.cursor ready.rowStride ready.reserve ready.blankBefore
      refine ⟨mid, RunsBetween.branch (Fin.last 8) (fun _ => hrewind) (fun h => ?_),
        ?_, ?_, ?_⟩
      · exact (hk.ne' (guard.mp h)).elim
      · rw [hmid]
        refine ⟨ready.transcript, ready.blankBefore, ?_, ?_, ?_, ?_, ready.flag,
          ?_, ?_, ?_, ?_, ready.silent⟩
        · simp [viewCfg, passMount, entryPos]
        · intro z hz
          apply ready.scratch
          have hmove : c.workTapePos 0 ≤ scratch := by
            dsimp only [scratch]
            exact le_add_of_nonneg_right (by positivity)
          change z ≥ Function.update (Function.update c.workTapePos 1 start) 0 scratch 0 -
            (columnClock w gap rows.length : ℤ) at hz
          rw [Function.update_self] at hz
          change z ≥ c.workTapePos 0 - (columnClock w gap rows.length : ℤ)
          omega
        · simpa [viewCfg, passMount] using ready.width
        · simpa [viewCfg, passMount] using ready.gap
        · simpa [viewCfg, passMount] using ready.flagPos
        · simpa [viewCfg, passMount] using ready.rowStride
        · simpa [viewCfg, passMount] using ready.reserve
        · simpa [viewCfg, passMount] using ready.entryStride
      · simpa only [hmid] using counter
      · simpa [hmid] using counterPos
    · have hblank := guard.mpr (Nat.eq_zero_of_not_pos hk)
      have hnop : RunsBetween (nop 9 Bool) c c 1 18 :=
        RunsBetween.of_runFrom (runFrom_nop_withState c)
      have ht : 1 ≤ t := by dsimp only [t, rewindColumnClock]; omega
      refine ⟨c, RunsBetween.branch (Fin.last 8) (fun h => (h hblank).elim)
        (fun _ => hnop.mono ht le_rfl), ?_, counter, counterPos⟩
      simpa only [passMount, Nat.eq_zero_of_not_pos hk, Nat.mul_zero] using ready
  let endCfg := checkColumns.runFrom (mid.withState (some checkColumns.q₀))
    (checkColumnsClock w k rows.length)
  have he := checkColumns_run mid hw start rows midReady midCounter midCounterPos hread hwrite
  have hcheck : RunsBetween checkColumns mid (endCfg.withState (none : Option Unit))
      (checkColumnsClock w k rows.length) (9 * (checkColumnsClock w k rows.length + 1)) :=
    RunsBetween.of_runFrom (Cfg.ext he.1 rfl rfl rfl rfl)
  have hr : result = (endCfg.withState (none : Option Unit)).withState none :=
    (prep.seq hcheck).1
  rw [hr]
  exact ⟨rfl, he.2.1, he.2.2.1, he.2.2.2⟩

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
