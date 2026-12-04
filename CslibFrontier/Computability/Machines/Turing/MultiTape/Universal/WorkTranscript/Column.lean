/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Replay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputFlag
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.FinCases

/-!
# Replaying a transcript column with a native machine

The transcript head advances from one entry in the selected column to the next,
skipping the intervening fields of other columns. The simulated tape is stored in
place. The entry and gap width templates are reused after each entry.
The native pass emits one agreement bit per entry, with a linear bound in the number
of rows for each fixed entry width and gap. Taking the conjunction of these bits gives the
semantic work-tape check.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open WorkCell

variable {k : ℕ} {input : List Bool}

/-- The physical address of a row's header in its column. -/
@[expose] public def entryPos (w gap n : ℕ) (start : ℤ) : ℤ :=
  start + n * (2 + 2 * (w : ℤ) + gap)

/-- The selected column is separated by a fixed gap between entries, ending at a blank flag. -/
public structure ColumnAt (w gap : ℕ) (cells : ℤ → Option Bool) (start : ℤ)
    (i : Fin k) (rows : List (WorkTranscriptRow k)) : Prop where
  /-- The physical entry at each row matches that row's read and action on this tape. -/
  entry : ∀ j : Fin rows.length,
    EntryAt w cells (entryPos w gap j start) (rows[j].read i) (rows[j].action i)
  /-- The next flag after the last row is blank. -/
  endFlag : cells (entryPos w gap rows.length start) = none

/-- A transcript written in time order, with all work-tape entries of one step stored
consecutively. The cells beyond the last row are blank. -/
public structure RowsAt (w : ℕ) (cells : ℤ → Option Bool) (start : ℤ)
    (rows : List (WorkTranscriptRow k)) : Prop where
  /-- The entries in each row are indexed by tape number. -/
  entry : ∀ (j : Fin rows.length) (i : Fin k),
    EntryAt w cells (entryPos w 0 (j * k + i) start) (rows[j].read i) (rows[j].action i)
  /-- The unwritten part starts immediately after the final row. -/
  blankFrom : ∀ z ≥ entryPos w 0 (rows.length * k) start, cells z = none

/-- The gap between entries in one column of the time-ordered log. -/
@[expose] public def columnGap (w k : ℕ) : ℕ := (k - 1) * (2 + 2 * w)

/-- The row-major address and the strided-column address select the same entry. -/
public theorem entryPos_column (w : ℕ) (start : ℤ) (i : Fin k) (j : ℕ) :
    entryPos w (columnGap w k) j (entryPos w 0 i start) =
      entryPos w 0 (j * k + i) start := by
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel (by have := i.isLt; omega)
  have hki : ((k - 1 : ℕ) : ℤ) + 1 = k := by exact_mod_cast hk
  have hstride : 2 + 2 * (w : ℤ) + ↑(columnGap w k) = k * (2 + 2 * (w : ℤ)) := by
    unfold columnGap
    push_cast only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    calc
      _ = (↑(k - 1 : ℕ) + 1) * (2 + 2 * (w : ℤ)) := by ring
      _ = _ := by rw [hki]
  unfold entryPos
  rw [hstride]
  push_cast
  ring

/-- Replay can use the time-ordered tape directly. Each pass skips the entries belonging
to the other work tapes and ends inside the blank suffix. -/
public theorem RowsAt.column {w : ℕ} {cells : ℤ → Option Bool} {start : ℤ}
    {rows : List (WorkTranscriptRow k)} (h : RowsAt w cells start rows) (i : Fin k) :
    ColumnAt w (columnGap w k) cells (entryPos w 0 i start) i rows := by
  constructor
  · intro j
    rw [entryPos_column]
    exact h.entry j i
  · rw [entryPos_column]
    apply h.blankFrom
    simp only [entryPos, Nat.cast_zero, add_zero]
    gcongr
    omega

/-- The physical cells of a row, with the work tapes ordered by their indices. -/
@[expose] public def rowCells (w : ℕ) (row : WorkTranscriptRow k) : List (Option Bool) :=
  (List.finRange k).flatMap fun i => entryCells w (row.read i) (row.action i)

@[simp]
public theorem length_rowCells (w : ℕ) (row : WorkTranscriptRow k) :
    (rowCells w row).length = k * (2 + 2 * w) := by
  rw [rowCells, List.length_flatMap_of_forall_length_eq (fun _ _ => length_entryCells ..)]
  simp [Nat.mul_comm]

private theorem entryAt_congr {w : ℕ} {a : TapeAct} {report : Option ℕ} {start : ℤ}
    {cells cells' : ℤ → Option Bool} (h : EntryAt w cells start report a)
    (heq : ∀ z, start ≤ z → z < start + (2 + 2 * (w : ℤ)) → cells' z = cells z) :
    EntryAt w cells' start report a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq _ le_rfl (by omega), h.writeFlag]
  · rw [heq _ (by omega) (by omega), h.direction]
  · intro j h0 hw
    rw [heq _ (by omega) (by omega), h.readBlock j h0 hw]
  · intro v hv j h0 hw
    rw [heq _ (by omega) (by omega), h.writeBlock v hv j h0 hw]

/-- Writing a row at the frontier preserves all earlier entries and extends the time-ordered
layout by one step. The width and the logical tape count are unchanged. -/
public theorem RowsAt.writeRow {w : ℕ} {cells : ℤ → Option Bool} {start : ℤ}
    {rows : List (WorkTranscriptRow k)} (h : RowsAt w cells start rows)
    (row : WorkTranscriptRow k) :
    let next := entryPos w 0 (rows.length * k) start
    let word := rowCells w row
    RowsAt w (CopyBlock.writeBlock cells next (fun z => word[z.toNat]?.getD none) word.length)
      start (rows ++ [row]) := by
  intro next word
  have hw : word.length = k * (2 + 2 * w) := length_rowCells ..
  let width := 2 + 2 * w
  have hwidth : (width : ℤ) = 2 + 2 * (w : ℤ) := by simp [width]
  have hadd (a b : ℕ) :
      entryPos w 0 (a + b) start = entryPos w 0 a start + b * (width : ℤ) := by
    simp only [entryPos, Nat.cast_zero, add_zero, Nat.cast_add, hwidth, add_mul, add_assoc]
  constructor
  · intro j i
    change EntryAt w _ _ (((rows ++ [row])[j.val]'j.isLt).read i)
      (((rows ++ [row])[j.val]'j.isLt).action i)
    by_cases hj : j.val < rows.length
    · have hlt : j.val * k + i.val + 1 ≤ rows.length * k := by
        simpa only [Nat.mul_comm] using
          Nat.succ_le_of_lt (Nat.mul_add_lt_mul_of_lt_of_lt hj i.isLt)
      rw [List.getElem_append_left hj]
      refine entryAt_congr (h.entry ⟨j, hj⟩ i) fun z _ hz => ?_
      apply CopyBlock.writeBlock_apply_of_outside
      left
      have hnext : entryPos w 0 (j.val * k + i.val) start + (width : ℤ) ≤ next := by
        have hs : entryPos w 0 (j.val * k + i.val + 1) start =
            entryPos w 0 (j.val * k + i.val) start + (width : ℤ) := by
          simpa using hadd (j.val * k + i.val) 1
        rw [← hs]
        simp only [entryPos, next, Nat.cast_zero, add_zero, ← hwidth]
        have hcast : ((j.val * k + i.val + 1 : ℕ) : ℤ) ≤ (rows.length * k : ℕ) := by
          exact_mod_cast hlt
        exact add_le_add_right (Int.mul_le_mul_of_nonneg_right hcast (Int.natCast_nonneg width)) _
      rw [← hwidth] at hz
      exact hz.trans_le hnext
    · have hlast : j.val = rows.length := by
        have := j.isLt
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hrow : (rows ++ [row])[j.val] = row := by
        rw [List.getElem_append_right (by omega : rows.length ≤ j.val)]
        simp only [hlast, Nat.sub_self, List.getElem_cons_zero]
      rw [hrow, hlast, hadd]
      refine entryAt_of_entryCells w (row.read i) (row.action i) _ _ fun n hn => ?_
      have hn' : n < width := by simpa [width] using hn
      have hindex : i.val * width + n < word.length := by
        rw [hw]
        change i.val * width + n < k * width
        simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt i.isLt hn'
      have hpos : (next + i.val * (width : ℤ)) + n = next + (i.val * width + n : ℕ) := by
        push_cast
        ring
      rw [hpos, CopyBlock.writeBlock_apply _ _ _ hindex, Int.toNat_natCast]
      have hget := List.getElem?_flatMap_mul_add (List.finRange k)
        (fun i => entryCells w (row.read i) (row.action i)) width
        (fun _ _ => length_entryCells ..) (i := i.val) (by simp) hn'
      change (rowCells w row)[i.val * width + n]? = _ at hget
      have hfin : (List.finRange k)[i.val] = i := by simp [List.getElem_finRange]
      rw [hget, hfin, List.getElem?_eq_getElem hn]
      rfl
  · intro z hz
    have hend : entryPos w 0 ((rows ++ [row]).length * k) start = next + word.length := by
      rw [List.length_append, List.length_singleton, Nat.add_mul, one_mul, hadd, hw, Nat.cast_mul]
    rw [hend] at hz
    rw [CopyBlock.writeBlock_apply_of_outside _ _ _ _ (Or.inr hz)]
    exact h.blankFrom z (by omega)

private def gapTapes : Fin 3 ↪ Fin 4 := ⟨![1, 0, 3], by decide⟩

private noncomputable def replayAndSkip :=
  (replayRow.extendTapes Fin.castSuccEmb).seq ((shift 1).extendTapes gapTapes)

/-- Replay the selected entries until the transcript's next write flag is blank.
The last tape holds the unary number of cells to skip after reading each entry. -/
public noncomputable def replayTape := whileCond (fun _ work => (work 1).isSome) replayAndSkip

private def Fits (w : ℕ) (t : Tape) : Prop := ∀ z, (eSym (t.cellAt z)).length ≤ w

private theorem Fits.apply {w : ℕ} {t : Tape} (ht : Fits w t) (a : TapeAct)
    (ha : ∀ v, a.1 = some v → (eSym v).length ≤ w) :
    Fits w (t.apply a) := by
  intro z
  rw [Tape.cellAt_apply]
  cases hw : a.1 with
  | none => exact ht z
  | some v =>
    by_cases hz : z = t.head
    · subst z
      simpa only [Option.elim_some, Function.update_self] using ha v hw
    · simpa only [Option.elim_some, Function.update_of_ne hz] using ht z

private def record (i : Fin k) (s : Tape × List Bool) (row : WorkTranscriptRow k) :
    Tape × List Bool :=
  (s.1.apply (row.action i), s.2 ++ [decide (s.1.read = row.read i)])

private theorem fold_record_fits (i : Fin k) (rows : List (WorkTranscriptRow k))
    {w : ℕ} (s : Tape × List Bool) (hs : Fits w s.1)
    (hf : ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w) :
    Fits w (rows.foldl (record i) s).1 := by
  induction rows generalizing s with
  | nil => exact hs
  | cons row rest ih =>
    exact ih _ (hs.apply _ (hf _ (List.mem_cons_self ..))) fun row' hm =>
      hf row' (List.mem_cons_of_mem _ hm)

private theorem all_fold_record (i : Fin k) (rows : List (WorkTranscriptRow k))
    (s : Tape × List Bool) :
    (rows.foldl (record i) s).2.all id = (s.2.all id && checkTape i s.1 rows) := by
  induction rows generalizing s with
  | nil => simp [checkTape]
  | cons row rest ih =>
    rw [List.foldl_cons, ih]
    simp [record, checkTape, List.all_append, Bool.and_assoc, eq_comm (a := s.1.read)]

/-- The native column clock, including the final test of the end flag. -/
@[expose] public def columnClock (w gap rows : ℕ) : ℕ :=
  rows * (8 * w + 2 * gap + 21) + 1

/-- The entire native column pass takes time linear in the number of rows for
each fixed width and gap. The transcript head finishes at the blank end flag, with the
transcript tape and both width templates unchanged. Conjoining the emitted comparisons
gives the semantic tape check. The width fits every initial symbol, claimed read and replacement. -/
public theorem replayTape_run (c : Cfg 4 Bool Unit input) {w gap : ℕ} (hw : 0 < w)
    (tape₀ : Tape) (i : Fin k) (rows : List (WorkTranscriptRow k))
    (hwidth : WidthAt (c.workTapes 2) (c.workTapePos 2) w)
    (hgap : WidthAt (c.workTapes 3) (c.workTapePos 3) gap)
    (htape : c.workTapes 0 = tape w tape₀.cellAt) (hpos : c.workTapePos 0 = w * tape₀.head)
    (hcol : ColumnAt w gap (c.workTapes 1) (c.workTapePos 1) i rows)
    (hfit : ∀ z, (eSym (tape₀.cellAt z)).length ≤ w)
    (hread : ∀ row ∈ rows, (eSym (row.read i)).length ≤ w)
    (hwrite : ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w) :
    let final := replayTape.runFrom (c.withState (some replayTape.q₀))
      (columnClock w gap rows.length)
    final.Halted ∧ final.inputPos = c.inputPos ∧
      final.workTapes 1 = c.workTapes 1 ∧ final.workTapes 2 = c.workTapes 2 ∧
      final.workTapes 3 = c.workTapes 3 ∧
      final.workTapePos 1 = entryPos w gap rows.length (c.workTapePos 1) ∧
      final.workTapePos 2 = c.workTapePos 2 ∧ final.workTapePos 3 = c.workTapePos 3 ∧
      final.output.all id = (c.output.all id && checkTape i tape₀ rows) := by
  let s n := (rows.take n).foldl (record i) (tape₀, c.output)
  let cfg n := { c with
    workTapes := Function.update c.workTapes 0 (tape w (s n).1.cellAt)
    workTapePos := ![(w : ℤ) * (s n).1.head, entryPos w gap n (c.workTapePos 1),
      c.workTapePos 2, c.workTapePos 3]
    output := (s n).2 }
  have hc : cfg 0 = c := by
    refine Cfg.ext rfl rfl ?_ (funext fun j => ?_) rfl
    · change Function.update c.workTapes 0 (tape w tape₀.cellAt) = _
      rw [← htape, Function.update_eq_self]
    · fin_cases j <;> simp [cfg, s, entryPos, hpos]
  have hround n (hn : n < rows.length) :
      ((cfg n).workTapeSymbols 1).isSome = true ∧
        RunsBetween replayAndSkip (cfg n) (cfg (n + 1))
          (8 * w + 2 * gap + 20) (3 * (8 * w + 17) + 4 * (2 * gap + 5) + 1) := by
    have hrow : EntryAt w ((cfg n).workTapes 1) ((cfg n).workTapePos 1)
        (rows[n].read i) (rows[n].action i) := by simpa [cfg] using hcol.entry ⟨n, hn⟩
    constructor
    · simp only [Cfg.workTapeSymbols, hrow.writeFlag, Option.isSome_some]
    have hwidth' : WidthAt ((cfg n).workTapes 2) ((cfg n).workTapePos 2) w := by
      simpa [cfg] using hwidth
    have hfit' : Fits w (s n).1 :=
      fold_record_fits i _ _ hfit fun row hm => hwrite row (List.mem_of_mem_take hm)
    let view := viewCfg Fin.castSuccEmb (cfg n)
    have hrowRun := (RunsBetween.of_runFrom (replayRow_run view hw (s n).1.cellAt (s n).1.head
      (rows[n].read i) (rows[n].action i) hwidth' (by simp [view, viewCfg, cfg]) rfl hrow
      (hfit' _) (hread _ (List.getElem_mem hn)))).extendTapes Fin.castSuccEmb
    let m := { cfg (n + 1) with
      workTapePos := Function.update (cfg (n + 1)).workTapePos 1
        (entryPos w gap n (c.workTapePos 1) + 2 + w + w) }
    have hstep : s (n + 1) = record i (s n) rows[n] := by
      change (rows.take (n + 1)).foldl (record i) (tape₀, c.output) = _
      rw [List.take_succ_eq_append_getElem hn, List.foldl_append]
      rfl
    have hfirst : RunsBetween (replayRow.extendTapes Fin.castSuccEmb) (cfg n) m
        (8 * w + 16) (3 * (8 * w + 17) + 1) := by
      refine ⟨hrowRun.1.trans (congrArg (fun f : Cfg 4 Bool Unit input => f.withState none) ?_),
        hrowRun.2⟩
      rw [embed_castSucc]
      refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) ?_
      · induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          fin_cases j <;>
            simp [view, viewCfg, m, cfg, hstep, record, Tape.cellAt_apply, Function.update]
      · induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          fin_cases j <;>
            simp [view, viewCfg, m, cfg, hstep, record, Tape.head_apply, Function.update]
      · simp [view, viewCfg, m, cfg, hstep, record, Tape.read_eq]
    have hskip := RunsBetween.of_runFrom (shift_extendTapes_run gapTapes m gap 1
      (by simpa [gapTapes, m, cfg] using hgap))
    have hlast : { m with workTapePos := Function.update m.workTapePos 1 (m.workTapePos 1 + gap) } =
        cfg (n + 1) := by
      refine Cfg.ext rfl rfl rfl (funext fun j => ?_) rfl
      fin_cases j <;> simp [m, cfg, entryPos, Function.update, add_mul]
      ring
    have hgapTape : gapTapes 0 = 1 := rfl
    simp only [hgapTape, SignType.coe_one, mul_one] at hskip
    rw [hlast] at hskip
    exact (hfirst.seq hskip).mono (by omega) (by omega)
  have hend : ((cfg rows.length).workTapeSymbols 1).isSome = false := by
    change (c.workTapes 1 (entryPos w gap rows.length (c.workTapePos 1))).isSome = false
    rw [hcol.endFlag]
    rfl
  have hrun := runsBetween_whileCond (c := fun _ work => (work 1).isSome) cfg rows.length
    (fun _ => 8 * w + 2 * gap + 20) (fun _ => 3 * (8 * w + 17) + 4 * (2 * gap + 5) + 1)
    hround hend
  have hr : replayTape.runFrom (c.withState (some replayTape.q₀))
      (columnClock w gap rows.length) = (cfg rows.length).withState none := by
    have ht : 8 * w + 2 * gap + 20 + 1 = 8 * w + 2 * gap + 21 := by omega
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, ht, hc, replayTape,
      columnClock]
      using hrun.1
  rw [hr]
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simp [cfg, Cfg.withState]
  · simp [cfg, Cfg.withState]
  · simp [cfg, Cfg.withState]
  · change (s rows.length).2.all id = _
    simpa [s] using all_fold_record i rows (tape₀, c.output)

/-- Replay one column, marking the last tape if any claimed read disagrees with the tape.
The comparison bits are consumed by the flag adapter. -/
public noncomputable def replayTapeFlag := replayTape.flagOutput Bool.not true

/-- A column replay leaves a blank failure flag exactly when all of its reads agree.
The tape and head effects of the underlying pass and its linear clock are preserved. -/
public theorem replayTapeFlag_run (c : Cfg 4 Bool Unit input) {w gap : ℕ} (hw : 0 < w)
    (tape₀ : Tape) (i : Fin k) (rows : List (WorkTranscriptRow k))
    (hwidth : WidthAt (c.workTapes 2) (c.workTapePos 2) w)
    (hgap : WidthAt (c.workTapes 3) (c.workTapePos 3) gap)
    (htape : c.workTapes 0 = tape w tape₀.cellAt) (hpos : c.workTapePos 0 = w * tape₀.head)
    (hcol : ColumnAt w gap (c.workTapes 1) (c.workTapePos 1) i rows)
    (hfit : ∀ z, (eSym (tape₀.cellAt z)).length ≤ w)
    (hread : ∀ row ∈ rows, (eSym (row.read i)).length ≤ w)
    (hwrite : ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w) :
    let before := flagOutputCfg Bool.not true c
    let final := replayTapeFlag.runFrom (before.withState (some replayTapeFlag.q₀))
      (columnClock w gap rows.length)
    final.Halted ∧ final.inputPos = c.inputPos ∧ final.output = [] ∧
      final.workTapes 1 = c.workTapes 1 ∧ final.workTapes 2 = c.workTapes 2 ∧
      final.workTapes 3 = c.workTapes 3 ∧
      final.workTapePos 1 = entryPos w gap rows.length (c.workTapePos 1) ∧
      final.workTapePos 2 = c.workTapePos 2 ∧ final.workTapePos 3 = c.workTapePos 3 ∧
      final.workTapePos 4 = 0 ∧
      final.workTapes 4 = Function.update (fun _ => none) 0
        (if c.output.all id && checkTape i tape₀ rows then none else some true) := by
  intro before final
  have hr := replayTape_run c hw tape₀ i rows hwidth hgap htape hpos hcol hfit hread hwrite
  let src := replayTape.runFrom (c.withState (some replayTape.q₀))
    (columnClock w gap rows.length)
  have he : final = flagOutputCfg Bool.not true src := by
    change replayTapeFlag.runFrom (before.withState (some replayTapeFlag.q₀)) _ = _
    rw [replayTapeFlag, flagOutput_q₀]
    exact runFrom_flagOutput replayTape Bool.not true (c.withState (some replayTape.q₀)) _
  obtain ⟨halt, hin, ht, hw', hg', hpos', hwp, hgp, hflag⟩ := hr
  rw [he]
  refine ⟨halt, hin, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (flagOutputCfg Bool.not true src).workTapes (1 : Fin 4).castSucc = _
    simpa only [flagOutputCfg, Fin.lastCases_castSucc] using ht
  · change (flagOutputCfg Bool.not true src).workTapes (2 : Fin 4).castSucc = _
    simpa only [flagOutputCfg, Fin.lastCases_castSucc] using hw'
  · change (flagOutputCfg Bool.not true src).workTapes (3 : Fin 4).castSucc = _
    simpa only [flagOutputCfg, Fin.lastCases_castSucc] using hg'
  · change (flagOutputCfg Bool.not true src).workTapePos (1 : Fin 4).castSucc = _
    simpa only [flagOutputCfg, Fin.lastCases_castSucc] using hpos'
  · change (flagOutputCfg Bool.not true src).workTapePos (2 : Fin 4).castSucc = _
    simpa only [flagOutputCfg, Fin.lastCases_castSucc] using hwp
  · change (flagOutputCfg Bool.not true src).workTapePos (3 : Fin 4).castSucc = _
    simpa only [flagOutputCfg, Fin.lastCases_castSucc] using hgp
  · change (flagOutputCfg Bool.not true src).workTapePos (Fin.last 4) = 0
    simp only [flagOutputCfg, Fin.lastCases_last]
  · change (flagOutputCfg Bool.not true src).workTapes (Fin.last 4) = _
    have hn : src.output.any Bool.not = !(c.output.all id && checkTape i tape₀ rows) := by
      change src.output.all id = (c.output.all id && checkTape i tape₀ rows) at hflag
      simpa [List.not_all_eq_any_not] using congrArg Bool.not hflag
    simp only [flagOutputCfg, Fin.lastCases_last, hn]
    cases c.output.all id && checkTape i tape₀ rows <;> rfl

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
