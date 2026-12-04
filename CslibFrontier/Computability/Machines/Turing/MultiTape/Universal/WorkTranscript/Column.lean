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
import Mathlib.Tactic.FinCases

/-!
# Replaying a transcript column with a native machine

The head on the transcript tape advances from one physical entry to the next. The
simulated tape is stored in place and the width template is reused after each entry.
The native pass emits one agreement bit per entry, with a linear bound in the number
of entries for each fixed width. Taking the conjunction of these bits gives the
semantic work-tape check.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open WorkCell

variable {k : ℕ} {input : List Bool}

/-- The physical address of a row's header in its column. -/
@[expose] public def entryPos (w n : ℕ) (start : ℤ) : ℤ :=
  start + n * (2 + 2 * (w : ℤ))

/-- The selected column occupies consecutive fixed-width entries, ending at a blank flag. -/
public structure ColumnAt (w : ℕ) (cells : ℤ → Option Bool) (start : ℤ)
    (i : Fin k) (rows : List (WorkTranscriptRow k)) : Prop where
  /-- The physical entry at each row matches that row's read and action on this tape. -/
  entry : ∀ j : Fin rows.length,
    EntryAt w cells (entryPos w j start) (rows[j].read i) (rows[j].action i)
  /-- The next flag after the last row is blank. -/
  endFlag : cells (entryPos w rows.length start) = none

/-- Iterate the native row machine until the transcript's next write flag is blank. -/
public noncomputable def replayTape :
    MultiTapeTM 3 Bool ((ReplayEntryState ⊕ (Bool ⊕ Bool)) ⊕ Unit) :=
  whileCond (fun _ work => (work 1).isSome) replayRow

private theorem cellAt_apply (t : Tape) (a : TapeAct) :
    (t.apply a).cellAt = a.1.elim t.cellAt (Function.update t.cellAt t.head) := by
  funext z
  rcases a with ⟨write, d⟩
  cases write <;> simp [Tape.apply, Tape.cellAt_move, Tape.cellAt_write, Function.update_apply]

private def Fits (w : ℕ) (t : Tape) : Prop := ∀ z, (eSym (t.cellAt z)).length ≤ w

private theorem Fits.apply {w : ℕ} {t : Tape} (ht : Fits w t) (a : TapeAct)
    (ha : ∀ v, a.1 = some v → (eSym v).length ≤ w) :
    Fits w (t.apply a) := by
  intro z
  rw [cellAt_apply]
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

/-- The entire native column pass, with a linear bound in the number of entries times
their width. The transcript head finishes at the blank end flag, with the transcript
and width tapes unchanged. Conjoining the emitted comparisons gives the semantic
tape check. The width fits every initial symbol, claimed read and replacement. -/
public theorem replayTape_run (c : Cfg 3 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (tape₀ : Tape) (i : Fin k) (rows : List (WorkTranscriptRow k))
    (hwidth : WidthAt (c.workTapes 2) (c.workTapePos 2) w)
    (htape : c.workTapes 0 = tape w tape₀.cellAt) (hpos : c.workTapePos 0 = w * tape₀.head)
    (hcol : ColumnAt w (c.workTapes 1) (c.workTapePos 1) i rows)
    (hfit : ∀ z, (eSym (tape₀.cellAt z)).length ≤ w)
    (hread : ∀ row ∈ rows, (eSym (row.read i)).length ≤ w)
    (hwrite : ∀ row ∈ rows, ∀ v, (row.action i).1 = some v → (eSym v).length ≤ w) :
    let final := replayTape.runFrom (c.withState (some replayTape.q₀))
      (rows.length * (8 * w + 17) + 1)
    final.Halted ∧ final.inputPos = c.inputPos ∧
      final.workTapes 1 = c.workTapes 1 ∧ final.workTapes 2 = c.workTapes 2 ∧
      final.workTapePos 1 = entryPos w rows.length (c.workTapePos 1) ∧
      final.workTapePos 2 = c.workTapePos 2 ∧
      final.output.all id = (c.output.all id && checkTape i tape₀ rows) := by
  let s n := (rows.take n).foldl (record i) (tape₀, c.output)
  let cfg n := { c with
    workTapes := Function.update c.workTapes 0 (tape w (s n).1.cellAt)
    workTapePos := ![(w : ℤ) * (s n).1.head, entryPos w n (c.workTapePos 1), c.workTapePos 2]
    output := (s n).2 }
  have hc : cfg 0 = c := by
    refine Cfg.ext rfl rfl ?_ (funext fun j => ?_) rfl
    · change Function.update c.workTapes 0 (tape w tape₀.cellAt) = _
      rw [← htape, Function.update_eq_self]
    · fin_cases j <;> simp [cfg, s, entryPos, hpos]
  have hround n (hn : n < rows.length) :
      ((cfg n).workTapeSymbols 1).isSome = true ∧
        RunsBetween replayRow (cfg n) (cfg (n + 1)) (8 * w + 16) (3 * (8 * w + 17)) := by
    have hrow : EntryAt w ((cfg n).workTapes 1) ((cfg n).workTapePos 1)
        (rows[n].read i) (rows[n].action i) := by simpa [cfg] using hcol.entry ⟨n, hn⟩
    constructor
    · simp only [Cfg.workTapeSymbols, hrow.writeFlag, Option.isSome_some]
    have hwidth' : WidthAt ((cfg n).workTapes 2) ((cfg n).workTapePos 2) w := by
      simpa [cfg] using hwidth
    have hfit' : Fits w (s n).1 :=
      fold_record_fits i _ _ hfit fun row hm => hwrite row (List.mem_of_mem_take hm)
    have h := replayRow_run (cfg n) hw (s n).1.cellAt (s n).1.head
      (rows[n].read i) (rows[n].action i) hwidth' (by simp [cfg]) rfl hrow
      (hfit' _) (hread _ (List.getElem_mem hn))
    refine ⟨h.trans ?_, ?_⟩
    · have hstep : s (n + 1) = record i (s n) rows[n] := by
        change (rows.take (n + 1)).foldl (record i) (tape₀, c.output) = _
        rw [List.take_succ_eq_append_getElem hn, List.foldl_append]
        rfl
      refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) ?_
      · fin_cases j <;> simp [cfg, hstep, record, cellAt_apply, Cfg.withState, Function.update]
      · fin_cases j <;>
          simp [cfg, hstep, record, Tape.head_apply, entryPos, Cfg.withState,
            Function.update, add_mul]
        ring
      · simp [cfg, hstep, record, Tape.read_eq, Cfg.withState]
    · have hsp := (MultiTapeNTM.RunPath.ofDeterministic replayRow
        ((cfg n).withState (some replayRow.q₀)) (8 * w + 16)).space_le_mul_time_add_one
      change _ ≤ 3 * ((8 * w + 16) + 1) at hsp
      exact hsp
  have hend : ((cfg rows.length).workTapeSymbols 1).isSome = false := by
    change (c.workTapes 1 (entryPos w rows.length (c.workTapePos 1))).isSome = false
    rw [hcol.endFlag]
    rfl
  have hrun := runsBetween_whileCond (c := fun _ work => (work 1).isSome) cfg rows.length
    (fun _ => 8 * w + 16) (fun _ => 3 * (8 * w + 17)) hround hend
  have hr : replayTape.runFrom (c.withState (some replayTape.q₀))
      (rows.length * (8 * w + 17) + 1) = (cfg rows.length).withState none := by
    have ht : 8 * w + 16 + 1 = 8 * w + 17 := by omega
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, ht, hc, replayTape]
      using hrun.1
  rw [hr]
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · simp [cfg, Cfg.withState]
  · simp [cfg, Cfg.withState]
  · change (s rows.length).2.all id = _
    simpa [s] using all_fold_record i rows (tape₀, c.output)

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
