/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests of candidate modules)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Column

/-! # Work-tape transcript checks

A halt follows a write and a round trip of the work head. A forged observation and a suffix
after that halt are rejected. The native row test reads from a nonzero offset in a
transcript and writes the replacement to a negative work-tape address.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.UniversalWorkTranscript

open Turing Turing.MultiTapeTM.Universal

private def writeRight : TapeAct := (some (some 7), .pos)
private def moveLeft : TapeAct := (none, .neg)
private def stay : TapeAct := (none, .zero)

private def machine : Desc :=
  ⟨1, 0,
    [(⟨0, none, [none]⟩, ⟨.zero, [writeRight], none, some 1⟩),
      (⟨1, none, [none]⟩, ⟨.zero, [moveLeft], none, some 2⟩),
      (⟨2, none, [some 7]⟩, ⟨.zero, [stay], some 1, none⟩)]⟩

private def rows : List (WorkTranscriptRow 1) :=
  [⟨fun _ => none, fun _ => writeRight⟩, ⟨fun _ => none, fun _ => moveLeft⟩,
    ⟨fun _ => some 7, fun _ => stay⟩]

private def check : List (WorkTranscriptRow 1) → Option (List ℕ) :=
  WorkTranscriptRow.check machine [] (fun _ => Tape.blank) (some 0) 1

example : check rows = some [1] := by decide

example : check [⟨fun _ => some 7, fun _ => writeRight⟩] = none := by decide

example : check (rows ++ [⟨fun _ => some 7, fun _ => stay⟩]) = none := by decide

private def compareCfg (left right : List Bool) : Cfg 3 Bool Unit [] :=
  wordsCfg [] none ![left, right, [true, true]] []

private noncomputable def compareWords (left right : List Bool) : List Bool :=
  let tm := WorkCell.compareBlock
  (tm.runFrom ((compareCfg left right).withState (some tm.q₀)) 3).output

private theorem compareWords_eq (left right : List Bool) :
    compareWords left right = [decide (WorkCell.BlocksAgree (compareCfg left right) 2)] :=
  congrArg Cfg.output (WorkCell.compareBlock_run (compareCfg left right)
    (WorkCell.WidthAt.unary 2)).1

example : compareWords [true] [true] = [true] := by
  rw [compareWords_eq]
  decide +kernel

example : compareWords [true] [true, false] = [false] := by
  rw [compareWords_eq]
  decide +kernel

private def transcriptCell (i : ℤ) : Option ℕ :=
  if i = 1 then some 1 else if i = 2 then none else some 0

private def replayCfg : Cfg 3 Bool Unit [] :=
  ⟨none, 1, ![WorkCell.tape 2 (fun _ => none), WorkCell.tape 2 transcriptCell,
    tapeOfList [true, true]], ![-2, 2, 0], []⟩

example :
    let tm := WorkTranscriptRow.replayRow
    let final := tm.runFrom (replayCfg.withState (some tm.q₀)) 32
    final.output = [true] ∧ final.workTapes 0 (-2) = some true ∧
      final.workTapePos 0 = 0 ∧ final.workTapePos 1 = 8 := by
  have hrow : WorkTranscriptRow.EntryAt 2 (replayCfg.workTapes 1) (replayCfg.workTapePos 1)
      none (some (some 0), 1) := by
    refine ⟨by decide, by decide, WorkCell.tape_at (by decide) transcriptCell 2, ?_⟩
    intro v hv
    cases hv
    exact WorkCell.tape_at (by decide) transcriptCell 3
  dsimp only
  rw [show (32 : ℕ) = 8 * 2 + 16 by rfl,
    WorkTranscriptRow.replayRow_run replayCfg (w := 2) (by decide) (fun _ => none)
      (-1) none (some (some 0), 1) (WorkCell.WidthAt.unary 2) rfl rfl hrow (by decide)
      (by decide)]
  decide

private def firstRow : WorkTranscriptRow 2 :=
  ⟨![none, none], ![(some (some 0), 1), (none, 0)]⟩

private def secondRow : WorkTranscriptRow 2 :=
  ⟨![some 0, none], ![(none, -1), (none, 0)]⟩

private def rejectedColumn : List (WorkTranscriptRow 2) := [firstRow, secondRow]

private def written (cells : ℤ → Option Bool) (start : ℤ) (row : WorkTranscriptRow 2) :=
  let word := WorkTranscriptRow.rowCells 1 row
  MultiTapeTM.CopyBlock.writeBlock cells start (fun z => word[z.toNat]?.getD none) word.length

private def columnCells : ℤ → Option Bool :=
  written (written (fun _ => none) 2 firstRow) 10 secondRow

private def columnCfg : Cfg 4 Bool Unit [] :=
  ⟨none, 1, ![WorkCell.tape 1 Tape.blank.cellAt, columnCells, tapeOfList [true],
    tapeOfList [true, true, true, true]], ![0, 2, 0, 0], []⟩

private theorem columnAt : WorkTranscriptRow.ColumnAt 1 4 columnCells 2 0 rejectedColumn := by
  have h : WorkTranscriptRow.RowsAt 1 (fun _ => none) 2 ([] : List (WorkTranscriptRow 2)) :=
    ⟨fun j => j.elim0, fun _ _ => rfl⟩
  exact ((h.writeRow firstRow).writeRow secondRow).column 0

example :
    let tm := WorkTranscriptRow.replayTape
    let final := tm.runFrom (columnCfg.withState (some tm.q₀)) 75
    final.Halted ∧ final.workTapePos 1 = 18 ∧ final.output.all id = false := by
  have hwread : ∀ row ∈ rejectedColumn, (eSym (row.read 0)).length ≤ 1 := by
    intro row h
    simp only [rejectedColumn, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  have hwwrite :
      ∀ row ∈ rejectedColumn, ∀ v, (row.action 0).1 = some v → (eSym v).length ≤ 1 := by
    intro row h v hv
    simp only [rejectedColumn, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · cases hv
      decide
    · cases hv
  obtain ⟨hh, -, -, -, -, hp, -, -, hb⟩ := WorkTranscriptRow.replayTape_run columnCfg
    (w := 1) (by decide) Tape.blank 0 rejectedColumn (WorkCell.WidthAt.unary 1)
    (WorkCell.WidthAt.unary 4) rfl rfl columnAt (by simp [Tape.blank, Tape.cellAt, eSym])
    hwread hwwrite
  exact ⟨hh, hp, hb⟩

end CslibFrontierTests.UniversalWorkTranscript
