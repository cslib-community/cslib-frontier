/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WriteTaggedCells
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkCell
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkCell.Action
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Control
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Emit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.EncodeReads
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.RoundClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Verdict
import Mathlib.Tactic.FinCases

/-!
# Native work-cell operations and work-tape transcript tests

Concrete tests across the origin for `WorkCell` reads/writes/shifts/actions, tagged cell
encoding and transcript control, row/column replay, and transcript verdict checking.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.UniversalWorkTranscript

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-! ### Native work-cell reads, writes, shifts, and actions across the origin -/

section WorkCellSection

open Turing.MultiTapeTM.Universal.WorkCell

private def logical (p : ℤ) : Option ℕ := if p = -1 then some 1 else some 0

private def reader : Cfg 3 Bool Unit [true] :=
  ⟨none, 2, ![tape 2 logical, tapeOfList [false], tapeOfList [true, true]], ![-2, 0, 0], [false]⟩

private def writer : Cfg 3 Bool Unit [true] :=
  ⟨none, 2, ![tapeOfList [], tape 2 logical, tapeOfList [true, true]], ![0, -2, 0], [false]⟩

example :
    let c := reader.withState (some transfer.q₀)
    let f := transfer.runFrom c 7
    transfer.HaltsAt c 7 ∧ f.workTapes 1 = tapeOfList [true, true] ∧
      f.workTapes 2 = reader.workTapes 2 ∧ f.workTapePos = reader.workTapePos ∧
      (MultiTapeNTM.RunPath.ofDeterministic transfer c 7).visitedByTapeHead 0 ⊆
        Finset.Icc (-2) 0 := by
  have h := read_run reader (w := 2) (by decide) logical (-1) (WidthAt.unary 2) rfl rfl rfl
    (fun z hz => (tapeOfList_eq_none_iff [false] z).mpr (by simp; omega)) (by decide)
  refine ⟨h.haltsAt, ?_, ?_, ?_, h.confined 0⟩ <;> rw [h.reaches]
  · change Function.update reader.workTapes 1 _ 1 = _
    rw [Function.update_self]
    rfl
  · exact Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1) (tapeOfList (eSym (logical (-1)))) _
  · rfl

example :
    let c := writer.withState (some transfer.q₀)
    let f := transfer.runFrom c 7
    f.workTapes 1 (-2) = none ∧ f.workTapes 1 (-1) = none ∧ f.workTapes 1 0 = some true ∧
      f.inputPos = writer.inputPos ∧ f.output = writer.output := by
  have h := write_run writer (w := 2) (by decide) logical (-1) none (WidthAt.unary 2)
    (fun j _ _ => by change tapeOfList [] (0 + j) = _; rw [zero_add]; rfl) rfl rfl
  dsimp only
  rw [h.reaches]
  change (Function.update writer.workTapes 1 _) 1 (-2) = _ ∧ _
  simp only [Cfg.withState, Function.update_self]
  decide

example :
    let tm := shift 1
    let c := reader.withState (some tm.q₀)
    let f := tm.runFrom c 8
    tm.HaltsAt c 8 ∧ f.workTapePos 0 = 0 ∧ f.workTapes = reader.workTapes ∧
      (MultiTapeNTM.RunPath.ofDeterministic tm c 8).visitedByTapeHead 1 ⊆ {0} := by
  have h := move_run reader (w := 2) (-1) 1 (WidthAt.unary 2) rfl
  refine ⟨h.haltsAt, ?_, ?_, ?_⟩
  · rw [h.reaches]
    decide
  · rw [h.reaches]
    rfl
  · simpa [shiftCells, shifted, reader] using h.confined 1

private def source (p : ℤ) : Cfg 1 ℕ ℕ [4] :=
  ⟨some 3, 1, fun _ => logical, fun _ => p, [2]⟩

private def physical (p : ℤ) (scratch : List Bool) (scratchHead : ℤ := 0) :
    Cfg 3 Bool Unit [true] :=
  ⟨none, 2, ![tape 2 logical, tapeOfList scratch, tapeOfList [true, true]],
    ![2 * p, scratchHead, 0], [false]⟩

private def erase : Turing.Action 1 ℕ ℕ := ⟨0, fun _ => (some none, 1), none, some 5⟩

example :
    let a := (Act.ofAction erase).workTapes[0]?.getD (none, 0)
    let tm := applyAction a.1.isSome a.2
    let c := physical (-1) []
    let init := c.withState (some tm.q₀)
    let f := tm.runFrom init 15
    tm.HaltsAt init 15 ∧ f.workTapes 0 = tape 2 ((erase.apply (source (-1))).workTapes 0) ∧
      f.workTapePos 0 = 2 * (erase.apply (source (-1))).workTapePos 0 ∧
      f.workTapes 0 (-2) = none ∧ f.workTapes 0 0 = some true ∧
      f.workTapes 2 = c.workTapes 2 ∧ f.workTapePos 2 = c.workTapePos 2 ∧
      (MultiTapeNTM.RunPath.ofDeterministic tm init 15).visitedByTapeHead 0 ⊆
        Finset.Icc (-2) 0 := by
  have h := applyAction_run (physical (-1) []) (w := 2) (by decide) logical (-1) (some none, 1)
    (WidthAt.unary 2) rfl rfl (by
      intro v hv
      cases hv
      intro j _ _
      change tapeOfList _ (0 + j) = _
      rw [zero_add]
      rfl)
  refine ⟨h.haltsAt, ?_⟩
  erw [h.reaches]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Function.update (physical (-1) []).workTapes 0 _ 0 = _
    rw [Function.update_self]
    rfl
  · decide
  · decide
  · decide
  · simp only [Cfg.withState, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  · decide
  · refine (h.confined 0).trans ?_
    decide

example :
    let tm := applyAction false (-1)
    let c := physical 0 [true, true] 9
    let init := c.withState (some tm.q₀)
    let f := tm.runFrom init 8
    tm.HaltsAt init 8 ∧ f.workTapes = c.workTapes ∧ f.workTapePos 0 = -2 ∧
      f.workTapePos 1 = 9 ∧ f.inputPos = c.inputPos ∧ f.output = c.output ∧
      (MultiTapeNTM.RunPath.ofDeterministic tm init 8).visitedByTapeHead 1 ⊆ {9} := by
  have h := applyAction_run (physical 0 [true, true] 9) (w := 2) (by decide) logical 0 (none, -1)
    (WidthAt.unary 2) rfl rfl (by intro _ h; cases h)
  refine ⟨h.haltsAt, ?_⟩
  erw [h.reaches]
  refine ⟨Function.update_eq_self _ _, by decide, by decide, rfl, rfl, ?_⟩
  refine (h.confined 1).trans ?_
  decide

example :
    let tm := applyAction true 0
    let c := physical 0 [true, true]
    let init := c.withState (some tm.q₀)
    let f := tm.runFrom init 15
    tm.tr = (applyAction false 1).tr ∧ tm.HaltsAt init 15 ∧
      f.workTapes 0 1 = some true ∧ f.workTapePos = c.workTapePos ∧
      f.workTapes 1 = c.workTapes 1 := by
  have h := applyAction_run (physical 0 [true, true]) (w := 2) (by decide) logical 0
    (some (some 1), 0) (WidthAt.unary 2) rfl rfl (by
      intro v hv
      cases hv
      intro j _ _
      change tapeOfList _ (0 + j) = _
      rw [zero_add]
      rfl)
  refine ⟨applyAction_tr_eq _ _ _ _, h.haltsAt, ?_⟩
  erw [h.reaches]
  refine ⟨by decide, Function.update_eq_self _ _, ?_⟩
  simp only [Cfg.withState, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]

end WorkCellSection

/-! ### Transcript control, tagged-cell encoding, and round clock -/

section ControlSection

open Cslib.Encoding WorkTranscriptRow

private def ctrlReads : List (Option ℕ) := [none, some 1, some 0]
private def ctrlActions : List TapeAct := [(none, 0), (some none, -1), (none, 1)]
private def ctrlRequest : Key := ⟨0, some 0, ctrlReads⟩
private def ctrlFirst : Act := ⟨0, ctrlActions, some 1, none⟩
private def ctrlSecond : Act := ⟨0, ctrlActions, none, none⟩
private def ctrlMachine : Desc := ⟨3, 0, [(ctrlRequest, ctrlFirst), (ctrlRequest, ctrlSecond)]⟩

example :
    lookupAction (ctrlMachine, ctrlRequest) = some ctrlFirst ∧
      lookupAction (ctrlMachine, { ctrlRequest with work := ctrlReads.tail }) = none ∧
      rowActionFlag ⟨0, [], some ⟨0, [], none, none⟩⟩ = [true] ∧
      rowActionFlag ⟨0, [], none⟩ = [] ∧
      rowActionFlag ⟨0, [], some ctrlFirst⟩ = [] :=
  ⟨rfl, by decide, by decide, by decide, by decide⟩

private theorem noncanonicalBlankFlag : (encodeReadWord [false, true]).getLast? ≠ some true := by
  intro valid
  obtain ⟨word, h⟩ := (encodeReadWord_valid_iff _).mp valid
  have hn := congrArg List.length h
  simp only [List.length_cons, List.length_nil, length_tagCells] at hn
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (show word.length = 1 by omega)
  cases a with
  | none => exact (by decide : [false, true] ≠ tagCells [none]) h
  | some b => cases b <;> contradiction

private def emittedCells : List (Option Bool) := [none, some false, some true]

private def writerCfg : Cfg 2 Bool Unit [false] :=
  ⟨none, 1, ![fun z => if z < 5 then some false else tapeOfList (tagCells emittedCells) (z - 5),
    tapeOfList [true, true, true, true]], ![5, 2], [false]⟩

example :
    let start := writerCfg.withState (some writeTaggedCells.q₀)
    let final := writeTaggedCells.runFrom start 7
    writeTaggedCells.HaltsAt start 7 ∧
    final.workTapes 1 1 = some true ∧ final.workTapes 1 2 = none ∧
      final.workTapes 1 3 = some false ∧ final.workTapes 1 4 = some true ∧
      final.workTapePos 1 = 5 ∧ final.output = [false] := by
  have hsrc (i : ℕ) :
      writerCfg.workTapes 0 (writerCfg.workTapePos 0 + i) = (tagCells emittedCells)[i]? := by
    change (if (5 : ℤ) + i < 5 then some false else
      tapeOfList (tagCells emittedCells) (5 + i - 5)) = _
    rw [ite_eq_right (by omega), show (5 : ℤ) + i - 5 = i by omega]
    rfl
  refine ⟨WriteTaggedCells.haltsAt writerCfg emittedCells hsrc, ?_⟩
  have h := WriteTaggedCells.run writerCfg emittedCells hsrc
  erw [h]
  decide

example :
    let word := encodeReadWord [false, true]
    TransformsWordsAt splitReadFlag [] 1 1 ![[], [], word, []]
      ![word.dropLast, [], word, []] [] (9 * word.length + 29) (6 * word.length + 40) := by
  have h := splitReadFlag_run [] (encodeReadWord [false, true]) 1
  rw [ite_eq_right noncanonicalBlankFlag] at h
  exact h

private def mixedRow : WorkTranscriptRow 2 :=
  ⟨![none, some 1], ![(some none, -1), (none, 0)]⟩

private def mixedAction : Act := ⟨0, List.ofFn mixedRow.action, none, none⟩

example :
    (rowFromResponse mixedRow.read (some mixedAction)).map (List.ofFn ∘ (·.action)) =
        some [(some none, -1), (none, 0)] ∧
      (rowFromResponse mixedRow.read (some ctrlFirst)).isNone := by decide

example : taggedRowWord ⟨2, List.ofFn mixedRow.read, some mixedAction⟩ =
    [true, true, true, false, false, false, false, false, false, false, false, false,
      true, false, false, false, true, true, true, true, false, false, false, false] := by
  rw [taggedRowWord_of_row 2 mixedRow mixedAction rfl]
  decide

example (live : Bool) :
    let next : List Bool := if live then [true] else []
    let done : List Bool := if live then [false] else []
    let cfg := wordsCfg ([] : List Bool) (none : Option Unit)
      ![[true], next, [true], [false], done] []
    let final := finishRoundClock.runFrom (cfg.withState (some finishRoundClock.q₀)) 2
    final.workTapePos 2 = 1 ∧ final.workTapeSymbols 3 = none ∧
      (final.workTapeSymbols 4 ≠ none ↔ live = false) := by
  intro next done cfg final
  have hr := (runsBetween_finishRoundClock cfg).1
  change final = (finishRoundClockCfg cfg).withState none at hr
  rw [hr]
  obtain ⟨hp, hgo, hdone⟩ := finishRoundClockCfg_flags cfg 0 1 rfl rfl
  refine ⟨hp, not_not.mp (fun h => (Nat.lt_irrefl 1) (hgo.mp h).2.2), ?_⟩
  refine hdone.trans ?_
  cases live <;> simp [cfg, next, Cfg.workTapeSymbols, wordsCfg, tapeOfList_zero]

end ControlSection

/-! ### Work-tape transcript replay and verdict checking -/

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

private def missingTransition : Desc :=
  ⟨0, 0, [(⟨0, none, []⟩, ⟨.zero, [], some 1, some 1⟩)]⟩

example :
    check rows = some [1] ∧
      check [⟨fun _ => some 7, fun _ => writeRight⟩] = none ∧
      check (rows ++ [⟨fun _ => some 7, fun _ => stay⟩]) = none ∧
      simulate missingTransition [] 2 = ([eBit true], true) := by decide

example : ¬ WorkTranscriptRow.AcceptsBinaryTranscript missingTransition [] 2 := by
  rintro ⟨rows, _, _, h⟩
  unfold WorkTranscriptRow.check at h
  split at h
  · change WorkTranscriptRow.checkControl missingTransition [] (some 0) 1 rows =
      some [eBit true] at h
    cases rows with
    | nil => simp [WorkTranscriptRow.checkControl] at h
    | cons row tail =>
      cases tail <;>
        simp [WorkTranscriptRow.checkControl, missingTransition, inputSymbol, Universal.moveInput,
          Option.bind_eq_bind] at h
  · contradiction

private def compareCfg (left right : List Bool) : Cfg 3 Bool Unit [] :=
  wordsCfg [] none ![left, right, [true, true]] []

private noncomputable def compareWords (left right : List Bool) : List Bool :=
  let tm := WorkCell.compareBlock
  (tm.runFrom ((compareCfg left right).withState (some tm.q₀)) 3).output

private theorem compareWords_eq (left right : List Bool) :
    compareWords left right = [decide (WorkCell.BlocksAgree (compareCfg left right) 2)] :=
  congrArg Cfg.output (WorkCell.compareBlock_run (compareCfg left right)
    (WorkCell.WidthAt.unary 2)).1

example : compareWords [true] [true] = [true] ∧ compareWords [true] [true, false] = [false] := by
  rw [compareWords_eq, compareWords_eq]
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

private theorem rowsAt : WorkTranscriptRow.RowsAt 1 columnCells 2 rejectedColumn := by
  have h : WorkTranscriptRow.RowsAt 1 (fun _ => none) 2 ([] : List (WorkTranscriptRow 2)) :=
    ⟨fun j => j.elim0, fun _ _ => rfl⟩
  exact (h.writeRow firstRow).writeRow secondRow

private theorem columnAt : WorkTranscriptRow.ColumnAt 1 4 columnCells 2 0 rejectedColumn :=
  rowsAt.column 0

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

private def allColumnCfg : Cfg 9 Bool Unit [] :=
  ⟨none, 1, ![fun _ => none, columnCells, tapeOfList (MultiTapeTM.encUnary 1),
    tapeOfList (MultiTapeTM.encUnary 4), fun _ => none, tapeOfList (MultiTapeTM.encUnary 8),
    tapeOfList (MultiTapeTM.encUnary 152), tapeOfList (MultiTapeTM.encUnary 4),
    tapeOfList (MultiTapeTM.encUnary 2)], ![0, 18, 0, 0, 0, 0, 0, 0, 0], []⟩

example :
    let tm := WorkTranscriptRow.checkColumnsFromFrontier
    let time := WorkTranscriptRow.checkColumnsFromFrontierClock 1 2 rejectedColumn.length
    let final := tm.runFrom (allColumnCfg.withState (some tm.q₀)) time
    final.Halted ∧ final.workTapeSymbols 4 ≠ none := by
  have ready : WorkTranscriptRow.ColumnReplayReady 1 rejectedColumn 2
      (rejectedColumn.length * 2) true
      (MultiTapeTM.viewCfg (Fin.castSuccEmb : Fin 8 ↪ Fin 9) allColumnCfg) := by
    refine ⟨rowsAt, ?_, rfl, fun _ _ => rfl, WorkCell.WidthAt.unary 1, WorkCell.WidthAt.unary 4,
      ?_, rfl, WorkCell.WidthAt.unary 8, WorkCell.WidthAt.unary 152, WorkCell.WidthAt.unary 4, rfl⟩
    · intro z hz
      simp [allColumnCfg, MultiTapeTM.viewCfg, columnCells, written,
        MultiTapeTM.CopyBlock.writeBlock, show ¬ (10 : ℤ) ≤ z by omega,
        show ¬ (2 : ℤ) ≤ z by omega]
    · change (fun _ : ℤ => (none : Option Bool)) = Function.update (fun _ => none) 0 none
      exact (Function.update_eq_self _ _).symm
  have reads : ∀ i : Fin 2, ∀ row ∈ rejectedColumn, (eSym (row.read i)).length ≤ 1 := by
    intro i row h
    simp only [rejectedColumn, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> fin_cases i <;> decide
  have writes : ∀ i : Fin 2, ∀ row ∈ rejectedColumn, ∀ v,
      (row.action i).1 = some v → (eSym v).length ≤ 1 := by
    intro i row h v hv
    simp only [rejectedColumn, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> fin_cases i <;> cases hv
    decide
  obtain ⟨halt, -, -, flag⟩ := WorkTranscriptRow.checkColumnsFromFrontier_run allColumnCfg
    (by decide : 0 < 1) 2 rejectedColumn ready rfl rfl reads writes
  exact ⟨halt, fun h => (by decide : WorkTranscriptRow.checkTape 0 Tape.blank rejectedColumn ≠ true)
    (flag.mp h 0)⟩

private def verdictTapes : WorkTranscriptRow.TranscriptVerdictTapes 13 where
  completed := 12
  replay := Fin.castAddEmb 4
  compare := (Fin.castAddEmb 1 : Fin 3 ↪ Fin 4).trans (Fin.natAddEmb 9)
  disjoint := by
    intro i
    rintro ⟨j, h⟩
    exact Fin.castAdd_ne_natAdd j (i.castAdd 1) h

private def verdictCfg (outputPrefix : List ℕ) : Cfg 13 Bool Unit [] :=
  ⟨none, 1, ![fun _ => none, written (fun _ => none) 2 firstRow,
    tapeOfList (MultiTapeTM.encUnary 1), tapeOfList (MultiTapeTM.encUnary 4), fun _ => none,
    tapeOfList (MultiTapeTM.encUnary 8), tapeOfList (MultiTapeTM.encUnary 152),
    tapeOfList (MultiTapeTM.encUnary 4), tapeOfList (MultiTapeTM.encUnary 2),
    tapeOfList (Cslib.Encoding.encList MultiTapeTM.encUnary outputPrefix),
    tapeOfList WorkTranscriptRow.acceptingOutputWord,
    tapeOfList (MultiTapeTM.encUnary (WorkTranscriptRow.acceptingOutputWord.length + 1)),
    tapeOfList [true]], ![0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], []⟩

private noncomputable def verdictOutput (outputPrefix : List ℕ) : List Bool :=
  let tm := WorkTranscriptRow.checkTranscript verdictTapes
  (tm.runFrom ((verdictCfg outputPrefix).withState (some tm.q₀))
    (WorkTranscriptRow.checkTranscriptClock 1 2 1)).output

private theorem verdictOutput_true_iff (outputPrefix : List ℕ) :
    verdictOutput outputPrefix = [true] ↔ outputPrefix = [eBit true] := by
  have emptyLog :
      WorkTranscriptRow.RowsAt 1 (fun _ => none) 2 ([] : List (WorkTranscriptRow 2)) :=
    ⟨fun i => i.elim0, fun _ _ => rfl⟩
  have ready : WorkTranscriptRow.TranscriptVerdictReady verdictTapes 1 2
      [firstRow] outputPrefix (verdictCfg outputPrefix) := by
    refine ⟨⟨emptyLog.writeRow firstRow, ?_, rfl, fun _ _ => rfl, WorkCell.WidthAt.unary 1,
      WorkCell.WidthAt.unary 4, (Function.update_eq_self _ _).symm, rfl,
      WorkCell.WidthAt.unary 8, WorkCell.WidthAt.unary 152, WorkCell.WidthAt.unary 4, rfl⟩,
      rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, WorkCell.WidthAt.unary _⟩
    · intro z hz
      change written (fun _ => none) 2 firstRow z = none
      simp [written, MultiTapeTM.CopyBlock.writeBlock, show ¬ (2 : ℤ) ≤ z by omega]
    · intro i row h
      rw [List.mem_singleton.mp h]
      fin_cases i <;> decide
    · intro i row h v hv
      obtain rfl := List.mem_singleton.mp h
      fin_cases i <;> cases hv
      decide
  have accepted : ∀ i : Fin 2, WorkTranscriptRow.checkTape i Tape.blank [firstRow] = true := by
    decide
  have h := (WorkTranscriptRow.checkTranscript_run_completed verdictTapes (verdictCfg outputPrefix)
    (by change some true ≠ none; decide)
    (by decide : 0 < 1) 2 [firstRow] outputPrefix ready).2
  exact h.trans ⟨And.right, fun h => ⟨accepted, h⟩⟩

example : verdictOutput [eBit true] = [true] ∧ verdictOutput [eBit true, eBit false] ≠ [true] :=
  ⟨(verdictOutput_true_iff _).2 rfl, fun h =>
    (by decide : [eBit true, eBit false] ≠ [eBit true]) ((verdictOutput_true_iff _).1 h)⟩

end CslibFrontierTests.UniversalWorkTranscript
