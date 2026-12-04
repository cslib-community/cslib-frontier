/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests of candidate modules)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Replay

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

end CslibFrontierTests.UniversalWorkTranscript
