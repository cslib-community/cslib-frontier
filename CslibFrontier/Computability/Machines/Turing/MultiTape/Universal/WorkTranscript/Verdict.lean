/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.ReplayColumns
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkCell.Compare
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit

/-!
# Native verdict for a completed transcript

The verdict reads the writer's completion flag, replays the work-tape columns, and
compares the parked output prefix against the encoding of one true symbol. Incomplete
branches reach rejection without inspecting the transcript.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib.Encoding WorkCell

variable {K k : ℕ} {input : List Bool}

/-- The work tapes read by the native transcript verdict. -/
public structure TranscriptVerdictTapes (K : ℕ) where
  /-- The writer's completion flag. -/
  completed : Fin K
  /-- The replay layout, including the transcript and its private failure flag. -/
  replay : Fin 9 ↪ Fin K
  /-- The output prefix, the accepted word, and the unary comparison width. -/
  compare : Fin 3 ↪ Fin K
  /-- Column replay preserves all three output comparison tapes. -/
  disjoint : ∀ i, compare i ∉ Set.range replay

/-- The buffered list encoding of a singleton true output. -/
@[expose] public def acceptingOutputWord : List Bool := encList encUnary [eBit true]

/-- The replay and output registers at a completed writer endpoint. -/
public structure TranscriptVerdictReady (tapes : TranscriptVerdictTapes K) (w : ℕ)
    (start : ℤ) (rows : List (WorkTranscriptRow k)) (prefixWord : List ℕ)
    (c : Cfg K Bool Unit input) : Prop where
  /-- The transcript is at the append frontier and the replay registers are ready. -/
  replay : ColumnReplayReady w rows start (rows.length * k) true
    (viewCfg (Fin.castSuccEmb : Fin 8 ↪ Fin 9) (viewCfg tapes.replay c))
  /-- The count of columns, in unary. -/
  columns : c.workTapes (tapes.replay 8) = tapeOfList (encUnary k)
  /-- The column counter starts at the beginning of its unary word. -/
  columnsPos : c.workTapePos (tapes.replay 8) = 0
  /-- Each read fits the entry width. -/
  readFits : ∀ i : Fin k, ∀ row ∈ rows, (eSym (row.read i)).length ≤ w
  /-- Each write fits the entry width. -/
  writeFits : ∀ i : Fin k, ∀ row ∈ rows, ∀ v, (row.action i).1 = some v →
    (eSym v).length ≤ w
  /-- The writer stores the buffered output prefix. -/
  storedOutput : c.workTapes (tapes.compare 0) = tapeOfList (encList encUnary prefixWord)
  /-- The first comparison word begins at the current head. -/
  storedPos : c.workTapePos (tapes.compare 0) = 0
  /-- The other comparison word is the accepting word. -/
  target : c.workTapes (tapes.compare 1) = tapeOfList acceptingOutputWord
  /-- The target word begins at the current head. -/
  targetPos : c.workTapePos (tapes.compare 1) = 0
  /-- The comparison scans through the target word's terminating blank. -/
  width : WidthAt (c.workTapes (tapes.compare 2)) (c.workTapePos (tapes.compare 2))
    (acceptingOutputWord.length + 1)

private noncomputable def checkOutput (tapes : TranscriptVerdictTapes K) :=
  branch (tapes.replay 4) (nop K Bool) (compareBlock.extendTapes tapes.compare)

private noncomputable def checkCompleted (tapes : TranscriptVerdictTapes K) :=
  (checkColumnsFromFrontier.extendTapes tapes.replay).seq (checkOutput tapes)

/-- Emit an accepting bit exactly when the writer completed, the replay agrees, and
the buffered output is the word for a singleton true symbol. -/
public noncomputable def checkTranscript (tapes : TranscriptVerdictTapes K) :=
  branch tapes.completed (checkCompleted tapes) (nop K Bool)

/-- Clock for a completed verdict, including guards and output comparison. -/
@[expose] public def checkTranscriptClock (w k rows : ℕ) : ℕ :=
  1 + (checkColumnsFromFrontierClock w k rows + (1 + (acceptingOutputWord.length + 1 + 1)))

/-- The verdict needs time linear in the row count for a fixed entry width and arity. -/
public theorem checkTranscriptClock_le (w k rows : ℕ) :
    checkTranscriptClock w k rows ≤ (rows + 1) * checkTranscriptClock w k 1 := by
  let extra := 1 + (1 + (acceptingOutputWord.length + 1 + 1))
  have h : extra ≤ (rows + 1) * extra := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hc := Nat.add_le_add (checkColumnsFromFrontierClock_le w k rows) h
  have eq (a : ℕ) : 1 + (a + (1 + (acceptingOutputWord.length + 1 + 1))) = a + extra := by
    dsimp only [extra]
    omega
  simpa only [eq, checkTranscriptClock, Nat.mul_add] using hc

/-- An incomplete writer endpoint rejects without inspecting the log or its output prefix. -/
public theorem checkTranscript_run_incomplete (tapes : TranscriptVerdictTapes K)
    (c : Cfg K Bool Unit input) (blank : c.workTapeSymbols tapes.completed = none) (t : ℕ)
    (ht : 1 ≤ t) :
    (checkTranscript tapes).runFrom (c.withState (some (checkTranscript tapes).q₀)) (1 + t) =
      c.withState none :=
  runFrom_branch_nop tapes.completed (checkCompleted tapes) c ht blank

/-- An accepting verdict checks every claimed work-tape read and the exact buffered
output. A proper extension of the accepting prefix also fails the comparison. -/
public theorem checkTranscript_run_completed (tapes : TranscriptVerdictTapes K)
    (c : Cfg K Bool Unit input) (completed : c.workTapeSymbols tapes.completed ≠ none)
    {w : ℕ} (hw : 0 < w) (start : ℤ) (rows : List (WorkTranscriptRow k)) (prefixWord : List ℕ)
    (ready : TranscriptVerdictReady tapes w start rows prefixWord c) :
    let tm := checkTranscript tapes
    let final := tm.runFrom (c.withState (some tm.q₀)) (checkTranscriptClock w k rows.length)
    final.Halted ∧ (final.output = [true] ↔
      (∀ i : Fin k, checkTape i Tape.blank rows = true) ∧ prefixWord = [eBit true]) := by
  intro tm final
  let tReplay := checkColumnsFromFrontierClock w k rows.length
  let tCompare := acceptingOutputWord.length + 1 + 1
  let src := viewCfg tapes.replay c
  let replayed := checkColumnsFromFrontier.runFrom
    (src.withState (some checkColumnsFromFrontier.q₀)) tReplay
  have hReplay := checkColumnsFromFrontier_run src hw start rows ready.replay
    ready.columns ready.columnsPos ready.readFits ready.writeFits
  let afterReplay := embed tapes.replay (replayed.withState (none : Option Unit))
    c.workTapes c.workTapePos
  have replayRun : RunsBetween (checkColumnsFromFrontier.extendTapes tapes.replay) c afterReplay
      tReplay (9 * (tReplay + 1) + (K - 9)) :=
    (RunsBetween.of_runFrom (Cfg.ext hReplay.1 rfl rfl rfl rfl)).extendTapes tapes.replay
  have replaySilent : afterReplay.output = [] := hReplay.2.1
  have flag : afterReplay.workTapeSymbols (tapes.replay 4) = none ↔
      ∀ i : Fin k, checkTape i Tape.blank rows = true := by
    change afterReplay.workTapes (tapes.replay 4) (afterReplay.workTapePos (tapes.replay 4)) =
      none ↔ _
    rw [show afterReplay.workTapes (tapes.replay 4) = replayed.workTapes 4 from
      embed_workTapes_embed .., show afterReplay.workTapePos (tapes.replay 4) =
      replayed.workTapePos 4 from embed_workTapePos_embed ..]
    exact hReplay.2.2.2
  obtain ⟨after, s, hcompare, hverdict⟩ :
      ∃ (after : Cfg K Bool Unit input) (s : ℕ),
        RunsBetween (checkOutput tapes) afterReplay after (1 + tCompare) s ∧
        (after.output = [true] ↔
          (∀ i : Fin k, checkTape i Tape.blank rows = true) ∧ prefixWord = [eBit true]) := by
    by_cases hpass : afterReplay.workTapeSymbols (tapes.replay 4) = none
    · let testCfg := viewCfg tapes.compare afterReplay
      have words (i : Fin 3) : testCfg.workTapes i = c.workTapes (tapes.compare i) := by
        simp only [testCfg, viewCfg, afterReplay, embed, partialInv_eq_none _ (tapes.disjoint i)]
      have heads (i : Fin 3) : testCfg.workTapePos i = c.workTapePos (tapes.compare i) := by
        simp only [testCfg, viewCfg, afterReplay, embed, partialInv_eq_none _ (tapes.disjoint i)]
      have width : WidthAt (testCfg.workTapes 2) (testCfg.workTapePos 2)
          (acceptingOutputWord.length + 1) := by
        rw [words, heads]
        exact ready.width
      have agree : BlocksAgree testCfg (acceptingOutputWord.length + 1) ↔
          prefixWord = [eBit true] := by
        rw [blocksAgree_words_iff testCfg (encList encUnary prefixWord) acceptingOutputWord
          ((words 0).trans ready.storedOutput) ((words 1).trans ready.target)
          ((heads 0).trans ready.storedPos) ((heads 1).trans ready.targetPos)]
        rw [acceptingOutputWord]
        exact ⟨fun h => (encList encUnary).injective h, congrArg (encList encUnary)⟩
      let testEnd : Cfg 3 Bool Unit input := { testCfg with
        workTapePos := fun i => testCfg.workTapePos i + (acceptingOutputWord.length + 1 : ℕ)
        output := testCfg.output ++
          [decide (BlocksAgree testCfg (acceptingOutputWord.length + 1))] }
      have hTest : RunsBetween compareBlock testCfg testEnd tCompare (3 * (tCompare + 1)) :=
        RunsBetween.of_runFrom (compareBlock_run testCfg width).1
      have embedded := hTest.extendTapes tapes.compare
      refine ⟨_, _, RunsBetween.branch (tapes.replay 4) (first := nop K Bool) (s₁ := 0)
        (fun h => (h hpass).elim) (fun _ => embedded), ?_⟩
      change testCfg.output ++ [decide (BlocksAgree testCfg (acceptingOutputWord.length + 1))] =
        [true] ↔ _
      simp only [show testCfg.output = [] from replaySilent, List.nil_append, List.cons.injEq,
        eq_self, and_true, decide_eq_true_eq, agree]
      exact ⟨fun h => ⟨flag.mp hpass, h⟩, And.right⟩
    · have htime : 1 ≤ tCompare := by dsimp only [tCompare]; omega
      have reject := (RunsBetween.of_runFrom (runFrom_nop_withState afterReplay)).mono
        htime le_rfl
      refine ⟨_, _, RunsBetween.branch (tapes.replay 4)
        (second := compareBlock.extendTapes tapes.compare) (s₂ := 0)
        (fun _ => reject) (fun h => (hpass h).elim), ?_⟩
      have hn : ¬ ∀ i : Fin k, checkTape i Tape.blank rows = true := fun h =>
        hpass (flag.mpr h)
      simp [replaySilent, hn]
  have hc := replayRun.seq hcompare
  have run := RunsBetween.branch tapes.completed (second := nop K Bool) (s₂ := 0)
    (fun _ => hc) (fun h => (completed h).elim)
  have he : final = after.withState none := run.1
  rw [he]
  exact ⟨rfl, hverdict⟩

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
