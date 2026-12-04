/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkCell.Compare
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkCell.Action
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
import Mathlib.Tactic.FinCases

/-!
# Native replay of one work-tape transcript entry

The transcript head starts at the reported read. The width template lets the machine
compare that field to the simulated cell, restore the simulated head, and leave the
transcript head at the next field. If the selected action writes, that field supplies
the replacement. The machine emits the read comparison and applies the selected
write-and-move action. Each stage scans a bounded number of local blocks.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open WorkCell

private def readRewindStride (i : Fin 3) : SignType := if i = 0 then -1 else 0

/-- The finite control inherited from comparison, rewind, and the selected work-cell action. -/
public abbrev ReplayActionState :=
  (Bool ⊕ Bool) ⊕ (SignType × ((Unit ⊕ Bool) ⊕ (Bool ⊕ Bool)))

/-- Compare the reported read, advance the transcript head to the next field, then apply
the action selected by the entry mode. A write takes its symbol from that next field. -/
public noncomputable def replayAction (write : Bool) (d : SignType) :
    MultiTapeTM 3 Bool ReplayActionState :=
  (compareBlock.seq (backward readRewindStride)).seq (applyAction write d)

variable {input : List Bool}

private theorem compareRead_run (c : Cfg 3 Bool Unit input) {w : ℕ}
    (hw : WidthAt (c.workTapes 2) (c.workTapePos 2) w) :
    let tm := compareBlock.seq (backward readRewindStride)
    tm.runFrom (c.withState (some tm.q₀)) ((w + 1) + (w + 2)) =
      ({ c with workTapePos := Function.update c.workTapePos 1 (c.workTapePos 1 + w)
                output := c.output ++ [decide (BlocksAgree c w)] }).withState
        (none : Option (Bool ⊕ Bool)) ∧
      tm.HaltsAt (c.withState (some tm.q₀)) ((w + 1) + (w + 2)) := by
  let m : Cfg 3 Bool Unit input :=
    { c with workTapePos := fun i => c.workTapePos i + w
             output := c.output ++ [decide (BlocksAgree c w)] }
  obtain ⟨hc, hhc⟩ := compareBlock_run c hw
  change _ = m.withState none at hc
  have hm : WidthAt (m.workTapes 2) (m.workTapePos 2 - w) w := by simp [m, hw]
  obtain ⟨hr, hhr⟩ := backward_run readRewindStride m w hm
  have hseq := hhc.runFrom_seq (tm₁ := backward readRewindStride) (w + 2)
  have hhseq := hhc.seq (tm₁ := backward readRewindStride) (v := w + 2)
  rw [hc] at hseq hhseq
  refine ⟨hseq.trans ?_, hhseq hhr⟩
  change ((backward readRewindStride).runFrom
    (m.withState (some (backward readRewindStride).q₀)) (w + 2)).mapState
    (Option.map Sum.inr) = _
  rw [hr]
  refine Cfg.ext rfl rfl rfl (funext fun i => ?_) rfl
  fin_cases i <;> simp [m, readRewindStride, Cfg.mapState, Cfg.withState, Function.update]

/-- Replay reports whether the symbol claim is correct and applies the selected action. The
transcript head advances by one block to the replacement field and the width head returns
to its start. The exact runtime is at most `6 * w + 10`, independent of the head positions. -/
public theorem replayAction_run (c : Cfg 3 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (T : ℤ → Option ℕ) (p : ℤ) (report : Option ℕ) (a : TapeAct)
    (hwidth : WidthAt (c.workTapes 2) (c.workTapePos 2) w)
    (hlogical : c.workTapes 0 = tape w T) (hp : c.workTapePos 0 = w * p)
    (hread : SymbolAt w (c.workTapes 1) (c.workTapePos 1) report)
    (hfit : (eSym (T p)).length ≤ w) (hreport : (eSym report).length ≤ w)
    (hwrite : ∀ v, a.1 = some v → SymbolAt w (c.workTapes 1) (c.workTapePos 1 + w) v) :
    let tm := replayAction a.1.isSome a.2
    let time := (w + 1) + (w + 2) + ((if a.1.isSome then 2 * w + 3 else 0) + (2 * w + 4))
    tm.runFrom (c.withState (some tm.q₀)) time =
      ({ c with
        workTapes := Function.update c.workTapes 0 (tape w (a.1.elim T (Function.update T p)))
        workTapePos := Function.update
          (Function.update c.workTapePos 1 (c.workTapePos 1 + w)) 0 (w * (p + (a.2 : ℤ)))
        output := c.output ++ [decide (T p = report)] }).withState none ∧
      tm.HaltsAt (c.withState (some tm.q₀)) time ∧ time ≤ 6 * w + 10 := by
  let m : Cfg 3 Bool Unit input :=
    { c with workTapePos := Function.update c.workTapePos 1 (c.workTapePos 1 + w)
             output := c.output ++ [decide (BlocksAgree c w)] }
  have hwidth' : WidthAt (m.workTapes 2) (m.workTapePos 2) w := by
    simpa [m, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)] using hwidth
  have hp' : m.workTapePos 0 = w * p := by
    simpa [m, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)] using hp
  have hwrite' : ∀ v, a.1 = some v → SymbolAt w (m.workTapes 1) (m.workTapePos 1) v := by
    simpa [m] using hwrite
  obtain ⟨hc, hhc⟩ := compareRead_run c hwidth
  change _ = m.withState none at hc
  have hr := applyAction_run m hw T p a hwidth' hlogical hp' hwrite'
  have hactual : SymbolAt w (c.workTapes 0) (c.workTapePos 0) (T p) := by
    rw [hlogical, hp]
    exact symbolAt_tape hw T p
  have heq := blocksAgree_iff c hactual hread hfit hreport
  have hseq := hhc.runFrom_seq (tm₁ := applyAction a.1.isSome a.2)
    ((if a.1.isSome then 2 * w + 3 else 0) + (2 * w + 4))
  have hhseq := hhc.seq (tm₁ := applyAction a.1.isSome a.2)
    (v := (if a.1.isSome then 2 * w + 3 else 0) + (2 * w + 4))
  rw [hc] at hseq hhseq
  refine ⟨hseq.trans ?_, hhseq hr.haltsAt, ?_⟩
  · change ((applyAction a.1.isSome a.2).runFrom
        (m.withState (some (applyAction a.1.isSome a.2).q₀))
        ((if a.1.isSome then 2 * w + 3 else 0) + (2 * w + 4))).mapState
        (Option.map Sum.inr) = _
    rw [hr.reaches]
    simp [m, Cfg.mapState, Cfg.withState, heq]
  · split <;> omega

/-- A one-entry replay reads the write flag and signed direction before replaying its fields. -/
public inductive ReplayEntryState
  /-- Read the write flag, or halt at the end of the transcript. -/
  | start
  /-- Read the signed direction and enter the action phase. -/
  | direction (write : Bool)
  /-- Run the selected replay phase. -/
  | action (write : Bool) (d : SignType) (q : ReplayActionState)

private def moveReport (q : ReplayEntryState) : Action 3 Bool ReplayEntryState :=
  ⟨0, fun i => (none, if i = 1 then 1 else 0), none, some q⟩

private def decodeDirection : Option Bool → SignType
  | none => 0
  | some false => -1
  | some true => 1

/-- Dispatch to the replay action selected by the transcript's two-cell header. A blank
write-flag cell ends the pass. The direction uses the optional first bit of `encSign`. -/
public noncomputable def replayEntry : MultiTapeTM 3 Bool ReplayEntryState :=
  ofTr .start fun q inp work =>
    match q with
    | .start => match work 1 with
      | none => ⟨0, fun _ => (none, 0), none, none⟩
      | some write => moveReport (.direction write)
    | .direction write =>
      let d := decodeDirection (work 1)
      moveReport (.action write d (replayAction write d).q₀)
    | .action write d state =>
      let a := (replayAction write d).tr state inp work
      { a with state := a.state.map (.action write d) }

private theorem entry_runFrom_action (write : Bool) (d : SignType)
    (c : Cfg 3 Bool ReplayActionState input) (n : ℕ) :
    replayEntry.runFrom (c.mapState (Option.map (.action write d))) n =
      ((replayAction write d).runFrom c n).mapState (Option.map (.action write d)) := by
  let f := ReplayEntryState.action write d
  have hf : replayEntry.Follows (replayAction write d) f (.mapState (Option.map f)) := by
    intro q heads a ha
    rw [← tr_iff.mp ha]
    exact tr_iff.mpr (by simp [replayEntry, f]; rfl)
  exact runFrom_map (hf.stepHom (Cfg.mapState (Option.map f))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)) c n

private theorem entry_runFrom_header (c : Cfg 3 Bool Unit input) (write : Bool) (d : SignType)
    (hflag : c.workTapes 1 (c.workTapePos 1) = some write)
    (hdir : c.workTapes 1 (c.workTapePos 1 + 1) = (encSign d).head?) :
    replayEntry.runFrom (c.withState (some replayEntry.q₀)) 2 =
      ({ c with workTapePos := Function.update c.workTapePos 1 (c.workTapePos 1 + 2) }).withState
        (some (.action write d (replayAction write d).q₀)) := by
  let mid : Cfg 3 Bool Unit input :=
    { c with workTapePos := Function.update c.workTapePos 1 (c.workTapePos 1 + 1) }
  have h₁ : replayEntry.step (c.withState (some replayEntry.q₀)) =
      mid.withState (some (.direction write)) := by
    rw [step_of_state (q := .start) rfl]
    simp only [replayEntry, tr_ofTr, Cfg.workTapeSymbols, Cfg.withState, hflag]
    refine Cfg.ext rfl (by simp [Action.apply, moveReport, mid])
      (by simp [Action.apply, moveReport, mid]) (funext fun i => ?_)
      (by simp [Action.apply, moveReport, mid])
    fin_cases i <;> simp [Action.apply, moveReport, mid, Function.update]
  change replayEntry.runFrom (c.withState (some replayEntry.q₀)) (1 + 1) = _
  rw [runFrom_succ, runFrom_one, h₁, step_of_state (by rfl)]
  have hd : decodeDirection ((encSign d).head?) = d := by cases d <;> rfl
  simp only [replayEntry, tr_ofTr, Cfg.workTapeSymbols, Cfg.withState, mid, Function.update_self,
    hdir, hd]
  refine Cfg.ext rfl (by simp [Action.apply, moveReport]) (by simp [Action.apply, moveReport])
    (funext fun i => ?_) (by simp [Action.apply, moveReport])
  fin_cases i <;> simp [Action.apply, moveReport, Function.update]; omega

/-- Starting at a well-formed two-cell header, replay enters the selected mode in two
transitions. The remainder is the native run of that mode on the following fields. -/
public theorem replayEntry_runFrom_add (c : Cfg 3 Bool Unit input) (write : Bool)
    (d : SignType) (hflag : c.workTapes 1 (c.workTapePos 1) = some write)
    (hdir : c.workTapes 1 (c.workTapePos 1 + 1) = (encSign d).head?) (n : ℕ) :
    let tm := replayAction write d
    let fields := { c with workTapePos := Function.update c.workTapePos 1 (c.workTapePos 1 + 2) }
    replayEntry.runFrom (c.withState (some replayEntry.q₀)) (2 + n) =
      (tm.runFrom (fields.withState (some tm.q₀)) n).mapState (Option.map (.action write d)) := by
  rw [runFrom_add, entry_runFrom_header c write d hflag hdir]
  let fields := { c with workTapePos := Function.update c.workTapePos 1 (c.workTapePos 1 + 2) }
  exact entry_runFrom_action write d
    (fields.withState (some (replayAction write d).q₀)) n

private def advanceStride (i : Fin 3) : SignType := if i = 0 then 0 else 1

private def advanceScan : MultiTapeTM 3 Bool Bool :=
  countedMotion 2 0 advanceStride 0

private noncomputable def advanceSlot : MultiTapeTM 3 Bool (Bool ⊕ Bool) :=
  advanceScan.seq (backward 0)

private theorem advanceSlot_run (c : Cfg 3 Bool Unit input) {w : ℕ}
    (hw : WidthAt (c.workTapes 2) (c.workTapePos 2) w) :
    advanceSlot.runFrom (c.withState (some advanceSlot.q₀)) ((w + 2) + (w + 2)) =
      ({ c with workTapePos := Function.update c.workTapePos 1 (c.workTapePos 1 + w) }).withState
        (none : Option (Bool ⊕ Bool)) := by
  let m := CountedMotion.finish 0 advanceStride 0 c w
  have hp (j : ℕ) :
      CountedMotion.position 0 advanceStride c 2 j = c.workTapePos 2 + j := by
    simp [CountedMotion.position, advanceStride]
  obtain ⟨hs, hhs⟩ := CountedMotion.run 2 0 advanceStride 0 c w
    (by simpa only [hp] using hw.inside) (by simpa only [hp] using hw.after)
  have hm : WidthAt (m.workTapes 2) (m.workTapePos 2 - w) w := by
    simpa [m, CountedMotion.finish, hp] using hw
  obtain ⟨hr, _⟩ := backward_run 0 m w hm
  have hseq := hhs.runFrom_seq (tm₁ := backward 0) (w + 2)
  rw [hs] at hseq
  refine hseq.trans ?_
  change ((backward 0).runFrom
    (m.withState (some (backward 0).q₀)) (w + 2)).mapState
    (Option.map Sum.inr) = _
  rw [hr]
  refine Cfg.ext rfl rfl rfl (funext fun i => ?_) rfl
  fin_cases i <;>
    simp [m, CountedMotion.finish, CountedMotion.position, advanceStride, Cfg.mapState,
      Cfg.withState, Function.update]

/-- A physical transcript entry has a write flag, a direction cell, a width-sized read block
and a width-sized replacement block. The replacement block is ignored for a preserving action. -/
public structure EntryAt (w : ℕ) (cells : ℤ → Option Bool) (start : ℤ)
    (report : Option ℕ) (a : TapeAct) : Prop where
  /-- The first header cell distinguishes a write from a preserving action. -/
  writeFlag : cells start = some a.1.isSome
  /-- The next cell holds the optional first bit of the signed direction encoding. -/
  direction : cells (start + 1) = (encSign a.2).head?
  /-- The first block after the header holds the claimed symbol. -/
  readBlock : SymbolAt w cells (start + 2) report
  /-- A writing entry's second block holds the replacement symbol. -/
  writeBlock : ∀ v, a.1 = some v → SymbolAt w cells (start + 2 + w) v

/-- Replay a physical entry and advance the transcript head to the next header. -/
public noncomputable def replayRow :
    MultiTapeTM 3 Bool (ReplayEntryState ⊕ (Bool ⊕ Bool)) :=
  replayEntry.seq advanceSlot

/-- The selected action and read comparison are correct for a well-formed physical entry.
The native replay reaches the next header within `8 * w + 16` transitions and leaves the
width template at its original position. -/
public theorem replayRow_run (c : Cfg 3 Bool Unit input) {w : ℕ} (hw : 0 < w)
    (T : ℤ → Option ℕ) (p : ℤ) (report : Option ℕ) (a : TapeAct)
    (hwidth : WidthAt (c.workTapes 2) (c.workTapePos 2) w)
    (hlogical : c.workTapes 0 = tape w T) (hp : c.workTapePos 0 = w * p)
    (hrow : EntryAt w (c.workTapes 1) (c.workTapePos 1) report a)
    (hfit : (eSym (T p)).length ≤ w) (hreport : (eSym report).length ≤ w) :
    replayRow.runFrom (c.withState (some replayRow.q₀)) (8 * w + 16) =
      ({ c with
        workTapes := Function.update c.workTapes 0 (tape w (a.1.elim T (Function.update T p)))
        workTapePos := Function.update
          (Function.update c.workTapePos 1 (c.workTapePos 1 + 2 + w + w)) 0 (w * (p + (a.2 : ℤ)))
        output := c.output ++ [decide (T p = report)] }).withState none := by
  let n := (w + 1) + (w + 2) + ((if a.1.isSome then 2 * w + 3 else 0) + (2 * w + 4))
  let fields := { c with workTapePos := Function.update c.workTapePos 1 (c.workTapePos 1 + 2) }
  let m := { c with
    workTapes := Function.update c.workTapes 0 (tape w (a.1.elim T (Function.update T p)))
    workTapePos := Function.update
      (Function.update c.workTapePos 1 (c.workTapePos 1 + 2 + w)) 0 (w * (p + (a.2 : ℤ)))
    output := c.output ++ [decide (T p = report)] }
  have hw' : WidthAt (fields.workTapes 2) (fields.workTapePos 2) w := by
    simpa [fields] using hwidth
  have hp' : fields.workTapePos 0 = w * p := by simpa [fields] using hp
  have hr := replayAction_run fields hw T p report a hw' hlogical hp'
    (by simpa [fields] using hrow.readBlock) hfit hreport
    (by simpa [fields] using hrow.writeBlock)
  have he := replayEntry_runFrom_add c _ _ hrow.writeFlag hrow.direction n
  change _ = _ at he
  rw [hr.1] at he
  have he' : replayEntry.runFrom (c.withState (some replayEntry.q₀)) (2 + n) =
      m.withState none := by
    refine he.trans (Cfg.ext rfl rfl rfl (funext fun i => ?_) rfl)
    fin_cases i <;> simp [fields, m, Function.update, Cfg.withState, Cfg.mapState]
  have hm : WidthAt (m.workTapes 2) (m.workTapePos 2) w := by
    simpa [m] using hwidth
  have ha := advanceSlot_run m hm
  have hseq := runFrom_seq (tm₀ := replayEntry) (tm₁ := advanceSlot) he' (by rfl) ha (by rfl)
  have ht : 2 + n + ((w + 2) + (w + 2)) ≤ 8 * w + 16 := by have := hr.2.2; omega
  have hhalt : (replayRow.runFrom (c.withState (some replayRow.q₀))
      (2 + n + ((w + 2) + (w + 2)))).Halted := by
    exact congrArg Cfg.state hseq
  rw [runFrom_eq_of_halt _ _ ht hhalt]
  refine hseq.trans (Cfg.ext rfl rfl rfl (funext fun i => ?_) rfl)
  fin_cases i <;> simp [m, Cfg.mapState, Cfg.withState, Function.update]

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
