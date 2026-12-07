/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.MarkWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Sequential

-- The ordinary machines expose run laws but not their tables. These imports are used only
-- to identify the ordinary machines with the executable tables below.
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ForwardWork
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindWork
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.MarkWork

/-!
# Explicit work-tape cursor tables

These retained effect-free transition tables scan, rewind, mark and clear one work tape. Their
exact execution, head ranges and workspace bounds follow by identifying their ordinary
projections with the established deterministic plumbing machines.

## Main definitions

* `Turing.MultiTapeMachine.forwardWork`: scan to the word frontier.
* `Turing.MultiTapeMachine.rewindWork`: rewind a work-tape head, optionally overwriting cells.
* `Turing.MultiTapeMachine.markWork`: write immediately left of the head.
* `Turing.MultiTapeMachine.clearWork`: scan and erase while rewinding.

## Main results

* `Turing.MultiTapeMachine.runFrom_forwardWork`, `.runFrom_rewindWork`, `.runFrom_markWork`:
  exact completed runs.
* `Turing.MultiTapeMachine.workTapePos_runFrom_forwardWork`,
  `.workTapePos_runFrom_rewindWork`: exact head ranges for every prefix.
* `Turing.MultiTapeMachine.transformsTapes_clearWork`: clear semantics, time and workspace bounds.
-/

public section

namespace Turing.MultiTapeMachine

section WorkCursor

variable {Symbol : Type*}

/-- The explicit transition table that moves a one-tape head to the word frontier. -/
def forwardWork (Symbol : Type*) : MultiTapeMachine 1 Symbol Unit Empty Id :=
  ofTr () fun _ _ work ↦
    match work 0 with
    | some _ => ⟨0, fun _ => (none, 1), none, some ()⟩
    | none => ⟨0, fun _ => (none, 0), none, none⟩

private theorem toTM_forwardWork :
    (forwardWork Symbol).toTM = MultiTapeTM.forwardWork Symbol :=
  toTM_ofTr _ _

/-- Exact run of the explicit frontier scanner. -/
theorem runFrom_forwardWork {input : List Symbol} (inpos : Fin (input.length + 2))
    (w : List Symbol) (out : List Symbol) {p n : ℕ} (hpn : p + n = w.length) :
    (forwardWork Symbol).toTM.runFrom
        ⟨some (forwardWork Symbol).initial, inpos, fun _ => Turing.tapeOfList w,
          fun _ => (p : ℤ), out⟩ (n + 1) =
      ⟨none, inpos, fun _ => Turing.tapeOfList w, fun _ => (w.length : ℤ), out⟩ := by
  rw [toTM_forwardWork]
  exact MultiTapeTM.runFrom_forwardWork inpos w out hpn

/-- Every prefix of the explicit frontier scan keeps its head between the start and frontier. -/
theorem workTapePos_runFrom_forwardWork {input : List Symbol}
    (inpos : Fin (input.length + 2)) (w : List Symbol) (out : List Symbol)
    {p : ℕ} (hp : p ≤ w.length) (steps : ℕ) :
    ((forwardWork Symbol).toTM.runFrom
      ⟨some (forwardWork Symbol).initial, inpos, fun _ => Turing.tapeOfList w,
        fun _ => (p : ℤ), out⟩ steps).workTapePos 0 ∈ Set.Icc (p : ℤ) w.length := by
  rw [toTM_forwardWork]
  exact MultiTapeTM.workTapePos_runFrom_forwardWork inpos w out hp steps

/-- The explicit transition table that rewinds one work-tape head, optionally overwriting cells. -/
def rewindWork (Symbol : Type*) (write : Option (Option Symbol) := none) :
    MultiTapeMachine 1 Symbol MultiTapeTM.RewindWorkState Empty Id :=
  ofTr .start fun state _ work =>
    match state, work 0 with
    | .start, _ => ⟨0, fun _ => (none, -1), none, some .scan⟩
    | .scan, some _ => ⟨0, fun _ => (write, -1), none, some .scan⟩
    | .scan, none => ⟨0, fun _ => (none, 1), none, none⟩

private theorem toTM_rewindWork (write : Option (Option Symbol)) :
    (rewindWork Symbol write).toTM = MultiTapeTM.rewindWork Symbol write :=
  toTM_ofTr _ _

/-- Exact run of the explicit work-tape rewinder. -/
theorem runFrom_rewindWork {input : List Symbol} (write : Option (Option Symbol))
    (ip : Fin (input.length + 2)) (tape : ℤ → Option Symbol) (out : List Symbol)
    {w : List Symbol} (hw : tape = Turing.tapeOfList w) {p : ℕ} (hp : p ≤ w.length) :
    (rewindWork Symbol write).toTM.runFrom
        ⟨some (rewindWork Symbol write).initial, ip, fun _ => tape, fun _ => (p : ℤ), out⟩
        (p + 2) =
      ⟨none, ip,
        fun _ z => if 0 ≤ z ∧ z < p then write.getD (tape z) else tape z,
        fun _ => 0, out⟩ := by
  rw [toTM_rewindWork]
  exact MultiTapeTM.runFrom_rewindWork write ip tape out hw hp

/-- Rewinding without writing preserves the tape contents. -/
theorem runFrom_rewindWork_none {input : List Symbol} (ip : Fin (input.length + 2))
    (tape : ℤ → Option Symbol) (out : List Symbol) {w : List Symbol}
    (hw : tape = Turing.tapeOfList w) {p : ℕ} (hp : p ≤ w.length) :
    (rewindWork Symbol).toTM.runFrom
        ⟨some (rewindWork Symbol).initial, ip, fun _ => tape, fun _ => (p : ℤ), out⟩
        (p + 2) = ⟨none, ip, fun _ => tape, fun _ => 0, out⟩ := by
  rw [toTM_rewindWork]
  exact MultiTapeTM.runFrom_rewindWork_none ip tape out hw hp

/-- Rewinding from the frontier while erasing leaves the work tape blank. -/
theorem runFrom_rewindWork_erase {input : List Symbol} (ip : Fin (input.length + 2))
    (tape : ℤ → Option Symbol) (out : List Symbol) {w : List Symbol}
    (hw : tape = Turing.tapeOfList w) :
    (rewindWork Symbol (some none)).toTM.runFrom
        ⟨some (rewindWork Symbol (some none)).initial, ip, fun _ => tape,
          fun _ => (w.length : ℤ), out⟩ (w.length + 2) =
      ⟨none, ip, fun _ _ => none, fun _ => 0, out⟩ := by
  rw [toTM_rewindWork]
  exact MultiTapeTM.runFrom_rewindWork_erase ip tape out hw

/-- Every prefix of the explicit rewind stays between the blank before the word and its start. -/
theorem workTapePos_runFrom_rewindWork {input : List Symbol}
    (write : Option (Option Symbol)) (ip : Fin (input.length + 2))
    (tape : ℤ → Option Symbol) (out : List Symbol) {w : List Symbol}
    (hw : tape = Turing.tapeOfList w) {p : ℕ} (hp : p ≤ w.length) (steps : ℕ) :
    ((rewindWork Symbol write).toTM.runFrom
      ⟨some (rewindWork Symbol write).initial, ip, fun _ => tape,
        fun _ => (p : ℤ), out⟩ steps).workTapePos 0 ∈ Set.Icc (-1) (p : ℤ) := by
  rw [toTM_rewindWork]
  exact MultiTapeTM.workTapePos_runFrom_rewindWork write ip tape out hw hp steps

end WorkCursor

variable {Symbol : Type}

/-- The explicit two-step table that writes immediately to the left of a work-tape head. -/
def markWork (Symbol : Type) (write : Option Symbol) :
    MultiTapeMachine 1 Symbol MultiTapeTM.MarkWorkState Empty Id :=
  ofTr .start fun state _ _ =>
    match state with
    | .start => ⟨0, fun _ => (none, -1), none, some .put⟩
    | .put => ⟨0, fun _ => (some write, 1), none, none⟩

private theorem toTM_markWork (write : Option Symbol) :
    (markWork Symbol write).toTM = MultiTapeTM.markWork Symbol write :=
  toTM_ofTr _ _

/-- The explicit marker writes the cell immediately left of its head in exactly two steps. -/
theorem runFrom_markWork {input : List Symbol} (write : Option Symbol)
    (ip : Fin (input.length + 2)) (tape : ℤ → Option Symbol) (out : List Symbol) (p : ℤ) :
    (markWork Symbol write).toTM.runFrom
        ⟨some (markWork Symbol write).initial, ip, fun _ => tape, fun _ => p, out⟩ 2 =
      ⟨none, ip, fun _ => Function.update tape (p - 1) write, fun _ => p, out⟩ := by
  rw [toTM_markWork]
  exact MultiTapeTM.runFrom_markWork write ip tape out p

/-- The explicit table that scans to the word frontier and erases while rewinding. -/
def clearWork (Symbol : Type) :
    MultiTapeMachine 1 Symbol (Unit ⊕ MultiTapeTM.RewindWorkState) Empty Id :=
  (forwardWork Symbol).seq (rewindWork Symbol (some none))

private theorem toTM_clearWork :
    (clearWork Symbol).toTM = MultiTapeTM.clearWork Symbol := by
  rw [clearWork, toTM_seq, toTM_forwardWork, toTM_rewindWork]
  rfl

/-- The explicit clear table erases its work-tape word with the established time and
workspace bounds. -/
theorem transformsTapes_clearWork (word : List Symbol) :
    MultiTapeTM.TransformsTapes (clearWork Symbol).toTM
      (fun _ tapes => tapes 0 = word)
      (fun _ _ tapes' emitted => tapes' = (fun _ => []) ∧ emitted = [])
      (3 * (word.length + 1)) (word.length + 2) := by
  rw [toTM_clearWork]
  exact MultiTapeTM.transformsTapes_clearWork word

end Turing.MultiTapeMachine
