/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests of candidate modules)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WriteTaggedCells
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Control
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.EncodeReads

/-!
# Transcript control checks

The lookup uses the first matching transition for a vector on three work tapes.
The binary guess encoding distinguishes the valid blank tag from a second spelling
which would otherwise add an accepting occurrence.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.UniversalTranscriptControl

open Cslib.Encoding Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal WorkTranscriptRow

private def reads : List (Option ℕ) := [none, some 1, some 0]
private def actions : List TapeAct := [(none, 0), (some none, -1), (none, 1)]
private def request : Key := ⟨0, some 0, reads⟩
private def first : Act := ⟨0, actions, some 1, none⟩
private def second : Act := ⟨0, actions, none, none⟩
private def machine : Desc := ⟨3, 0, [(request, first), (request, second)]⟩

example : lookupAction (machine, request) = some first := rfl

example : lookupAction (machine, { request with work := reads.tail }) = none := by decide

example :
    encodeReadWord (tagCells [none, some true, some false]) =
      encList eSym reads ++ [true] :=
  encodeReadWord_tagCells _

example : (encodeReadWord [false, true]).getLast? ≠ some true := by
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


end CslibFrontierTests.UniversalTranscriptControl
