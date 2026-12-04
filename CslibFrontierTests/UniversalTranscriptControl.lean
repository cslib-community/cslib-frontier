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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Emit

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
    let word := encodeReadWord (tagCells [none, some true, some false])
    TransformsWordsAt splitReadFlag [] 1 1 ![[], [], word, []]
      ![encList eSym reads, [true], word, []] [] (9 * word.length + 29) (6 * word.length + 40) := by
  dsimp only
  have hword : encodeReadWord (tagCells [none, some true, some false]) =
      (encList eSym reads).concat true := by
    rw [List.concat_eq_append]
    exact encodeReadWord_tagCells _
  rw [hword]
  have h := splitReadFlag_run [] ((encList eSym reads).concat true) 1
  have hp : ((encList eSym reads).concat true).dropLast = encList eSym reads := by simp
  have hf : ((encList eSym reads).concat true).getLast? = some true := by simp
  rw [hp, hf, ite_eq_left rfl] at h
  exact h

example :
    let word := encodeReadWord [false, true]
    TransformsWordsAt splitReadFlag [] 1 1 ![[], [], word, []]
      ![word.dropLast, [], word, []] [] (9 * word.length + 29) (6 * word.length + 40) := by
  have h := splitReadFlag_run [] (encodeReadWord [false, true]) 1
  rw [ite_eq_right noncanonicalBlankFlag] at h
  exact h

example :
    ((Cslib.BitString.enumList 2).countP fun bits =>
      decide ((encodeReadWord bits).getLast? = some true)) = 3 := by
  have h := countP_validReadWords 1 (fun _ => true)
  simpa using h

example : rowActionFlag ⟨0, [], some ⟨0, [], none, none⟩⟩ = [true] := by decide
example : rowActionFlag ⟨0, [], none⟩ = [] := by decide
example : rowActionFlag ⟨0, [], some first⟩ = [] := by decide

private def mixedRow : WorkTranscriptRow 2 :=
  ⟨![none, some 1], ![(some none, -1), (none, 0)]⟩

private def mixedAction : Act := ⟨0, List.ofFn mixedRow.action, none, none⟩

example : (rowFromResponse mixedRow.read (some mixedAction)).map (List.ofFn ∘ (·.action)) =
    some [(some none, -1), (none, 0)] := by decide

example : (rowFromResponse mixedRow.read (some first)).isNone := by decide

example : taggedRowWord ⟨2, List.ofFn mixedRow.read, some mixedAction⟩ =
    [true, true, true, false, false, false, false, false, false, false, false, false,
      true, false, false, false, true, true, true, true, false, false, false, false] := by
  rw [taggedRowWord_of_row 2 mixedRow mixedAction rfl]
  decide

end CslibFrontierTests.UniversalTranscriptControl
