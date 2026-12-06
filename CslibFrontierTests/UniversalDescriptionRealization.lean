/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.DescriptionRealization

/-! Tests for the finite native machine of a concrete description. -/

namespace Turing.MultiTapeTM.Universal

private def exampleDesc : Desc :=
  ⟨2, 3,
    [(⟨3, some 7, [none, none]⟩, ⟨1, [(some (some 11), -1)], some 13, some 4⟩),
     (⟨3, some 7, [none, none]⟩, ⟨0, [], some 99, none⟩),
     (⟨4, some 9, [none, none]⟩,
      ⟨1, [(some none, 1), (some (some 17), 1), (some (some 101), 1)], some 19, some 5⟩),
     (⟨5, none, [some 11, none]⟩, ⟨0, [], some 23, none⟩)]⟩

private def exampleInput : List ℕ := [7, 9, 1000000]

private def firstTape : Fin exampleDesc.tapes := ⟨0, by decide⟩

-- The first repeated key wins. The short work action leaves the second head at home.
example : simulate exampleDesc exampleInput 1 = ([13], false) ∧
    (run exampleDesc exampleInput 1).workTapes.map Tape.head = [-1, 0] := by decide

-- The machine reaches the oversized symbol after taking the row with a surplus work action.
example : simulate exampleDesc exampleInput 2 = ([13, 19], false) ∧
    (run exampleDesc exampleInput 2).inputPos = 3 ∧
    (run exampleDesc exampleInput 2).workTapes.map Tape.head = [0, 1] := by decide

-- The oversized symbol misses even with a matching row for a blank. The heads stay put.
example : simulate exampleDesc exampleInput 3 = ([13, 19], true) ∧
    (run exampleDesc exampleInput 3).inputPos = 3 ∧
    (run exampleDesc exampleInput 3).workTapes.map Tape.head = [0, 1] := by decide

example :
    let c := exampleDesc.nativeMachine.runFrom
      (exampleDesc.nativeMachine.initCfg (exampleDesc.nativeInput exampleInput)) 3
    (c.output.map Fin.val, c.state.isNone) = ([13, 19], true) := by
  dsimp only
  rw [exampleDesc.native_simulate]
  decide

-- The nonblank work cell written before the first left move survives the later steps.
example :
    let c := exampleDesc.nativeMachine.runFrom
      (exampleDesc.nativeMachine.initCfg (exampleDesc.nativeInput exampleInput)) 3
    (c.workTapes firstTape 0).map Fin.val = some 11 := by
  have h := congrArg (fun cfg => cfg.workTapes firstTape 0)
    (exampleDesc.native_run exampleInput 3)
  exact h.trans (by decide)

example :
    let m := hennieStearns exampleDesc.nativeMachine
    ∃ T ≤ (80 * exampleDesc.tapes + 2) * 4 * (Nat.log 2 4 + 1),
      let c := m.runFrom (m.initCfg ((exampleDesc.nativeInput exampleInput).map Sum.inl)) T
      c.Halted ∧ c.output = [Sum.inl (exampleDesc.nativeSymbol 13),
        Sum.inl (exampleDesc.nativeSymbol 19)] := by
  have h := exampleDesc.hennieStearns_halted_prefix exampleInput 3 (by decide)
  rw [show simulate exampleDesc exampleInput 3 = ([13, 19], true) by decide] at h
  exact h

end Turing.MultiTapeTM.Universal
