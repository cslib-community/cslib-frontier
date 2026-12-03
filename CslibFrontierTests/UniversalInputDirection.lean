/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Move

/-! The runtime direction register moves the physical cursor silently at both boundaries and
across a multi-bit token, including a stationary request at the virtual left blank. -/

namespace CslibFrontierTests.UniversalInputDirection

open Turing MultiTapeTM MultiTapeTM.Universal

private def emptyTable : Desc := ⟨0, 0, []⟩

private def observe (x : List ℕ) (p : Fin ((eCursorInput (emptyTable, x)).length + 2))
    (m : SignType) : Option (Option Bool ⊕ Unit) × ℕ × ℤ × Option Bool × List Bool :=
  let machine := MultiTapeMachine.directedUnaryCursor
  let start := MultiTapeMachine.Config.emptyOracleEquiv.symm
    (wordsCfgAt (eCursorInput (emptyTable, x)) p (some machine.initial) (fun _ => encSign m) [true])
  let finish := (machine.step^[16] start).tapes
  (finish.state, finish.inputPos.val, finish.workTapePos 0, finish.workTapeSymbols 0, finish.output)

example : observe [] 4 0 = (none, 4, 0, none, [true]) ∧
    observe [] 4 (-1) = (none, 4, 0, some false, [true]) ∧
    observe [] 5 1 = (none, 5, 0, some true, [true]) := ⟨rfl, rfl, rfl⟩

example : observe [0, 0, 2] 7 1 = (none, 12, 0, some true, [true]) ∧
    observe [0, 0, 2] 12 (-1) = (none, 7, 0, some false, [true]) := by decide

private def bounce : Desc := ⟨0, 0,
  [(⟨0, some 3, []⟩, ⟨1, [], none, some 1⟩),
   (⟨1, some 0, []⟩, ⟨-1, [], none, none⟩)]⟩

-- The second transition crosses the previously matched three on its way back to position one.
example (tail : List ℕ) :
    let x := 3 :: 0 :: tail
    TransformsWordsAt MultiTapeMachine.directedUnaryCursor.toTM (eCursorInput (bounce, x))
      (physicalInputPos bounce x 2) (physicalInputPos bounce x 1)
      (fun _ => [false]) (fun _ => [false]) [] (4 * (descLen bounce + 1)) 1 :=
  InputCursor.transformsWordsAt_directedUnaryCursor_run bounce _ 1

-- The same first transition can reach an arbitrarily large token. A miss leaves the head
-- there, and the dispatched stay halts in a single native step.
example :
    let x := [3, 1000000]
    let c := run bounce x 1
    c.inputPos = 2 ∧ inputSymbol x c.inputPos = some 1000000 ∧
      (run bounce x 2).state = none ∧ InputCursor.motion bounce x c = 0 ∧
      TransformsWordsAt MultiTapeMachine.directedUnaryCursor.toTM (eCursorInput (bounce, x))
        (physicalInputPos bounce x c.inputPos) (physicalInputPos bounce x (run bounce x 2).inputPos)
        (fun _ => []) (fun _ => []) [] 1 1 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact InputCursor.transformsWordsAt_directedUnaryCursor bounce [3, 1000000] 2 (by decide) 0

end CslibFrontierTests.UniversalInputDirection
