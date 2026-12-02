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

end CslibFrontierTests.UniversalInputDirection
