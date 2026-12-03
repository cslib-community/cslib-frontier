/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (tests)

-- The `decide` checks compute the unexposed `schedCode` body and its private block helpers.
import all CslibFrontier.Probability.MarkovChain.LampCode

/-! Concrete checks for the fixed-horizon code at the last lamp addition. -/

set_option linter.privateModule false

namespace CslibFrontierTests.LampScheduleCode

open Cslib.Probability.MarkovChain.Lamp

private def addLamp : Move 2 1 := ⟨0, 0, 0⟩
private def moveCell : Move 2 1 := ⟨0, 1, 0⟩

private def addThenMove : Fin 2 → Option (Move 2 1) := ![some addLamp, some moveCell]
private def addThenHold : Fin 2 → Option (Move 2 1) := ![some addLamp, none]
private def moveThenAdd : Fin 2 → Option (Move 2 1) := ![some moveCell, some addLamp]

-- The address of the only lamp takes no bits. Both zero counts still have unary terminators.
example : schedCode addThenMove = [true, false, false, false] := by decide

-- The count is recorded when the cell move occurs before reading the lamp.
example : schedCode moveThenAdd = [false, true, true, false, false] := by decide

-- Replacing a trailing cell move by a hold preserves the translation for any fixed histories.
example (H : Fin 2 → Fin 3 → ℤ) :
    zOf 2 (fun u => u 0) addThenMove H = zOf 2 (fun u => u 0) addThenHold H :=
  zOf_eq_of_schedCode_eq _ 2 _ (by decide) H

end CslibFrontierTests.LampScheduleCode
