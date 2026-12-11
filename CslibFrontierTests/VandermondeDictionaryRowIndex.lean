/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.RowIndex

/-! At budget zero, either value of the zero-cost bit is admissible and the cost-two bit is
always false. -/

open Cslib.PartyTensor.RowIndex

example : count [0, 2] 0 = 2 := by decide

example : unrank [0, 2] 0 0 = [false, false] := by decide

example : unrank [0, 2] 0 1 = [true, false] := by decide
