/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.CastLE

/-!
# Tests for `Wire.castLE` and `Program.ofLines`

Concrete witnesses for `Cslib.Circuits.Wire.castLE`, `Cslib.Circuits.Wire.castLE_comp_castSucc`,
`Cslib.Circuits.Program.ofLines`, and `Cslib.Circuits.Program.lines_ofLines`.
-/

namespace CslibFrontierTests.Computability.Circuit.CastLE

open Cslib.Circuits

-- `Wire.castLE` preserves input wires and widens gate indices; `castSucc` commutes with it.
example :
    Wire.castLE (by decide : 1 ≤ 3) (.input 1 : Wire 2 1) = .input 1 ∧
      Wire.castLE (by decide : 1 ≤ 3) (.gate 0 : Wire 2 1) = .gate 0 ∧
      Wire.Renaming.castSucc (Wire.castLE (by decide : 1 ≤ 3) (.gate 0 : Wire 2 1)) =
        Wire.castLE (Nat.le_succ_of_le (by decide : 1 ≤ 3)) (.gate 0 : Wire 2 1) :=
  ⟨rfl, rfl, Wire.castLE_comp_castSucc _ _⟩

-- `Program.lines_ofLines` identifies every widened line of `Program.ofLines twoLines`, and
-- `Program.lines_eval` evaluates both gates on a concrete input.
example :
    let twoLines : (k : Fin 2) → Line (fullSignature 2 ℕ) 2 k.val := fun
      | ⟨0, _⟩ => ⟨.fn fun a => a 0 + a 1, fun i => if i.val = 0 then .input 0 else .input 1⟩
      | ⟨1, _⟩ => ⟨.fn fun a => a 0 + a 1, fun i => if i.val = 0 then .gate 0 else .input 1⟩
    let testInput : Fin 2 → ℕ := fun i => if i = 0 then 3 else 5
    (Program.ofLines twoLines).lines 0 = (twoLines 0).mapWires (Wire.castLE (by decide : 0 ≤ 2)) ∧
      (Program.ofLines twoLines).lines 1 =
        (twoLines 1).mapWires (Wire.castLE (by decide : 1 ≤ 2)) ∧
      (Program.ofLines twoLines).eval fullInterpretation testInput 0 = 8 ∧
      (Program.ofLines twoLines).eval fullInterpretation testInput 1 = 13 := by
  intro twoLines testInput
  have h0 : (Program.ofLines twoLines).lines 0 =
      (twoLines 0).mapWires (Wire.castLE (by decide : 0 ≤ 2)) :=
    Program.lines_ofLines twoLines 0
  have h1 : (Program.ofLines twoLines).lines 1 =
      (twoLines 1).mapWires (Wire.castLE (by decide : 1 ≤ 2)) :=
    Program.lines_ofLines twoLines 1
  have e0 : (Program.ofLines twoLines).eval fullInterpretation testInput 0 = 8 := by
    rw [← Program.lines_eval, h0]
    simp [Line.eval, Line.mapWires, fullSignature, fullInterpretation, twoLines, testInput,
      Wire.castLE]
  have e1 : (Program.ofLines twoLines).eval fullInterpretation testInput 1 = 13 := by
    rw [← Program.lines_eval, h1]
    simpa [Line.eval, Line.mapWires, fullSignature, fullInterpretation, twoLines, testInput,
      Wire.castLE] using e0
  exact ⟨h0, h1, e0, e1⟩

end CslibFrontierTests.Computability.Circuit.CastLE
