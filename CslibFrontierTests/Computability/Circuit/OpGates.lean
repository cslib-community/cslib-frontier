/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.OpGates

/-!
# Tests for `OpGates`

Concrete witnesses for `Cslib.Circuits.Program.opGateSet`, `Cslib.Circuits.Program.opGates`,
`Cslib.Circuits.Circuit.opGates`, `Cslib.Circuits.Program.opGateSet_gate`,
`Cslib.Circuits.Program.opGates_gate`, `Cslib.Circuits.Program.opGates_add_le_of_disjoint`,
`Cslib.Circuits.Circuit.opGates_le_size`, and `Cslib.Circuits.Circuit.opGates_mapInputs`.
-/

namespace CslibFrontierTests.Computability.Circuit.OpGates

open Cslib.Circuits

-- Empty program has empty `opGateSet` and zero `opGates`.
example :
    let twoOpSig : Signature := ⟨Bool, fun _ => 2⟩
    (Program.empty : Program twoOpSig 2 0).opGateSet (fun b => b) = ∅ ∧
      (Program.empty : Program twoOpSig 2 0).opGates (fun b => b) = 0 := by
  intro twoOpSig
  simp [Program.opGates, Program.opGateSet_empty]

-- Two-gate program with one `false` gate and one `true` gate satisfies `opGates_gate`,
-- `opGates_add_le_of_disjoint`, `opGates_le_size`, `Circuit.opGates_le_size`, and
-- `Circuit.opGates_mapInputs`.
example :
    let twoOpSig : Signature := ⟨Bool, fun _ => 2⟩
    let line0 : Line twoOpSig 2 0 :=
      ⟨false, fun i => if i = 0 then .input 0 else .input 1⟩
    let line1 : Line twoOpSig 2 1 :=
      ⟨true, fun i => if i = 0 then .gate 0 else .input 1⟩
    let sampleProgram : Program twoOpSig 2 2 :=
      (Program.empty.gate line0).gate line1
    let sampleCircuit : Circuit twoOpSig 2 1 :=
      ⟨sampleProgram, fun _ => .gate 1⟩
    sampleProgram.opGates (fun b => b) = 1 ∧
      sampleProgram.opGates (fun b => !b) = 1 ∧
      sampleProgram.opGates (fun b => b) + sampleProgram.opGates (fun b => !b) ≤ 2 ∧
      sampleCircuit.opGates (fun b => b) ≤ sampleCircuit.size ∧
      (sampleCircuit.mapInputs (fun i : Fin 2 => i)).opGates (fun b => b) =
        sampleCircuit.opGates (fun b => b) := by
  intro twoOpSig line0 line1 sampleProgram sampleCircuit
  have h1 : sampleProgram.opGates (fun b => b) = 1 := by
    rw [show sampleProgram = (Program.empty.gate line0).gate line1 from rfl,
      Program.opGates_gate, Program.opGates_gate]
    simp [Program.opGates, Program.opGateSet_empty, line0, line1]
  have h2 : sampleProgram.opGates (fun b => !b) = 1 := by
    rw [show sampleProgram = (Program.empty.gate line0).gate line1 from rfl,
      Program.opGates_gate, Program.opGates_gate]
    simp [Program.opGates, Program.opGateSet_empty, line0, line1]
  have h3 : sampleProgram.opGates (fun b => b) + sampleProgram.opGates (fun b => !b) ≤ 2 :=
    sampleProgram.opGates_add_le_of_disjoint (fun op hT hF => by cases op <;> simp at hT hF)
  have h4 : sampleCircuit.opGates (fun b => b) ≤ sampleCircuit.size :=
    sampleCircuit.opGates_le_size _
  have h5 : (sampleCircuit.mapInputs (fun i : Fin 2 => i)).opGates (fun b => b) =
      sampleCircuit.opGates (fun b => b) :=
    sampleCircuit.opGates_mapInputs _ _
  exact ⟨h1, h2, h3, h4, h5⟩

-- `opGateSet_gate` and `mem_opGateSet_iff` identify the exact index of the `true` gate.
example :
    let twoOpSig : Signature := ⟨Bool, fun _ => 2⟩
    let line0 : Line twoOpSig 2 0 :=
      ⟨false, fun i => if i = 0 then .input 0 else .input 1⟩
    let line1 : Line twoOpSig 2 1 :=
      ⟨true, fun i => if i = 0 then .gate 0 else .input 1⟩
    let sampleProgram : Program twoOpSig 2 2 :=
      (Program.empty.gate line0).gate line1
    (1 : Fin 2) ∈ sampleProgram.opGateSet (fun b => b) ∧
      (0 : Fin 2) ∉ sampleProgram.opGateSet (fun b => b) := by
  intro twoOpSig line0 line1 sampleProgram
  have hgate : sampleProgram.opGateSet (fun b => b) = {(1 : Fin 2)} := by
    rw [show sampleProgram = (Program.empty.gate line0).gate line1 from rfl,
      Program.opGateSet_gate, Program.opGateSet_gate]
    simp [Program.opGateSet_empty, line0, line1]
  rw [hgate]
  decide

end CslibFrontierTests.Computability.Circuit.OpGates
