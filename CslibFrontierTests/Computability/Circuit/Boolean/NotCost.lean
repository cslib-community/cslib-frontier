/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.NotCost

/-!
# Tests for De Morgan negation-gate counts

Concrete circuits exercising `Boolean.notCost`, `Circuit.notCount`, and the partition and bound
lemmas relating `notCost`, `binaryCost`, `nonconstantCost`, and `Circuit.size`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.NotCost

open Cslib.Circuits Cslib.Circuits.Boolean

/-- A two-input De Morgan program with one `.not` gate and one `.or` gate. -/
@[expose] def negOrProgram : Program Boolean.signature 2 2 :=
  (Program.empty : Program Boolean.signature 2 0)
    |>.gate ⟨Boolean.Op.not, fun _ => .input 0⟩
    |>.gate ⟨Boolean.Op.or, ![.gate 0, .input 1]⟩

/-- A two-input single-output circuit built from `negOrProgram`. -/
@[expose] def negOrCircuit : Circuit Boolean.signature 2 1 where
  program := negOrProgram
  outputs _ := .gate 1

theorem negOrCircuit_notCount : negOrCircuit.notCount = 1 := rfl
theorem negOrCircuit_binaryCost : negOrCircuit.program.cost Boolean.binaryCost = 1 := rfl
theorem negOrCircuit_nonconstantCost :
    negOrCircuit.program.cost Boolean.nonconstantCost = 2 := rfl

theorem negOrCircuit_partition :
    negOrCircuit.program.cost Boolean.binaryCost + negOrCircuit.notCount =
      negOrCircuit.program.cost Boolean.nonconstantCost :=
  Program.cost_binaryCost_add_notCost negOrCircuit.program

theorem negOrCircuit_notCount_le_size : negOrCircuit.notCount ≤ negOrCircuit.size :=
  negOrCircuit.notCount_le_size

theorem negOrCircuit_notCount_le_nonconstant :
    negOrCircuit.notCount ≤ negOrCircuit.program.cost Boolean.nonconstantCost :=
  negOrCircuit.notCount_le_cost_nonconstantCost

/-- A pure-binary De Morgan program with a single `.and` gate. -/
@[expose] def pureAndProgram : Program Boolean.signature 2 1 :=
  (Program.empty : Program Boolean.signature 2 0)
    |>.gate ⟨Boolean.Op.and, ![.input 0, .input 1]⟩

theorem pureAndProgram_binaryCost : pureAndProgram.cost Boolean.binaryCost = 1 := rfl

theorem pureAndProgram_notCount : pureAndProgram.cost Boolean.notCost = 0 :=
  Program.cost_notCost_eq_zero_of_cost_binaryCost_eq (p := pureAndProgram) rfl

/-- A De Morgan program with a constant gate and a negation gate. -/
@[expose] def constNotProgram : Program Boolean.signature 1 2 :=
  (Program.empty : Program Boolean.signature 1 0)
    |>.gate ⟨Boolean.Op.const true, Fin.elim0⟩
    |>.gate ⟨Boolean.Op.not, fun _ => .gate 0⟩

theorem constNotProgram_notCost : constNotProgram.cost Boolean.notCost = 1 := rfl
theorem constNotProgram_nonconstantCost :
    constNotProgram.cost Boolean.nonconstantCost = 1 := rfl
theorem constNotProgram_notCost_le : constNotProgram.cost Boolean.notCost ≤ 2 :=
  Program.cost_notCost_le constNotProgram

end CslibFrontierTests.Computability.Circuit.Boolean.NotCost
