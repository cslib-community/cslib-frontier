/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.CircuitFlip
import CslibFrontier.Computability.Circuit.Boolean.Formula

/-! # CircuitFlip regression tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.CircuitFlip

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

private def exampleCircuit : CircuitFlipInstance :=
  let x : Formula signature 2 := .input 0
  let y : Formula signature 2 := .input 1
  let disagree := x.xor y
  let bothFalse := x.not.and y.not
  ⟨2, 2, disagree.toCircuit.append bothFalse.toCircuit⟩

-- A one-bit neighbor has cost two; the cheaper input is two flips away.
example : CircuitFlip exampleCircuit [false, false] ∧
    CircuitFlip.cost exampleCircuit [true, true] <
      CircuitFlip.cost exampleCircuit [false, false] := by
  refine ⟨⟨rfl, fun i hi => ?_⟩, by decide⟩
  change i < 2 at hi
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl <;> decide

example : ¬ CircuitFlip exampleCircuit [true, false] := by
  intro h
  exact (by decide : ¬ CircuitFlip.cost exampleCircuit [true, false] ≤
    CircuitFlip.cost exampleCircuit (CircuitFlip.flipInput [true, false] 1)) (h.2 1 (by decide))

private def emptyCircuit : CircuitFlipInstance :=
  ⟨0, 0, Circuit.wiring signature Fin.elim0⟩

example : CircuitFlip emptyCircuit [] := by
  refine ⟨rfl, fun i hi => ?_⟩
  change i < 0 at hi
  omega

end CslibFrontierTests.CircuitFlip
