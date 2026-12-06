/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.MassProduction.OracleIteration
import Mathlib.Tactic.FinCases

/-!
# Actual adaptive oracle iteration

A two-bit state queries its own address, then shifts the answer into its first coordinate.
The next address therefore depends on the answer just returned. The examples exercise both
different and repeated addresses, zero iterations, and the finite compilation bounds with
explicit circuits for the ordinary state updates.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OracleIteration

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.MassProduction

private def pushAnswer (b : Bool) (x : BitString 2) : BitString 2 :=
  ![b, x 0]

private def pushAnswerCircuit (b : Bool) : Circuit signature 2 2 :=
  ⟨.gate .empty ⟨.const b, Fin.elim0⟩, ![.gate 0, .input 0]⟩

private theorem pushAnswer_complexity (b : Bool) :
    complexity interpretation (pushAnswer b) ≤ 1 := by
  apply complexity_le_of_computes (pushAnswerCircuit b)
  intro x
  funext i
  fin_cases i <;> rfl

private def xorTable (x : BitString 2) : Bool :=
  x 0 ^^ x 1

-- The first answer changes the second address from [true, false] to [true, true].
-- The all-false input repeatedly queries the same address, which is permitted.
example :
    oracleStep xorTable id pushAnswer ![true, false] = ![true, true] ∧
    (oracleStep xorTable id pushAnswer)^[2] ![true, false] = ![false, true] ∧
    (oracleStep xorTable id pushAnswer)^[3] ![false, false] = ![false, false] := by
  decide

-- The zero-step state transformation is exactly the free identity wiring.
example (F : BooleanFunction 2) :
    ecomplexityFrom interpretation nonconstantCost (oracleStep F id pushAnswer)^[0] id = 0 := by
  simpa only [Function.iterate_zero] using
    (ecomplexityFrom_self (I := interpretation) (cost := nonconstantCost)
      (id : BitString 2 → BitString 2))

-- An actual adaptive state machine, rather than a supplied decision tree, instantiates both
-- compilation theorems. The two-query block has the stated overhead 4 * (2 + 2 * 6) = 56.
example (F : BooleanFunction 2) (r : ℕ) :
    ecomplexityFrom interpretation nonconstantCost (oracleStep F id pushAnswer)^[2] id ≤
      massComplexity F 4 + (56 : ℕ) ∧
    ecomplexityFrom interpretation nonconstantCost (oracleStep F id pushAnswer)^[2 * r] id ≤
      (r : ℕ∞) * (massComplexity F 4 + (56 : ℕ)) := by
  have hA : complexity interpretation (id : BitString 2 → BitString 2) ≤ 0 := by
    simpa only [Function.comp_id] using
      (complexity_wiring (I := interpretation) (id : Fin 2 → Fin 2)).le
  constructor
  · simpa using ecomplexityFrom_oracleStep_iterate_le F id pushAnswer hA
      pushAnswer_complexity 2
  · simpa using ecomplexityFrom_oracleStep_iterate_mul_le F id pushAnswer hA
      pushAnswer_complexity 2 r

end CslibFrontierTests.OracleIteration
