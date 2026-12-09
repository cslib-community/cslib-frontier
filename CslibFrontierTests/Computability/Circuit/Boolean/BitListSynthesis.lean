/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.BitListSynthesis
import Mathlib.Data.Fin.VecNotation

/-!
# Strict-`module` tests for `Boolean.BitListSynthesis`

Exercises concrete little-endian bit-list evaluation (`bitsListVal`), full-adder arithmetic
(`faSum`, `faCarry`), and concrete `fullInterpretation (k := 2)` synthesis bounds for
`synthesis_fullAdder`, `synthesis_mux`, and `synthesis_cmpEq`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.BitListSynthesis

open Cslib.Circuits Cslib.Circuits.Boolean.BitListSynthesis

/-- Concrete little-endian 3-bit evaluation (`[true, false, true] ↦ 1 + 0 + 4 = 5`) and full-adder
check (`1 + 1 + 1 = 3 = 1 + 2 * 1`). -/
example :
    bitsListVal [fun x : Fin 3 → Bool => x 0, fun x => x 1, fun x => x 2] ![true, false, true] = 5 ∧
      faSum true true true = true ∧ faCarry true true true = true := by
  decide

/-- Concrete 3-bit equality comparator synthesis against constant `t = 5 < 2 ^ 3` in `3` gates. -/
example :
    let bits : List ((Fin 3 → Bool) → Bool) := [fun x => x 0, fun x => x 1, fun x => x 2]
    Synthesis (fullInterpretation (k := 2)) (inputs 3 ∪ {fun _ => true})
      {fun x => decide (bitsListVal bits x = 5)} 3 := by
  intro bits
  refine synthesis_cmpEq bits 5 (Set.mem_union_right _ rfl) ?_ (by decide)
  intro f hf
  simp only [listSet, Set.mem_ofPred_eq, bits, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact Set.mem_union_left _ ⟨0, rfl⟩
  · exact Set.mem_union_left _ ⟨1, rfl⟩
  · exact Set.mem_union_left _ ⟨2, rfl⟩

/-- Concrete 3-to-2 full-adder (`5` gates) and 2-to-1 multiplexer (`3` gates) synthesis witnesses on
input wires `x 0, x 1, x 2`. -/
example :
    Synthesis (fullInterpretation (k := 2)) (inputs 3)
      ({fun x : Fin 3 → Bool => faSum (x 0) (x 1) (x 2)} ∪
        {fun x : Fin 3 → Bool => faCarry (x 0) (x 1) (x 2)}) 5 ∧
    Synthesis (fullInterpretation (k := 2)) (inputs 3)
      {fun x : Fin 3 → Bool => if x 0 then x 2 else x 1} 3 :=
  ⟨synthesis_fullAdder ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩,
   synthesis_mux ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩⟩

end CslibFrontierTests.Computability.Circuit.Boolean.BitListSynthesis
