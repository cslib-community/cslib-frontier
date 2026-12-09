/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.TreeReduction
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask

/-!
# Tests for `UnboundedCircuitSpace.TreeReduction`

Concrete witnesses exercising `UnboundedXorCircuitValue`, `embedDeMorganInstance_eval`,
`eval_circuitSubtree_output`, `nodeCoords_bounds`, `unpackBits_counterAssignment_eq_testBit`,
and `Nat.testBit_add_two_pow_of_lt`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.UnboundedCircuitSpace Cslib.TreeEval.Ary Cslib.TreeEval.Ary.Packed

example :
    let g0 : Line Unbounded.extSignature 2 0 := ⟨.gate 2, ![.input 0, .input 1]⟩
    let g1 : Line Unbounded.extSignature 2 1 := ⟨.ac .not, ![.gate 0]⟩
    let c : Circuit Unbounded.extSignature 2 1 :=
      ⟨(Program.empty.gate g0).gate g1, fun _ => .gate 1⟩
    (⟨2, c, ![true, true]⟩ :
      Σ n, Circuit Unbounded.extSignature n 1 × BitString n) ∈ UnboundedXorCircuitValue := by
  intro g0 g1 c
  change c.eval (Unbounded.extInterpretation (modGate 2)) ![true, true] 0 = true
  decide

example :
    let g0 : Line Unbounded.extSignature 2 0 := ⟨.gate 2, ![.input 0, .input 1]⟩
    let g1 : Line Unbounded.extSignature 2 1 := ⟨.ac .not, ![.gate 0]⟩
    let c : Circuit Unbounded.extSignature 2 1 :=
      ⟨(Program.empty.gate g0).gate g1, fun _ => .gate 1⟩
    (circuitSubtree 2 c.code.1 (List.ofFn ![true, false]) 1 1 1 le_rfl).eval
      ⟨0, by decide⟩ = false := by
  intro g0 g1 c
  rw [eval_circuitSubtree_output c ![true, false] (b := 1) (g_out := 1) (by decide) (by decide)]
  decide

example :
    let dm : Circuit Boolean.signature 2 1 :=
      ⟨Program.empty.gate ⟨.and, ![.input 0, .input 1]⟩, fun _ => .gate 0⟩
    (embedDeMorganInstance ⟨2, dm, ![true, false]⟩).2.1.eval
      (Unbounded.extInterpretation (modGate 2)) ![true, false] 0 = false := by
  intro dm
  dsimp only [embedDeMorganInstance]
  rw [embedDeMorganInstance_eval]
  decide

example :
    (nodeCoords 3 [0, 1]).2 = 1 ∧ (nodeCoords 3 [0, 1]).2 ≤ (nodeCoords 3 [0, 1]).1 ∧
      (nodeCoords 3 [0, 1]).1 ≤ 3 :=
  nodeCoords_bounds 3 [0, 1] (by decide)

example :
    unpackBits (b := 2) (r := 1) (m := 2) (by decide)
      (blocksEquiv (m := 2) (k := 1) (fun q : Fin (2 * 1) =>
        (⟨gridDigit (2 ^ 2) 11 q, Nat.mod_lt _ (Nat.two_pow_pos 2)⟩ : Fin (2 ^ 2)))
        ⟨1, by decide⟩)
      ⟨0, by decide⟩ = (11 : ℕ).testBit 2 :=
  unpackBits_counterAssignment_eq_testBit (b := 2) (r := 1) (m := 2) (by decide) (by decide)
    11 ⟨1, by decide⟩ ⟨0, by decide⟩

example : (5 + 2 ^ 3).testBit 3 = true := by
  rw [Nat.testBit_add_two_pow_of_lt (prev := 5) (len := 3) (j := 3) (by decide)]
  decide

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace
