/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.TreeReduction
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `UnboundedCircuitSpace`

Boundary witnesses exercising:
- direct evaluation of `circuitSubtree` on repeated-wire `XOR` gates, `0`-input circuits with
  arity-`0` `AND`/`OR` constants, and `0`-gate direct-input-wire circuits;
- direct `embedDeMorganInstance` output agreement on a fan-in-2 De Morgan circuit.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.UnboundedCircuitSpace

/-- Direct `circuitSubtree.eval` boundary witnesses:
1. Repeated input wire in an `XOR` gate: `XOR(x₀, x₀) = false` and `XOR(x₀, x₀, x₀) = x₀`.
2. Zero-input (`n = 0`) circuit using arity-`0` `AND` (`true`) and arity-`0` `OR` (`false`).
3. Zero-gate (`g = 0`) direct-input-wire circuit (`outWire < n`). -/
example :
    let cXor2 : Circuit Unbounded.extSignature 1 1 :=
      ⟨Program.empty.gate ⟨.gate 2, ![.input 0, .input 0]⟩, ![.gate 0]⟩
    let cXor3 : Circuit Unbounded.extSignature 1 1 :=
      ⟨Program.empty.gate ⟨.gate 3, ![.input 0, .input 0, .input 0]⟩, ![.gate 0]⟩
    let cZeroIn : Circuit Unbounded.extSignature 0 1 :=
      ⟨((Program.empty (σ := Unbounded.extSignature)).gate
        ⟨Unbounded.ExtOp.ac (.and 0), Fin.elim0⟩).gate
        ⟨Unbounded.ExtOp.ac (.or 0), Fin.elim0⟩, ![.gate 0]⟩
    let cDirect : Circuit Unbounded.extSignature 2 1 :=
      ⟨Program.empty, ![.input 1]⟩
    (circuitSubtree 1 cXor2.code.1 [true] 1 0 0 le_rfl).eval 0 = false ∧
    (circuitSubtree 1 cXor3.code.1 [true] 1 0 0 le_rfl).eval 0 = true ∧
    (circuitSubtree 1 cXor3.code.1 [false] 1 0 0 le_rfl).eval 0 = false ∧
    (circuitSubtree 0 cZeroIn.code.1 [] 2 0 0 le_rfl).eval (0 : Fin 2) = true ∧
    (circuitSubtree 0 cZeroIn.code.1 [] 2 0 0 le_rfl).eval (1 : Fin 2) = false ∧
    cDirect.eval (Unbounded.extInterpretation (modGate 2)) (![false, true] : BitString 2) 0 =
      true ∧
    cDirect.eval (Unbounded.extInterpretation (modGate 2)) (![true, false] : BitString 2) 0 =
      false := by
  decide

/-- Direct evaluation of `embedDeMorganInstance` on a 3-gate De Morgan circuit computing
`¬x₀ ∨ (x₀ ∧ x₁)` across all four 2-bit inputs. -/
example :
    let c : Circuit Boolean.signature 2 1 :=
      ⟨(((Program.empty (σ := Boolean.signature)).gate ⟨Boolean.Op.not, ![.input 0]⟩).gate
        ⟨Boolean.Op.and, ![.input 0, .input 1]⟩).gate
        ⟨Boolean.Op.or, ![.gate 0, .gate 1]⟩, ![.gate 2]⟩
    let evalEmb (x : BitString 2) : Bool :=
      (embedDeMorganInstance ⟨2, c, x⟩).2.1.eval (Unbounded.extInterpretation (modGate 2)) x 0
    evalEmb ![false, false] = true ∧
    evalEmb ![false, true] = true ∧
    evalEmb ![true, false] = false ∧
    evalEmb ![true, true] = true := by
  decide

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace
