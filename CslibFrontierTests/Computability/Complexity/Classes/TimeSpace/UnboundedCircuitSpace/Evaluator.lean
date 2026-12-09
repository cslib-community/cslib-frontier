/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.Evaluator

/-!
# Tests for `UnboundedCircuitSpace.Evaluator`

Concrete witnesses exercising `computableInSpace_eval_unboundedXorCircuit`,
`unboundedXorCircuitValue_mem_DSPACE_sqrt`, `computableInSpace_eval_circuitValue`, and
`circuitValue_mem_DSPACE_sqrt`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Complexity.UnboundedCircuitSpace Turing Turing.MultiTapeTM

/-- Fan-in-3 XOR followed by NOT (`g = 2`) evaluated in `O(√(g log g) + log |enc|)` space on both
accepting (`![true, false, true]`) and rejecting (`![true, false, false]`) inputs. -/
example :
    let g0 : Line Unbounded.extSignature 3 0 := ⟨.gate 3, ![.input 0, .input 1, .input 2]⟩
    let g1 : Line Unbounded.extSignature 3 1 := ⟨.ac .not, ![.gate 0]⟩
    let c : Circuit Unbounded.extSignature 3 1 :=
      ⟨(Program.empty.gate g0).gate g1, fun _ => .gate 1⟩
    let x₁ : Σ n, Circuit Unbounded.extSignature n 1 × BitString n := ⟨3, c, ![true, false, true]⟩
    let x₀ : Σ n, Circuit Unbounded.extSignature n 1 × BitString n := ⟨3, c, ![true, false, false]⟩
    ∃ t c k, ∃ State : Type, Finite State ∧ ∃ tm : MultiTapeTM k Bool State,
      tm.ComputesInTimeAndSpace (encUnboundedXorCircuitValue x₁) (encBool true) t
        (c * (Nat.sqrt (2 * (Nat.log2 2 + 1)) +
          Nat.log2 (encUnboundedXorCircuitValue x₁).length + 1)) ∧
      tm.Computes (encUnboundedXorCircuitValue x₀) (encBool false) := by
  intro g0 g1 c x₁ x₀
  obtain ⟨time, c₀, k, State, hfin, tm, htm⟩ := computableInSpace_eval_unboundedXorCircuit
  have h1 := htm x₁
  have h0 := htm x₀
  have hev1 : c.eval (Unbounded.extInterpretation (modGate 2)) ![true, false, true] 0 = true := by
    decide
  have hev0 : c.eval (Unbounded.extInterpretation (modGate 2)) ![true, false, false] 0 = false := by
    decide
  refine ⟨time x₁, c₀, k, State, hfin, tm, ?_, ?_⟩
  · exact ⟨by simpa only [x₁, hev1] using h1.1, h1.2.1, h1.2.2⟩
  · simpa only [x₀, hev0] using h0.1

/-- `UnboundedXorCircuitValue` lies in `DSPACE(√(L log L))`. -/
example :
    UnboundedXorCircuitValue ∈
      DSPACE encUnboundedXorCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1))) :=
  unboundedXorCircuitValue_mem_DSPACE_sqrt

/-- Canonical De Morgan NAND circuit (`g = 2`) evaluated in `O(√(g log g) + log |enc|)` space on
both accepting (`![true, false]`) and rejecting (`![true, true]`) inputs. -/
example :
    let g0 : Line Boolean.signature 2 0 := ⟨.and, ![.input 0, .input 1]⟩
    let g1 : Line Boolean.signature 2 1 := ⟨.not, ![.gate 0]⟩
    let c : Circuit Boolean.signature 2 1 :=
      ⟨(Program.empty.gate g0).gate g1, fun _ => .gate 1⟩
    let x₁ : Σ n, Circuit Boolean.signature n 1 × BitString n := ⟨2, c, ![true, false]⟩
    let x₀ : Σ n, Circuit Boolean.signature n 1 × BitString n := ⟨2, c, ![true, true]⟩
    ∃ t c k, ∃ State : Type, Finite State ∧ ∃ tm : MultiTapeTM k Bool State,
      tm.Computes (encCircuitValue x₁) (encBool true) ∧
      tm.ComputesInTimeAndSpace (encCircuitValue x₀) (encBool false) t
        (c * (Nat.sqrt (2 * (Nat.log2 2 + 1)) +
          Nat.log2 (encCircuitValue x₀).length + 1)) := by
  intro g0 g1 c x₁ x₀
  obtain ⟨time, c₀, k, State, hfin, tm, htm⟩ := computableInSpace_eval_circuitValue
  have h1 := htm x₁
  have h0 := htm x₀
  have hev1 : c.eval Boolean.interpretation ![true, false] 0 = true := by decide
  have hev0 : c.eval Boolean.interpretation ![true, true] 0 = false := by decide
  refine ⟨time x₀, c₀, k, State, hfin, tm, ?_, ?_⟩
  · simpa only [x₁, hev1] using h1.1
  · exact ⟨by simpa only [x₀, hev0] using h0.1, h0.2.1, h0.2.2⟩

/-- Canonical De Morgan `CircuitValue` lies in `DSPACE(√(L log L))`. -/
example :
    CircuitValue ∈ DSPACE encCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1))) :=
  circuitValue_mem_DSPACE_sqrt

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace
