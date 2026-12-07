/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.ScalarTropical.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for scalar tropical circuits

Concrete witnesses exercising:
* the `ZeroIdRule.toZero` vs. `ZeroIdRule.toId` boundary on `0 · extId`;
* `ApproxRaywise.of_boundedError` and `recession_eq_target` on a 3-input `(max, +, ·_{≥0})` circuit
  computing `max (x₀ + x₁ + x₂) (2 · x₀) + 5`;
* `exists_balancedAddGate` on the support-3 generator `(1, 1, 1)`, verifying
  `k < 3 * |supp| ≤ 2 * k` and `gate ∈ addGateSet`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.ScalarTropical.Basic

open Cslib.Circuits Cslib.Circuits.ScalarTropical

/-- Single-input circuit computing `0 · extId`, distinguishing `ZeroIdRule.toZero` (`some 0`) from
`ZeroIdRule.toId` (`none`). -/
private def zeroScaleExtIdCircuit : Circuit signature 1 1 where
  size := 2
  program :=
    ((Program.empty : Program signature 1 0).gate ⟨Op.extId, Fin.elim0⟩).gate
      ⟨Op.scale 0 (le_refl 0), ![.gate (Fin.last 0)]⟩
  outputs := fun _ => .gate (Fin.last 1)

example (x : Fin 1 → ℝ) :
    evalCircuit .max .toZero zeroScaleExtIdCircuit x = some 0 ∧
    evalCircuit .max .toId zeroScaleExtIdCircuit x = none := by
  constructor <;>
    simp only [zeroScaleExtIdCircuit, evalCircuit, Circuit.eval, Program.trace, Wire.elim_gate,
      Program.eval_gate_last, Line.eval, Function.comp_def, Matrix.cons_val_zero,
      interpretation, evalScale, ↓reduceIte]

/-- 3-input `(max, +, ·_{≥0})` circuit computing `((x₀ + x₁) + x₂) + 5` (3 addition gates,
1 constant gate). -/
private def sumPlusFiveCircuit : Circuit signature 3 1 where
  size := 4
  program :=
    ((((Program.empty : Program signature 3 0).gate ⟨Op.add, ![.input 0, .input 1]⟩).gate
        ⟨Op.add, ![.gate (Fin.last 0), .input 2]⟩).gate
        ⟨Op.const 5, Fin.elim0⟩).gate
        ⟨Op.add, ![.gate (Fin.castSucc (Fin.last 1)), .gate (Fin.last 2)]⟩
  outputs := fun _ => .gate (Fin.last 3)

private theorem eval_sumPlusFiveCircuit (x : Fin 3 → ℝ) :
    evalCircuit .max .toZero sumPlusFiveCircuit x = some (x 0 + x 1 + x 2 + 5) := by
  simp only [sumPlusFiveCircuit, evalCircuit, Circuit.eval, Program.trace, Wire.elim_gate,
    Wire.elim_input, Program.eval_gate_last, Program.eval_gate_castSucc, Line.eval,
    Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, interpretation]

/-- `sumPlusFiveCircuit` approximates the positively homogeneous target `x₀ + x₁ + x₂` with bounded
additive error `5`, so `recession_eq_target` extracts a finite generator set matching `x₀ + x₁ + x₂`
on `ℝ_{≥0}³`, and `exists_balancedAddGate` finds a balanced `+`-gate for `(1, 1, 1)`. -/
example :
    ∃ S : NonemptyVecs 3,
      wireGen .toZero sumPlusFiveCircuit.program (sumPlusFiveCircuit.outputs 0) = some S ∧
      (∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) →
        ExtMode.max.evalFinset S.val S.property (fun y => ∑ i : Fin 3, y i * x i) =
          x 0 + x 1 + x 2) := by
  refine recession_eq_target (mode := .max) (rule := .toZero) (C := sumPlusFiveCircuit)
    (target := fun x => x 0 + x 1 + x 2)
    (fun M hM x _ => by ring) ?_
  refine ApproxRaywise.of_boundedError 5
    (fun x _ => by rw [eval_sumPlusFiveCircuit]; rfl)
    (fun x _ => by
      rw [eval_sumPlusFiveCircuit]
      simp only [Option.getD_some, add_sub_cancel_left]
      norm_num)

/-- Balanced `+`-gate descent on `(1, 1, 1)` (`|supp| = 3`) in `sumPlusFiveCircuit`. -/
example :
    ∃ S : NonemptyVecs 3,
      wireGen .toZero sumPlusFiveCircuit.program (sumPlusFiveCircuit.outputs 0) = some S ∧
      Nonempty (BalancedAssignment .toZero sumPlusFiveCircuit.program S (fun _ => 1) 3) := by
  have hgen : wireGen .toZero sumPlusFiveCircuit.program (sumPlusFiveCircuit.outputs 0) =
      some ⟨{fun _ => 1}, Finset.singleton_nonempty _⟩ := by
    simp only [sumPlusFiveCircuit, wireGen, Program.trace, Wire.elim_gate, Wire.elim_input,
      Program.eval_gate_last, Program.eval_gate_castSucc, Line.eval, Function.comp_def, genInterp,
      inputGen, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.singleton_product_singleton,
      Finset.image_singleton, Option.some.injEq, Subtype.mk.injEq, Finset.singleton_inj]
    funext i
    fin_cases i <;> simp
  refine ⟨⟨{fun _ => 1}, Finset.singleton_nonempty _⟩, hgen, ?_⟩
  refine exists_balancedAddGate sumPlusFiveCircuit.program (sumPlusFiveCircuit.outputs 0) hgen
    (Finset.mem_singleton_self _) (by decide) ?_
  have hsupp : vecSupport (fun _ : Fin 3 => (1 : ℝ)) = Finset.univ := by
    ext i
    simp [mem_vecSupport_iff]
  rw [hsupp, Finset.card_univ, Fintype.card_fin]

end CslibFrontierTests.Computability.Circuit.ScalarTropical.Basic
