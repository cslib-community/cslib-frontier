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
* `Tropical.ApproxRaywise.of_boundedError`, `recession_eq_target`, and `card_addGateSet` on a
  3-input `(max, +, ·_{≥0})` circuit computing `max (x₀ + x₁ + x₂) (2 · x₀) + 5` (exercising `add`,
  `scale`, `ext`, and `const`);
* `exists_balancedAddGate` on the support-3 generator `(1, 1, 1)`, verifying
  `k < 3 * |supp| ≤ 2 * k` and `gate ∈ addGateSet`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.ScalarTropical.Basic

open Finset Cslib.Circuits Cslib.Circuits.ScalarTropical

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

/-- 3-input `(max, +, ·_{≥0})` circuit computing `max ((x₀ + x₁) + x₂) (2 · x₀) + 5`
(3 addition gates, 1 scale gate, 1 binary max gate, 1 constant gate). -/
private def maxScaleSumPlusFiveCircuit : Circuit signature 3 1 where
  size := 6
  program :=
    ((((((Program.empty : Program signature 3 0).gate ⟨Op.add, ![.input 0, .input 1]⟩).gate
        ⟨Op.add, ![.gate (Fin.last 0), .input 2]⟩).gate
        ⟨Op.scale 2 (by norm_num), ![.input 0]⟩).gate
        ⟨Op.ext 1, ![.gate (Fin.castSucc (Fin.last 1)), .gate (Fin.last 2)]⟩).gate
        ⟨Op.const 5, Fin.elim0⟩).gate
        ⟨Op.add, ![.gate (Fin.castSucc (Fin.last 3)), .gate (Fin.last 4)]⟩
  outputs := fun _ => .gate (Fin.last 5)

private theorem eval_maxScaleSumPlusFiveCircuit (x : Fin 3 → ℝ) :
    evalCircuit .max .toZero maxScaleSumPlusFiveCircuit x =
      some (max (x 0 + x 1 + x 2) (2 * x 0) + 5) := by
  let p3 : Program signature 3 3 :=
    (((Program.empty : Program signature 3 0).gate ⟨Op.add, ![.input 0, .input 1]⟩).gate
      ⟨Op.add, ![.gate (Fin.last 0), .input 2]⟩).gate
      ⟨Op.scale 2 (by norm_num), ![.input 0]⟩
  have harg : (fun i : Fin 2 =>
      Wire.elim (fun k => some (x k)) (p3.eval (interpretation .max .toZero) fun k => some (x k))
        (![Wire.gate (Fin.last 1).castSucc, Wire.gate (Fin.last 2)] i)) =
      ![some (x 0 + x 1 + x 2), some (2 * x 0)] := by
    funext i
    match i with
    | 0 =>
      simp only [p3, Matrix.cons_val_zero, Matrix.cons_val_one, Wire.elim_gate, Wire.elim_input,
        Program.eval_gate_castSucc, Program.eval_gate_last, Line.eval, Function.comp_def,
        interpretation]
    | 1 =>
      simp only [p3, Matrix.cons_val_one, Matrix.cons_val_zero, Wire.elim_gate, Wire.elim_input,
        Program.eval_gate_last, Line.eval, Function.comp_def, interpretation, evalScale]
  have hext : evalExt .max ![some (x 0 + x 1 + x 2), some (2 * x 0)] =
      some (max (x 0 + x 1 + x 2) (2 * x 0)) := by
    simp only [evalExt]
    have hlive : (Finset.univ.filter fun i : Fin 2 =>
        (![some (x 0 + x 1 + x 2), some (2 * x 0)] i).isSome) = Finset.univ := by
      ext i; fin_cases i <;> simp
    simp only [hlive, Finset.univ_nonempty, ↓reduceDIte, ExtMode.evalFinset, Option.some.injEq]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      match i with
      | 0 => exact le_max_left _ _
      | 1 => exact le_max_right _ _
    · exact max_le
        (Finset.le_sup' (f := fun i : Fin 2 => (![some (x 0 + x 1 + x 2), some (2 * x 0)] i).getD 0)
          (Finset.mem_univ (0 : Fin 2)))
        (Finset.le_sup' (f := fun i : Fin 2 => (![some (x 0 + x 1 + x 2), some (2 * x 0)] i).getD 0)
          (Finset.mem_univ (1 : Fin 2)))
  simp only [maxScaleSumPlusFiveCircuit, evalCircuit, Circuit.eval, Program.trace, Wire.elim_gate,
    Program.eval_gate_last, Program.eval_gate_castSucc, Line.eval, Function.comp_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, interpretation]
  change (match evalExt .max (fun i : Fin 2 =>
      Wire.elim (fun k => some (x k)) (p3.eval (interpretation .max .toZero) fun k => some (x k))
        (![Wire.gate (Fin.last 1).castSucc, Wire.gate (Fin.last 2)] i)), some (5 : ℝ) with
    | some a, some b => some (a + b)
    | _, _ => none) = some (max (x 0 + x 1 + x 2) (2 * x 0) + 5)
  rw [harg, hext]

/-- `maxScaleSumPlusFiveCircuit` has exactly `3` addition gates (`card_addGateSet` and
`Program.cost addCost`), approximates the positively homogeneous target
`max (x₀ + x₁ + x₂) (2 · x₀)` with bounded additive error `5`, and `recession_eq_target` extracts a
finite generator set computing the target exactly on `ℝ_{≥ 0}³`. -/
example :
    #(addGateSet maxScaleSumPlusFiveCircuit.program) = 3 ∧
    maxScaleSumPlusFiveCircuit.program.cost addCost = 3 ∧
    ∃ S : NonemptyVecs 3,
      wireGen .toZero maxScaleSumPlusFiveCircuit.program (maxScaleSumPlusFiveCircuit.outputs 0) =
        some S ∧
      (∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) →
        ExtMode.max.evalFinset S.val S.property (fun y => ∑ i : Fin 3, y i * x i) =
          max (x 0 + x 1 + x 2) (2 * x 0)) := by
  have hcost : maxScaleSumPlusFiveCircuit.program.cost addCost = 3 := by
    simp [maxScaleSumPlusFiveCircuit]
  refine ⟨(card_addGateSet _).trans hcost, hcost,
    recession_eq_target (mode := .max) (rule := .toZero) (C := maxScaleSumPlusFiveCircuit)
      (target := fun x => max (x 0 + x 1 + x 2) (2 * x 0)) ?_
      (fun x _ => by rw [eval_maxScaleSumPlusFiveCircuit]; rfl) ?_⟩
  · intro M hM x _
    have h1 : M * x 0 + M * x 1 + M * x 2 = M * (x 0 + x 1 + x 2) := by ring
    have h2 : 2 * (M * x 0) = M * (2 * x 0) := by ring
    rw [h1, h2, mul_max_of_nonneg _ _ hM.le]
  · exact Tropical.ApproxRaywise.of_boundedError (B := 5)
      (fun _ hx _ hM => Tropical.smul_mem_nonnegCone hx hM.le)
      (fun x _ => by
        rw [eval_maxScaleSumPlusFiveCircuit]
        simp only [Option.getD_some, add_sub_cancel_left]
        norm_num)

/-- Negative witness: `x ↦ x₀` is not within raywise sublinear error of `0` on `ℝ_{≥ 0}¹`. -/
example : ¬ Tropical.ApproxRaywise (Tropical.nonnegCone 1) (fun x => x 0) 0 := fun h => by
  have h1 := h.eq_of_tendsto (g := fun x => x 0) (fun _ _ _ _ => by simp)
    (fun x _ => tendsto_const_nhds.congr' <| by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
      simp [mul_div_cancel_left₀ _ hM.ne']) (fun _ => 1) (fun _ => zero_le_one)
  norm_num at h1

private def g1 : Fin 3 → ℝ := fun _ => 1

private def g2 : Fin 3 → ℝ := fun i => 2 * (Pi.single (M := fun _ => ℝ) (0 : Fin 3) 1 i)

private theorem wireGen_maxScaleSumPlusFiveCircuit :
    wireGen .toZero maxScaleSumPlusFiveCircuit.program (maxScaleSumPlusFiveCircuit.outputs 0) =
      some ⟨{g1, g2}, Finset.insert_nonempty _ _⟩ := by
  classical
  let S1 : NonemptyVecs 3 := ⟨{g1}, Finset.singleton_nonempty _⟩
  let S2 : NonemptyVecs 3 := ⟨{g2}, Finset.singleton_nonempty _⟩
  let p3 : Program signature 3 3 :=
    (((Program.empty : Program signature 3 0).gate ⟨Op.add, ![.input 0, .input 1]⟩).gate
      ⟨Op.add, ![.gate (Fin.last 0), .input 2]⟩).gate
      ⟨Op.scale 2 (by norm_num), ![.input 0]⟩
  have harg : (fun i : Fin 2 =>
      Wire.elim (inputGen 3) (p3.eval (genInterp .toZero 3) (inputGen 3))
        (![Wire.gate (Fin.last 1).castSucc, Wire.gate (Fin.last 2)] i)) =
      ![some S1, some S2] := by
    have hsum :
        (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) + Pi.single 1 1 + Pi.single 2 1 = g1 := by
      funext i; fin_cases i <;> simp [g1]
    funext i
    match i with
    | 0 =>
      simp only [p3, S1, Matrix.cons_val_zero, Wire.elim_gate, Program.eval_gate_castSucc,
        Program.eval_gate_last, Line.eval, Function.comp_def, Wire.elim_input, Matrix.cons_val_one,
        genInterp, inputGen, Finset.singleton_product_singleton, Finset.image_singleton, hsum]
    | 1 =>
      simp only [p3, S2, Matrix.cons_val_one, Matrix.cons_val_zero, Wire.elim_gate,
        Program.eval_gate_last, Line.eval, Function.comp_def, Wire.elim_input, genInterp,
        inputGen, Finset.image_singleton, OfNat.ofNat_ne_zero, ↓reduceIte]
      rfl
  have hext : genInterp .toZero 3 (.ext 1) ![some S1, some S2] =
      some ⟨{g1, g2}, Finset.insert_nonempty _ _⟩ := by
    simp only [genInterp]
    have hlive : (Finset.univ.filter fun i : Fin 2 => (![some S1, some S2] i).isSome) =
        Finset.univ := by
      ext i; fin_cases i <;> simp
    simp only [hlive, Finset.univ_nonempty, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq]
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha⟩
      match a with
      | 0 => left; simpa [S1] using ha
      | 1 => right; simpa [S2] using ha
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [S1]⟩
      · exact ⟨1, by simp [S2]⟩
  have hstep : wireGen .toZero maxScaleSumPlusFiveCircuit.program
      (maxScaleSumPlusFiveCircuit.outputs 0) =
      genInterp .toZero 3 .add
        ![genInterp .toZero 3 (.ext 1) (fun i : Fin 2 =>
            Wire.elim (inputGen 3) (p3.eval (genInterp .toZero 3) (inputGen 3))
              (![Wire.gate (Fin.last 1).castSucc, Wire.gate (Fin.last 2)] i)),
          some ⟨{0}, Finset.singleton_nonempty _⟩] := by
    simp only [maxScaleSumPlusFiveCircuit, wireGen, Program.trace, Wire.elim_gate,
      Program.eval_gate_last, Program.eval_gate_castSucc, Line.eval, Function.comp_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, genInterp]
    rfl
  rw [hstep, harg, hext]
  simp only [genInterp, Matrix.cons_val_zero, Matrix.cons_val_one, Option.some.injEq,
    Subtype.mk.injEq]
  ext v
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha | ha, rfl⟩, rfl⟩
    · left; simpa [add_zero] using ha
    · right; simpa [add_zero] using ha
  · rintro (rfl | rfl)
    · exact ⟨g1, 0, ⟨Or.inl rfl, rfl⟩, add_zero g1⟩
    · exact ⟨g2, 0, ⟨Or.inr rfl, rfl⟩, add_zero g2⟩

/-- Balanced `+`-gate descent on `(1, 1, 1)` (`|supp| = 3`) in `maxScaleSumPlusFiveCircuit`. -/
example :
    ∃ S : NonemptyVecs 3,
      wireGen .toZero maxScaleSumPlusFiveCircuit.program (maxScaleSumPlusFiveCircuit.outputs 0) =
        some S ∧
      Nonempty
        (BalancedAssignment .toZero maxScaleSumPlusFiveCircuit.program S g1 3) := by
  refine ⟨⟨{g1, g2}, Finset.insert_nonempty _ _⟩, wireGen_maxScaleSumPlusFiveCircuit, ?_⟩
  refine exists_balancedAddGate maxScaleSumPlusFiveCircuit.program
    (maxScaleSumPlusFiveCircuit.outputs 0) wireGen_maxScaleSumPlusFiveCircuit
    (Finset.mem_insert_self _ _) (by decide) ?_
  have hsupp : vecSupport g1 = Finset.univ := by
    ext i
    simp [g1, mem_vecSupport_iff]
  rw [hsupp, Finset.card_univ, Fintype.card_fin]

end CslibFrontierTests.Computability.Circuit.ScalarTropical.Basic
