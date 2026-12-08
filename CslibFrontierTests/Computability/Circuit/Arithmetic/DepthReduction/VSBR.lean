/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (client and boundary tests for VSBR depth reduction)

import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.VSBR
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Client tests for Strassen homogenization and VSBR depth reduction

Exercises the public API of
`CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.VSBR` on concrete witnesses over
`ℕ`, `ZMod 2`, and `ℚ`:

* `quadHomogCircuit`: a 3-gate homogeneous circuit computing `X 0 * X 1 + X 0 * X 0`, checking
  `isHomogeneous_wirePoly`, `deg_heavyChild_add_lightChild`, `deg_lightChild_le_heavyChild`,
  `mem_frontier_iff`, `partialPoly_self`, `partialPoly_eq_zero_of_deg_lt`,
  `isHomogeneous_partialPoly`, and `wirePoly_eq_sum_frontier` at `m = 1`.
* `cubicHomogCircuit`: a 2-gate homogeneous circuit computing `(X 0 * X 1) * X 0`, checking
  `partialPoly_eq_sum_frontier` with `1 = deg v ≤ m = 2 < deg u = 3`.
* `cubicInhomogCircuit`: a 4-gate inhomogeneous circuit computing `X 0 * X 1 * X 0 + 1`, checking
  `exists_homogCircuit_component` over `ZMod 2`, `exists_lowDepth_circuit_of_totalDegree_le` over
  `ℕ` and `ZMod 2`, and `exists_logProductDepth_SPCircuit_of_totalDegree_le` over `ℚ`.
* `zeroFamily_logSqDepth_rat`: witnesses `mem_VP_iff_exists_logSqDepth` over `ℚ`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DepthReductionVSBR

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Circuits.Arithmetic.DepthReduction
open MvPolynomial

/-- A 3-gate arithmetic circuit computing the homogeneous quadratic `X 0 * X 1 + X 0 * X 0`. -/
private def quadCircuit (K : Type*) : Circuit (arithSignature K) 2 1 where
  size := 3
  program :=
    let p₁ : Program (arithSignature K) 2 1 :=
      Program.gate .empty ⟨.mul, ![.input 0, .input 1]⟩
    let p₂ : Program (arithSignature K) 2 2 :=
      Program.gate p₁ ⟨.mul, ![.input 0, .input 0]⟩
    Program.gate p₂ ⟨.add, ![.gate 0, .gate 1]⟩
  outputs _ := .gate 2

/-- A 2-gate homogeneous circuit computing `(X 0 * X 1) * X 0`. -/
private def cubicHomogCircuit (K : Type*) [Zero K] : HomogCircuit K 2 where
  circuit := {
    size := 2
    program :=
      let p₁ : Program (arithSignature K) 2 1 :=
        Program.gate .empty ⟨.mul, ![.input 0, .input 1]⟩
      Program.gate p₁ ⟨.mul, ![.gate 0, .input 0]⟩
    outputs := fun _ => .gate 1 }
  deg
    | .input _ => 1
    | .gate 0 => 2
    | .gate 1 => 3
  deg_input _ := rfl
  deg_gate k := by
    fin_cases k
    · change LineDegOk _ ((Program.gate _ _).lines (Fin.castSucc (Fin.last 0))) 2
      rw [Program.lines_gate_castSucc, Program.lines_gate_last]
      rfl
    · change LineDegOk _ ((Program.gate _ _).lines (Fin.last 1)) 3
      rw [Program.lines_gate_last]
      rfl

/-- A 4-gate arithmetic circuit computing the inhomogeneous cubic `X 0 * X 1 * X 0 + 1`. -/
private def cubicInhomogCircuit (K : Type*) [One K] : Circuit (arithSignature K) 2 1 where
  size := 4
  program :=
    let p₁ : Program (arithSignature K) 2 1 :=
      Program.gate .empty ⟨.mul, ![.input 0, .input 1]⟩
    let p₂ : Program (arithSignature K) 2 2 :=
      Program.gate p₁ ⟨.mul, ![.gate 0, .input 0]⟩
    let p₃ : Program (arithSignature K) 2 3 :=
      Program.gate p₂ ⟨.const 1, Fin.elim0⟩
    Program.gate p₃ ⟨.add, ![.gate 1, .gate 2]⟩
  outputs _ := .gate 3

private theorem polynomial_cubicInhomogCircuit (K : Type*) [CommSemiring K] :
    (cubicInhomogCircuit K).polynomial 0 = X 0 * X 1 * X 0 + 1 := by
  unfold Circuit.polynomial Circuit.eval cubicInhomogCircuit
  dsimp only
  change (Program.gate _ _).trace (arithInterpretationWith K C) X (.gate (Fin.last 3)) = _
  rw [Program.trace_gate_last]
  simp only [arithInterpretationWith_add, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : (Program.gate (Program.empty (σ := arithSignature K) (inputCount := 2))
      ⟨.mul, ![.input 0, .input 1]⟩).trace
      (arithInterpretationWith K (C : K → MvPolynomial (Fin 2) K)) X (.gate 0) = X 0 * X 1 := by
    change (Program.gate _ _).trace _ _ (.gate (Fin.last 0)) = _
    rw [Program.trace_gate_last]
    simp [Program.trace_input]
  have h1 : (Program.gate (Program.gate
      (Program.empty (σ := arithSignature K) (inputCount := 2))
      ⟨.mul, ![.input 0, .input 1]⟩) ⟨.mul, ![.gate 0, .input 0]⟩).trace
      (arithInterpretationWith K (C : K → MvPolynomial (Fin 2) K)) X (.gate 1) =
      X 0 * X 1 * X 0 := by
    change (Program.gate _ _).trace _ _ (.gate (Fin.last 1)) = _
    rw [Program.trace_gate_last]
    simp only [arithInterpretationWith_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Program.trace_input]
    rw [h0]
  have h2 : (Program.gate (Program.gate (Program.gate
      (Program.empty (σ := arithSignature K) (inputCount := 2))
      ⟨.mul, ![.input 0, .input 1]⟩) ⟨.mul, ![.gate 0, .input 0]⟩) ⟨.const 1, Fin.elim0⟩).trace
      (arithInterpretationWith K (C : K → MvPolynomial (Fin 2) K)) X (.gate 2) = 1 := by
    change (Program.gate _ _).trace _ _ (.gate (Fin.last 2)) = _
    rw [Program.trace_gate_last]
    simp
  have h1' : (Program.gate (Program.gate (Program.gate
      (Program.empty (σ := arithSignature K) (inputCount := 2))
      ⟨.mul, ![.input 0, .input 1]⟩) ⟨.mul, ![.gate 0, .input 0]⟩) ⟨.const 1, Fin.elim0⟩).trace
      (arithInterpretationWith K (C : K → MvPolynomial (Fin 2) K)) X (.gate 1) =
      X 0 * X 1 * X 0 := by
    change (Program.gate _ _).trace _ _ (Wire.castSucc (.gate (1 : Fin 2))) = _
    rw [Program.trace_gate_castSucc, h1]
  rw [h1', h2]

private theorem totalDegree_cubicInhomogCircuit_le (K : Type*) [CommSemiring K] :
    ((cubicInhomogCircuit K).polynomial 0).totalDegree ≤ 3 := by
  rw [polynomial_cubicInhomogCircuit]
  have h3 : (X 0 * X 1 * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 3 :=
    ((isHomogeneous_X K (0 : Fin 2)).mul (isHomogeneous_X K 1)).mul (isHomogeneous_X K 0)
  exact (totalDegree_add _ _).trans (max_le h3.totalDegree_le (by simp))

/-- Explicit syntactically homogeneous `HomogCircuit` witness wrapping `quadCircuit K`. -/
private def quadHomogCircuit (K : Type*) [Zero K] : HomogCircuit K 2 where
  circuit := quadCircuit K
  deg
    | .input _ => 1
    | .gate _ => 2
  deg_input _ := rfl
  deg_gate k := by
    fin_cases k
    · change LineDegOk _
        ((quadCircuit K).program.lines (Fin.castSucc (Fin.castSucc (Fin.last 0)))) 2
      dsimp only [quadCircuit]
      rw [Program.lines_gate_castSucc, Program.lines_gate_castSucc, Program.lines_gate_last]
      rfl
    · change LineDegOk _ ((quadCircuit K).program.lines (Fin.castSucc (Fin.last 1))) 2
      dsimp only [quadCircuit]
      rw [Program.lines_gate_castSucc, Program.lines_gate_last]
      rfl
    · change LineDegOk _ ((quadCircuit K).program.lines (Fin.last 2)) 2
      dsimp only [quadCircuit]
      rw [Program.lines_gate_last]
      exact ⟨rfl, rfl⟩

/-- Non-vacuity of `wirePoly_eq_sum_frontier` and structural properties on `quadHomogCircuit ℚ`. -/
theorem quadHomogCircuit_frontier_eq :
    let H := quadHomogCircuit ℚ
    let out := H.circuit.outputs 0
    H.wirePoly out =
      ∑ k ∈ H.frontier 1,
        H.partialPoly out (.gate k) *
          H.wirePoly (H.heavyChild k) * H.wirePoly (H.lightChild k) ∧
    (H.wirePoly out).IsHomogeneous 2 ∧
    H.partialPoly out out = 1 ∧
    H.partialPoly (.input 0) out = 0 ∧
    (H.partialPoly out (.input 0)).IsHomogeneous 1 :=
  ⟨(quadHomogCircuit ℚ).wirePoly_eq_sum_frontier le_rfl (by decide),
    (quadHomogCircuit ℚ).isHomogeneous_wirePoly _,
    (quadHomogCircuit ℚ).partialPoly_self _,
    (quadHomogCircuit ℚ).partialPoly_eq_zero_of_deg_lt (by decide),
    (quadHomogCircuit ℚ).isHomogeneous_partialPoly (by decide)⟩

/-- Non-vacuity of `partialPoly_eq_sum_frontier` on `cubicHomogCircuit ℚ` with
`1 = deg (.input 0) ≤ 2 < 3 = deg (outputs 0)`. -/
theorem cubicHomogCircuit_partialPoly_frontier_eq :
    let H := cubicHomogCircuit ℚ
    let out := H.circuit.outputs 0
    H.partialPoly out (.input 0) =
      ∑ k ∈ H.frontier 2,
        H.partialPoly out (.gate k) *
          H.partialPoly (H.heavyChild k) (.input 0) * H.wirePoly (H.lightChild k) :=
  (cubicHomogCircuit ℚ).partialPoly_eq_sum_frontier (by decide) (by decide) (by decide)

/-- Non-vacuity of `exists_homogCircuit_component` on `cubicInhomogCircuit (ZMod 2)` at `k = 3`. -/
theorem homogCircuit_component_cubic_zmod2 :
    ∃ H : HomogCircuit (ZMod 2) 2,
      H.circuit.polynomial 0 =
        ((cubicInhomogCircuit (ZMod 2)).polynomial 0).homogeneousComponent 3 ∧
      H.deg (H.circuit.outputs 0) = 3 ∧
      H.circuit.size ≤ (3 + 1) ^ 2 * (4 + 1) :=
  exists_homogCircuit_component (cubicInhomogCircuit (ZMod 2)) 3

/-- Non-vacuity of VSBR fan-in-two depth reduction over `ℕ` and `ZMod 2` on
`cubicInhomogCircuit`. -/
theorem vsbr_lowDepth_nat_zmod2 :
    (∃ c' : Circuit (arithSignature ℕ) 2 1,
      c'.polynomial 0 = X 0 * X 1 * X 0 + 1 ∧
      c'.depth ≤ (2 * (Nat.log 2 4 + 1) + 2) *
        (Nat.clog 2 (4 ^ 2 * 5 + 2 + 3 + 2) + 3)) ∧
    (∃ c' : Circuit (arithSignature (ZMod 2)) 2 1,
      c'.polynomial 0 = X 0 * X 1 * X 0 + 1 ∧
      c'.depth ≤ (2 * (Nat.log 2 4 + 1) + 2) *
        (Nat.clog 2 (4 ^ 2 * 5 + 2 + 3 + 2) + 3)) := by
  constructor
  · obtain ⟨c', hpoly, hdepth, _⟩ :=
      exists_lowDepth_circuit_of_totalDegree_le (cubicInhomogCircuit ℕ)
        (totalDegree_cubicInhomogCircuit_le ℕ)
    exact ⟨c', hpoly.trans (polynomial_cubicInhomogCircuit ℕ), hdepth⟩
  · obtain ⟨c', hpoly, hdepth, _⟩ :=
      exists_lowDepth_circuit_of_totalDegree_le (cubicInhomogCircuit (ZMod 2))
        (totalDegree_cubicInhomogCircuit_le (ZMod 2))
    exact ⟨c', hpoly.trans (polynomial_cubicInhomogCircuit (ZMod 2)), hdepth⟩

/-- Non-vacuity of VSBR `O(log d)` product-depth `SPCircuit` reduction over `ℚ`. -/
theorem vsbr_logProductDepth_rat :
    ∃ C' : SPCircuit ℚ 2,
      C'.polynomial = X 0 * X 1 * X 0 + 1 ∧
      C'.productDepth ≤ 2 * (Nat.log 2 4 + 1) := by
  obtain ⟨C', hpoly, hpd, _⟩ :=
    exists_logProductDepth_SPCircuit_of_totalDegree_le (cubicInhomogCircuit ℚ)
      (totalDegree_cubicInhomogCircuit_le ℚ)
  exact ⟨C', hpoly.trans (polynomial_cubicInhomogCircuit ℚ), hpd⟩

/-- The constant family `n ↦ 0` lies in `VP ℚ`, witnessing both directions of
`mem_VP_iff_exists_logSqDepth`. -/
theorem zeroFamily_logSqDepth_rat :
    let f : PolynomialFamily ℚ := ⟨fun _ => 1, fun _ => 0⟩
    f.IsPFamily ∧
    ∃ c : ∀ n, Circuit (arithSignature ℚ) (f.vars n) 1,
      PolynomiallyBounded (fun n => (c n).size) ∧
      (∃ C : ℕ, ∀ n, (c n).depth ≤ C * (Nat.log 2 (n + 2)) ^ 2 + C) ∧
      ∀ n, (c n).polynomial 0 = f.poly n := by
  dsimp only
  rw [← mem_VP_iff_exists_logSqDepth]
  refine ⟨⟨PolynomiallyBounded.const 1, by simpa using (PolynomiallyBounded.const 0)⟩,
    fun _ => {
      size := 1
      program := Program.gate .empty ⟨.const 0, Fin.elim0⟩
      outputs := fun _ => .gate 0 },
    PolynomiallyBounded.const 1, fun _ => ?_⟩
  change (Program.gate (Program.empty (σ := arithSignature ℚ) (inputCount := 1))
    ⟨.const 0, Fin.elim0⟩).trace (arithInterpretationWith ℚ C) X (.gate (Fin.last 0)) = 0
  rw [Program.trace_gate_last]
  simp

end CslibFrontierTests.DepthReductionVSBR
