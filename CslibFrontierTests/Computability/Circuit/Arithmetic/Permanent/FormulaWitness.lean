/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Circuit.Arithmetic.Permanent
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.FormulaWitness
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Permanent.FormulaWitness`

Concrete witnesses exercising `booleanSum_add` (over a commutative semiring `ℕ`),
`exists_booleanSum_formula_of_circuit` on a concrete degree-2 arithmetic circuit over both `ℤ` and
`ZMod 2` (confirming characteristic-independence), and the `VNP` formula and permanent-projection
witness theorems on `permFamily`.
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.PermanentFormulaWitness

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-- `booleanSum_add` over the commutative semiring `ℕ`: summing two nested single-bit Boolean
variables over `X 0 + X 1 + X 2` evaluates to `4 * X 0 + 4` in both nested and combined forms. -/
example :
    booleanSum 1 (booleanSum 1 ((X 0 + X 1 + X 2 : MvPolynomial (Fin ((1 + 1) + 1)) ℕ))) =
      booleanSum (1 + 1)
        (projection
          (fun i : Fin ((1 + 1) + 1) => Sum.inl (Fin.cast (Nat.add_assoc 1 1 1) i))
          (X 0 + X 1 + X 2 : MvPolynomial (Fin ((1 + 1) + 1)) ℕ)) :=
  booleanSum_add (X 0 + X 1 + X 2 : MvPolynomial (Fin ((1 + 1) + 1)) ℕ)

/-- Concrete 3-gate arithmetic circuit computing `(X 0 + X 1) * (X 0 + 1)` over any commutative
ring `K`. -/
private def sampleCircuit (K : Type*) [CommRing K] : Circuit (arithSignature K) 2 1 where
  program :=
    let p0 : Program (arithSignature K) 2 1 :=
      Program.empty.gate ⟨.const 1, Fin.elim0⟩
    let p1 : Program (arithSignature K) 2 2 :=
      p0.gate ⟨.add, ![.input 0, .input 1]⟩
    let p2 : Program (arithSignature K) 2 3 :=
      p1.gate ⟨.add, ![.input 0, .gate 0]⟩
    p2.gate ⟨.mul, ![.gate 1, .gate 2]⟩
  outputs := ![.gate 3]

private theorem sampleCircuit_poly (K : Type*) [CommRing K] :
    (sampleCircuit K).polynomial 0 = (X 0 + X 1) * (X 0 + 1) := by
  let p0 : Program (arithSignature K) 2 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
  let p1 : Program (arithSignature K) 2 2 := p0.gate ⟨.add, ![.input 0, .input 1]⟩
  let p2 : Program (arithSignature K) 2 3 := p1.gate ⟨.add, ![.input 0, .gate 0]⟩
  let p3 : Program (arithSignature K) 2 4 := p2.gate ⟨.mul, ![.gate 1, .gate 2]⟩
  have h0 : p0.eval (arithInterpretationWith K C) X (Fin.last 0) = 1 := by
    dsimp only [p0]
    rw [Program.eval_gate_last]
    simp [Line.eval, arithInterpretationWith]
  have h1 : p1.eval (arithInterpretationWith K C) X (Fin.last 1) = X 0 + X 1 := by
    dsimp only [p1]
    rw [Program.eval_gate_last]
    simp [Line.eval, arithInterpretationWith]
  have h2 : p2.eval (arithInterpretationWith K C) X (Fin.last 2) = X 0 + 1 := by
    dsimp only [p2]
    rw [Program.eval_gate_last]
    simp only [Line.eval, arithInterpretationWith, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_input, Wire.elim_gate]
    dsimp only [p1]
    rw [show (0 : Fin 2) = Fin.castSucc (Fin.last 0) from rfl, Program.eval_gate_castSucc, h0]
  change p3.eval (arithInterpretationWith K C) X (Fin.last 3) = _
  dsimp only [p3]
  rw [Program.eval_gate_last]
  simp only [Line.eval, arithInterpretationWith, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate]
  rw [show (1 : Fin 3) = Fin.castSucc (Fin.last 1) from rfl, show p2 = p1.gate _ from rfl,
    Program.eval_gate_castSucc, h1, show (2 : Fin 3) = Fin.last 2 from rfl]
  exact congrArg ((X 0 + X 1) * ·) h2

private theorem totalDegree_sampleCircuit (K : Type*) [CommRing K] [Nontrivial K] :
    ((sampleCircuit K).polynomial 0).totalDegree ≤ 2 := by
  rw [sampleCircuit_poly]
  calc ((X 0 + X 1 : MvPolynomial (Fin 2) K) * (X 0 + 1)).totalDegree
      ≤ (X 0 + X 1 : MvPolynomial (Fin 2) K).totalDegree +
        (X 0 + 1 : MvPolynomial (Fin 2) K).totalDegree := totalDegree_mul _ _
    _ ≤ 1 + 1 := Nat.add_le_add
        ((totalDegree_add _ _).trans
          (max_le (totalDegree_X (R := K) (0 : Fin 2)).le
            (totalDegree_X (R := K) (1 : Fin 2)).le))
        ((totalDegree_add _ _).trans
          (max_le (totalDegree_X (R := K) (0 : Fin 2)).le (by simp)))
    _ = 2 := rfl

/-- Over `ℤ`, the concrete degree-2 circuit `sampleCircuit ℤ` equals the Boolean sum of a formula
with at most `63` Boolean variables (`(2 + 1)³ + (2 + 1)² * 4 = 63`). -/
example :
    ∃ (m : ℕ) (F : Formula (arithSignature ℤ) (2 + m)),
      m ≤ 63 ∧
      booleanSum m (F.eval (arithInterpretationWith ℤ C) X) = (X 0 + X 1) * (X 0 + 1) := by
  obtain ⟨m, F, hm, -, hsum⟩ :=
    exists_booleanSum_formula_of_circuit (sampleCircuit ℤ) (totalDegree_sampleCircuit ℤ)
  refine ⟨m, F, ?_, hsum.trans (sampleCircuit_poly ℤ)⟩
  simpa [sampleCircuit, Circuit.size] using hm

/-- Over `ZMod 2` (characteristic 2), `exists_booleanSum_formula_of_circuit` still produces an exact
Boolean-sum formula witness for `(X 0 + X 1) * (X 0 + 1)`. -/
example :
    ∃ (m : ℕ) (F : Formula (arithSignature (ZMod 2)) (2 + m)),
      m ≤ 63 ∧
      booleanSum m (F.eval (arithInterpretationWith (ZMod 2) C) X) = (X 0 + X 1) * (X 0 + 1) := by
  obtain ⟨m, F, hm, -, hsum⟩ :=
    exists_booleanSum_formula_of_circuit (sampleCircuit (ZMod 2)) (totalDegree_sampleCircuit _)
  refine ⟨m, F, ?_, hsum.trans (sampleCircuit_poly (ZMod 2))⟩
  simpa [sampleCircuit, Circuit.size] using hm

/-- Over `ZMod 2` (and `ℤ`), `permFamily ∈ VNP` admits both polynomially bounded arithmetic
formula witnesses and polynomially bounded generic-permanent projection witnesses. -/
example :
    (∃ (M S : ℕ → ℕ)
        (F : ∀ n, Formula (arithSignature (ZMod 2)) ((permFamily (ZMod 2)).vars n + M n)),
      Cslib.PolynomiallyBounded M ∧ Cslib.PolynomiallyBounded S ∧
      (∀ n, (F n).size ≤ S n) ∧
      (∀ n, (permFamily (ZMod 2)).poly n =
        booleanSum (M n) ((F n).eval (arithInterpretationWith (ZMod 2) C) X))) ∧
    (∃ (M D : ℕ → ℕ) (Q : ∀ n, MvPolynomial (Fin ((permFamily ℤ).vars n + M n)) ℤ),
      Cslib.PolynomiallyBounded M ∧ Cslib.PolynomiallyBounded D ∧
      (∀ n, IsProjection (Q n) (genericMatrix ℤ (D n)).permanent) ∧
      (∀ n, (permFamily ℤ).poly n = booleanSum (M n) (Q n))) :=
  ⟨exists_booleanSum_formula_of_mem_VNP (permFamily_mem_VNP (R := ZMod 2)),
    exists_booleanSum_isProjection_permanent_of_mem_VNP (permFamily_mem_VNP (R := ℤ))⟩

end CslibFrontierTests.PermanentFormulaWitness
