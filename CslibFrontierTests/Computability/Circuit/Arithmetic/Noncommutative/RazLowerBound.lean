/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazLowerBound

/-!
# Tests for Raz's Exponential Lower Bounds for Non-Commutative Circuits

Concrete non-vacuity and client checks for `RazLowerBound`:
* Explicit `3`-gate circuit computing `doubled ℚ (Fin 2) 1 = x₀² + x₁²` verifying
  `cost_mulCost_le_size`, `input_mem_inputSupport_of_doubled`, `le_two_mul_size_of_doubled`, and
  `two_le_size_of_doubled`.
* Explicit `3`-gate circuits for `noncommPermanent ℚ 2` and `cayleyDeterminant (ZMod 2) 2`
  (characteristic `2`), verifying `two_le_size_of_noncommPermanent` and
  `two_le_size_of_cayleyDeterminant`.
* Concrete non-scalar ring-constant circuit over `FreeAlgebra ℚ ℕ` (using constants `±(z₀ z₁)`),
  exercising `exists_scalar_circuit_of_freeAlgebra_eval` with exact size and `mulCost` preservation.
* Client instantiations over `ZMod 2` and `ℚ` for `size_lower_bound_noncommPermanent`,
  `size_lower_bound_cayleyDeterminant`, `exists_const_rpow_le_size_doubled_freeAlgebra`, and the
  unconditional dichotomy `raz_lower_bounds_or_contractingCase`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.RazLowerBound

open FreeAlgebra Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Concrete small circuit helper (`x_a x_b + x_c x_d`) -/

private def twoMulAddCircuit (K : Type) [CommSemiring K] {n : ℕ} (a b c d : Fin n) :
    Circuit (arithSignature K) n 1 :=
  let p0 : Program (arithSignature K) n 1 := Program.empty.gate ⟨.mul, ![.input a, .input b]⟩
  let p1 : Program (arithSignature K) n 2 := p0.gate ⟨.mul, ![.input c, .input d]⟩
  let p2 : Program (arithSignature K) n 3 := p1.gate ⟨.add, ![.gate 0, .gate 1]⟩
  ⟨p2, fun _ => .gate 2⟩

private theorem twoMulAddCircuit_poly (K : Type) [CommSemiring K] {n : ℕ} (a b c d : Fin n) :
    (twoMulAddCircuit K a b c d).noncommPolynomial 0 = ι K a * ι K b + ι K c * ι K d := by
  let p0 : Program (arithSignature K) n 1 := Program.empty.gate ⟨.mul, ![.input a, .input b]⟩
  let p1 : Program (arithSignature K) n 2 := p0.gate ⟨.mul, ![.input c, .input d]⟩
  let p2 : Program (arithSignature K) n 3 := p1.gate ⟨.add, ![.gate 0, .gate 1]⟩
  rw [Circuit.noncommPolynomial_eq_eval]
  change p2.eval (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n))))
    (ι K) (Fin.last 2) = _
  rw [show p2 = p1.gate ⟨ArithOp.add, ![.gate 0, .gate 1]⟩ from rfl, Program.eval_gate_last]
  simp only [Line.eval, arithInterpretationWith_add, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Wire.elim_gate]
  have h0 : p1.eval (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n)))) (ι K)
      (Fin.castSucc (Fin.last 0)) = ι K a * ι K b := by
    rw [show p1 = p0.gate ⟨ArithOp.mul, ![.input c, .input d]⟩ from rfl,
      Program.eval_gate_castSucc,
      show p0 = Program.empty.gate ⟨ArithOp.mul, ![.input a, .input b]⟩ from rfl,
      Program.eval_gate_last]
    simp [Line.eval]
  have h1 : p1.eval (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n)))) (ι K)
      (Fin.last 1) = ι K c * ι K d := by
    rw [show p1 = p0.gate ⟨ArithOp.mul, ![.input c, .input d]⟩ from rfl, Program.eval_gate_last]
    simp [Line.eval]
  exact congrArg₂ (· + ·) h0 h1

private def doubled21Circuit : Circuit (arithSignature ℚ) 2 1 :=
  twoMulAddCircuit ℚ 0 0 1 1

private theorem doubled21Circuit_poly :
    doubled21Circuit.noncommPolynomial 0 = doubled ℚ (Fin 2) 1 := by
  rw [doubled21Circuit, twoMulAddCircuit_poly]
  apply ext_coeff
  intro w
  rw [map_add]
  have hw2 : ∀ a : Fin 2, ι ℚ a * ι ℚ a =
      FreeMonoid.lift (ι ℚ) (FreeMonoid.ofFn (fun _ : Fin 1 => a) *
        FreeMonoid.ofFn (fun _ : Fin 1 => a)) := fun a => by
    simp [FreeMonoid.ofFn]
  rw [hw2 0, hw2 1, coeff_lift_ι, coeff_lift_ι]
  by_cases h0 : w = FreeMonoid.ofFn (fun _ : Fin 1 => (0 : Fin 2)) *
      FreeMonoid.ofFn (fun _ : Fin 1 => (0 : Fin 2))
  · subst h0
    rw [coeff_doubled, ite_eq_left rfl, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (fun h => by
        have := congrFun (FreeMonoid.ofFn_mul_ofFn_injective h).1 0
        exact absurd this (by decide)),
      add_zero]
  · by_cases h1 : w = FreeMonoid.ofFn (fun _ : Fin 1 => (1 : Fin 2)) *
        FreeMonoid.ofFn (fun _ : Fin 1 => (1 : Fin 2))
    · subst h1
      rw [coeff_doubled, ite_eq_left rfl, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (fun h => by
          have := congrFun (FreeMonoid.ofFn_mul_ofFn_injective h).1 0
          exact absurd this (by decide)),
        zero_add]
    · rw [Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1, add_zero]
      by_cases hlen : w.toList.length = 2
      · obtain ⟨u, hu⟩ := FreeMonoid.exists_ofFn_eq w hlen
        let a : Fin 1 → Fin 2 := fun _ => u 0
        let b : Fin 1 → Fin 2 := fun _ => u 1
        have hwab : w = FreeMonoid.ofFn a * FreeMonoid.ofFn b := by
          rw [← hu, FreeMonoid.ofFn_mul_ofFn]
          congr 1
          funext i
          fin_cases i <;> rfl
        rw [hwab, coeff_doubled]
        refine (ite_eq_right fun hab => ?_).symm
        have ha : a 0 = 0 ∨ a 0 = 1 := by
          generalize a 0 = v
          fin_cases v <;> simp
        rcases ha with ha0 | ha1
        · have haf : a = fun _ => 0 := funext fun i => by fin_cases i; exact ha0
          exact h0 (by rw [hwab, ← hab, haf])
        · have haf : a = fun _ => 1 := funext fun i => by fin_cases i; exact ha1
          exact h1 (by rw [hwab, ← hab, haf])
      · exact ((isHomogeneous_doubled (K := ℚ) (X := Fin 2) (m := 1)).coeff_eq_zero hlen).symm

/-- Non-vacuity check on `doubled21Circuit`: size `3`, `mulCost = 2`, full input support, and
`2 ≤ size`. -/
example :
    doubled21Circuit.program.cost ArithOp.mulCost ≤ doubled21Circuit.size ∧
    (0 : Fin 2) ∈ doubled21Circuit.inputSupport ∧
    (1 : Fin 2) ∈ doubled21Circuit.inputSupport ∧
    2 ≤ 2 * doubled21Circuit.size ∧
    2 ≤ doubled21Circuit.size :=
  ⟨cost_mulCost_le_size doubled21Circuit,
   input_mem_inputSupport_of_doubled (by decide) doubled21Circuit doubled21Circuit_poly 0,
   input_mem_inputSupport_of_doubled (by decide) doubled21Circuit doubled21Circuit_poly 1,
   le_two_mul_size_of_doubled (by decide) (by decide) doubled21Circuit doubled21Circuit_poly,
   two_le_size_of_doubled (by decide) (by decide) doubled21Circuit doubled21Circuit_poly⟩

/-! ### Concrete `N = 2` permanent (`ℚ`) and Cayley determinant (`ZMod 2`) checks -/

private def perm2Circuit (K : Type) [CommSemiring K] : Circuit (arithSignature K) (2 * 2) 1 :=
  twoMulAddCircuit K 0 3 1 2

private theorem perm2Circuit_poly (K : Type) [CommSemiring K] :
    (perm2Circuit K).noncommPolynomial 0 = noncommPermanent K 2 := by
  rw [perm2Circuit, twoMulAddCircuit_poly, noncommPermanent]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  rfl

/-- In characteristic `2`, `cayleyDeterminant (ZMod 2) 2 = noncommPermanent (ZMod 2) 2`. -/
example :
    2 ≤ (perm2Circuit ℚ).size ∧ 2 ≤ (perm2Circuit (ZMod 2)).size := by
  refine ⟨two_le_size_of_noncommPermanent (by decide) (perm2Circuit ℚ) (perm2Circuit_poly ℚ), ?_⟩
  have hdet : (perm2Circuit (ZMod 2)).noncommPolynomial 0 = cayleyDeterminant (ZMod 2) 2 := by
    rw [perm2Circuit_poly, noncommPermanent, cayleyDeterminant]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · rw [h, Units.val_neg, Units.val_one, neg_one_zsmul, ← neg_one_smul (ZMod 2),
        show (-1 : ZMod 2) = 1 by decide, one_smul]
  exact two_le_size_of_cayleyDeterminant (by decide) (perm2Circuit (ZMod 2)) hdet

/-! ### Concrete free-ring constant elimination witness over `FreeAlgebra ℚ ℕ` -/

private noncomputable def freeRingWitnessCircuit :
    Circuit (arithSignature (FreeAlgebra ℚ ℕ)) 2 1 :=
  let r : FreeAlgebra ℚ ℕ := ι ℚ 0 * ι ℚ 1
  let p0 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 1 :=
    Program.empty.gate ⟨.const r, Fin.elim0⟩
  let p1 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 2 :=
    p0.gate ⟨.const (-r), Fin.elim0⟩
  let p2 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 3 :=
    p1.gate ⟨.add, ![.gate 0, .gate 1]⟩
  let p3 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 4 :=
    p2.gate ⟨.mul, ![.input 0, .input 1]⟩
  let p4 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 5 :=
    p3.gate ⟨.add, ![.gate 2, .gate 3]⟩
  ⟨p4, fun _ => .gate 4⟩

/-- Non-vacuity check for `exists_scalar_circuit_of_freeAlgebra_eval`: a `5`-gate circuit with
non-scalar constants `±(z₀ z₁)` in `FreeAlgebra ℚ ℕ` reduces to a `5`-gate scalar circuit with
`1` multiplication computing `ι ℚ 0 * ι ℚ 1`. -/
example :
    ∃ c' : Circuit (arithSignature ℚ) 2 1,
      c'.noncommPolynomial 0 = ι ℚ 0 * ι ℚ 1 ∧
      c'.size = 5 ∧
      c'.program.cost ArithOp.mulCost = 1 := by
  have heval : ∀ x : Fin 2 → FreeAlgebra ℚ ℕ,
      freeRingWitnessCircuit.eval (arithInterpretation (FreeAlgebra ℚ ℕ)) x 0 =
        FreeAlgebra.lift ℚ x (ι ℚ 0 * ι ℚ 1) := by
    intro x
    rw [map_mul, lift_ι_apply, lift_ι_apply]
    let r : FreeAlgebra ℚ ℕ := ι ℚ 0 * ι ℚ 1
    let p0 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 1 :=
      Program.empty.gate ⟨.const r, Fin.elim0⟩
    let p1 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 2 :=
      p0.gate ⟨.const (-r), Fin.elim0⟩
    let p2 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 3 :=
      p1.gate ⟨.add, ![.gate 0, .gate 1]⟩
    let p3 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 4 :=
      p2.gate ⟨.mul, ![.input 0, .input 1]⟩
    let p4 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 5 :=
      p3.gate ⟨.add, ![.gate 2, .gate 3]⟩
    let I := arithInterpretation (FreeAlgebra ℚ ℕ)
    have hp0 : p0.eval I x (Fin.last 0) = r := by
      rw [show p0 = Program.empty.gate ⟨ArithOp.const r, Fin.elim0⟩ from rfl,
        Program.eval_gate_last]
      simp [Line.eval, I, arithInterpretation]
    have hp1_0 : p1.eval I x (Fin.castSucc (Fin.last 0)) = r := by
      rw [show p1 = p0.gate ⟨ArithOp.const (-r), Fin.elim0⟩ from rfl,
        Program.eval_gate_castSucc, hp0]
    have hp1_1 : p1.eval I x (Fin.last 1) = -r := by
      rw [show p1 = p0.gate ⟨ArithOp.const (-r), Fin.elim0⟩ from rfl, Program.eval_gate_last]
      simp [Line.eval, I, arithInterpretation]
    have hp2 : p2.eval I x (Fin.last 2) = 0 := by
      rw [show p2 = p1.gate ⟨ArithOp.add, ![.gate 0, .gate 1]⟩ from rfl, Program.eval_gate_last]
      change p1.eval I x (Fin.castSucc (Fin.last 0)) + p1.eval I x (Fin.last 1) = 0
      rw [hp1_0, hp1_1, add_neg_cancel]
    have hp3_2 : p3.eval I x (Fin.castSucc (Fin.last 2)) = 0 := by
      rw [show p3 = p2.gate ⟨ArithOp.mul, ![.input 0, .input 1]⟩ from rfl,
        Program.eval_gate_castSucc, hp2]
    have hp3_3 : p3.eval I x (Fin.last 3) = x 0 * x 1 := by
      rw [show p3 = p2.gate ⟨ArithOp.mul, ![.input 0, .input 1]⟩ from rfl, Program.eval_gate_last]
      simp [Line.eval, I, arithInterpretation]
    change p4.eval I x (Fin.last 4) = x 0 * x 1
    rw [show p4 = p3.gate ⟨ArithOp.add, ![.gate 2, .gate 3]⟩ from rfl, Program.eval_gate_last]
    change p3.eval I x (Fin.castSucc (Fin.last 2)) + p3.eval I x (Fin.last 3) = x 0 * x 1
    rw [hp3_2, hp3_3, zero_add]
  obtain ⟨c', hc', hsz, hmul⟩ :=
    exists_scalar_circuit_of_freeAlgebra_eval freeRingWitnessCircuit heval
  exact ⟨c', hc', hsz, by simpa [freeRingWitnessCircuit, ArithOp.mulCost] using hmul⟩

/-! ### Client instantiations over `ZMod 2` and `ℚ`, and unconditional dichotomy -/

/-- Over `ZMod 2` (characteristic `2`), `FlatCase (ZMod 2)` yields explicit permanent, determinant,
and free-ring `doubled` circuit lower bounds. -/
example (hFlat : Cslib.Circuits.Arithmetic.Separation.TwoCases.FlatCase (ZMod 2))
    (cP cD : Circuit (arithSignature (ZMod 2)) (4 * 4) 1)
    (hcP : cP.noncommPolynomial 0 = noncommPermanent (ZMod 2) 4)
    (hcD : cD.noncommPolynomial 0 = cayleyDeterminant (ZMod 2) 4) :
    (2 : ℝ) ^ (((4 / 2 : ℕ) : ℝ) / 3) / (((4 / 2 : ℕ) : ℝ) ^ 2) ^ (3 * Real.pi) ≤
        (cP.size : ℝ) + 2 ∧
    (2 : ℝ) ^ (((4 / 2 : ℕ) : ℝ) / 3) / (((4 / 2 : ℕ) : ℝ) ^ 2) ^ (3 * Real.pi) ≤
        (cD.size : ℝ) + 5 :=
  ⟨size_lower_bound_noncommPermanent (isPrice_euclideanTwo_of_flatCase hFlat) (by decide) cP hcP,
   size_lower_bound_cayleyDeterminant (isPrice_euclideanTwo_of_flatCase hFlat) (by decide) cD hcD⟩

/-- Client instantiation of the free-ring Theorem 3 lower bound over `FreeAlgebra (ZMod 2) ℕ`. -/
example (hFlat : Cslib.Circuits.Arithmetic.Separation.TwoCases.FlatCase (ZMod 2)) :
    ∃ α : ℝ, 0 < α ∧
      ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k →
        ∀ c : Circuit (arithSignature (FreeAlgebra (ZMod 2) ℕ)) n 1,
          (∀ x : Fin n → FreeAlgebra (ZMod 2) ℕ,
            c.eval (arithInterpretation (FreeAlgebra (ZMod 2) ℕ)) x 0 =
              FreeAlgebra.lift (ZMod 2) x (doubled (ZMod 2) (Fin n) k)) →
          (n : ℝ) ^ (α * (2 * k : ℝ)) ≤ (c.size : ℝ) := by
  obtain ⟨α, hα, hbound⟩ := exists_const_rpow_le_size_doubled_freeAlgebra
  exact ⟨α, hα, fun hn hk c hc => hbound (isPrice_euclideanTwo_of_flatCase hFlat) hn hk c hc⟩

/-- Unconditional dichotomy client check over `ZMod 2` and `ℚ`. -/
example :
    (Cslib.Circuits.Arithmetic.Separation.TwoCases.ContractingCase (ZMod 2) ∨
      ∃ α : ℝ, 0 < α ∧
        (∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → ∀ c : Circuit (arithSignature (ZMod 2)) n 1,
          c.noncommPolynomial 0 = doubled (ZMod 2) (Fin n) k →
          (n : ℝ) ^ (α * (2 * k : ℝ)) ≤ (c.size : ℝ)) ∧
        (∀ {N : ℕ}, 2 ≤ N → ∀ c : Circuit (arithSignature (ZMod 2)) (N * N) 1,
          c.noncommPolynomial 0 = noncommPermanent (ZMod 2) N →
          (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ)) ∧
        (∀ {N : ℕ}, 2 ≤ N → ∀ c : Circuit (arithSignature (ZMod 2)) (N * N) 1,
          c.noncommPolynomial 0 = cayleyDeterminant (ZMod 2) N →
          (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ))) ∧
    (Cslib.Circuits.Arithmetic.Separation.TwoCases.ContractingCase ℚ ∨
      ∃ α : ℝ, 0 < α ∧
        (∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → ∀ c : Circuit (arithSignature ℚ) n 1,
          c.noncommPolynomial 0 = doubled ℚ (Fin n) k →
          (n : ℝ) ^ (α * (2 * k : ℝ)) ≤ (c.size : ℝ)) ∧
        (∀ {N : ℕ}, 2 ≤ N → ∀ c : Circuit (arithSignature ℚ) (N * N) 1,
          c.noncommPolynomial 0 = noncommPermanent ℚ N →
          (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ)) ∧
        (∀ {N : ℕ}, 2 ≤ N → ∀ c : Circuit (arithSignature ℚ) (N * N) 1,
          c.noncommPolynomial 0 = cayleyDeterminant ℚ N →
          (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ))) :=
  ⟨raz_lower_bounds_or_contractingCase (ZMod 2), raz_lower_bounds_or_contractingCase ℚ⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.RazLowerBound
