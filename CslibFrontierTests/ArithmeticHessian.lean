/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Arithmetic.Hessian
import CslibFrontier.Computability.Circuit.Arithmetic.Pairing
import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Algebra.Field.ZMod

/-!
# Arithmetic circuits and Hessian lower bounds

The mixed product attains the bound, including in characteristic two. Tests also cover shared
gates, outputs before unused gates, free input/output wiring, zero inputs, scalar multiplication,
and supplied affine inputs. A polynomial vanishing as a function over `ZMod 2` has a nonzero
Hessian, showing why formal-polynomial computation is essential.
-/

namespace CslibFrontierTests.ArithmeticHessian

open Cslib.Circuits MvPolynomial

private def product (K : Type*) : Circuit (arithSignature K) 2 1 :=
  Circuit.oneGate .mul id

private theorem hessian_product {K : Type*} [Field K] (x : Fin 2 → K) :
    hessian x (X 0 * X 1) = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hessian]

private theorem rank_hessian_product {K : Type*} [Field K] (x : Fin 2 → K) :
    (hessian x (X 0 * X 1)).rank = 2 := by
  rw [hessian_product, Matrix.rank_of_isUnit]
  · rfl
  · rw [Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two]

-- Formal-polynomial evaluation, value evaluation, and the sharp Hessian multiplication lower bound
-- for the two-variable product over every field (including characteristic two).
example {K : Type*} [Field K] (x : Fin 2 → K) (c : Circuit (arithSignature K) 2 1)
    (hc : c.eval (arithInterpretationWith K MvPolynomial.C) X 0 = X 0 * X 1) :
    (product K).eval (arithInterpretationWith K MvPolynomial.C) X 0 =
        (X 0 * X 1 : MvPolynomial (Fin 2) K) ∧
      MvPolynomial.eval x
        ((product K).eval (arithInterpretationWith K MvPolynomial.C) X 0) =
          (product K).eval (arithInterpretation K) x 0 ∧
      1 ≤ c.program.cost ArithOp.mulCost ∧
      (product (ZMod 2)).program.cost ArithOp.mulCost = 1 ∧
      (hessian (fun _ => (0 : ZMod 2)) (X (0 : Fin 2) * X 1)).rank = 2 :=
  ⟨by simp [product],
    (product K).eval_arithInterpretationWith_mvPolynomial id x 0,
    by simpa [rank_hessian_product] using c.hessian_rank_ceilDiv_two_le id (fun _ => 0) 0 _ hc,
    rfl,
    rank_hessian_product _⟩

-- One product is read twice by an addition. An unused constant follows both output gates.
private def sharedProduct : Circuit (arithSignature ℚ) 2 3 where
  size := 3
  program := (((Program.empty : Program (arithSignature ℚ) 2 0).gate ⟨.mul, Wire.input⟩).gate
    ⟨.add, fun _ => .gate 0⟩).gate ⟨.const 7, Fin.elim0⟩
  outputs := ![.gate 0, .gate 1, .input 0]

example (x : Fin 2 → ℚ) (j : Fin 3) :
    sharedProduct.program.cost ArithOp.mulCost = 1 ∧
      sharedProduct.eval (arithInterpretationWith ℚ MvPolynomial.C) X =
        ![X 0 * X 1, X 0 * X 1 + X 0 * X 1, (X 0 : MvPolynomial (Fin 2) ℚ)] ∧
      (hessian x (sharedProduct.eval (arithInterpretationWith ℚ MvPolynomial.C) X j)).rank ≤ 2 ∧
      (hessian x (sharedProduct.eval (arithInterpretationWith ℚ MvPolynomial.C) X 2)).rank = 0 ∧
      (hessian x ((Circuit.id (arithSignature ℚ) 2).eval
        (arithInterpretationWith ℚ MvPolynomial.C) X 0)).rank ≤ 0 :=
  ⟨rfl,
    by funext k; fin_cases k <;> rfl,
    sharedProduct.hessian_rank_le id x j,
    by change (hessian x (X 0)).rank = 0; simp,
    (Circuit.id (arithSignature ℚ) 2).hessian_rank_le id x 0⟩

-- Constants can be indexed by a different type, and a constant circuit needs no inputs.
private def constantCircuit : Circuit (arithSignature Bool) 0 1 :=
  Circuit.oneGate (.const true) Fin.elim0

-- Scalar multiplication is included in the chosen cost model.
private def scalarProduct : Circuit (arithSignature ℚ) 1 1 where
  size := 2
  program := ((Program.empty : Program (arithSignature ℚ) 1 0).gate ⟨.const 3, Fin.elim0⟩).gate
    ⟨.mul, ![.input 0, .gate 0]⟩
  outputs := fun _ => .gate 1

example (x₁ : Fin 1 → ℚ) (x₂ : Fin 2 → ℚ) :
    constantCircuit.eval
        (arithInterpretationWith Bool (fun b => MvPolynomial.C (if b then (7 : ℚ) else 0))) X 0 =
          MvPolynomial.C 7 ∧
      constantCircuit.program.cost ArithOp.mulCost = 0 ∧
      (hessian (Fin.elim0 : Fin 0 → ℚ) (MvPolynomial.C 7)).rank ⌈/⌉ 2 ≤
        constantCircuit.program.cost ArithOp.mulCost ∧
      scalarProduct.program.cost ArithOp.mulCost = 1 ∧
      scalarProduct.eval (arithInterpretation ℚ) x₁ 0 = x₁ 0 * 3 ∧
      (hessian x₂ ((Program.empty : Program (arithSignature ℚ) 1 0).trace
        (arithInterpretationWith ℚ MvPolynomial.C) (fun _ => X 0 + MvPolynomial.C 3)
          (.input 0))).rank ≤ 0 :=
  ⟨by simp [constantCircuit],
    rfl,
    constantCircuit.hessian_rank_ceilDiv_two_le (fun b => if b then 7 else 0) Fin.elim0 0 _ rfl,
    rfl,
    rfl,
    by apply Program.rank_hessian_trace_le (constant := id); intro i; simp⟩

private noncomputable def vanishingPolynomial : MvPolynomial (Fin 2) (ZMod 2) :=
  (X 0 ^ 2 - X 0) * X 1

example (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x vanishingPolynomial = 0 ∧
      (hessian x vanishingPolynomial).rank = 2 := by
  refine ⟨?_, ?_⟩
  · have h (a : ZMod 2) : a ^ 2 = a := by revert a; decide
    simp [vanishingPolynomial, h]
  · have h : hessian x vanishingPolynomial = !![0, 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [vanishingPolynomial, hessian, pow_two, ZModModule.add_self, ZModModule.neg_eq_self]
    rw [h, ← hessian_product x]
    exact rank_hessian_product x

/-! ### Supplied polynomial inputs and bilinear pairing -/

section RelativeAndPairing

private noncomputable def helper : MvPolynomial (Fin 2) ℚ := X 0 * X 1

private def reuseHelper : Circuit (arithSignature ℚ) 1 1 := Circuit.oneGate .add ![0, 0]

private def helperOutputs : Circuit (arithSignature ℚ) (2 + 1) 2 :=
  Circuit.wiring _ ![2, 2]

example {K : Type*} [Field K] (point : Fin 2 → ℚ) (j : Fin 2) (pointK : Fin 3 → K)
    (p q : MvPolynomial (Fin 3) K) :
    (hessian (fun _ => (0 : ℚ)) helper).rank = 2 ∧
      (Circuit.id (arithSignature ℚ) 1).program.cost ArithOp.mulCost = 0 ∧
      (∃ a : Fin 1 → ℚ,
        (hessian point helper - ∑ i, a i • hessian point helper).rank ≤ 0) ∧
      (hessian point helper - ∑ _i : Fin 1, (1 : ℚ) • hessian point helper).rank = 0 ∧
      (∃ a : Fin 1 → ℚ,
        (hessian point (helper + helper) - ∑ i, a i • hessian point helper).rank ≤ 0) ∧
      (hessian point (helper + helper) -
        ∑ _i : Fin 1, (2 : ℚ) • hessian point helper).rank = 0 ∧
      (∃ a : Fin 1 → ℚ,
        (hessian point helper - ∑ i, a i • hessian point helper).rank ≤ 0) ∧
      ∃ a : Fin 2 → K,
        (hessian pointK (p * q) - ∑ i, a i • hessian pointK (![p, q] i)).rank ≤ 2 := by
  refine ⟨rank_hessian_product _, rfl,
    (Circuit.id (arithSignature ℚ) 1).exists_hessian_residual id point (fun _ => helper) 0
      helper rfl,
    by simp,
    reuseHelper.exists_hessian_residual id point (fun _ => helper) 0 _ rfl,
    by simp [two_smul],
    ?_,
    (Circuit.oneGate (n := 2) (.mul : ArithOp K) id).exists_hessian_residual
      id pointK ![p, q] 0 (p * q) rfl⟩
  · apply helperOutputs.exists_helper_hessian_residual id point (fun _ => helper) j helper
    fin_cases j <;> rfl

private def pairingCircuit (K : Type*) [Zero K] : Circuit (arithSignature K) (2 + 2) 2 where
  size := 4
  program := ((((Program.empty : Program (arithSignature K) 4 0).gate
    ⟨.mul, ![.input 0, .input 2]⟩).gate ⟨.mul, ![.input 1, .input 3]⟩).gate
      ⟨.add, ![.gate 0, .gate 1]⟩).gate ⟨.const 0, Fin.elim0⟩
  outputs := ![.gate 2, .gate 0]

private theorem pairingCircuit_computes {K : Type*} [Field K] :
    (pairingCircuit K).eval (arithInterpretationWith K MvPolynomial.C)
      (Fin.append (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i))) 0 =
        ∑ i : Fin 2, X (Sum.inl i) * X (Sum.inr i) := by
  change X (Sum.inl (0 : Fin 2)) * X (Sum.inr (0 : Fin 2)) +
    X (Sum.inl (1 : Fin 2)) * X (Sum.inr (1 : Fin 2)) = _
  simp [Fin.sum_univ_two]

private def emptyPairing : Circuit (arithSignature ℚ) (0 + 0) 1 :=
  Circuit.oneGate (.const 0) Fin.elim0

example {K : Type*} [Field K] :
    (pairingCircuit K).program.cost ArithOp.mulCost = 2 ∧
      2 ≤ (pairingCircuit K).program.cost ArithOp.mulCost ∧
      2 ≤ (pairingCircuit (ZMod 2)).program.cost ArithOp.mulCost ∧
      emptyPairing.program.cost ArithOp.mulCost = 0 ∧
      0 ≤ emptyPairing.program.cost ArithOp.mulCost :=
  ⟨rfl,
    (pairingCircuit K).pairing_le_mulCost id 0 pairingCircuit_computes,
    (pairingCircuit (ZMod 2)).pairing_le_mulCost id 0 pairingCircuit_computes,
    rfl,
    by apply emptyPairing.pairing_le_mulCost id 0; simp [emptyPairing]⟩

/-- String-labelled constants need no semiring structure on the labels. -/
example : ∃ c : Circuit (arithSignature String) 0 1,
    c.size ≤ 1 ∧ ∀ x, c.eval (arithInterpretationWith String String.length) x 0 = 5 := by
  have h : Synthesis (arithInterpretationWith String String.length) (inputs 0) {fun _ => 5} 1 :=
    Synthesis.arith_const "hello"
  obtain ⟨c, hc, hs⟩ := h.exists_circuit
  exact ⟨c, hs, fun x => congrFun (hc x) 0⟩

end RelativeAndPairing

end CslibFrontierTests.ArithmeticHessian
