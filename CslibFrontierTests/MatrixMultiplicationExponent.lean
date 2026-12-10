/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.AsymptoticRank
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Characteristic
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Perimeter
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import CslibFrontier.Foundations.LinearAlgebra.Tensor.RestrictScalars
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # The matrix multiplication exponent: boundary witnesses and formal-vs-semantic separation -/

namespace CslibFrontierTests.MatrixMultiplicationExponent

open Cslib.Circuits.Arithmetic.MatrixMultiplication

/-! ### Formal versus semantic correctness over `𝔽₂`

Over `𝔽₂` every element satisfies `c ^ 2 = c`. So a circuit that multiplies the `1 × 1` matrices
`(a)` and `(b)` and squares the result outputs `a b` on every input, yet does not compute matrix
multiplication formally because its output polynomial is `(X₀ X₁) ^ 2 ≠ X₀ X₁`. -/

section Formal

open Cslib.Circuits MvPolynomial

private abbrev P := MvPolynomial (Fin (1 * 1 + 1 * 1)) (ZMod 2)

private def ab {U : Type*} [Mul U] (x : Fin (1 * 1 + 1 * 1) → U) : U :=
  leftMatrix x 0 0 * rightMatrix x 0 0

private theorem exists_squaring :
    ∃ C : Circuit (arithSignature (ZMod 2)) (1 * 1 + 1 * 1) (1 * 1),
      C.Computes (arithInterpretationWith (ZMod 2) (MvPolynomial.C : ZMod 2 → P))
        fun x _ => ab x * ab x := by
  have h : Synthesis (arithInterpretationWith (ZMod 2) (MvPolynomial.C : ZMod 2 → P))
      (inputs _) {fun x => ab x * ab x} 2 :=
    (Synthesis.arith_mul (s := inputs _) (f := fun x : Fin (1 * 1 + 1 * 1) → P => leftMatrix x 0 0)
      (g := fun x => rightMatrix x 0 0) ⟨_, rfl⟩ ⟨_, rfl⟩).trans
      (Synthesis.arith_mul (f := ab) (g := ab) (Set.mem_union_right _ rfl)
        (Set.mem_union_right _ rfl))
  obtain ⟨C, hC, -⟩ := (h.mono Set.Subset.rfl (fun _ ⟨_, e⟩ => e.symm) le_rfl :
    Synthesis _ (inputs _) (Set.range fun (_ : Fin (1 * 1)) x => ab x * ab x) 2)
      |>.exists_circuit_outputs
  exact ⟨C, hC⟩

example : ∃ C : Circuit (arithSignature (ZMod 2)) (1 * 1 + 1 * 1) (1 * 1),
    (∀ A B : Matrix (Fin 1) (Fin 1) (ZMod 2),
      C.eval (arithInterpretation (ZMod 2)) (matrixInputs (ZMod 2) A B) = entry (ZMod 2) (A * B)) ∧
    ¬ ComputesMatMul (ZMod 2) C := by
  obtain ⟨C, hC⟩ := exists_squaring
  refine ⟨C, fun A B => funext fun t => ?_, fun h => ?_⟩
  · change C.eval (arithInterpretationWith (ZMod 2) id) _ t = _
    have e := C.eval_arithInterpretationWith_mvPolynomial id (matrixInputs (ZMod 2) A B) t
    rw [Function.comp_id, hC] at e
    have hl : eval (matrixInputs (ZMod 2) A B) (leftMatrix X 0 0) = A 0 0 := by
      rw [leftMatrix_apply, eval_X]
      exact congrFun (congrFun (leftMatrix_matrixInputs A B) 0) 0
    have hr : eval (matrixInputs (ZMod 2) A B) (rightMatrix X 0 0) = B 0 0 := by
      rw [rightMatrix_apply, eval_X]
      exact congrFun (congrFun (rightMatrix_matrixInputs A B) 0) 0
    have hsq : ∀ c : ZMod 2, c * c = c := by decide
    rw [← e]
    simp only [ab, map_mul, hl, hr, hsq]
    simp [entry, Matrix.mul_apply, Fin.eq_zero]
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have e := congrFun h 0
    rw [hC] at e
    have hx : (ab (X : Fin (1 * 1 + 1 * 1) → P)) ≠ 0 := mul_ne_zero (X_ne_zero _) (X_ne_zero _)
    have hd : (ab (X : Fin (1 * 1 + 1 * 1) → P)).totalDegree = 2 := by
      rw [ab, leftMatrix_apply, rightMatrix_apply,
        totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _), totalDegree_X, totalDegree_X]
    have he : entry P (leftMatrix X * rightMatrix X) 0 = ab X := by
      simp [entry, Matrix.mul_apply, ab, Fin.eq_zero]
    rw [he] at e
    have := congrArg totalDegree e
    rw [totalDegree_mul_of_isDomain hx hx, hd] at this
    omega

end Formal

/-! ### Empty-leg boundary, scalar restriction, and tripod perimeter comparison -/

open Cslib Cslib.Tensor in
example (T : Tensor ℕ (Fin 0) (Fin 3) ℕ) : rank T = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact rank_le_iff.mpr ⟨0, 0, 0, funext fun x => Fin.elim0 x⟩

open Cslib Cslib.Tensor in
example : Rank 120 (mm 2 3 5 : Tensor (ZMod 2) _ _ _) := by
  have h := Rank.restrictScalars (K := ZMod 2) (L := GaloisField 2 2)
    (T := mm 2 3 5) (r := 30) (by rw [map_mm]; exact rank_mm 2 3 5)
  simpa [GaloisField.finrank 2 (by decide : 2 ≠ 0)] using h

example : ∃ (p : ℕ) (_ : Fact p.Prime), omega (ZMod p) < 5 / 2 :=
  exists_prime_field_of_omega_lt ((omega_le_nine_quarters ℚ).trans_lt (by norm_num))

example {K : Type} [Field K] (F : Cslib.PartyTensor.SpectralPoint K (Fin 3)) {u : ℝ} (hu : 0 < u)
    (hP : F.wireExponent 0 2 + F.wireExponent 0 1 + F.wireExponent 1 2 = 6 * u)
    (hD : F.unitExponent ![0, 1, 2] = (8 / 3) * u) : 9 / 4 ≤ omega K := by
  have h := perimeter_le_omega_mul_unitExponent F 0 1 2
  rw [hP, hD] at h
  apply le_of_mul_le_mul_right _ hu
  nlinarith only [h]

end CslibFrontierTests.MatrixMultiplicationExponent
