/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Concrete client witnesses for `SparsePolyShiftFFT`

Exercises the public `B₂` Taylor-shift, Gao–Mateer base-`(X² + X)` split, Cantor basis transform,
Boolean-cube evaluation, subspace-vanishing additive FFT/IFFT, and end-to-end monomial-input
Cantor additive FFT APIs in a strict `module` client (no `import all`), including `k = 0`/`n = 0,1`
boundaries, `n = 4, 5, 6, 8` concrete checks, and explicit non-vacuous Cantor bases in `𝔽₄` and
`𝔽₁₆`.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Circuits.Boolean.SparsePolyShiftFFT Polynomial

/-! ### 1. Concrete `n = 0, 1, 4, 5, 6, 8` witnesses for Taylor shift -/

/-- `n = 1` (`k = 0`) and `n = 0` boundaries plus `n = 4` (`k = 2`): `p(X) = 1 + X² + X³` shifts
to `p(X + 1) = 1 + X + X³` in `4` XOR gates and depth `≤ 2`. -/
example :
    (taylorShiftB2 0).size = 0 ∧
    (taylorShiftGeneralB2 0).size = 0 ∧
    (taylorShiftGeneralB2 1).size = 0 ∧
    (taylorShiftB2 2).size = 4 ∧
    (taylorShiftB2 2).program.cost binaryB2Cost = 4 ∧
    (taylorShiftB2 2).depth ≤ 2 ∧
    (taylorShiftB2 2).eval fullInterpretation ![true, false, true, true] =
      ![true, true, false, true] ∧
    (taylorShiftB2 2).eval fullInterpretation
      ((taylorShiftB2 2).eval fullInterpretation ![true, false, true, true]) =
      ![true, false, true, true] := by
  refine ⟨size_taylorShiftB2 0, Nat.eq_zero_of_le_zero (size_taylorShiftGeneralB2_le 0),
    Nat.eq_zero_of_le_zero (size_taylorShiftGeneralB2_le 1), size_taylorShiftB2 2,
    (cost_binaryB2Cost_taylorShiftB2 2).trans (size_taylorShiftB2 2),
    depth_taylorShiftB2_le 2, ?_, eval_taylorShiftB2_involutive 2 _⟩
  apply polyOfBitsFin_injective
  rw [eval_taylorShiftB2]
  have ht : bitEquiv.symm true = 1 := by decide
  have hf : bitEquiv.symm false = 0 := by decide
  change (polyOfBitsFin (n := 4) ![true, false, true, true]).comp (X + 1) =
    polyOfBitsFin (n := 4) ![true, true, false, true]
  simp only [polyOfBitsFin, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, ht, hf,
    Polynomial.C_0, Polynomial.C_1, pow_zero, pow_one, zero_mul, one_mul, add_zero,
    Polynomial.add_comp, Polynomial.pow_comp, Polynomial.one_comp, Polynomial.X_comp]
  change (1 + (X + 1) ^ 2 + (X + 1) ^ 3 : (ZMod 2)[X]) = 1 + X + X ^ 3
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  linear_combination (2 * X ^ 2 + 2 * X + 1) * h2

/-- `n = 8`: `p(X) = X⁷` shifts to `(X + 1)⁷ = ∑_{i < 8} X^i` in `12` XOR gates and depth `≤ 3`. -/
example :
    (taylorShiftB2 3).size = 12 ∧
    (taylorShiftB2 3).program.cost binaryB2Cost = 12 ∧
    (taylorShiftB2 3).depth ≤ 3 ∧
    (taylorShiftB2 3).eval fullInterpretation
      ![false, false, false, false, false, false, false, true] =
      ![true, true, true, true, true, true, true, true] := by
  refine ⟨size_taylorShiftB2 3,
    (cost_binaryB2Cost_taylorShiftB2 3).trans (size_taylorShiftB2 3),
    depth_taylorShiftB2_le 3, ?_⟩
  apply polyOfBitsFin_injective
  rw [eval_taylorShiftB2]
  have ht : bitEquiv.symm true = 1 := by decide
  have hf : bitEquiv.symm false = 0 := by decide
  change (polyOfBitsFin (n := 8) ![false, false, false, false, false, false, false, true]).comp
      (X + 1) =
    polyOfBitsFin (n := 8) ![true, true, true, true, true, true, true, true]
  simp only [polyOfBitsFin, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, ht, hf,
    Polynomial.C_0, Polynomial.C_1, pow_zero, pow_one, zero_mul, one_mul, add_zero, zero_add,
    Polynomial.pow_comp, Polynomial.X_comp]
  change ((X + 1) ^ 7 : (ZMod 2)[X]) = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  linear_combination (3 * X ^ 6 + 10 * X ^ 5 + 17 * X ^ 4 + 17 * X ^ 3 + 10 * X ^ 2 + 3 * X) * h2

/-- Non-power-of-two `n = 5` and `n = 6`: `taylorShiftGeneralB2` computes `p(X + 1)` with zero
padding and satisfies `size ≤ n * log₂ n`, `depth ≤ ⌈log₂ n⌉`, and pure-XOR `binaryB2Cost`. -/
example :
    (taylorShiftGeneralB2 5).eval fullInterpretation ![true, false, false, true, true] =
      ![true, true, true, true, true] ∧
    (taylorShiftGeneralB2 5).size ≤ 5 * Nat.log 2 5 ∧
    (taylorShiftGeneralB2 5).depth ≤ Nat.clog 2 5 ∧
    (taylorShiftGeneralB2 5).program.cost binaryB2Cost = (taylorShiftGeneralB2 5).size ∧
    (taylorShiftGeneralB2 6).size ≤ 6 * Nat.log 2 6 ∧
    (taylorShiftGeneralB2 6).depth ≤ Nat.clog 2 6 := by
  refine ⟨?_, size_taylorShiftGeneralB2_le 5, depth_taylorShiftGeneralB2_le 5,
    cost_binaryB2Cost_taylorShiftGeneralB2 5, size_taylorShiftGeneralB2_le 6,
    depth_taylorShiftGeneralB2_le 6⟩
  apply polyOfBitsFin_injective
  rw [eval_taylorShiftGeneralB2]
  have ht : bitEquiv.symm true = 1 := by decide
  have hf : bitEquiv.symm false = 0 := by decide
  simp only [polyOfBitsFin, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, ht, hf,
    Polynomial.C_0, Polynomial.C_1, pow_zero, pow_one, zero_mul, one_mul, add_zero,
    Polynomial.add_comp, Polynomial.pow_comp, Polynomial.one_comp, Polynomial.X_comp]
  change (1 + (X + 1) ^ 3 + (X + 1) ^ 4 : (ZMod 2)[X]) = 1 + X + X ^ 2 + X ^ 3 + X ^ 4
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  linear_combination (2 * X ^ 3 + 4 * X ^ 2 + 3 * X + 1) * h2

/-! ### 2. Concrete `n = 4, 8` witnesses for Gao–Mateer split and Cantor basis transform -/

/-- `n = 4` (`k = 1`) and `n = 8` (`k = 2, 3`): exact size, depth, pure-XOR cost, and polynomial
decomposition for `gaoMateerSplitB2` and `monomialToCantorB2`. -/
example :
    (gaoMateerSplitB2 1).size = 2 ∧
    (gaoMateerSplitB2 1).program.cost binaryB2Cost = 2 ∧
    (gaoMateerSplitB2 1).depth ≤ 2 ∧
    (gaoMateerSplitB2 2).size = 8 ∧
    (gaoMateerSplitB2 2).depth ≤ 4 ∧
    (monomialToCantorB2 2).size = 2 ∧
    (monomialToCantorB2 2).program.cost binaryB2Cost = 2 ∧
    (monomialToCantorB2 3).size = 12 ∧
    (monomialToCantorB2 3).depth ≤ 6 ∧
    (let out := (gaoMateerSplitB2 1).eval fullInterpretation ![true, false, true, true]
     let p₀ := polyOfBitsFin fun j : Fin 2 => out ⟨j.val, by omega⟩
     let p₁ := polyOfBitsFin fun j : Fin 2 => out ⟨2 + j.val, by omega⟩
     polyOfBitsFin ![true, false, true, true] =
       p₀.comp (X ^ 2 + X) + X * p₁.comp (X ^ 2 + X)) ∧
    ∑ i : Fin 4,
      Polynomial.C (bitEquiv.symm
        ((monomialToCantorB2 2).eval fullInterpretation ![true, false, true, true] i)) *
        cantorBasisPoly 2 i =
      polyOfBitsFin ![true, false, true, true] := by
  refine ⟨size_gaoMateerSplitB2 1,
    (cost_binaryB2Cost_gaoMateerSplitB2 1).trans (size_gaoMateerSplitB2 1),
    depth_gaoMateerSplitB2_le 1, size_gaoMateerSplitB2 2, depth_gaoMateerSplitB2_le 2, ?_, ?_,
    ?_, depth_monomialToCantorB2_le 3, eval_gaoMateerSplitB2 1 ![true, false, true, true],
    eval_monomialToCantorB2 2 ![true, false, true, true]⟩
  · have h := size_monomialToCantorB2 2; omega
  · rw [cost_binaryB2Cost_monomialToCantorB2 2]; have h := size_monomialToCantorB2 2; omega
  · have h := size_monomialToCantorB2 3; omega

/-! ### 3. Concrete `n = 4, 8` witnesses for Boolean-cube subspace-vanishing evaluation -/

/-- `n = 4` (`k = 2`) and `n = 8` (`k = 3`): concrete Möbius/hypercube evaluation, pure-XOR cost,
and involutivity. -/
example :
    (hypercubeEvalB2 2).size = 4 ∧
    (hypercubeEvalB2 2).program.cost binaryB2Cost = 4 ∧
    (hypercubeEvalB2 2).depth ≤ 2 ∧
    (hypercubeEvalB2 2).eval fullInterpretation ![true, true, false, true] =
      ![true, false, true, true] ∧
    (hypercubeEvalB2 2).eval fullInterpretation
      ((hypercubeEvalB2 2).eval fullInterpretation ![true, true, false, true]) =
      ![true, true, false, true] ∧
    (hypercubeEvalB2 3).size = 12 ∧
    (hypercubeEvalB2 3).depth ≤ 3 ∧
    (hypercubeEvalB2 3).eval fullInterpretation
      ![true, false, true, false, true, false, false, true] =
      ![true, true, false, false, false, false, true, false] := by
  refine ⟨size_hypercubeEvalB2 2,
    (cost_binaryB2Cost_hypercubeEvalB2 2).trans (size_hypercubeEvalB2 2),
    depth_hypercubeEvalB2_le 2, ?_, eval_hypercubeEvalB2_involutive 2 _,
    size_hypercubeEvalB2 3, depth_hypercubeEvalB2_le 3, ?_⟩
  · funext u; rw [eval_hypercubeEvalB2]; revert u; decide
  · funext u; rw [eval_hypercubeEvalB2]; revert u; decide

/-! ### 4. Concrete `n = 4, 8` witnesses for `BinaryField` additive FFT and Cantor basis -/

/-- Full-field additive FFT and IFFT at `n = 4` (`BinaryField 2`) and `n = 8` (`BinaryField 3`):
concrete size, depth, pure-XOR cost, normalization, evaluation, and two-sided inverse checks. -/
example (c4 : Fin 4 → BinaryField 2) (u4 : Fin 4) (c8 : Fin 8 → BinaryField 3) (u8 : Fin 8)
    (x4 : BitString (4 * 2)) :
    (fullFieldAdditiveFftB2 (w := 2) (by decide)).size ≤ 24 ∧
    (fullFieldAdditiveFftB2 (w := 2) (by decide)).depth ≤ 6 ∧
    (fullFieldAdditiveFftB2 (w := 2) (by decide)).program.cost binaryB2Cost =
      (fullFieldAdditiveFftB2 (w := 2) (by decide)).size ∧
    (subspaceAdditiveIfftB2 (w := 2) (by decide) (BinaryField.basis (by decide)) 0).size ≤ 24 ∧
    (subspaceAdditiveIfftB2 (w := 2) (by decide) (BinaryField.basis (by decide)) 0).depth ≤ 6 ∧
    (fullFieldAdditiveFftB2 (w := 3) (by decide)).size ≤ 144 ∧
    (fullFieldAdditiveFftB2 (w := 3) (by decide)).depth ≤ 12 ∧
    (normSubspacePoly (BinaryField.basis (w := 2) (by decide)) 1).eval
      (BinaryField.basis (w := 2) (by decide) 1) = 1 ∧
    (subspaceAdditiveIfftB2 (w := 2) (by decide) (BinaryField.basis (by decide)) 0).eval
      fullInterpretation
      ((fullFieldAdditiveFftB2 (w := 2) (by decide)).eval fullInterpretation x4) = x4 ∧
    (fullFieldAdditiveFftB2 (w := 2) (by decide)).eval fullInterpretation
      ((subspaceAdditiveIfftB2 (w := 2) (by decide) (BinaryField.basis (by decide)) 0).eval
        fullInterpretation x4) = x4 ∧
    decodeFieldVec (w := 2) (by decide)
      ((fullFieldAdditiveFftB2 (w := 2) (by decide)).eval fullInterpretation
        (encodeFieldVec (by decide) c4)) u4 =
      (∑ i : Fin 4, Polynomial.C (c4 i) *
        subspaceBasisPoly (BinaryField.basis (by decide)) i).eval
        ((BinaryField.equivFin (w := 2) (by decide)).symm u4) ∧
    decodeFieldVec (w := 3) (by decide)
      ((fullFieldAdditiveFftB2 (w := 3) (by decide)).eval fullInterpretation
        (encodeFieldVec (by decide) c8)) u8 =
      (∑ i : Fin 8, Polynomial.C (c8 i) *
        subspaceBasisPoly (BinaryField.basis (by decide)) i).eval
        ((BinaryField.equivFin (w := 3) (by decide)).symm u8) := by
  refine ⟨?_, ?_, cost_binaryB2Cost_subspaceAdditiveFftB2 (w := 2) (by decide) _ 0, ?_, ?_, ?_, ?_,
    eval_normSubspacePoly_self _ (BinaryField.basis (by decide)).linearIndependent 1,
    eval_subspaceAdditiveIfftB2_fft (w := 2) (by decide) (BinaryField.basis (by decide)) 0 x4,
    eval_subspaceAdditiveFftB2_ifft (w := 2) (by decide) (BinaryField.basis (by decide)) 0 x4,
    eval_fullFieldAdditiveFftB2 (w := 2) (by decide) c4 u4,
    eval_fullFieldAdditiveFftB2 (w := 3) (by decide) c8 u8⟩
  · exact (size_subspaceAdditiveFftB2_le (w := 2) (by decide) _ 0).trans (by decide)
  · exact (depth_subspaceAdditiveFftB2_le (w := 2) (by decide) _ 0).trans (by decide)
  · exact (size_subspaceAdditiveIfftB2_le (w := 2) (by decide) _ 0).trans (by decide)
  · exact (depth_subspaceAdditiveIfftB2_le (w := 2) (by decide) _ 0).trans (by decide)
  · exact (size_subspaceAdditiveFftB2_le (w := 3) (by decide) _ 0).trans (by decide)
  · exact (depth_subspaceAdditiveFftB2_le (w := 3) (by decide) _ 0).trans (by decide)

/-- Non-vacuous monomial-input Cantor additive FFT at `n = 4` (`𝔽₄`) with explicit Cantor basis
`![1, α]`, basis equivalence, size/depth bounds, and pure-XOR cost. -/
example (a4 : Fin 4 → BinaryField 2) (u4 : Fin 4) :
    let β4 : Fin 2 → BinaryField 2 := ![1, AdjoinRoot.root (leastIrreducible 2)]
    IsCantorBasis β4 ∧
    subspaceBasisPoly β4 3 = (cantorBasisPoly 2 3).map (algebraMap (ZMod 2) (BinaryField 2)) ∧
    4 * (cantorAdditiveFftMonomialB2 (w := 2) (by decide) β4 0).size ≤ 112 ∧
    (cantorAdditiveFftMonomialB2 (w := 2) (by decide) β4 0).depth ≤ 8 ∧
    (cantorAdditiveFftMonomialB2 (w := 2) (by decide) β4 0).program.cost binaryB2Cost =
      (cantorAdditiveFftMonomialB2 (w := 2) (by decide) β4 0).size ∧
    decodeFieldVec (w := 2) (by decide)
      ((cantorAdditiveFftMonomialB2 (w := 2) (by decide) β4 0).eval fullInterpretation
        (encodeFieldVec (by decide) a4)) u4 =
      (polyOfFieldVec a4).eval (subspacePoint β4 0 u4) := by
  have hirr2 : leastIrreducible 2 = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    have hcode : leastIrreducibleCode 8 2 = 7 := by decide
    have h := polyOfCode_leastIrreducibleCode (B := 8) (p := 2) (by decide) (by decide)
    rw [hcode] at h
    rw [← h, show (7 : ℕ) = 2 * 3 + 1 from rfl, polyOfCode_two_mul_add_one, polyOfCode_three]
    ring
  have hβ4 : IsCantorBasis (w := 2) (k := 2) ![1, AdjoinRoot.root (leastIrreducible 2)] := by
    refine ⟨fun _ => rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    let α : BinaryField 2 := AdjoinRoot.root (leastIrreducible 2)
    have hroot : α ^ 2 + α + 1 = 0 := by
      have h := (congrArg (Polynomial.eval₂ (algebraMap (ZMod 2) (BinaryField 2)) α)
        hirr2.symm).trans (AdjoinRoot.eval₂_root (leastIrreducible 2))
      simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one] using h
    change α ^ 2 + α = 1
    calc α ^ 2 + α = (α ^ 2 + α + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 1 := by rw [hroot, zero_add]
  exact ⟨hβ4, hβ4.subspaceBasisPoly_eq 3,
    (size_cantorAdditiveFftMonomialB2_le (w := 2) (by decide) _ 0).trans (by decide),
    (depth_cantorAdditiveFftMonomialB2_le (w := 2) (by decide) _ 0).trans (by decide),
    cost_binaryB2Cost_cantorAdditiveFftMonomialB2 (w := 2) (by decide) _ 0,
    eval_cantorAdditiveFftMonomialB2 (w := 2) (by decide) _ hβ4 0 a4 u4⟩

/-- Non-vacuous monomial-input Cantor additive FFT at `n = 8` (`𝔽₁₆`) with explicit Cantor basis
`![1, α² + α, α]`. -/
example (a8 : Fin 8 → BinaryField 4) (u8 : Fin 8) :
    let α4 := AdjoinRoot.root (leastIrreducible 4)
    let β8 : Fin 3 → BinaryField 4 := ![1, α4 ^ 2 + α4, α4]
    IsCantorBasis β8 ∧
    decodeFieldVec (w := 4) (by decide)
      ((cantorAdditiveFftMonomialB2 (w := 4) (by decide) β8 0).eval fullInterpretation
        (encodeFieldVec (by decide) a8)) u8 =
      (polyOfFieldVec a8).eval (subspacePoint β8 0 u8) := by
  intro α4 β8
  have hirr4 : leastIrreducible 4 = Polynomial.X ^ 4 + Polynomial.X + 1 := by
    have hcode : leastIrreducibleCode 32 4 = 19 := by decide
    have h := polyOfCode_leastIrreducibleCode (B := 32) (p := 4) (by decide) (by decide)
    rw [hcode] at h
    rw [← h, show (19 : ℕ) = 2 * 9 + 1 from rfl, polyOfCode_two_mul_add_one,
      show (9 : ℕ) = 2 * 4 + 1 from rfl, polyOfCode_two_mul_add_one,
      show (4 : ℕ) = 2 * 2 from rfl, polyOfCode_two_mul, polyOfCode_two]
    ring
  have hβ8 : IsCantorBasis β8 := by
    have hroot : α4 ^ 4 + α4 + 1 = 0 := by
      have h := (congrArg (Polynomial.eval₂ (algebraMap (ZMod 2) (BinaryField 4)) α4)
        hirr4.symm).trans (AdjoinRoot.eval₂_root (leastIrreducible 4))
      simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one] using h
    refine ⟨fun _ => rfl, fun j hj => ?_⟩
    have hj2 : j < 2 := by omega
    interval_cases j
    · change (α4 ^ 2 + α4) ^ 2 + (α4 ^ 2 + α4) = 1
      have h2 : (2 : BinaryField 4) = 0 := CharTwo.two_eq_zero
      have hsq : (α4 ^ 2 + α4) ^ 2 = α4 ^ 4 + α4 ^ 2 := by linear_combination (α4 ^ 2 * α4) * h2
      rw [hsq]
      calc α4 ^ 4 + α4 ^ 2 + (α4 ^ 2 + α4)
          = α4 ^ 4 + (α4 ^ 2 + α4 ^ 2) + α4 := by ring
        _ = (α4 ^ 4 + α4 + 1) + 1 := by
            rw [CharTwo.add_self_eq_zero, add_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = 1 := by rw [hroot, zero_add]
    · rfl
  exact ⟨hβ8, eval_cantorAdditiveFftMonomialB2 (w := 4) (by decide) _ hβ8 0 a8 u8⟩

/-- External strict-`module` client checks: coefficient extraction, encoding round-trip,
injectivity, and infinite-family Cantor tower basis existence (`exists_isCantorBasis_two_pow` and
`exists_isCantorBasis_of_le_two_pow`). -/
example (m : ℕ) (ω : BinaryField (2 ^ m)) (a : Fin (2 ^ 2 ^ m) → BinaryField (2 ^ m))
    (u : Fin (2 ^ 2 ^ m)) (c4 : Fin 4 → BinaryField 2) (x4 : BitString (4 * 2)) :
    let hw2 : (2 : ℕ) ≠ 0 := by decide
    let hwM : 2 ^ m ≠ 0 := (Nat.two_pow_pos m).ne'
    (polyOfBitsFin ![true, false, true]).coeff 2 = bitEquiv.symm true ∧
    (polyOfFieldVec c4).coeff 2 = c4 ⟨2, by decide⟩ ∧
    decodeFieldVec hw2 (encodeFieldVec hw2 c4) = c4 ∧
    encodeFieldVec hw2 (decodeFieldVec hw2 x4) = x4 ∧
    Function.Injective (subspacePoint (BinaryField.basis hw2) 0) ∧
    (∃ β : Fin 3 → BinaryField 4, IsCantorBasis β) ∧
    (∃ β : Fin (2 ^ m) → BinaryField (2 ^ m),
      IsCantorBasis β ∧
      decodeFieldVec hwM
        ((cantorAdditiveFftMonomialB2 hwM β ω).eval fullInterpretation (encodeFieldVec hwM a)) u =
        (polyOfFieldVec a).eval (subspacePoint β ω u)) := by
  intro hw2 hwM
  refine ⟨?_, ?_, decodeFieldVec_encodeFieldVec hw2 c4,
    encodeFieldVec_decodeFieldVec hw2 x4,
    subspacePoint_injective (BinaryField.basis hw2).linearIndependent 0,
    exists_isCantorBasis_of_le_two_pow (m := 2) (k := 3) (by decide), ?_⟩
  · simpa using coeff_polyOfBitsFin ![true, false, true] 2
  · simpa using coeff_polyOfFieldVec c4 2
  · obtain ⟨β, hβ⟩ := exists_isCantorBasis_two_pow m
    exact ⟨β, hβ, eval_cantorAdditiveFftMonomialB2 hwM β hβ ω a u⟩

end CslibFrontierTests.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT
