/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuaternionicPencil
import Mathlib.Tactic.NormNum

/-! # Tests for Multivariate Quaternionic Pencils and Complex-Rank-Two Multiaffinity -/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.QuaternionicPencil

open Cslib.QuatMatrix Cslib.RealStable MvPolynomial
open scoped ComplexOrder

/-- Concrete `2 × 2` quaternionic pencil satisfies real stability, `IsTopX0 2`, `X₁`-degree `≤ 1`,
and evaluates `qdet(3 I₂ + diag(1, 0)) = 12`. -/
example :
    let u : Fin 2 → Quaternion ℝ := ![1, 0]
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) (Quaternion ℝ) := Fin.cons 1 ![quatOuter u u]
    let p := qdetMvPoly (0 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) H
    p.IsRealStable ∧ IsTopX0 2 p ∧ (mvLine p 0 0).Monic ∧ (mvLine p 0 0).natDegree = 2 ∧
      (∀ m ∈ p.support, m 1 ≤ 1) ∧ MvPolynomial.eval ![3, 1] p = 12 := by
  intro u H p
  let A : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
    Matrix.diagonal ![((4 : ℝ) : Quaternion ℝ), ((3 : ℝ) : Quaternion ℝ)]
  have hB₀ : IsQuatHerm (0 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) := by
    simpa using isQuatHerm_smul (0 : ℝ) (isQuatHerm_one 2)
  have hH : ∀ i : Fin 2, IsQuatHerm (H i) :=
    Fin.cases (isQuatHerm_one 2) (Fin.cases (isQuatHerm_quatOuter u) (fun i => Fin.elim0 i))
  have hPSD : ∀ i : Fin 2, (chiMat (H i)).PosSemidef := fun i => by
    fin_cases i
    · simpa [H, chiMat_one] using Matrix.PosSemidef.one (R := ℂ) (n := Fin (2 * 2))
    · simpa [H] using chiMat_quatOuter_posSemidef u
  have hPD : (∑ i : Fin 2, chiMat (H i)).PosDef := by
    rw [Fin.sum_univ_two]
    simpa [H, chiMat_one] using (Matrix.PosDef.one (R := ℂ) (n := Fin (2 * 2))).add_posSemidef
      (chiMat_quatOuter_posSemidef u)
  have hdiag : (0 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) + ∑ i : Fin 2,
      (![3, 1] : Fin 2 → ℝ) i • H i = A := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, H, A, quatOuter, u, Quaternion.ext_iff]; norm_num
  have hA : IsQuatHerm A := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [A, quatConjTrans]
  have hchi : chiMat A = Matrix.diagonal ![(4 : ℂ), 4, 3, 3] := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [A, chiMat, quatC1, quatC2, Complex.ext_iff]
  have hAPD : (chiMat A).PosDef :=
    hchi ▸ Matrix.posDef_diagonal_iff.mpr fun i => by fin_cases i <;> norm_num
  have hevq := hdiag ▸ eval_qdetMvPoly hB₀ hH ![3, 1]
  have hdet := qdet_sq_eq_det_of_alternating (stdSkew_mul_chiMat_alternating hA).1
    (stdSkew_mul_chiMat_alternating hA).2
  have hsq : MvPolynomial.eval ![3, 1] p ^ 2 = 12 ^ 2 := Complex.ofReal_injective (by
    rw [Complex.ofReal_pow, hevq, hdet, hchi, Matrix.det_diagonal]; simp [Fin.prod_univ_four]
    norm_num)
  have hpos : 0 < MvPolynomial.eval ![3, 1] p := by
    rw [← Complex.ofReal_re (MvPolynomial.eval ![3, 1] p), hevq]; exact qdet_pos_of_posDef hA hAPD
  have htop := isTopX0_qdetMvPoly_cons_one hB₀ (H := ![quatOuter u u])
    (Fin.cases (isQuatHerm_quatOuter u) (fun i => Fin.elim0 i))
  exact ⟨(isRealStable_qdetMvPoly hB₀ hH hPSD hPD).2.1, htop, (mvLine_zero_of_isTopX0 htop).1,
    (mvLine_zero_of_isTopX0 htop).2, qdetMvPoly_deg_le_one hB₀ hH 1 u rfl, by nlinarith⟩

/--
info: 'Cslib.QuatMatrix.map_qdetMvPoly_eq_qdet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.map_qdetMvPoly_eq_qdet

/--
info: 'Cslib.QuatMatrix.aeval_qdetMvPoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.aeval_qdetMvPoly

/--
info: 'Cslib.QuatMatrix.eval_qdetMvPoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.eval_qdetMvPoly

/--
info: 'Cslib.QuatMatrix.isRealStable_qdetMvPoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.isRealStable_qdetMvPoly

/--
info: 'Cslib.QuatMatrix.isTopX0_qdetMvPoly_cons_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.isTopX0_qdetMvPoly_cons_one

/--
info: 'Cslib.QuatMatrix.mvLine_zero_of_isTopX0' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.mvLine_zero_of_isTopX0

/--
info: 'Cslib.QuatMatrix.qdetMvPoly_deg_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.qdetMvPoly_deg_le_one

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.QuaternionicPencil
