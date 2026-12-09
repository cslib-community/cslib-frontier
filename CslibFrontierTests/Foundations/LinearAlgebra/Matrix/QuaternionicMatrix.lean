/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuaternionicMatrix
import Mathlib.Tactic.NormNum

/-! # Tests for Symplectic Matrix Embedding and Quaternionic Determinant -/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.QuaternionicMatrix

open Cslib.QuatMatrix Cslib.InterlacingFamilies
open scoped ComplexOrder

/-- Concrete `2 × 2` quaternionic rank-`≤ 2` outer product `u u*` preserves Hermitianness,
symplectic multiplication, PSD-ness, exact trace `2 ∑ ‖u_i‖²`, and positive `qdet`. -/
example :
    let u : Fin 2 → Quaternion ℝ := ![⟨1, 1, 0, 0⟩, ⟨0, 0, 1, 1⟩]
    let A := 1 + quatOuter u u
    chiMat (A * A) = chiMat A * chiMat A ∧
      (chiMat (quatOuter u u)).PosSemidef ∧
      (chiMat (quatOuter u u)).trace = (8 : ℂ) ∧
      (qdet (chiMat A)).im = 0 ∧
      0 < (qdet (chiMat A)).re ∧
      (chiMat A - (-1 : ℂ) • 1).PosDef := by
  intro u A
  have hH : IsQuatHerm A := isQuatHerm_add (isQuatHerm_one 2) (isQuatHerm_quatOuter u)
  have hPD : (chiMat A).PosDef := by
    rw [chiMat_add, chiMat_one]
    exact (Matrix.PosDef.one (R := ℂ) (n := Fin (2 * 2))).add_posSemidef
      (chiMat_quatOuter_posSemidef u)
  have htr : (chiMat (quatOuter u u)).trace = (8 : ℂ) := by
    rw [chiMat_quatOuter_trace]
    have hsum : ∑ i : Fin 2, Quaternion.normSq (u i) = 4 := by
      rw [Fin.sum_univ_two]
      simp [u, Quaternion.normSq_def]; norm_num
    rw [hsum]; norm_num
  have hrr := (qdetCharPoly_spec hH).2.1
  have hm : 0 ≤ minRoot (qdetCharPoly A) := by
    have hmem : minRoot (qdetCharPoly A) ∈ (qdetCharPoly A).roots :=
      (mem_roots_minRoot_and_maxRoot hrr (by rw [(qdetCharPoly_spec hH).2.2.1]; decide)).1
    obtain ⟨i, hi⟩ := (qdetCharPoly_spec hH).2.2.2.1 _ hmem
    rw [hi]; exact le_of_lt (hPD.eigenvalues_pos i)
  refine ⟨chiMat_mul A A, chiMat_quatOuter_posSemidef u, htr,
    qdet_im_zero_of_isQuatHerm hH, qdet_pos_of_posDef hH hPD, ?_⟩
  simpa using posDef_chiMat_of_lt_minRoot hH (y := -1) (by linarith)

/-- `qdet (y I - χ(I)) = (y - 1)^D` at `D = 2`, `y = 3` equals `4`. -/
example :
    (((qdetCharPoly (1 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ))).eval 3 : ℝ) : ℂ) = 4 := by
  have h := (qdetCharPoly_spec (isQuatHerm_one 2)).2.2.2.2.2 3
  rw [h, chiMat_one]
  have hmat : ((3 : ℝ) : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) - 1 = (2 : ℂ) • 1 := by
    ext i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  rw [hmat, qdet_smul_one]; norm_num

/--
info: 'Cslib.QuatMatrix.chiMat_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.chiMat_mul

/--
info: 'Cslib.QuatMatrix.chiMat_conjTranspose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.chiMat_conjTranspose

/--
info: 'Cslib.QuatMatrix.chiMat_quatOuter_posSemidef' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.chiMat_quatOuter_posSemidef

/--
info: 'Cslib.QuatMatrix.chiMat_quatOuter_trace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.chiMat_quatOuter_trace

/--
info: 'Cslib.QuatMatrix.qdet_sq_eq_det_of_alternating' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.qdet_sq_eq_det_of_alternating

/--
info: 'Cslib.QuatMatrix.qdetCharPoly_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.qdetCharPoly_spec

/--
info: 'Cslib.QuatMatrix.qdet_im_zero_of_isQuatHerm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.qdet_im_zero_of_isQuatHerm

/--
info: 'Cslib.QuatMatrix.qdet_pos_of_posDef' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.qdet_pos_of_posDef

/--
info: 'Cslib.QuatMatrix.posDef_chiMat_of_lt_minRoot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.posDef_chiMat_of_lt_minRoot

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.QuaternionicMatrix
