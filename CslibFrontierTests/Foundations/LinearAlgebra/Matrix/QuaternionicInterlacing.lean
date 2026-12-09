/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuaternionicInterlacing
import Mathlib.Tactic.NormNum

/-! # Tests for Quaternionic Lower-Root Interlacing Bounds -/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.QuaternionicInterlacing

open Cslib.QuatMatrix Cslib.InterlacingFamilies Finset
open scoped BigOperators

/-- Concrete `D = 2, M = 8, ε = 1 / 4` witness producing a support realization whose smallest
quaternionic eigenvalue strictly exceeds `1 - 2√(1/4 · 3/4)`. -/
example :
    let prob : Fin 8 → Bool → ℝ := fun _ _ => 1 / 2
    let vec : Fin 8 → Bool → Fin 2 → Quaternion ℝ :=
      fun _ b => if b then ![⟨1 / 2, 0, 0, 0⟩, 0] else ![0, ⟨0, 0, 1 / 2, 0⟩]
    (∃ g : Fin 8 → Bool, (∀ i, 0 < prob i (g i)) ∧
      let A := ∑ i : Fin 8, quatOuter (vec i (g i)) (vec i (g i))
      ∀ (hA : IsQuatHerm A) (k : Fin (2 * 2)),
        1 - 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) < (hA.isHermitian).eigenvalues k) ∧
    (∃ g : Fin 8 → Bool, (∀ i, 0 < prob i (g i)) ∧
      minRoot (∑ f : Fin 8 → Bool, (∏ i : Fin 8, prob i (f i)) •
        qdetCharPoly (∑ i : Fin 8, quatOuter (vec i (f i)) (vec i (f i)))) ≤
      minRoot (qdetCharPoly (∑ i : Fin 8, quatOuter (vec i (g i)) (vec i (g i))))) := by
  intro prob vec
  have hsum : ∑ i : Fin 8, ∑ a : Bool, prob i a • chiMat (quatOuter (vec i a) (vec i a)) = 1 := by
    have hi (i : Fin 8) :
        ∑ a : Bool, prob i a • chiMat (quatOuter (vec i a) (vec i a)) = (1 / 8 : ℂ) • 1 := by
      simp only [Fintype.sum_bool, prob, vec, ↓reduceIte, Bool.false_eq_true]
      refine Matrix.ext fun r c => ?_
      fin_cases r <;> fin_cases c <;>
        simp [chiMat, quatC1, quatC2, quatOuter, Complex.ext_iff] <;> norm_num
    simp_rw [hi, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have htr (i : Fin 8) :
      ∑ a : Bool, prob i a * (∑ d : Fin 2, Quaternion.normSq (vec i a d)) ≤ (1 / 4 : ℝ) := by
    simp only [Fintype.sum_bool, prob, vec, ↓reduceIte, Bool.false_eq_true, Fin.sum_univ_two,
      Quaternion.normSq_def]
    norm_num
  exact ⟨exists_quaternionic_interlacing_lambda_min_gt (by decide : 0 < 2) prob
      (fun _ _ => by norm_num) (fun _ => by simp [prob]) vec (by norm_num) (by norm_num) hsum htr,
    exists_support_minRoot_ge (by decide : 0 < 2) prob (fun _ _ => by norm_num)
      (fun _ => by simp [prob]) vec⟩

/--
info: 'Cslib.QuatMatrix.exists_support_minRoot_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.exists_support_minRoot_ge

/--
info: 'Cslib.QuatMatrix.exists_quaternionic_interlacing_lambda_min_gt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.QuatMatrix.exists_quaternionic_interlacing_lambda_min_gt

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.QuaternionicInterlacing
