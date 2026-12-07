/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Concentration

/-!
# Tests for strong support concentration and equal-rank Markov lemma

Concrete checks for `IsStronglyConcentratedMat`, `applyDualMat`, `rank_list_prod_eq_of_adjacent`,
`isStronglyConcentrated_invertible_prod`, `shiftFreeze`, `shiftedFrozenInterval`, and `shiftROABP`.
-/

public section

namespace CslibFrontierTests.SumROABPPit.Concentration

open scoped Polynomial
open Cslib.Circuits.Arithmetic Cslib.Circuits.Arithmetic.SumROABPPit MvPolynomial

example : IsStronglyConcentratedMat 0 (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ)) := by
  intro m
  by_cases hm : m = 0
  · subst hm; exact Submodule.subset_span ⟨0, by simp, rfl⟩
  · have hz : matCoeff (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ)) m = 0 := by
      ext i j; simp only [matCoeff, Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
      split_ifs
      · rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]; simp [Ne.symm hm]
      · simp
    rw [hz]; exact Submodule.zero_mem _

private def topLeft : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ where
  toFun M := M 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

example : (applyDualMat topLeft (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ))).coeff 0 =
    1 := by
  rw [coeff_applyDualMat]
  change (matCoeff (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ)) 0) 0 0 = 1
  simp only [matCoeff, Matrix.map_apply, Matrix.one_apply, ↓reduceIte]
  rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]; simp

example : ([1, 1] : List (Matrix (Fin 2) (Fin 2) ℚ)).prod.rank = 2 := by
  have h := rank_list_prod_eq_of_adjacent (K := ℚ) (w := 2) (r := 2) [1, 1] (by simp)
    (fun A hA => by rcases List.mem_cons.1 hA with rfl | hA' <;> simp_all [Matrix.rank_one])
    (fun j hj => by
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; simp [Matrix.rank_one])
  exact h.1

example : IsStronglyConcentratedMat 1
    ((Matrix.of ![![(1 : ℚ), 0]]).map (C : ℚ → MvPolynomial (Fin 2) ℚ) *
      taggedProd [(0, Matrix.of ![![(1 : ℚ[X]), Polynomial.X], ![0, 1]])]) := by
  refine isStronglyConcentrated_invertible_prod (D := 1) (w := 2)
    (Matrix.of ![![1, 0]]) [(0, Matrix.of ![![1, Polynomial.X], ![0, 1]])] (by simp) ?_
  intro p hp
  rw [List.mem_singleton] at hp; subst hp
  have h1 : (Matrix.of ![![(1 : ℚ[X]), Polynomial.X], ![0, 1]]).map (Polynomial.eval 0) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h1]; exact isUnit_one

/-- Concrete width-2, degree-1 unknown-order ROABP used for shift-freeze tests. -/
noncomputable def simpleROABP : UnknownOrderROABP ℚ 2 1 2 where
  order := Equiv.refl _
  leftVec := ![1, 0]
  rightVec := ![0, 1]
  layer _ := Matrix.of ![![1, Polynomial.X], ![0, 1]]
  layer_natDegree_le _ i j := by fin_cases i <;> fin_cases j <;> simp

example : shiftedFrozenInterval simpleROABP 0 ∅ 0 2 = simpleROABP.intervalProd 0 2 :=
  shiftedFrozenInterval_zero_empty simpleROABP 0 2

example (a : Fin 2 → ℚ) :
    (shiftROABP simpleROABP a).evalPoly = shiftFreeze a ∅ simpleROABP.evalPoly :=
  evalPoly_shiftROABP simpleROABP a

end CslibFrontierTests.SumROABPPit.Concentration
