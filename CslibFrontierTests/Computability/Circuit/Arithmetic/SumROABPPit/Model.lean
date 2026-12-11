/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model

/-!
# Tests for the unknown-order ROABP model

Concrete tests for `UnknownOrderROABP`, `paddedIntervalProd`, `transpose`, `baseChange`,
`genericRank`, `IsSumUnknownOrderROABP`, `sumROABPClass`, and `isROABP_to_unknownOrderROABP`.
-/

public section

namespace CslibFrontierTests.SumROABPPit.Model

open Cslib.Circuits.Arithmetic Cslib.Circuits.Arithmetic.SumROABPPit MvPolynomial

/-- A concrete width-2, degree-1 unknown-order ROABP reading `X 1` then `X 0`, computing
`X 1 + X 0`. -/
noncomputable def sumVarsROABP : UnknownOrderROABP ℚ 2 1 2 where
  order := Equiv.swap 0 1
  leftVec := ![1, 0]
  rightVec := ![0, 1]
  layer _ := Matrix.of ![![1, Polynomial.X], ![0, 1]]
  layer_natDegree_le _ i j := by
    fin_cases i <;> fin_cases j <;> simp

theorem sumVarsROABP_evalPoly :
    sumVarsROABP.evalPoly = (X 1 + X 0 : MvPolynomial (Fin 2) ℚ) := by
  have hprod : sumVarsROABP.intervalProd 0 2 =
      sumVarsROABP.intervalProd 0 1 * sumVarsROABP.intervalProd 1 2 :=
    (sumVarsROABP.intervalProd_mul (a := 0) (b := 1) (c := 2) (by omega) (by omega)).symm
  have h0 := sumVarsROABP.intervalProd_singleton 0
  have h1 := sumVarsROABP.intervalProd_singleton 1
  dsimp at h0 h1
  rw [UnknownOrderROABP.evalPoly, hprod, h0, h1]
  simp [sumVarsROABP, Fin.sum_univ_two, Matrix.mul_apply, add_comm]

theorem sumVarsROABP_padded_offdiag :
    sumVarsROABP.paddedIntervalProd 0 3 0 1 = 0 := by
  rw [sumVarsROABP.paddedIntervalProd_full_apply]; simp

theorem sumVarsROABP_transpose_evalPoly :
    sumVarsROABP.transpose.evalPoly = (X 1 + X 0 : MvPolynomial (Fin 2) ℚ) := by
  have htr : sumVarsROABP.transpose.intervalProd 0 2 =
      (sumVarsROABP.intervalProd 0 2).transpose :=
    sumVarsROABP.intervalProd_transpose (a := 0) (b := 2) (by omega) le_rfl
  rw [UnknownOrderROABP.evalPoly, htr]
  simp only [UnknownOrderROABP.transpose, Matrix.transpose_apply]
  rw [← sumVarsROABP_evalPoly, UnknownOrderROABP.evalPoly]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sumVarsROABP_baseChange :
    (sumVarsROABP.baseChange (E := ℚ)).evalPoly = (X 1 + X 0 : MvPolynomial (Fin 2) ℚ) := by
  rw [UnknownOrderROABP.evalPoly_baseChange, sumVarsROABP_evalPoly, map_add, map_X, map_X]

theorem sumVarsROABP_mem_class :
    (X 1 + X 0 : MvPolynomial (Fin 2) ℚ) ∈ sumROABPClass ℚ 2 1 1 2 1 := by
  refine ⟨⟨fun _ => sumVarsROABP, by simp [sumVarsROABP_evalPoly]⟩, ?_⟩
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))

theorem isROABP_X0_to_unknownOrder :
    ∃ P : UnknownOrderROABP ℚ 2 1 1, P.evalPoly = (X 0 : MvPolynomial (Fin 2) ℚ) := by
  refine isROABP_to_unknownOrderROABP ⟨[0], fun _ => Matrix.of fun _ _ => Polynomial.X, 0, 0,
    by decide, fun _ _ _ => by simp, ?_⟩
  simp [roabpProd]

example : genericRank (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ)) = 2 := by
  simp [genericRank, Matrix.rank_one]

end CslibFrontierTests.SumROABPPit.Model
