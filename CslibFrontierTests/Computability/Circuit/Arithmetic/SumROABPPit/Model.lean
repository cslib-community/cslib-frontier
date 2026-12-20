/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.ROABP

/-!
# Tests for the unknown-order ROABP model and PIT

Concrete tests for `UnknownOrderROABP`, `paddedIntervalProd`, `transpose`, `baseChange`,
`genericRank`, `IsSumUnknownOrderROABP`, `sumROABPClass`, `isROABP_to_unknownOrderROABP`, and the
`CslibFrontier.Computability.Circuit.Arithmetic.PIT.ROABP` quasi-polynomial-time PIT interface.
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

example : UnknownOrderROABPPIT ∈ Cslib.Complexity.QP encUnknownOrderROABP :=
  unknownOrderROABPPIT_mem_QP

example :
    (⟨2, 1, 2, sumVarsROABP⟩ : Σ n d w, UnknownOrderROABP ℚ n d w) ∉ UnknownOrderROABPPIT := by
  rw [mem_unknownOrderROABPPIT, sumVarsROABP_evalPoly]
  intro h
  have hv := congrArg (MvPolynomial.eval ![1, 0]) h
  simp at hv

example : IsROABP 2 1 sumVarsROABP.evalPoly :=
  isROABP_unknownOrderROABP_evalPoly sumVarsROABP (by decide) (by decide)

example :
    2 ≤ (encUnknownOrderROABP ⟨2, 1, 2, sumVarsROABP⟩).length ∧
      1 ≤ (encUnknownOrderROABP ⟨2, 1, 2, sumVarsROABP⟩).length ∧
      2 ≤ (encUnknownOrderROABP ⟨2, 1, 2, sumVarsROABP⟩).length ∧
      2 + 1 + 2 ≤ (encUnknownOrderROABP ⟨2, 1, 2, sumVarsROABP⟩).length :=
  ⟨numVars_le_length_encUnknownOrderROABP sumVarsROABP,
    degree_le_length_encUnknownOrderROABP sumVarsROABP,
    width_le_length_encUnknownOrderROABP sumVarsROABP,
    params_add_le_length_encUnknownOrderROABP sumVarsROABP⟩

example :
    let P : UnknownOrderROABP ℚ 2 1 2 :=
      { order := Equiv.swap 0 1
        leftVec := ![1, 0]
        rightVec := ![1, 0]
        layer := fun t =>
          if t = 0 then Matrix.of ![![Polynomial.X, -Polynomial.X], ![0, 0]]
          else Matrix.of ![![1, 0], ![1, 0]]
        layer_natDegree_le := fun t i j => by
          fin_cases t <;> fin_cases i <;> fin_cases j <;> simp }
    (⟨2, 1, 2, P⟩ : Σ n d w, UnknownOrderROABP ℚ n d w) ∈ UnknownOrderROABPPIT := by
  intro P
  rw [mem_unknownOrderROABPPIT, UnknownOrderROABP.evalPoly]
  have hprod : P.intervalProd 0 2 = P.intervalProd 0 1 * P.intervalProd 1 2 :=
    (P.intervalProd_mul (a := 0) (b := 1) (c := 2) (by omega) (by omega)).symm
  have h0 := P.intervalProd_singleton 0
  have h1 := P.intervalProd_singleton 1
  dsimp at h0 h1
  rw [hprod, h0, h1]
  simp [P, Fin.sum_univ_two, Matrix.mul_apply]

example :
    let P0c : UnknownOrderROABP ℚ 0 0 1 :=
      { order := Equiv.refl (Fin 0)
        leftVec := ![2]
        rightVec := ![1]
        layer := fun t => t.elim0
        layer_natDegree_le := fun t => t.elim0 }
    (⟨0, 0, 1, P0c⟩ : Σ n d w, UnknownOrderROABP ℚ n d w) ∉ UnknownOrderROABPPIT := by
  intro P0c
  rw [mem_unknownOrderROABPPIT, UnknownOrderROABP.evalPoly, P0c.intervalProd_empty le_rfl]
  intro h
  have hv := congrArg (MvPolynomial.eval Fin.elim0) h
  simp [P0c] at hv

example :
    let P00 : UnknownOrderROABP ℚ 0 0 0 :=
      { order := Equiv.refl (Fin 0)
        leftVec := Fin.elim0
        rightVec := Fin.elim0
        layer := fun t => t.elim0
        layer_natDegree_le := fun t => t.elim0 }
    (⟨0, 0, 0, P00⟩ : Σ n d w, UnknownOrderROABP ℚ n d w) ∈ UnknownOrderROABPPIT := by
  intro P00
  rw [mem_unknownOrderROABPPIT, UnknownOrderROABP.evalPoly]
  simp

example :
    let P1 : UnknownOrderROABP ℚ 1 1 1 :=
      { order := Equiv.refl (Fin 1)
        leftVec := ![1]
        rightVec := ![1]
        layer := fun _ => Matrix.of ![![Polynomial.X]]
        layer_natDegree_le := fun _ i j => by
          fin_cases i
          fin_cases j
          simp }
    IsROABP 1 1 P1.evalPoly ∧
      (⟨1, 1, 1, P1⟩ : Σ n d w, UnknownOrderROABP ℚ n d w) ∉ UnknownOrderROABPPIT := by
  intro P1
  refine ⟨isROABP_unknownOrderROABP_evalPoly P1 (by decide) (by decide), ?_⟩
  have h0 := P1.intervalProd_singleton 0
  dsimp at h0
  rw [mem_unknownOrderROABPPIT, UnknownOrderROABP.evalPoly, h0]
  intro h
  have hv := congrArg (MvPolynomial.eval ![1]) h
  simp [P1] at hv

end CslibFrontierTests.SumROABPPit.Model
