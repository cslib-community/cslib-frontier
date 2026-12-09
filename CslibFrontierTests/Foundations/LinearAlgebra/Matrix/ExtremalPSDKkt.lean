/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDKkt
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Log-Determinant Coercivity and KKT Optimality -/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.ExtremalPSDKkt

open _root_.Matrix Cslib.Matrix

example :
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![diagonal ![1, 2], diagonal ![3, 1]]
    objF Finset.univ B (diagonal ![2, 1]) = (Real.log 4 + Real.log 7) / 2 := by
  simp only [objF, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.diagonal_apply]
  norm_num

example : 0 < (diagonal ![(2 : ℝ), 3] * diagonal ![(1 : ℝ), 0]).trace :=
  trace_mul_pos_of_posDef
    (Matrix.posDef_diagonal_iff.mpr fun i => by fin_cases i <;> norm_num)
    (Matrix.posSemidef_diagonal_iff.mpr fun i => by fin_cases i <;> norm_num)
    fun h => by have := congrFun (congrFun h 0) 0; simp at this

/--
info: 'Cslib.Matrix.hermitian_spectral_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.hermitian_spectral_sq

/--
info: 'Cslib.Matrix.trace_mul_pos_of_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.trace_mul_pos_of_posDef

/--
info: 'Cslib.Matrix.objF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.objF

/--
info: 'Cslib.Matrix.continuousOn_objF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.continuousOn_objF

/--
info: 'Cslib.Matrix.isCompact_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.isCompact_sublevel

/--
info: 'Cslib.Matrix.kkt_stationarity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.kkt_stationarity

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.ExtremalPSDKkt
