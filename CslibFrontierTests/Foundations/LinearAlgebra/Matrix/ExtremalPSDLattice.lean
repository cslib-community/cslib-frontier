/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDLattice
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases

/-! # Tests for Greedy Integer Lattice Basis and Cramer Bounds -/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.ExtremalPSDLattice

open _root_.Matrix Cslib.Matrix

example :
    let B₀ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 1]
    (((2 * 1 : ℝ) ^ (2 - 1)) • (B₀.map Int.cast * B₀.map Int.cast) -
      B₀.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  intro B₀
  have hPSD : (B₀.map (Int.cast : ℤ → ℝ)).PosSemidef := by
    have h : B₀.map (Int.cast : ℤ → ℝ) = Matrix.vecMulVec ![1, 1] ![1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₀, Matrix.vecMulVec]
    simpa [h] using Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), 1]
  simpa using posSemidef_le_pow_sq_of_int (d := 2) (K₁ := 1) hPSD fun i j => by
    fin_cases i <;> fin_cases j <;> decide

/--
info: 'Cslib.Matrix.sq_le_trace_smul_of_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.sq_le_trace_smul_of_posSemidef

/--
info: 'Cslib.Matrix.posSemidef_le_pow_sq_of_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.posSemidef_le_pow_sq_of_int

/--
info: 'Cslib.Matrix.xNormSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.xNormSq

/--
info: 'Cslib.Matrix.xNormSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.xNormSq_nonneg

/--
info: 'Cslib.Matrix.xNormSq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.xNormSq_pos

/--
info: 'Cslib.Matrix.sum_xNormSq_col_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.sum_xNormSq_col_eq

/--
info: 'Cslib.Matrix.gsetOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.gsetOf

/--
info: 'Cslib.Matrix.gset_span_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.gset_span_eq

/--
info: 'Cslib.Matrix.exists_greedy_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.exists_greedy_prefix

/--
info: 'Cslib.Matrix.sum_log_xNormSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.sum_log_xNormSq_nonneg

/--
info: 'Cslib.Matrix.cramer_xNormSq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.cramer_xNormSq_le

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.ExtremalPSDLattice
