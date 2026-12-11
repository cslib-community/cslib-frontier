/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BSS.OrderedTree
import Mathlib.Tactic.NormNum

/-!
# Tests for algebraic computation trees, ordered trees, and BSS machines
-/

namespace CslibTests.BSS.AlgTree

open Cslib.BSS MvPolynomial

/-- Depth and evaluation of a depth-2 `AlgTree` over `ℚ` computing `(x₀ + x₁) * x₀`. -/
example :
    let T : AlgTree ℚ (Fin 2) (AlgArg ℚ (Fin 2)) :=
      .comp .add (.input 0) (.input 1) <|
        .comp .mul (.val 0) (.input 0) <|
          .leaf (.val 1)
    T.depth = 2 ∧ T.evalArg ![3, 4] = some 21 := by
  intro T
  refine ⟨rfl, ?_⟩
  simp only [T, AlgTree.evalArg, AlgTree.runFrom_comp_add, AlgTree.runFrom_comp_mul,
    AlgTree.runFrom_leaf, AlgArg.eval, List.getD_eq_getElem?_getD, Option.map_some]
  norm_num

/-- Generic-path rational extraction produces a rational representation for `(x₀ + x₁) * x₀`. -/
example :
    ∃ N D : MvPolynomial (Fin 2) ℚ,
      D ≠ 0 ∧ ((X 0 + X 1) * X 0 : MvPolynomial (Fin 2) ℚ) * D = N ∧
      Cslib.Circuits.Arithmetic.HasCircuit N 13 ∧ Cslib.Circuits.Arithmetic.HasCircuit D 13 := by
  let T : AlgTree ℚ (Fin 2) (AlgArg ℚ (Fin 2)) :=
    .comp .add (.input 0) (.input 1) <|
      .comp .mul (.val 0) (.input 0) <|
        .leaf (.val 1)
  refine T.exists_rational_repr_of_infinite fun x => ?_
  simp [T, AlgTree.evalArg, AlgTree.runFrom_comp_add, AlgTree.runFrom_comp_mul,
    AlgTree.runFrom_leaf, AlgArg.eval]

/-- A concrete uniform BSS machine that loads `x₀`, adds `1`, and halts unrolls soundly. -/
example :
    let M : BSSMachine ℚ :=
      { numWork := 2
        numIdx := 2
        prog := [.idxZero 1, .load 0 1, .constLoad 1 1, .arith .add 0 0 1, .halt 0] }
    M.run 5 ![3] = .halted 4 ∧
      (M.unroll 1 5).evalArg ![3] = some 4 ∧
      (M.unroll 1 5).depth ≤ 5 := by
  intro M
  have hrun : M.run 5 ![3] = .halted 4 := by
    dsimp [M, BSSMachine.run, BSSMachine.runFrom, BSSMachine.step, BSSMachine.initState,
      BSSInstr.exec]
    norm_num [Function.update]
  exact ⟨hrun, M.evalArg_unroll_of_halted hrun, M.depth_unroll_le 1 5⟩

end CslibTests.BSS.AlgTree

namespace CslibTests.BSS.OrderedTree

open Cslib.BSS MvPolynomial

/-- A concrete ordered computation tree branching on `0 < x₀`. -/
example :
    let T : OrdAlgTree ℚ (Fin 1) (AlgArg ℚ (Fin 1)) :=
      .branch .pos (.input 0) (.leaf (.const 1)) (.leaf (.const (-1)))
    T.evalArg ![2] = some 1 ∧ T.evalArg ![-3] = some (-1) := by
  intro T
  refine ⟨?_, ?_⟩
  · simp [T, AlgTree.evalArg, AlgTree.runFrom_branch, AlgTree.runFrom_leaf, AlgArg.eval]
  · simp [T, AlgTree.evalArg, AlgTree.runFrom_branch, AlgTree.runFrom_leaf, AlgArg.eval]
    norm_num

/-- Univariate positivity above `cauchyBound` on `X - 2 ∈ ℚ[X]`. -/
example :
    0 < (Polynomial.X - Polynomial.C (2 : ℚ)).eval
      (cauchyBound (Polynomial.X - Polynomial.C (2 : ℚ))) := by
  have hlc : 0 < (Polynomial.X - Polynomial.C (2 : ℚ)).leadingCoeff := by
    simp [Polynomial.leadingCoeff_X_sub_C]
  exact eval_pos_of_cauchyBound_le hlc le_rfl

/-- Univariate positivity within `posRadius` on `1 - X ∈ ℚ[X]`. -/
example :
    0 < (Polynomial.C (1 : ℚ) - Polynomial.X).eval
      (posRadius (Polynomial.C (1 : ℚ) - Polynomial.X)) := by
  have h0 : 0 < (Polynomial.C (1 : ℚ) - Polynomial.X).coeff 0 := by simp
  exact eval_pos_of_le_posRadius h0 (posRadius_pos h0) le_rfl

/-- Rational extraction on an `OrdAlgTree ℚ` computing `x₀ + 1`. -/
example :
    ∃ N D : MvPolynomial (Fin 1) ℚ,
      D ≠ 0 ∧ (X 0 + 1 : MvPolynomial (Fin 1) ℚ) * D = N ∧
      Cslib.Circuits.Arithmetic.HasCircuit N 8 ∧ Cslib.Circuits.Arithmetic.HasCircuit D 8 := by
  let T : OrdAlgTree ℚ (Fin 1) (AlgArg ℚ (Fin 1)) :=
    .comp .add (.input 0) (.const 1) (.leaf (.val 0))
  refine T.exists_rational_repr fun x => ?_
  simp [T, AlgTree.evalArg, AlgTree.runFrom_comp_add, AlgTree.runFrom_leaf, AlgArg.eval]

/-- Concrete 5-slot compilation of a halting equality-branching BSS machine into `OrdBSSMachine`. -/
example :
    let M : BSSMachine ℚ := { numWork := 1, numIdx := 1, prog := [.constLoad 0 2, .halt 0] }
    M.toOrdBSSMachine.run 10 (Fin.elim0 : Fin 0 → ℚ) = .halted 2 := by
  intro M
  refine M.toOrdBSSMachine_run_of_halted (fuel := 2) ?_
  dsimp [M, BSSMachine.run, BSSMachine.runFrom, BSSMachine.step, BSSMachine.initState,
    BSSInstr.exec]
  simp [Function.update]

end CslibTests.BSS.OrderedTree
