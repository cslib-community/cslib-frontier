/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BSS.AlgTree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Tests for field-polymorphic algebraic computation trees and BSS machines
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

example :
    (Cslib.Circuits.Arithmetic.permFamily ℚ).toFieldFuncFamily ∈ SumFP_BSS ℚ ∧
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      (Cslib.Circuits.Arithmetic.hcFamily (ZMod 2)).toFieldFuncFamily ∈ SumFP_BSS (ZMod 2) :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨permFamily_mem_SumFP_BSS ℚ, hcFamily_mem_SumFP_BSS (ZMod 2)⟩

end CslibTests.BSS.AlgTree
