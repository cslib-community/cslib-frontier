/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.HigherType.SecondOrderPoly

/-! # Tests for oracle length functions and second-order polynomials -/

namespace CslibFrontierTests.Computability.Complexity.HigherType.SecondOrderPoly

open Cslib.Complexity.HigherType Cslib.Complexity.HigherType.SecondOrderPoly

-- Oracle length of identity, zero, and doubling (`x ↦ 2 * x`).
example : oracleLength id 5 = 5 ∧ oracleLength (fun _ => 0) 5 = 0 := by
  simp

-- Concrete evaluation, type-0 substitution, and type-1 substitution on `F(n + 1) * n`.
example :
    let P : SecondOrderPoly := .mul (.apply (.add .var (.const 1))) .var
    let Q : SecondOrderPoly := .add (.apply .var) (.const 2)
    P.depth = 1 ∧
      P.eval (· * 3) 4 = 60 ∧
      (P.substVar (.const 2)).eval (· + 10) 99 = 26 ∧
      (P.substOracle Q).eval (· * 2) 3 = 30 ∧
      (P.substOracle Q).depth ≤ P.depth * Q.depth := by
  refine ⟨rfl, rfl, by simp, by simp, depth_substOracle_le _ _⟩

-- Embedding univariate `Polynomial ℕ` at depth 0 and collapsing bounded oracles.
example (n : ℕ) :
    let p : Polynomial ℕ := Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
    (fromPoly p).depth = 0 ∧ (fromPoly p).eval (fun m => 2 ^ m) n = n ^ 2 + 3 * n + 5 := by
  simp

-- Strict asymptotic oracle-depth hierarchy: no depth-`≤ 2` expression dominates `iterApply 3`.
example (P : SecondOrderPoly) (hP : P.depth ≤ 2) :
    ¬ ∀ F : ℕ → ℕ, Monotone F → ∀ n, (iterApply 3).eval F n ≤ P.eval F n := fun h =>
  not_dominated_iterApply_of_depth_le 2 P hP fun F hF => ⟨0, fun n _ => h F hF n⟩

/--
info: 'Cslib.Complexity.HigherType.oracleLength_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oracleLength_comp_le

/--
info: 'Cslib.Complexity.HigherType.SecondOrderPoly.eval_substOracle' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms eval_substOracle

/--
info: 'Cslib.Complexity.HigherType.SecondOrderPoly.exists_poly_of_depth_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_poly_of_depth_zero

/--
info: 'Cslib.Complexity.HigherType.SecondOrderPoly.not_dominated_iterApply_of_depth_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_dominated_iterApply_of_depth_le

end CslibFrontierTests.Computability.Complexity.HigherType.SecondOrderPoly
