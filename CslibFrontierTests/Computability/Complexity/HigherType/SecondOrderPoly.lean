/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.HigherType.SecondOrderPoly

/-! # Tests for oracle length functions and second-order polynomials -/

namespace CslibFrontierTests.Computability.Complexity.HigherType.SecondOrderPoly

open Cslib.Complexity.HigherType Cslib.Complexity.HigherType.SecondOrderPoly

-- Oracle length of identity, zero, and a `{0, 1}`-valued oracle.
example :
    oracleLength id 5 = 5 ∧
      oracleLength (fun _ => 0) 5 = 0 ∧
      oracleLength (fun x => x % 2) 5 ≤ 1 :=
  ⟨oracleLength_id 5, oracleLength_const_zero 5,
    oracleLength_le_one_of_le_one (fun x => Nat.le_of_lt_succ (Nat.mod_lt x (by decide))) 5⟩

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
    let P : SecondOrderPoly := .add (.apply .var) .var
    (fromPoly p).depth = 0 ∧
      (fromPoly p).eval (fun m => 2 ^ m) n = n ^ 2 + 3 * n + 5 ∧
      P.eval (fun m => m % 3) n ≤ (P.collapseConst 2).eval n := by
  refine ⟨by simp, by simp, ?_⟩
  exact SecondOrderPoly.eval_le_collapseConst _
    (fun m => Nat.le_of_lt_succ (Nat.mod_lt m (by decide))) n

-- Strict asymptotic oracle-depth hierarchy: no depth-`≤ 2` expression dominates `iterApply 3`.
example (P : SecondOrderPoly) (hP : P.depth ≤ 2) :
    ¬ ∀ F : ℕ → ℕ, Monotone F → ∀ n, (iterApply 3).eval F n ≤ P.eval F n := fun h =>
  not_dominated_iterApply_of_depth_le 2 P hP fun F hF => ⟨0, fun n _ => h F hF n⟩

-- Guard axiom-minimality: `eval_substOracle` is purely constructive (`[propext]` only).
/--
info: 'Cslib.Complexity.HigherType.SecondOrderPoly.eval_substOracle' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms eval_substOracle

end CslibFrontierTests.Computability.Complexity.HigherType.SecondOrderPoly
