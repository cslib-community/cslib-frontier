/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.Submodular.DoubleGreedy
import CslibFrontier.Algorithms.Lean.Submodular.KnapsackGreedy
import Mathlib.Data.Rat.Defs
meta import CslibFrontier.Algorithms.Lean.Submodular.DoubleGreedy
meta import CslibFrontier.Algorithms.Lean.Submodular.KnapsackGreedy

/-!
# Boundary and Executable Checks for Double Greedy and Knapsack Submodular Maximization

Focused boundary witnesses exercising subtle model edges in a `module` client:
1. Empty ground list (`xs = []`) for deterministic Double Greedy, Khuller–Moss–Naor, and Sviridenko
   (output `∅` and zero queries of every kind).
2. Non-monotone directed-cut witness (`0 ↔ 1` of weight `2`, `1 → 2` of weight `3`) for
   `doubleGreedyDet` and `doubleGreedyDetQuery`, including exact `2n = 6` value-oracle queries and
   invariance under duplicate elements in `xs`.
3. Budget `B = 0` boundary for `knapsackGreedy` and `sviridenkoGreedy` (output `∅`, `0` value
   queries, `n` weight queries).
4. `|OPT| = 2` separation witness where `knapsackGreedy` achieves `12 / 20 < 1 - 1/e` while
   `sviridenkoGreedy` achieves `20`, with exact separate value- and weight-query counts and
   invariance under duplicate ground elements.
5. `|OPT| = 4` exact-boundary witness (`3 * marginalGain f S₀ e = f S₀`) testing the non-strict
   `≤` guard in Sviridenko's size-`3` seed marginal-gain filter.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SubmodularNonMonotoneKnapsack

open Cslib.Query Cslib.Algorithms.Lean.Submodular

/-! ## 1. Non-monotone Double Greedy checks -/

private def nonMonoCut (S : Finset (Fin 3)) : ℤ :=
  (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∉ S then 2 else 0) +
  (if (1 : Fin 3) ∈ S ∧ (0 : Fin 3) ∉ S then 2 else 0) +
  (if (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∉ S then 3 else 0)

private def cutOracle : {ι : Type} → ValueQuery (Fin 3) ℤ ι → ι :=
  ValueQuery.oracleOf nonMonoCut

/-! ## 2. Knapsack `|OPT| = 2` and `B = 0` instances over `ℚ` -/

private def sepVal : Fin 3 → ℚ
  | 0 => 2
  | 1 => 10
  | 2 => 10

private def sepWeight : Fin 3 → ℚ
  | 0 => 1
  | 1 => 10
  | 2 => 10

private def sepObj : Finset (Fin 3) → ℚ := modularSum sepVal

private def sepOracle : {ι : Type} → ValueWeightQuery (Fin 3) ℚ ι → ι :=
  SumQuery.combine (ValueQuery.oracleOf sepObj) (WeightQuery.oracleOf sepWeight)

/-! ## 3. Sviridenko `|OPT| = 4` tight gain-filter boundary (`3 * marginalGain = f S₀`) -/

private def boundaryVal : Fin 5 → ℚ
  | 4 => 5
  | _ => 2

private def boundaryWeight : Fin 5 → ℚ
  | 4 => 4
  | _ => 1

private def boundaryObj : Finset (Fin 5) → ℚ := modularSum boundaryVal

private def boundaryOracle : {ι : Type} → ValueWeightQuery (Fin 5) ℚ ι → ι :=
  SumQuery.combine (ValueQuery.oracleOf boundaryObj) (WeightQuery.oracleOf boundaryWeight)

section ExecutableBoundaryChecks
set_option linter.hashCommand false

-- Empty ground list: output `∅` and zero queries of every kind.
#guard doubleGreedyDet nonMonoCut ([] : List (Fin 3)) == ∅
#guard (doubleGreedyDetQuery (α := Fin 3) (β := ℤ) []).countQueries cutOracle == 0
#guard knapsackGreedy sepObj sepWeight 20 ([] : List (Fin 3)) == ∅
#guard (knapsackGreedyQuery (α := Fin 3) (β := ℚ) [] 20).countQueries sepOracle == 0
#guard sviridenkoGreedy sepObj sepWeight 20 ([] : List (Fin 3)) == ∅
#guard (sviridenkoGreedyQuery (α := Fin 3) (β := ℚ) [] 20).countQueries sepOracle == 0

-- Non-monotone Double Greedy witness (`f {1} = 5 > 0 = f {0, 1, 2}`): output `{0, 2}`,
-- exact `2n = 6` value queries, and invariance under duplicate elements in `xs`.
#guard doubleGreedyDet nonMonoCut [0, 1, 2] == ({0, 2} : Finset (Fin 3))
#guard (doubleGreedyDetQuery [0, 1, 2]).eval cutOracle == ({0, 2} : Finset (Fin 3))
#guard (doubleGreedyDetQuery [0, 1, 2]).countQueries cutOracle == 6
#guard (doubleGreedyDetQuery [0, 1, 0, 2, 1]).eval cutOracle == ({0, 2} : Finset (Fin 3))
#guard (doubleGreedyDetQuery [0, 1, 0, 2, 1]).countQueries cutOracle == 6

-- Zero budget (`B = 0`) with positive item weights: returns `∅`, `0` value queries, `3` weight
-- queries.
#guard knapsackGreedy sepObj sepWeight 0 [0, 1, 2] == ∅
#guard SumQuery.countInl sepOracle (knapsackGreedyQuery [0, 1, 2] 0) == 0
#guard SumQuery.countInr sepOracle (knapsackGreedyQuery [0, 1, 2] 0) == 3
#guard sviridenkoGreedy sepObj sepWeight 0 [0, 1, 2] == ∅
#guard SumQuery.countInl sepOracle (sviridenkoGreedyQuery [0, 1, 2] 0) == 0
#guard SumQuery.countInr sepOracle (sviridenkoGreedyQuery [0, 1, 2] 0) == 3

-- `|OPT| = 2` separation: KMN gets `{0, 1}` (val 12), Sviridenko gets `{1, 2}` (val 20);
-- exact separate value/weight query counts and invariance under duplicates in `xs`.
#guard knapsackGreedy sepObj sepWeight 20 [0, 1, 2] == ({0, 1} : Finset (Fin 3))
#guard (knapsackGreedyQuery [0, 1, 2] 20).eval sepOracle == ({0, 1} : Finset (Fin 3))
#guard SumQuery.countInl sepOracle (knapsackGreedyQuery [0, 1, 2] 20) == 10
#guard SumQuery.countInr sepOracle (knapsackGreedyQuery [0, 1, 2] 20) == 3
#guard (knapsackGreedyQuery [0, 1, 0, 2, 1, 2] 20).eval sepOracle == ({0, 1} : Finset (Fin 3))
#guard SumQuery.countInl sepOracle (knapsackGreedyQuery [0, 1, 0, 2, 1, 2] 20) == 10
#guard SumQuery.countInr sepOracle (knapsackGreedyQuery [0, 1, 0, 2, 1, 2] 20) == 3

#guard sviridenkoGreedy sepObj sepWeight 20 [0, 1, 2] == ({1, 2} : Finset (Fin 3))
#guard (sviridenkoGreedyQuery [0, 1, 2] 20).eval sepOracle == ({1, 2} : Finset (Fin 3))
#guard SumQuery.countInr sepOracle (sviridenkoGreedyQuery [0, 1, 2] 20) == 3
#guard (sviridenkoGreedyQuery [0, 1, 0, 2, 1, 2] 20).eval sepOracle == ({1, 2} : Finset (Fin 3))
#guard SumQuery.countInr sepOracle (sviridenkoGreedyQuery [0, 1, 0, 2, 1, 2] 20) == 3
#guard SumQuery.countInl sepOracle (sviridenkoGreedyQuery [0, 1, 2] 20) ==
  SumQuery.countInl sepOracle (sviridenkoGreedyQuery [0, 1, 0, 2, 1, 2] 20)

-- `|OPT| = 4` tight boundary for Sviridenko's size-3 seed filter: for `S₀ = {0, 1, 2}`,
-- `f S₀ = 6` and `3 * marginalGain f S₀ 3 = 3 * 2 = 6 ≤ 6` holds with equality, so element `3`
-- is retained and `sviridenkoGreedy` recovers the unique optimum `{0, 1, 2, 3}` (value `8`).
#guard sviridenkoGreedy boundaryObj boundaryWeight 4 [0, 1, 2, 3, 4] ==
  ({0, 1, 2, 3} : Finset (Fin 5))
#guard (sviridenkoGreedyQuery [0, 1, 2, 3, 4] 4).eval boundaryOracle ==
  ({0, 1, 2, 3} : Finset (Fin 5))
#guard SumQuery.countInr boundaryOracle (sviridenkoGreedyQuery [0, 1, 2, 3, 4] 4) == 5

end ExecutableBoundaryChecks

end CslibFrontierTests.SubmodularNonMonotoneKnapsack
