/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Model
public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.FredmanSort
public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Zaslavsky
public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.ThreeSum
public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Convolution
public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.KSum

/-!
# Deterministic Linear Decision Trees for Real 3SUM, Convolution-3SUM, and `k`-SUM

Umbrella module re-exporting deterministic linear decision tree upper bounds over `ℝ` (and
unrestricted `ℤ` via `ℤ ↪ ℝ`) for the headline 3SUM, Convolution-3SUM, and `k`-SUM algorithms in
CSLib's query-complexity monad `Cslib.FreeM` (`Cslib.Algorithms.Lean.Query.FreeM`), built on
polymorphic query/permutation helpers over ordered abelian groups and hyperplane-arrangement
counting bounds over ordered fields:

* `CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Model`: arity-certified ternary
  linear sign queries (`LinearQuery`, `LinearSignQuery`, `honestLinearOracle`, `weakenLinear`).
* `CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.FredmanSort`: pure-`ℕ`
  dyadic-midpoint Fredman sorting (`lexLt`, `lexRankPerm`, `fredmanSort`, `eval_fredmanSort`,
  `countQueries_fredmanSort_le`) matching [Fredman1976Sort].
* `CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Zaslavsky`: Zaslavsky ternary
  hyperplane-arrangement deletion–contraction bound (`signPattern`, `ternarySignPatterns`,
  `zaslavskyCount`, `card_ternarySignPatterns_le`, `realizableLexPerms`,
  `card_realizableLexPerms_le`, `countQueries_fredmanSort_realizable_le`) after [Zaslavsky1975]
  and [Buck1943].
* `CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.ThreeSum`: deterministic
  4-linear decision trees for 3-set and distinct-position Real/Integer 3SUM
  (`realThreeSetSum4Linear`, `realThreeSum4Linear`) in `≤ 24 n^{3/2} √(log₂ (n + 2))` queries
  ([GronlundPettie2018]).
* `CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Convolution`: deterministic
  4-linear decision trees for 3-array and one-array Real/Integer Convolution-3SUM
  (`realThreeArrayConv3Sum4Linear`, `realConv3Sum4Linear`) in `≤ 20 n^{3/2} √(log₂ (n + 2))`
  queries ([GronlundPettie2018]).
* `CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.KSum`: deterministic `k`-linear
  decision tree for even `k`-SUM (`realEvenKSum`, achieving `O_k(n^{k/2})` queries for
  `k = 2r ≥ 4`) and `(2k - 2)`-linear decision tree for odd `k`-SUM (`realOddKSum`, achieving
  `O_k(n^{k/2} √(log₂ (n + 2)))` queries for `k = 2r + 1 ≥ 3`) ([GronlundPettie2018]).

## Implementation notes

Internal algorithmic infrastructure — pure mergesort with Tie-Cycle Monotonicity, ternary/filtered
binary search (`SortSearch`), the Grønlund–Pettie block-difference staircase search engine
(`Staircase`), and discrete-to-real block-size bounds (`Bounds`) — lives in sibling helper modules
imported privately by `ThreeSum`, `Convolution`, and `KSum`, keeping this umbrella module's public
surface focused on the query model, Fredman sorting, Zaslavsky arrangement bounds, and headline
3SUM / Convolution-3SUM / `k`-SUM decision trees.

## References

* [Michael L. Fredman, *How good is the information theory bound in sorting?*][Fredman1976Sort]
  (distinct from `[Fredman1976]` on all-pairs shortest paths).
* [Thomas Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*][Zaslavsky1975] (cf. [R. C. Buck, *Partition of space*][Buck1943]).
* [Allan Grønlund and Seth Pettie,
  *Threesomes, degenerates, and love triangles*][GronlundPettie2018]
  (linear decision tree bounds for 3SUM, Convolution-3SUM, and `k`-SUM).
-/
