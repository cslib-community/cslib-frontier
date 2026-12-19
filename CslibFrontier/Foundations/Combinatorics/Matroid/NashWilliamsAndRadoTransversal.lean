/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Matroid.NashWilliamsAndRadoTransversal.FrankIntersection
public import CslibFrontier.Foundations.Combinatorics.Matroid.NashWilliamsAndRadoTransversal.RadoTransversal
public import CslibFrontier.Foundations.Combinatorics.Matroid.NashWilliamsAndRadoTransversal.NashWilliamsGraphs

/-!
# Frank's Pure-`ℤ` Weighted Matroid Intersection Duality, Rado's Transversal Theorem,
and Nash-Williams's Spanning-Tree Packing and Exact Graph Arboricity Theorems

Strictly zero-`Real` (`assert_not_exists Real`), zero-LP matroid and finite-graph min–max duality
theorems over `ℕ`, `ℕ∞`, and `ℤ`, stated directly on Mathlib's `Matroid` and `SimpleGraph`.

This module re-exports three focused submodules:

* `NashWilliamsAndRadoTransversal.FrankIntersection`: `IsWeightOpt`, `IsCardWeightOpt`,
  `maxIndepWeight` (with `maxIndepWeight_le_iff`, `sum_le_maxIndepWeight`,
  `maxIndepWeight_eq_of_isWeightOpt`), and Frank's pure-`ℤ` weighted two-matroid intersection
  weight-splitting and strong min–max duality theorems (`frank_card_weighted_matroid_intersection`,
  `frank_weighted_matroid_intersection`, `frank_maxWeight_eq_min_optSum`) [Frank1981] [Edmonds1970]
  [Krogdahl1977] [Schrijver2003].
* `NashWilliamsAndRadoTransversal.RadoTransversal`: Rado–Ore defect matroid transversal min–max
  (`rado_partial_transversal_minmax`), Rado's matroid transversal `iff` (`rado_transversal_iff`),
  and pure-`ℤ` weighted Rado transversal potential duality (`rado_weighted_transversal_duality`)
  [Rado1942] [Ore1955] [Frank1981] [Schrijver2003].
* `NashWilliamsAndRadoTransversal.NashWilliamsGraphs`: `partitionCrossEdges`, `inducedEdgeFinset`,
  `graphArboricity`, simple-graph Nash-Williams–Tutte spanning-tree packing
  (`nash_williams_spanning_tree_packing_iff`, `tutte_nash_williams_of_two_mul_edgeCut_le`,
  `spanning_tree_packing_completeGraph_iff`), and Nash-Williams exact graph arboricity
  (`nash_williams_arboricity_iff`, `graphArboricity_le_iff`, `graphArboricity_completeGraph`,
  `graphArboricity_completeBipartiteGraph`, `graphArboricity_le_three_of_planar_density`)
  [NashWilliams1961] [Tutte1961] [Edmonds1965Lehman] [NashWilliams1964].

## References

(Publication metadata and DOIs are verified in `references.bib`; exact internal theorem numbers and
page locators inside paywalled primary PDFs have not been directly inspected and are marked
`unverified` in the results registry.)

* [J. Edmonds, *Lehman's Switching Game and a Theorem of Tutte and
  Nash-Williams*][Edmonds1965Lehman] (*J. Res. Nat. Bur. Standards Sect. B* 69B(1–2), 1965,
  pp. 73–77)
* [J. Edmonds, *Submodular Functions, Matroids, and Certain Polyhedra*][Edmonds1970]
* [A. Frank, *A Weighted Matroid Intersection Algorithm*][Frank1981] (*J. Algorithms* 2(4), 1981,
  pp. 328–336)
* [S. Krogdahl, *The Dependence Graph for Bases in Matroids*][Krogdahl1977] (*Discrete Math.*
  19(1), 1977, pp. 47–59)
* [C. St. J. A. Nash-Williams, *Edge-Disjoint Spanning Trees of Finite Graphs*][NashWilliams1961]
  (*J. London Math. Soc.* s1-36(1), 1961, pp. 445–450)
* [C. St. J. A. Nash-Williams, *Decomposition of Finite Graphs into Forests*][NashWilliams1964]
  (*J. London Math. Soc.* s1-39(1), 1964, p. 12)
* [Ø. Ore, *Graphs and Matching Theorems*][Ore1955] (*Duke Math. J.* 22, 1955, pp. 625–639)
* [R. Rado, *A Theorem on Independence Relations*][Rado1942] (*Quart. J. Math.* os-13(1), 1942,
  pp. 83–89)
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003]
* [W. T. Tutte, *On the Problem of Decomposing a Graph into n Connected Factors*][Tutte1961]
  (*J. London Math. Soc.* s1-36(1), 1961, pp. 221–230)
-/

assert_not_exists Real
assert_not_exists Complex
