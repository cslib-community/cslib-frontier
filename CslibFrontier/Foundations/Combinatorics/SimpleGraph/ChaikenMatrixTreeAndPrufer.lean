/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.AllMinors
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.CayleyDegreeSeq
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.Prufer
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.Scoins
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.UndirectedForests

/-!
# Chaiken's All-Minors Matrix-Tree Theorem, Scoins's Formulas, and Prüfer's Bijection

Umbrella module re-exporting the strictly zero-`Real` and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`), all-`CommRing` formalization of multi-root
determinantal forest identities and constructive labelled-tree bijections:

* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.AllMinors`:
  `finsetComplMinor`, `IsRootedInForest`, `IsChaikenForest`, `chaikenInversions`, `chaikenSign`,
  `forestArcWeight`, `rootStepDist`, **Chaiken's (1982) all-minors weighted directed matrix-tree
  theorem** (`chaiken_all_minors_matrix_tree`), and its principal-minor
  (`chaiken_principal_minor_inForest`), single-cofactor (`chaiken_single_cofactor`), and two-root
  electrical transfer-minor (`chaiken_two_root_transfer_minor`) specializations.
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.UndirectedForests`
  — `IsSpanningRootedForest` and the undirected Kirchhoff–Chaiken weighted `W`-rooted
  spanning-forest minor theorem (`kirchhoff_chaiken_undirected_rootedForest`).
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.Scoins`:
  Cayley's `W`-rooted spanning-forest formula (`card_rootedInForests_complete`),
  `scoinsForestCount`, Scoins's (1962) `m ^ (n - 1) * n ^ (m - 1)` spanning-tree formula for
  `completeBipartiteGraph (Fin m) (Fin n)` (`scoins_card_spanningTrees_completeBipartite`), and its
  multi-root `W`-rooted forest generalization (`scoins_card_rootedForests_completeBipartite`).
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.Prufer`:
  Prüfer's (1918) computable decoder/encoder (`pruferDecodeEdges`, `pruferDecode`,
  `pruferEncodeList`, `pruferEncode`), equivalence (`pruferEquiv`), two-sided round-trips
  (`isTree_pruferDecode`, `pruferEncode_pruferDecode`, `pruferDecode_pruferEncode`), and exact
  degree-frequency law (`degree_pruferDecode`, `degree_eq_count_pruferEquiv_add_one`).
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.CayleyDegreeSeq`:
  Cayley's multinomial degree-sequence formula (`cayley_card_trees_with_degreeSeq`), exact
  realizability `iff` (`exists_tree_with_degreeSeq_iff`), and all-`CommRing` multivariate
  vertex-weight generating polynomial (`cayley_sum_prod_vertexWeight_trees`).

## References

* S. Chaiken, *A combinatorial proof of the all minors matrix tree theorem*, SIAM J. Alg. Disc.
  Meth. 3 (1982).
* S. Chaiken and D. J. Kleitman, *Matrix tree theorems*, J. Combin. Theory Ser. A 24 (1978).
* H. I. Scoins, *The number of trees with nodes of alternate parity*, Proc. Cambridge Philos. Soc.
  58 (1962).
* H. Prüfer, *Neuer Beweis eines Satzes über Permutationen*, Arch. Math. Phys. (3) 27 (1918).
* [A. Cayley, *A theorem on trees*][Cayley1889] (see also [Kirchhoff1847] and [Tutte1948]).
-/

assert_not_exists Real
assert_not_exists Complex
