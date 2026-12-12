/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.ChvatalDegree
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.ChvatalErdos
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.CamionMoon
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.LandauScore
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.EdmondsGallai
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.PetersenMatching

/-!
# Bondy–Chvátal–Erdős Hamiltonian theory, Rédei–Landau tournaments, and Edmonds–Gallai

Umbrella module re-exporting the zero-`Real` formalization of three classical combinatorial
graph-theory pillars under `Cslib.Combinatorics.HamiltonianAndGallai`:

1. **Hamiltonian closure, degree sequences, and connectivity–independence criteria:**
   Bondy–Chvátal closure, Ore's and Dirac's theorems, Chvátal's exact degree-sequence theorem
   with extremal sharpness graphs, and the Chvátal–Erdős Hamiltonian cycle and path theorems on
   `Cslib.ForMathlib.SimpleGraph.IsVertexConnected`.
2. **Tournament parity, vertex-pancyclicity, and score sequences:**
   Berge's digraph-complement Hamiltonian-path parity theorem, Rédei's odd-Hamiltonian-path
   theorem, Camion's strong-connectivity characterization and Moon's vertex-pancyclicity theorem,
   and Landau's tournament score-sequence characterization.
3. **Edmonds–Gallai matching structure and Petersen's cubic matching theorem:**
   The canonical Gallai–Edmonds partition `(gallaiD, gallaiA, gallaiC)` with factor-critical
   odd components, maximum-matching structure, and Tutte–Berge barrier identity, bridges to
   `SimpleGraph.Subgraph` matchings and `SimpleGraph.ConnectedComponent`, Petersen's `≤ 2`-bridge
   and bridgeless cubic matching theorems, and Sylvester's `16`-vertex `3`-bridge sharpness graph.

## Submodule structure

* `BondyChvatal`: cyclic-equivalence Hamiltonian characterization, Ore–Bondy–Chvátal 2-opt
  edge-addition invariance, iterated Bondy–Chvátal closure, and Ore's and Dirac's theorems.
* `ChvatalDegree`: `sortedDegrees`, Chvátal's exact degree-sequence theorem, and the extremal
  non-Hamiltonian graph family `chvatalExtremalGraph`.
* `ChvatalErdos`: `HasHamiltonianPath` bridge to `SimpleGraph.Walk.IsHamiltonian`, and the
  Chvátal–Erdős Hamiltonian cycle and path theorems.
* `BergeRedei`: tournament and directed Hamiltonian path definitions, Berge's complement-parity
  theorem, and Rédei's odd-Hamiltonian-path theorem.
* `CamionMoon`: strong connectivity, directed cycles through vertices, and the combined
  Camion–Moon characterization of strongly connected tournaments.
* `LandauScore`: computable tournament out-scores, `Set.ncard` bridge, and Landau's
  majorization characterization of tournament score sequences.
* `MatchingCore`: computable `Finset`-based edge matchings, Gallai–Edmonds partition definitions,
  induced connected components, symmetric-difference component flipping, and vertex-deletion
  lifting lemmas.
* `EdmondsGallai`: Schrijver's stability-lemma proof of `edmonds_gallai_decomposition`
  ([Schrijver2003], Vol. A, §24.4b).
* `PetersenMatching`: bridges to `SimpleGraph.Subgraph.{IsMatching,IsPerfectMatching}` and
  `SimpleGraph.ConnectedComponent`, Petersen's `≤ 2`-bridge and bridgeless cubic matching
  theorems, and Sylvester's `3`-bridge cubic sharpness graph.

## Implementation notes

This umbrella file performs pure `public import` re-exports of the six leaf submodules above
(transitively covering all nine submodules) and asserts `assert_not_exists Real` across their
entire transitive import closure so downstream clients can import a single entry point with
identical declarations and signatures.

## References

* G. A. Dirac, *Some theorems on abstract graphs*, Proc. London Math. Soc. (3) **2** (1952),
  69–81.
* O. Ore, *Note on Hamilton circuits*, Amer. Math. Monthly **67** (1960), no. 1, 55.
* V. Chvátal, *On Hamilton's ideals*, J. Combin. Theory Ser. B **12** (1972), no. 2, 163–168.
* V. Chvátal and P. Erdős, *A note on Hamiltonian circuits*, Discrete Math. **2** (1972), no. 2,
  111–113.
* J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Math. **15** (1976), no. 2,
  111–135.
* L. Rédei, *Ein kombinatorischer Satz*, Acta Litt. Sci. Szeged **7** (1934), 39–43.
* C. Berge, *Graphs and Hypergraphs*, North-Holland, Amsterdam, 1973, Ch. 10, §2.
* P. Camion, *Chemins et circuits hamiltoniens des graphes complets*, C. R. Acad. Sci. Paris
  **249** (1959), 2151–2152.
* J. W. Moon, *On subtournaments of a tournament*, Canad. Math. Bull. **9** (1966), no. 3,
  297–301.
* H. G. Landau, *On dominance relations and the structure of animal societies: III. The condition
  for a score structure*, Bull. Math. Biophys. **15** (1953), 143–148.
* T. Gallai, *Kritische Graphen II*, Magyar Tud. Akad. Mat. Kutató Int. Közl. **8** (1963),
  373–395; *Maximale Systeme unabhängiger Kanten*, ibid. **9** (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. **17** (1965), 449–467.
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003], Vol. A,
  §24.4b (pp. 423–425).
* J. Petersen, *Die Theorie der regulären graphs*, Acta Math. **15** (1891), 193–220.
-/

assert_not_exists Real
