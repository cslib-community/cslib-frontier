/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.GraphOrderingDegree

/-! # Collected results: polynomial calculus degree lower bound for the graph ordering principle -/

register_result "polynomial-calculus-graph-ordering-principle-degree" where
  title := "Mikša–Nordström: polynomial calculus degree lower bound for the graph ordering \
    principle on boundary expanders"
  topic := "proof complexity"
  sources := [
    { paper := MiksaNordstrom2024,
      theorem := "Theorem 5.3 (with Definition 5.2, the formula (5.1), and Definition 4.9, \
        Theorem 4.11 and Corollary 4.14 for the overlap)",
      locator := "J. ACM 71(6), Article 37, §5 Applications, printed pp. 37:35–37:36 (Theorem \
        5.3 and its proof)" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.not_refutableInDegree_graphOrdering,
    Cslib.Logic.PL.PC.not_refutableInDegree_graphOrdering_pcr,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphOrdering,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphOrdering_pcr
  ]
  corollaries := [
    Cslib.Logic.PL.PC.graphOrderingCluster_isCompatible,
    Cslib.Logic.PL.PC.graphOrderingCluster_isRespectful,
    Cslib.Logic.PL.PC.graphOrderingCluster_isBoundaryExpander,
    Cslib.Logic.PL.CNF.not_satisfiable_graphOrdering
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The author compared the \
    statements with the text of the J. ACM version of Theorem 5.3, Definition 5.2, the formula \
    (5.1) and the proof of Theorem 5.3 (the sets V_v, the respectful assignments making a \
    neighbour minimal or u maximal, overlap 2), and with the remarks after it; the Galesi–Lauria \
    paper the theorem is credited to was not read, and the proof of Corollary 4.14 was not \
    checked beyond the generalisation recorded in expansion-pseudo-reduction."
  scope := "DEVIATION FROM THE SOURCE: the degree bound is one degree weaker than Theorem 5.3's \
    (degree > c s / 4, from Corollary 4.14 with overlap 2); here 2 (K + 1) ≤ c s / 2 excludes \
    degree K, so refutations have degree ≥ ⌊c s / 4⌋ and not > c s / 4. It is not a rounding of \
    the same statement; it is the gap of expansion-pseudo-reduction, caused by derivability on \
    the cube working with degree K + 1. The graph ordering principle GOP(G) \
    (CNF.graphOrdering) of an undirected graph G : SimpleGraph (Fin n): variables (u, v) read \
    'u < v'; transitivity clauses for pairwise distinct triples, asymmetry and totality clauses \
    for pairs, and for each vertex v the non-minimality clause over its neighbours (the source's \
    (5.1a)–(5.1d)). PC.RefutableInDegree is taken for the clause polynomials CNF.toBoolPolys \
    together with the Boolean axioms, over any field; the PCR statements (twin variables, \
    CNF.toPCRPolys) are an addition of this library, not in the source. Hypotheses: every set J \
    of at most s vertices has at least c |J| boundary vertices, the vertices outside J with \
    exactly one neighbour in J (vertexBoundary, the source's Definition 5.2 non-bipartite \
    boundary expander), with real s ≥ 1 and c. Conclusion: for every K with 2 (K + 1) ≤ c s / 2 \
    there is no refutation of degree at most K. The formula is unsatisfiable for n ≥ 1 \
    (CNF.not_satisfiable_graphOrdering). Not covered: the source's corollary that bounded-degree \
    boundary expanders give formulas with refutations of size polynomial in the number of \
    variables and degree Ω(√N) (optimality of the size–degree tradeoff, which needs the \
    polynomial-size refutations), the existence of the expanders, and the Galesi–Lauria version \
    with the weaker vertex expansion |N(J) \\ J| ≥ c |J| on 3-regular graphs."
