/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.GraphPigeonholeDegree

/-! # Collected results: polynomial calculus degree lower bounds for the graph pigeonhole
principles with slack -/

register_result "polynomial-calculus-graph-pigeonhole-degree" where
  title := "Mikša–Nordström: polynomial calculus degree lower bound for the graph pigeonhole \
    principle and its onto version on boundary expanders with additive slack"
  topic := "proof complexity"
  sources := [
    { paper := MiksaNordstrom2024,
      theorem := "Theorem 5.4 (with Definition 4.8 and Theorem 4.11 for the slack)",
      locator := "J. ACM 71(6), Article 37, §5 Applications, printed pp. 37:36–37:37 (Theorem \
        5.4 and its proof sketch)" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.not_refutableInDegree_graphPigeonhole_dual,
    Cslib.Logic.PL.PC.not_refutableInDegree_graphOntoPigeonhole_dual,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphPigeonhole_dual,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphOntoPigeonhole_dual,
    Cslib.Logic.PL.PC.not_refutableInDegree_graphPigeonhole_pcr,
    Cslib.Logic.PL.PC.not_refutableInDegree_graphOntoPigeonhole_pcr
  ]
  corollaries := [
    Cslib.Logic.PL.PC.not_refutableInDegree_graphPigeonhole,
    Cslib.Logic.PL.PC.not_refutableInDegree_graphOntoPigeonhole,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphPigeonhole,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphOntoPigeonhole,
    Cslib.Logic.PL.PC.graphPigeonholeCluster_isCompatible,
    Cslib.Logic.PL.PC.graphPigeonholeCluster_isRespectful,
    Cslib.Logic.PL.PC.graphPigeonholeCluster_isSlackExpander,
    Cslib.Logic.PL.PC.graphPigeonholeCluster_one_notMem_ideal,
    Cslib.Logic.PL.CNF.not_satisfiable_graphOntoPigeonhole
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The author compared the \
    statement with the text of the J. ACM version of Theorem 5.4 and its proof sketch (the \
    sets V_v of the holes, the respectful assignment putting the pigeon u in the hole v, the \
    satisfiability of small subformulas by a matching with some pigeons in several holes), and \
    did not check the proof of Theorem 4.11 beyond the generalisation recorded in \
    expansion-pseudo-reduction-slack."
  scope := "DEVIATION FROM THE SOURCE: the degree bound is one degree weaker than Theorem 5.4's \
    (degree > c s / 2 - ξ); here K + 1 + ξ ≤ c s / 2 excludes degree K, so refutations have \
    degree ≥ ⌊c s / 2 - ξ⌋ and not >. It is the gap of expansion-pseudo-reduction-slack. The \
    formulas: PHP(G) (CNF.graphPigeonhole) and Onto-PHP(G) (CNF.graphOntoPigeonhole) of a \
    bipartite graph G : Fin m → Fin n → Bool between m pigeons and n holes, one variable for \
    each edge. ENCODING: the headline theorems take the clause polynomials in the source's \
    equation (2.2), where 1 means false (CNF.toDualBoolPolys), together with the Boolean axioms, \
    over any field; the statements for CNF.toBoolPolys (1 means true) are corollaries, from \
    which they follow by PC.refutableInDegree_toDualBoolPolys_iff (X v ↦ 1 - X v preserves \
    degrees). PROOF SYSTEM: the theorems are about the formal system of Definition 2.2 \
    (PC.IsProof), whereas the source works with multilinear polynomials from p. 37:8; a \
    multilinear refutation of degree d is a formal one of degree at most d + 1, so the measures \
    differ by at most one. PCR: the source remarks (p. 37:7) that the degree of refuting a CNF \
    formula is the same in PC and in PCR, so its Deg applies to both; the separate PCR \
    statements (twin variables, CNF.toPCRPolys) are this library's, with the same one-degree \
    gap. Hypotheses: every set J of at most s ≥ 1 pigeons has at least c |J| - ξ boundary \
    holes (holes with exactly one neighbour in J), ξ ≥ 0; every such J can be matched into the \
    holes by a map injective on J along edges; for Onto-PHP(G), no hole is isolated. The source \
    assumes |U| = n and |V| = n - 1 (which makes the formula unsatisfiable) and no isolated \
    vertex in V, and states one matching hypothesis; the graph sizes are not used here and \
    PHP(G) needs no isolated-hole hypothesis, so the statement covers the source's. The \
    source's matching is of U' into V, as here. Checked instance (an example in the module): \
    the 2^64 vertices of the hypercube as pigeons and its vertices other than 0 as holes (so \
    Onto-PHP is unsatisfiable, CNF.not_satisfiable_graphOntoPigeonhole); every pigeon has 63 \
    or 64 holes and two pigeons have at most two holes in common, so every set of at most 5 \
    pigeons has at least 54 boundary holes per pigeon and is matched by Hall's theorem, giving \
    no refutation of degree at most 64 over ZMod 2, a degree at which every clause of the \
    formula is available as an input. The size lower bound for these formulas is not stated \
    here."
