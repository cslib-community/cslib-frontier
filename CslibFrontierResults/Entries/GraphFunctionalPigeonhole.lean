/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.GraphFunctionalPigeonhole

/-! # Collected results: polynomial calculus lower bounds for the functional pigeonhole principle
on expander graphs -/

register_result "polynomial-calculus-graph-functional-pigeonhole" where
  title := "Mikša–Nordström: polynomial calculus degree and size lower bounds for the functional \
    pigeonhole principle on bounded-left-degree boundary expanders"
  topic := "proof complexity"
  sources := [
    { paper := MiksaNordstrom2024,
      theorem := "Theorem 5.8; its proof applies Definition 4.9 (overlap) and Corollary 4.14 (the \
        degree criterion), and Theorem 2.3 for the size",
      locator := "J. ACM 71(6), Article 37, §5 Applications, printed pp. 37:38–37:39 (Theorem \
        5.8 and its proof); the construction of the clusters is equation (5.2); the formula \
        FPHP(G) is defined in §3.3 by the clauses (3.7a)–(3.7c), printed p. 37:16" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.not_refutableInDegree_graphFunctionalPigeonhole,
    Cslib.Logic.PL.PC.not_refutableInDegree_graphFunctionalPigeonhole_pcr,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphFunctionalPigeonhole,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphFunctionalPigeonhole_pcr,
    Cslib.Logic.PL.PC.exp_le_of_pc_refutableInSize_graphFunctionalPigeonhole,
    Cslib.Logic.PL.PC.exp_le_of_pcr_refutableInSize_graphFunctionalPigeonhole
  ]
  corollaries := [
    Cslib.Logic.PL.PC.graphFPHPCluster_isCompatible,
    Cslib.Logic.PL.PC.graphFPHPCluster_isRespectful,
    Cslib.Logic.PL.PC.graphFPHPCluster_isBoundaryExpander,
    Cslib.Logic.PL.CNF.not_satisfiable_graphFunctionalPigeonhole
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The author compared the \
    statements with the text of the J. ACM version of Theorem 5.8, its proof (the clusters (5.2), \
    the respectful assignment ρ_{u,v}, overlap at most d) and the remark before Theorem 5.9, and \
    did not check the proof of Corollary 4.14 beyond the generalisation recorded in \
    expansion-pseudo-reduction."
  scope := "DEVIATION FROM THE SOURCE: the degree bound is one degree weaker than Theorem 5.8's \
    (Corollary 4.14: every degree ≤ c s / (2 d) is excluded); here d (K + 1) ≤ c s / 2 \
    excludes degree K, so refutations have degree ≥ ⌊c s / (2 d)⌋ and not > c s / (2 d). It is \
    not a rounding of the same statement; it is the gap of expansion-pseudo-reduction, caused \
    by derivability on the cube working with degree K + 1, and is the same gap as the \
    library's d = 1 hypothesis. The size bounds are not affected (their constants are not \
    optimised). The formula FPHP(G) (CNF.graphFunctionalPigeonhole): a bipartite graph G : Fin \
    m → Fin n → Bool between m pigeons and n holes, one variable for each edge, the pigeon \
    clause of each pigeon over its neighbouring holes, the hole clauses of two distinct \
    pigeons sharing a neighbouring hole, and the functionality clauses of two distinct holes \
    of a pigeon. PC.RefutableInDegree and PC.size are taken for the clause polynomials \
    CNF.toBoolPolys together with the Boolean axioms (PC) or for CNF.toPCRPolys (PCR, twin \
    variables), over any field. Hypotheses: every pigeon has at most d ≥ 1 neighbours; every \
    set of at most s pigeons has at least c |J| unique-neighbour holes (the source's (s, \
    δ)-boundary expander, c = δ) with real s ≥ 1 and c. Degree: for every K with d (K + 1) ≤ c \
    s / 2 there is no refutation of degree at most K, so every refutation has degree at least \
    ⌊c s / (2 d)⌋ (see the deviation above). Size: if d D ≤ c s / 2, max d 2 + 2 ≤ D, 0 < m \
    and N bounds the number of edges, every PC refutation with the Boolean axioms has at least \
    exp((D - max d 2 - 2)² / (4 N)) monomials and every PCR refutation at least exp((D - max d \
    2 - 2)² / (8 N)) (PC.size, monomials counted per line), by the size-degree tradeoff \
    polynomial-calculus-size-degree. For d, c constant, s = γ n, N ≤ d m and m = O(n) this is \
    exp(Ω(n)), the source's second claim; with N = d m the bound is exp(Θ(s²/m)) in general, \
    so for m = n² it is only exp(O(1)). The source's Theorem 5.8 does not bound the number m \
    of pigeons separately: it divides by the number of variables through Theorem 2.3 and \
    applies the claim to graphs with n + 1 pigeons and n holes, so it uses m = O(n) \
    implicitly; this is an accepted reading here, with m kept explicit in the theorems. The \
    asymptotic form is not stated as a separate declaration. The source assumes constant left \
    degree and boundary expansion with n the number of holes; here s, c, d and m are free \
    parameters. The existence of such expanders is not part of Theorem 5.8."
