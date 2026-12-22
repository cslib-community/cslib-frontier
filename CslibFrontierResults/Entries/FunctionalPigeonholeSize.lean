/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.FunctionalPigeonholeSize

/-! # Collected results: exponential polynomial calculus size bounds for the functional
pigeonhole principle -/

register_result "polynomial-calculus-functional-pigeonhole-cnf-size" where
  title := "Mikša–Nordström: polynomial calculus (resolution) refutations of the functional \
    pigeonhole principle FPHP^{n+1}_n have exponential size"
  topic := "proof complexity"
  sources := [
    { paper := MiksaNordstrom2024,
      theorem := "Theorem 5.9 and the restriction paragraph that precedes it (with Theorem 5.8, \
        registered as polynomial-calculus-graph-functional-pigeonhole)",
      locator := "J. ACM 71(6), Article 37, §5 Applications, printed p. 37:39 (the paragraph \
        after the proof of Theorem 5.8, which restricts FPHP^{n+1}_n to FPHP(G), and the \
        statement of Theorem 5.9)" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.exp_le_of_pc_refutableInSize_functionalPigeonhole_succ,
    Cslib.Logic.PL.PC.exp_le_of_pcr_refutableInSize_functionalPigeonhole_succ
  ]
  corollaries := [
    Cslib.Logic.PL.PC.exp_le_of_pc_refutableInSize_functionalPigeonhole,
    Cslib.Logic.PL.PC.exp_le_of_pcr_refutableInSize_functionalPigeonhole
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The author compared the \
    statements with Theorem 5.9 and the restriction argument before it (set x_{u,v} to false for \
    the non-edges of an expander, so that FPHP^{n+1}_n ↾ ρ_G = FPHP(G), and restrictions do not \
    increase refutation size)."
  scope := "The standard CNF encoding of the functional pigeonhole principle \
    CNF.functionalPigeonhole (n + 1) n (pigeon clauses, hole clauses and functionality \
    clauses), as the polynomials CNF.toBoolPolys together with the Boolean axioms (PC) or \
    CNF.toPCRPolys (PCR, twin variables) over any field; PC.RefutableInSize counts monomials \
    over all lines. For n ≥ 2^53 every PC refutation has at least exp(n / 2^106) monomials and \
    every PCR refutation at least exp(n / 2^107), so the size is exp(Ω(n)) as in the source; \
    the constants are those of the proof here, not optimised. The proof follows the source: \
    the left-degree-3 boundary expander on n + 1 pigeons and n holes of \
    exists_threeXOR_boundaryExpander (s = ⌊n / 2^44⌋, c = 1/2, from the 3-XOR separation file, \
    not a new construction), the substitution of 0 for the variable of each non-edge (and, \
    with twin variables, 1 for the false literal), which sends every input of FPHP^{n+1}_n to \
    0 or to an input of FPHP(G) without increasing the number of monomials of a line, and the \
    size bound of polynomial-calculus-graph-functional-pigeonhole for FPHP(G), which has at \
    most 3(n + 1) variables. The two corollaries are quantitative restriction lemmas, not \
    statements of the source: for any bipartite graph with left degree at most d and the \
    expansion hypothesis of Theorem 5.8, with d D ≤ c s / 2, max d 2 + 2 ≤ D, 0 < m and N \
    bounding the number of edges, they bound the size of every refutation of the complete \
    FPHP^m_n for arbitrary m and n; Theorem 5.9 itself is the case of n + 1 pigeons and n \
    holes. The substitution lemmas they use (support of a substitution, refutations through a \
    substitution, and the size–degree consequence) are in the modules of the size–degree \
    tradeoff and are not registered here. The existence of the expanders is the source's \
    citation of [26] (Hoory–Linial–Wigderson); here it is the probabilistic argument of the \
    existing 3-XOR file, with its own constants."
