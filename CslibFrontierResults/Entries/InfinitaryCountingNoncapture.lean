/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.CaiFurerImmerman

/-! # A polynomial-time query that infinitary counting logic does not define -/

register_result "infinitary-counting-logic-noncapture" where
  title := "A polynomial-time query on finite simple graphs outside C^k_∞ω for every k"
  topic := "descriptive complexity"
  original := true
  sources := [
    { paper := CaiFurerImmerman1992,
      theorem := "Corollary 7.1 and Remark 7.2",
      locator := "Section 7, p. 19 (authors' copy opt.pdf, printed = PDF pp.)" },
    { paper := AtseriasBulatovDawar2007,
      theorem := "Theorem 4",
      locator := "Section 3, p. 7 (author's copy abd-icalp07.pdf)" }
  ]
  theorems := [
    Cslib.Logic.FO.adjMatrixSolvableGraphs_mem_P_not_infinitaryCountingDefinable
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI source check by cfi-source-check (Claude Opus \
    5.6, 2027-01-02, commit 0adf59dbfab1, \
    https://github.com/cslib-community/cslib-frontier/pull/26306#issuecomment-8309075792; not \
    human review) against CaiFurerImmerman1992 pp. 6 and 15-20 (authors' copy, \
    https://people.cs.umass.edu/~immerman/pub/opt.pdf, SHA-256 8ec3a622) and \
    AtseriasBulatovDawar2007 pp. 1-12 (author's copy, \
    https://www.cl.cam.ac.uk/~ad260/papers/abd-icalp07.pdf, SHA-256 2e72373e). The published \
    versions were not compared."
  scope := "The query asks whether A x = 1 has a solution over the two-element field, where A is \
    the adjacency matrix of a finite simple graph and every right-hand side is one. The class is \
    closed under isomorphism, and its query language under the structure encoding encStructure is \
    in P on multi-tape Turing machines. For every k, no C^k_∞ω formula without free variables (k \
    variables in total, disjunctions over any index universe) holds in exactly the graphs of the \
    class among all finite simple graphs. The sources have other queries: Corollary 7.1 for \
    counting sentences with o(n) variables and a graph isomorphism problem, Remark 7.2 for \
    inductive logic with counting, and Theorem 4 for C^ω_∞ω and systems of equations in at most \
    three variables over a non-trivial finite Abelian group. The query here is a special case of \
    linear systems over the two-element field, with equations of unbounded length, and neither \
    source states the result for it. The proof uses a variant of the graphs of \
    CaiFurerImmerman1992, with one triangle for each base edge. Theorem 4 itself is not \
    formalized. The same class for a fixed-point logic with counting, with one sort of variables, \
    is in polynomial-time-query-outside-fixed-point-counting; Remark 7.2 is not claimed as \
    stated. The empty graph is in the class and the graph with one vertex is not."
