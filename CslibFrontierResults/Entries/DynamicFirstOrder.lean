/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.FirstOrder.Dynamic.UndirectedReachability

/-! # Undirected reachability under insertions and deletions of arcs -/

register_result "undirected-reachability-dynfo" where
  title := "Undirected reachability is in DynFO, without a built-in order"
  topic := "descriptive complexity"
  original := true
  sources := [
    { paper := PatnaikImmerman1997,
      theorem := "Theorem 4.1 and footnote 2",
      locator := "Section 4, pp. 7–9 (authors' copy dynfo.pdf, printed = PDF pp.)" },
    { paper := DattaEtAl2018,
      theorem := "Definition of DynFO",
      locator := "Section 3.1, pp. 7–9 (arXiv:1502.07467v3, printed = PDF pp.)" }
  ]
  theorems := [
    Cslib.Logic.FO.Dynamic.undirectedReach_mem_DynFO
  ]
  corollaries := [
    Cslib.Logic.FO.Dynamic.mem_undirectedReach_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI source check by dynfo-source-check (Claude Opus \
    5.6, 2027-01-02, commit 2c438f84d85d, \
    https://github.com/cslib-community/cslib-frontier/pull/26392#issuecomment-8312408483; not \
    human review) against PatnaikImmerman1997 pp. 1-19 (authors' copy, \
    https://people.cs.umass.edu/~immerman/pub/dynfo.pdf, SHA-256 897f39f5) and DattaEtAl2018 \
    pp. 1-13 and 16-33 (arXiv:1502.07467v3, SHA-256 2d407731). The published versions were not \
    compared."
  scope := "One dynamic program with first-order update formulas maintains, on every finite \
    universe, the set of all pairs of vertices that are connected when the direction of the arcs \
    is ignored. Input and auxiliary relations are empty at the start, there is no built-in order \
    or arithmetic, and the program has two auxiliary relations, of arity 2 and 4. DynFO is the \
    class of DattaEtAl2018, with a formula for the answer, which must be correct also before the \
    first change, and with relation symbols only. This is a variant of Theorem 4.1 of \
    PatnaikImmerman1997, with these differences. Their class has a built-in order and BIT, and \
    initial auxiliary relations that first-order formulas compute from the size of the universe. \
    For the case without an order, their footnote 2 orders the edges by time of insertion; here \
    the vertices are ordered by their first appearance in an inserted arc. Their input is an \
    undirected graph, and one request changes (a, b) and (b, a) together; here the input is any \
    binary relation, and one change inserts or deletes one arc. Their query is Boolean, for two \
    constants that requests can set; here it is binary. Their program stores a spanning forest \
    and the vertices on its paths, with separate rules for insertions and deletions; here the \
    program stores which pairs of vertices the forest connects without a given edge, with one \
    repair rule for both. The statement of the source is not derived here. DattaEtAl2018 (p. 4) \
    says that undirected reachability is in this class and credits the 1994 conference version \
    of PatnaikImmerman1997. Its Theorem 5, on directed graphs, implies the result with its \
    Proposition 4 and is not formalized."
