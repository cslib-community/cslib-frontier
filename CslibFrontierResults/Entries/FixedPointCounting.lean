/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.CaiFurerImmerman.FixedPointCounting
import CslibFrontier.Logics.FirstOrder.FiniteVariable.FixedPointCounting

/-!
# Collected results: what fixed-point logic with counting does not define
-/

register_result "polynomial-time-query-outside-fixed-point-counting" where
  title := "Fixed-point logic with counting, with one sort of variables, does not define every \
    polynomial-time query"
  topic := "descriptive complexity"
  original := true
  sources := [
    { paper := CaiFurerImmerman1992,
      theorem := "Corollary 7.1 and Remark 7.2",
      locator := "Section 7, p. 19 (authors' copy opt.pdf, printed = PDF pp.)" }
  ]
  theorems := [
    Cslib.Logic.FO.FPC.adjMatrixSolvableGraphs_mem_P_not_definable
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI source check by fpc-source-check (Claude Opus \
    5.6, 2027-01-02, commit 19626aa0d973, \
    https://github.com/cslib-community/cslib-frontier/pull/26388#issuecomment-8312278691; not \
    human review) against CaiFurerImmerman1992 pp. 1-9 and 19-20 (authors' copy, \
    https://people.cs.umass.edu/~immerman/pub/opt.pdf, SHA-256 8ec3a622) and \
    AtseriasBulatovDawar2007 pp. 1-4 and 7 (author's copy, \
    https://www.cl.cam.ac.uk/~ad260/papers/abd-icalp07.pdf, SHA-256 2e72373e). The published \
    versions were not compared."
  scope := "The query asks whether A x = 1 has a solution over the two-element field, where A is \
    the adjacency matrix of a finite simple graph and every right-hand side is one. The class is \
    closed under isomorphism, and its query language under the structure encoding encStructure is \
    in P on multi-tape Turing machines. No sentence of the library's fixed-point logic with \
    counting holds in exactly the graphs of the class among all nonempty finite simple graphs. The \
    empty graph is in the class; the undefinability does not depend on it. The logic has \
    inflationary fixed points of any arity and the quantifier 'at least i elements', for a number \
    variable i; one sort of variables ranges over the elements and the numbers 0, …, |V| with \
    their order. Remark 7.2 is about inductive logic with counting, where elements and numbers \
    have separate variables and fixed points are least fixed points; Corollary 7.1 is about \
    counting sentences with o(n) variables. Both have a graph isomorphism problem as the query. \
    AtseriasBulatovDawar2007 conclude from their Theorem 4 that fixed-point logic with counting \
    does not define the solvability of linear systems over a finite field (pp. 1-2 of the author's \
    copy). The query here is a special case, which their theorem does not cover. No translation \
    between the logic of Remark 7.2 and the one here is proved, so Remark 7.2 is not claimed as \
    stated. The two steps are in fixed-point-counting-in-infinitary-counting and \
    infinitary-counting-logic-noncapture."

register_result "fixed-point-counting-in-infinitary-counting" where
  title := "Fixed-point logic with counting, with one sort of variables, inside C^ω_∞ω"
  topic := "descriptive complexity"
  original := true
  sources := [
    { paper := GradelOtto1993,
      theorem := "Lemma 3.2 (Immerman), the inclusion",
      locator := "Section 3, p. 11 (authors' preprint GrOt-csl92.ps)" },
    { paper := Dawar2015,
      theorem := "Theorem 2.3",
      locator := "Section 2, p. 11" }
  ]
  theorems := [
    Cslib.Logic.FO.FPC.exists_infinitaryCountingFormula,
    Cslib.Logic.FO.BijPebbleWinsForever.holds_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI source check by fpc-source-check (Claude Opus \
    5.6, 2027-01-02, commit 19626aa0d973, \
    https://github.com/cslib-community/cslib-frontier/pull/26388#issuecomment-8312278691; not \
    human review) against GradelOtto1993 pp. 1-16 (authors' preprint GrOt-csl92.ps, SHA-256 \
    009cfb29) and Dawar2015 pp. 7-13 (copy with the journal's page numbers, SHA-256 36eb31b5). \
    The printed pages of GradelOtto1993 were not compared."
  scope := "For every formula φ of the library's fixed-point logic with counting over a \
    relational vocabulary, with free variables in a finite type that stand for elements, and \
    every k ≥ pebbleBound φ, one C^k_∞ω formula is equivalent to φ in all nonempty structures; \
    its disjunctions have index types in Type. On infinite structures the logic has no meaning in \
    the sources. The bound pebbleBound φ is the largest number of variables in scope at one place \
    of φ, number variables and all free variables included, and at least one. Positions from which \
    Duplicator wins the infinite bijective k-pebble game satisfy the same formulas with \
    pebbleBound at most k whose free variables are placed pebbles. The logic has inflationary \
    fixed points of any arity and the quantifier 'at least i elements', for a number variable i; \
    one sort of variables ranges over the elements and the numbers 0, …, |M| with their order, \
    and number variables are never free. The sources have two sorts of variables and counting \
    terms. GradelOtto1993 has the same range of numbers. In Dawar2015 the number variables range \
    over ℕ and each number quantifier is bounded by a term. No translation between these logics \
    and the one here is proved, so Lemma 3.2 and Theorem 2.3 are not claimed as stated. Lemma 3.2 \
    also says that the inclusion is strict; this is not proved. Evaluation in polynomial time is \
    not formalized."
