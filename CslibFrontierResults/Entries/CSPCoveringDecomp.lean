/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Covering

/-!
# Collected results: covering morphisms, acyclic 1-consistency, and component decomposition
-/

register_result "fin-csp-covering-decomp" where
  title := "Covering morphisms, acyclic 1-consistency, and component decomposition for \
    multi-sorted finite-domain CSPs"
  topic := "complexity theory"
  original := true
  sources := [
    { paper := BartoKozik2012,
      theorem := "Section 2.2 Theorem 2.11 (Absorption Theorem) and Section 4 Theorem 4.1 \
        (Cyclic Term Theorem; background algebraic CSP foundations)",
      locator := "arXiv:1201.0557v3 / LMCS 8(1:07) 2012, Section 2.2 (pp. 8–12) and Section 4 \
        (pp. 19–25)" },
    { paper := BartoKrokhinWillard2017,
      theorem := "Section 4.4 Definition 39 and Theorem 41 (Taylor and WNU terms; background \
        algebraic CSP survey context)",
      locator := "Dagstuhl Follow-Ups 7, 2017, Section 4.4 (pp. 17–18)" }
  ]
  theorems := [
    Cslib.Complexity.FinCSP.MultiSortedCSP.isCovering_spec,
    Cslib.Complexity.FinCSP.MultiSortedCSP.acyclic_is1Consistent_spec,
    Cslib.Complexity.FinCSP.MultiSortedCSP.restrictVars_component_spec
  ]
  review := .recorded
  scope := "Independent formulation citing BartoKozik2012 and BartoKrokhinWillard2017 as \
    background algebraic CSP references. \
    Covers: (1) MultiSortedCSP.isCovering_spec — covering morphisms pull back solutions, \
    1-consistency, cycle-consistency, and polymorphisms of arbitrary arity K, push forward valid \
    constraint paths preserving pathRel, and push forward closed-path linkedness without requiring \
    WellFormed; \
    (2) MultiSortedCSP.acyclic_is1Consistent_spec — well-formed, locally nonempty, 1-consistent \
    instances with acyclic bipartite incidence graphs are satisfiable, globally 1-consistent, and \
    cycle-consistent (including numVars = 0, nullary constraints, repeated scope variables, and \
    multiple connected components); and \
    (3) MultiSortedCSP.restrictVars_component_spec — variable-partition restriction produces \
    well-formed covering subinstances with unique solution gluing and exact decomposition of \
    satisfiability, 1-consistency, cycle-consistency, arbitrary-arity polymorphisms, and \
    closed-path linkedness. \
    Does not cover linked-component contractions, algebraic reductions, or the full WNU dichotomy \
    algorithm."
