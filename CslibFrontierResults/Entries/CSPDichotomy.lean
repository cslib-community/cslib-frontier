/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Dichotomy

/-!
# Collected results: Bulatov–Zhuk finite-domain CSP dichotomy
-/

register_result "fin-csp-bulatov-zhuk-dichotomy" where
  title := "Bulatov–Zhuk finite-domain CSP dichotomy"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.FinCSP.exactCSPSAT_dichotomy_of_finite,
    Cslib.Complexity.FinCSP.exactCSPSAT_mem_P_or_npComplete
  ]
  review := .recorded
  scope := "Independent assembly of the finite-domain CSP dichotomy combining the native \
    polynomial-time Zhuk tractability arm (ZhukSolver.exactCSPSAT_mem_P_of_hasWNUOnCore) and the \
    algebraic no-WNU NP-hardness arm (WNUHardness.npComplete_of_not_hasWNUOnCore), \
    matching the signature layout of Boolean Schaefer.lean. References verified BartoKozik2012, \
    BartoKrokhinWillard2017, Bodirsky2026, BurrisSankappanavar1981, and Chen2006CSP keys in \
    module docstrings as background algebraic CSP context only; D. Zhuk, A Proof of the CSP \
    Dichotomy Conjecture (J. ACM 67(5), Art. 30, 2020; arXiv:1704.01914v11) and A. Bulatov, \
    A Dichotomy Theorem for Nonuniform CSPs (FOCS 2017; arXiv:1703.03021) were not directly \
    inspected in full text or added to references.bib (no exact theorem or page locator is \
    claimed). Covers fixed finite universe-polymorphic domains D : Type* and fixed finite \
    relation alphabets Rel : Type for typed exact-arity ExactCSPSAT D arity sem (repeated \
    variables, empty scopes, nullary relations, and empty relations allowed; malformed scopes \
    rejected; total assignments required, so ExactCSPSAT is empty when D is empty). Tractability \
    is native multi-tape Turing machine P (encCSP encRel encNat) with template-dependent \
    constants separate from instance size (no uniform preprocessing bound). Hardness is native \
    polynomial-time many-one NPComplete (PolyTimeHard); the full log-space reduction endpoint of \
    BartoKrokhinWillard2017 Section 4.4 Corollary 42 (p. 18; Section 3, p. 7) remains open. No \
    P != NP separation assumption is used. Updating ROADMAP.md, tools/maps/test_maps.py, and \
    tools/maps/site/blueprints.js is deferred to a follow-up PR so the tools/ \
    optional-landmark assertion stays synchronized."
