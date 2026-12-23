/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionReduction

/-! # Collected results: a cube degree bound for the expansion operator with additive slack -/

register_result "expansion-slack-cube-degree" where
  title := "A polynomial calculus degree lower bound from the expansion operator with additive \
    slack, after Mikša–Nordström Theorem 4.11"
  topic := "proof complexity"
  original := true
  sources := [
    { paper := MiksaNordstrom2024,
      theorem := "Theorem 4.11 (degree lower bound when every set of at most s left clusters is \
        satisfiable with the background), with Definition 4.8 for the slack",
      locator := "J. ACM 71(6), Article 37, §4.2 Main Technical Results, printed pp. 37:22–37:23" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.ClusteredAxioms.one_notMem_cubeDerivableModulo_slack,
    Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator_one_slack
  ]
  corollaries := [
    Cslib.Logic.PL.PC.ClusteredAxioms.one_notMem_ideal
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The author compared the \
    statement of Theorem 4.11 and Definition 4.8 with the text of the J. ACM version; the proof \
    is the proof of expansion-pseudo-reduction-slack followed by the value of the operator at \
    1, and the proofs of Lemmas 4.17–4.19 and 4.30 of the source were not compared."
  scope := "INDEPENDENT FORMULATION AFTER THEOREM 4.11; the source is background only, and its \
    exact endpoint is not covered (it stays open in #20938). SOURCE: Theorem 4.11 gives degree \
    > (c s - 2 ξ)/(2 ℓ) when every set of at most s left clusters is satisfiable together with \
    the background, for a representation with (s, c, ξ)-boundary expansion (Definition 4.8) \
    and overlap at most ℓ. LEAN: for a compatible and respectful representation with every \
    variable in at most ℓ ≥ 1 right clusters, an (s, c, ξ)-boundary expander (IsSlackExpander), \
    real s ≥ 1, ℓ (K + 1) + ξ ≤ c s / 2, and 1 outside the ideal of the background and the \
    axioms of every set of at most s left clusters, there is no refutation of degree at most K \
    modulo the background (one_notMem_cubeDerivableModulo_slack); the operator fixes 1 when 1 \
    is outside the ideal of the support of the empty set (expansionOperator_one_slack). GAP: \
    with B = (c s - 2 ξ)/(2 ℓ), the hypothesis excludes degree at most K whenever K + 1 ≤ B, so \
    Lean proves that every refutation has degree ≥ ⌊B⌋; the source proves degree > B, that is \
    ≥ ⌊B⌋ + 1. The Lean bound is one degree weaker; this is the gap of \
    expansion-pseudo-reduction, caused by derivability on the cube working with degree K + 1. \
    PREMISE: the source asks for a common zero of the background and the axioms of every such \
    set; here 1 lies outside the ideal they generate. A common zero gives it \
    (one_notMem_ideal), and for a finite set of variables over a field the two are equivalent: \
    without a common zero each point indicator of the cube is a multiple of a generator and the \
    indicators add up to 1. EXPANSION: Definition 4.8 counts the respectful boundary of J and \
    separately requires every right variable set to respect the background (Definition 4.4). \
    Lean's IsSlackExpander counts the ordinary boundary, and respectfulness is the separate \
    hypothesis IsRespectful, that every edge has a respectful assignment, which makes the \
    ordinary boundary the respectful one. The source's side condition |Vars(f)| ≤ (c s - 2 ξ)/(2 \
    ℓ) on the polynomials is not needed. A checked instance with positive slack (an example in \
    the module): two left vertices with the same two right neighbours, ξ = 2, whose \
    Sup_s(∅) is all of L."
