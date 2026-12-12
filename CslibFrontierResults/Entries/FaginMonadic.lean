/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.FaginMonadic

/-! # Fagin (1975) monadic NP separations on finite simple graphs -/

register_result "fagin-monadic-np" where
  title := "Fagin: connectivity is not in monadic NP, MonadicNP ≠ MonadicCoNP, \
    MonadicESO ⊂ ESO, and L ⊄ MonadicNP"
  topic := "descriptive complexity"
  sources := [
    { paper := Libkin2004,
      theorem := "Theorem 4.12 (Hanf locality rank) and Proposition 7.14 (Graph connectivity \
        ∈ ∀MSO \\ ∃MSO, citing Fagin 1975)",
      locator := "Author full PDF (fmt.pdf, 2012 printing), §4.1 p. 52, §7.1 Def. 7.3 p. 115, \
        §7.3 pp. 119–121, §7.8 p. 136" },
    { paper := Goldreich2007DraftR2,
      theorem := "Theorem 5.6 (Undirected connectivity UCONN ∈ L)",
      locator := "Public draft r2.pdf (Jan 2007), §5.2.4 p. 170" },
    { paper := Reingold2008,
      theorem := "USTCON ∈ L (SL = L)",
      locator := "ECCC TR04-094 (preprint), Abstract & §1 p. 1" }
  ]
  theorems := [
    Cslib.Logic.ESO.not_monadicGraphDefinable_connected,
    Cslib.Logic.ESO.not_monadicDefinable_connectedSimpleGraphs,
    Cslib.Logic.ESO.exists_monadicDefinable_not_monadicCoDefinable_graph,
    Cslib.Logic.ESO.exists_definable_not_monadicDefinable_graph,
    Cslib.Logic.ESO.queryLanguage_connectedSimpleGraphs_mem_L,
    Cslib.Logic.ESO.exists_queryLanguage_mem_L_not_monadicDefinable_graph
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a (not human \
    review). Verified open-access sources: Leonid Libkin's full PDF fmt.pdf for Libkin2004 \
    (SHA-256 dac2cdd4, §4.1 Thm. 4.12 p. 52, §7.1 Def. 7.3 p. 115, §7.3 Prop. 7.14 pp. 119–121, \
    §7.8 notes p. 136 crediting Fagin1975), Oded Goldreich's public draft r2.pdf for \
    Goldreich2007DraftR2 (SHA-256 40c735ae, §5.2.4 Thm. 5.6 p. 170), and ECCC TR04-094 for \
    Reingold2008 (SHA-256 5bc8772f, p. 1). Paywalled Fagin1975 (ZMLG 21:89–96), Immerman1999, \
    and JACM Reingold2008 pagination are unverified. Non-vacuity witnesses verified in \
    CslibFrontierTests/Computability/Complexity/DescriptiveComplexity.lean."
  scope := "Finite structures over the pure graph language FirstOrder.Language.graph with no \
    built-in linear order (originating in Fagin1975; cf. Immerman1999). Monadic ESO restricts \
    every existentially quantified relation variable to arity 1. Connectivity is Mathlib's \
    SimpleGraph.Connected (the empty graph is not connected; K₁ is connected). Disconnectedness \
    is defined by one unary relation variable; full ESO defines connectivity via one binary \
    strict-order variable. The non-definability proof uses Hanf locality on colored cycles \
    C_{a+b} vs C_a ⊕g C_b, yielding Connected ∉ MonadicESO, MonadicNP ≠ MonadicCoNP, \
    MonadicESO ⊂ ESO, and L ⊄ MonadicNP on finite simple graphs via a log-space reduction to \
    UCONN ∈ L (Goldreich2007DraftR2 Thm. 5.6 / Reingold2008 ECCC TR04-094)."
