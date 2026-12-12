/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.SymbolicDynamics.KriegerEmbedding
import CslibFrontier.Computability.SymbolicDynamics.Marker
import CslibFrontier.Computability.SymbolicDynamics.MarkovShift

/-! # Krieger's embedding theorem for mixing shifts of finite type -/

register_result "krieger-embedding" where
  title := "Krieger's embedding theorem for mixing shifts of finite type"
  topic := "automata theory"
  sources := [
    { paper := Krieger1982,
      theorem := "Theorem 3",
      locator := "pp. 195–202" },
    { paper := LindMarcus1995,
      theorem := "Theorem 10.1.1",
      locator := "Chapter 10, §10.1" },
    { paper := BealPerrin1997,
      theorem := "Theorem 12.2 (with mixing target hypothesis restored)",
      locator := "Volume II, Chapter 10, §12, p. 503" }
  ]
  theorems := [
    Cslib.SymbolicDynamics.Subshift.properlyEmbeds_iff_of_isMixing_isSFT,
    Cslib.SymbolicDynamics.fullTwoShift_properlyEmbeds_reducible_equal_entropy
  ]
  corollaries := [
    Cslib.SymbolicDynamics.Subshift.topEntropy_lt_of_ssubset_of_isMixing_isSFT,
    Cslib.SymbolicDynamics.Subshift.properlyEmbeds_imp_of_isMixing_isSFT,
    Cslib.SymbolicDynamics.exists_markerSet
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against Krieger (1982), Theorem 3, \
    Lind and Marcus (1995), Theorem 10.1.1, and Béal and Perrin (1997), Volume II, Chapter 10, \
    §12, Theorem 12.2, p. 503; not human review."
  scope := "For any two-sided subshift X over a finite alphabet A and any mixing shift of finite \
    type Y over a finite alphabet B, proves that X embeds properly into Y (via an injective, \
    non-surjective sliding block code) if and only if X.topEntropy < Y.topEntropy (in WithBot ℝ, \
    with ⊥ for the empty subshift) and X.leastPeriodCount p ≤ Y.leastPeriodCount p for every \
    least period p ≥ 1. Also proves the reducible boundary example \
    fullTwoShift_properlyEmbeds_reducible_equal_entropy: the full two-shift embeds properly into \
    its disjoint union with an isolated fixed point (a non-mixing SFT) with equal topological \
    entropy log 2, showing that the mixing hypothesis omitted in Béal–Perrin (1997, Theorem 12.2, \
    p. 503) is necessary for the strict entropy inequality. Uses finite-alphabet subshifts on ℤ \
    with the standard sliding-block-code / higher-block-recoding / Krieger marker-lemma API; \
    the irreducible non-mixing (periodic) refinement of Krieger's theorem is not formalized."
