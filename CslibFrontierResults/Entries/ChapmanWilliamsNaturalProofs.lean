/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.SelfReducible

/-!
# Chapman–Williams natural-proof equivalence against one-sided and self-certifying solvers
-/

open Cslib.Circuits.Boolean in
register_result "chapman-williams-one-sided-natural-proofs" where
  title := "Chapman–Williams: circuit lower bounds and NP ⊄ P/poly are equivalent to natural \
    properties useful against one-sided solvers"
  topic := "meta-complexity"
  sources := [
    { paper := ChapmanWilliams2015,
      theorem := "Theorem 1.1 and Theorem 2.2 (author single-column preprint)",
      locator := "Author single-column preprint itcs-single-column.pdf (Dec 10, 2014; MIT CSAIL; \
        SHA-256 bc57f580), §1 pp. 2–3, §2.1 Theorem 2.2 pp. 5–6, §3 Theorem 1.1 pp. 7–8" }
  ]
  theorems := [
    notMem_PPoly_iff_exists_isNatural_oneSidedPPoly,
    forall_eventually_lt_complexity_iff_exists_isNatural_oneSidedPPoly,
    exists_selfCertifying_SAT_solver,
    NP_not_subset_PPoly_iff_exists_isNatural_SAT,
    NP_not_subset_PPoly_iff_exists_isNatural_PPoly_SAT
  ]
  corollaries := [
    SAT_mem_PPolyOn_iff_image_mem_PPoly
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b against \
    ChapmanWilliams2015 open-access MIT author single-column preprint itcs-single-column.pdf \
    (Dec 10, 2014, SHA-256 bc57f580); ACM ITCS '15 proceedings PDF and pp. 263–270 pagination \
    paywalled/unverified; RazborovRudich1997 cited only as historical background; not human \
    review."
  scope := "Proves that A ∉ PPoly holds iff a nonuniform AC⁰-natural property accepts every slice \
    of A and is infinitely-often useful (NaturalProof.IsUsefulInfinitelyOften) against \
    OneSidedPPoly A = {L ∈ PPoly | L ≤ A}, with an almost-everywhere companion using \
    NaturalProof.IsUseful. Via SAT.search and SAT.verifier, upgrades any L ∈ PPoly to a \
    self-certifying solver in OneSidedPPoly (encCNF '' SAT), yielding both nonuniform AC⁰-natural \
    and P/poly-natural equivalences for NP ⊄ P/poly contrasting with Razborov–Rudich \
    (RazborovRudich1997). Constructiveness scope: Chapman–Williams Theorem 1.1 uses uniform \
    AC⁰/n^{o(1)} (polylog advice in truth-table length N = 2^n for fixed polynomial circuit size), \
    whereas this formalization uses nonuniform AC0 and PPoly matching NaturalProof.lean (giving a \
    single property rejecting all of OneSidedPPoly A simultaneously)."
