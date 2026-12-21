/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.PP.Vinodchandran

/-!
# Vinodchandran's circuit lower bound for PP
-/

register_result "vinodchandran-pp-circuit-lower-bound" where
  title := "Vinodchandran's theorem: PP is not contained in SIZE(n^k) for any fixed k"
  topic := "circuit complexity"
  sources := [
    { paper := Vinodchandran2005,
      theorem := "Theorem 1 and Corollary 2 (Main Result)",
      locator := "ECCC TR04-056 (July 1, 2004), §2 Theorem 1 & Corollary 2, printed p. 2" }
  ]
  theorems := [
    Cslib.Complexity.exists_mem_PP_notMem_SIZE,
    Cslib.Complexity.PH_subset_MA_of_PP_subset_PPolyOn,
    Cslib.Complexity.PH_subset_PP_of_PP_subset_PPolyOn
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-vinod against \
    Vinodchandran2005 open-access ECCC TR04-056 (July 1, 2004, SHA-256 1036691d); published \
    TCS 347(1-2):415-418 and auxiliary papers Vereshchagin1992, Kannan1982, Toda1991, and \
    LundFortnowKarloffNisan1992 are paywalled and omitted from sources; agent review is not \
    human review."
  scope := "For every k : ℕ, constructs a language L ∈ PP encBits outside SIZE (c * (n + 1) ^ k) \
    for all c (exists_mem_PP_notMem_SIZE), matching ECCC TR04-056 Corollary 2. Under PP ⊆ PPoly, \
    proves PH ⊆ MA (PH_subset_MA_of_PP_subset_PPolyOn) directly via Toda's theorem, parsimonious \
    Cook–Levin, #P oracle closure in PPoly, and LFKN sum-check for SharpSATExact, then composes \
    with MA_subset_PP (via SBP) to obtain PH ⊆ PP and import Kannan's Σ₃ lower bound. Uses \
    strict-majority PP (> 1/2) and De Morgan gate-count SIZE (c * (n + 1) ^ k) rather than ≥ 1/2 \
    and bare n^k over all vertices."
