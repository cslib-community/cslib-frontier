/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.PCPPReduction
import CslibFrontier.Computability.PCP.PCPPReduction.LongCode

/-!
# Collected results: PCPP reductions for Boolean circuits (O'Donnell §7.2, §7.5)
-/

register_result "odonnell-pcpp-reduction" where
  title := "PCPP reductions for Boolean circuits and generic 3-OR query reduction"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Definition 7.17 (PCPP reduction for Boolean circuits) and \
        Exercise 7.12 (3-query 3-OR PCPP query reduction)",
      locator := "arXiv:2105.10386v1, §7.2 & §7.5, printed pp. 182–183, 197" }
  ]
  theorems := [
    Cslib.PCP.allThreeOR_toThreeORPCPP,
    Cslib.PCP.proofLen_toThreeORPCPP,
    Cslib.PCP.isPCPPFor_toThreeORPCPP,
    Cslib.PCP.computableInPolyTime_toThreeORPCPP,
    Cslib.PCP.PCPPReduction.toThreeOR_allThreeOR
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    source-check (Gemini, via @orbitingflea, separate context confirmed in \
    https://github.com/cslib-community/cslib-frontier/pull/25818#issuecomment-8301136906) on \
    2027-01-02 at c4cc619667ab8d94410c92ba330c617f73a23091 \
    (https://github.com/cslib-community/cslib-frontier/pull/25818#issuecomment-8300116625; \
    landed unchanged after metadata-only restacks in commit f8ae50a3386d) against \
    ODonnell2014 arXiv:2105.10386v1 (SHA-256 \
    624b33577351086b7d8140d288af81ea9d60150ee1e56c5645060a45b4c9acb6): §4.6 Exercise 4.13 \
    (printed pp. 108-109), §7.2 Definition 7.17 (printed pp. 182-183), §7.3 (printed p. 187), \
    and §7.5 Exercise 7.12 (printed p. 197)."
  scope := "All De Morgan Boolean circuits c : Σ n, Circuit signature n 1 and arbitrary r-query \
    (1 ≤ r) PCPP reductions with proof length ℓ and rejection rate lam > 0. Formalizes Definition \
    7.17 (PCPPDesc, PCPPReduction with deterministic multi-tape TM time and space \
    O((|encCircuit 1 c| + ℓ c + 1) ^ D)) and Exercise 7.12 (toThreeORPCPP and \
    PCPPReduction.toThreeOR), reducing any r-query PCPP reduction to a 3-query exact-3-OR PCPP \
    reduction with proof length at most ℓ c + m * ((r - 3) * 2 ^ r) (unchanged when r ≤ 3) and \
    rejection rate lam / (r * 2 ^ r)."

register_result "odonnell-pcpp-reduction-long-code" where
  title := "3-query length-2^(2^n) Long-Code PCPP reduction for Boolean circuits"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Theorem 7.18 (3-query length-2^(2^n) PCPP reduction)",
      locator := "arXiv:2105.10386v1, §7.2, printed p. 183" }
  ]
  theorems := [
    Cslib.PCP.isPCPPFor_longCodePCPPDesc,
    Cslib.PCP.computableInO_longCodePCPPDesc,
    Cslib.PCP.longCodeThreeORPCPPReduction_allThreeOR
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    source-check (Gemini, via @orbitingflea, separate context confirmed in \
    https://github.com/cslib-community/cslib-frontier/pull/25818#issuecomment-8301136906) on \
    2027-01-02 at c4cc619667ab8d94410c92ba330c617f73a23091 \
    (https://github.com/cslib-community/cslib-frontier/pull/25818#issuecomment-8300116625; \
    landed unchanged after metadata-only restacks in commit f8ae50a3386d) against \
    ODonnell2014 arXiv:2105.10386v1 (SHA-256 \
    624b33577351086b7d8140d288af81ea9d60150ee1e56c5645060a45b4c9acb6): §7.2 Theorem 7.16 \
    (printed p. 181) and Theorem 7.18 (printed p. 183), and §7.5 Exercise 7.12 (printed p. 197)."
  scope := "All De Morgan Boolean circuits c : Σ n, Circuit signature n 1 (including n = 0). \
    Formalizes Theorem 7.18 (longCodePCPPDesc, longCodePCPPReduction) as a uniform 3-query PCPP \
    reduction with proof length 2 ^ (2 ^ n), rejection rate 1 / 1000, and deterministic multi-tape \
    TM time and space O((|encCircuit 1 c| + 2 ^ (2 ^ n) + 1) ^ D), together with its exact-3-OR \
    corollary longCodeThreeORPCPPReduction via Exercise 7.12."
