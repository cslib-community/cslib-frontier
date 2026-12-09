/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.FineGrained.LCSHardness

/-!
# Collected results: OVH-hardness of Longest Common Subsequence
-/

register_result "ovh-hardness-of-lcs" where
  title := "Truly subquadratic Longest Common Subsequence over a 6-symbol alphabet refutes OVH"
  topic := "fine-grained complexity"
  sources := [
    { paper := AbboudBackursWilliams2015, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.DecidableInTimeO.decidableInTimeO_OV_of_lcsFin6,
    Cslib.Complexity.not_decidableInTimeO_lcsFin6_of_OVH,
    Cslib.Complexity.DecidableInTimeO.of_lcsFin6_size,
    Cslib.Complexity.not_decidableInTimeO_lcsFin6_size_of_OVH
  ]
  corollaries := [
    Cslib.Complexity.ovToLCS_mem_LCSFin6_iff,
    Cslib.Complexity.OV.computableInO_ovToLCS
  ]
  review := .recorded
  scope := "Multi-tape Turing machines (DecidableInTimeO / ComputableInO) on LCSFin6 over the \
    fixed 6-symbol alphabet Fin 6 (binary-alphabet hardness as in Bringmann–Künnemann 2015 \
    remains open). Unconditionally reduces OV to LCSFin6 in O((|A| + |B|) * (d + 1)) time and \
    space, so an L ^ (2 - ε) LCSFin6 decider decides OV in N ^ (2 - min ε 1) * (d + 1) ^ 2 time. \
    Conditional lower bounds assume the repository's moderate-dimension OVH (not SETH, which is \
    refuted on native machines). Paper-level citation only; awaits independent \
    statement-to-source check."
