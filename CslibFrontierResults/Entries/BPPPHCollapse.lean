/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.BPP.PHCollapse

/-!
# Collapse of the polynomial hierarchy into BPP
-/

register_result "ph-eq-bpp-of-np-subset-bpp" where
  title := "If NP is contained in BPP, then PH equals BPP"
  topic := "randomized complexity"
  sources := [
    { paper := Zachos1988, theorem := "Theorem 10(c): NP ⊆ BPP implies PH = BPP",
      locator := "§7, Theorem 10(c), p. 447" }
  ]
  theorems := [Cslib.Complexity.PH_eq_BPP_of_NP_encBits_subset_BPP]
  review := .agentReviewed
  reviewNote := "Independent agent reviewer-codex-edemaine checked Zachos (1988), §7, \
    Theorem 10(c), p. 447, against PH_eq_BPP_of_NP_encBits_subset_BPP and the definitions of \
    encBits, NP, BPP, DecidesWithBoundedError, PH, and SigmaP at e577a0679f. \
    See https://github.com/cslib-community/cslib-frontier/pull/9227#pullrequestreview-6124272560."
  scope := "For every instance encoding, if NP on raw bitstrings is contained in BPP (equivalently \
    NP enc ⊆ BPP enc for all encodings), then the bounded-quantifier polynomial hierarchy PH \
    equals seeded-verifier BPP. Proved directly by induction on the hierarchy level using error \
    amplification and a union bound, combined with Sipser–Lautemann (BPP ⊆ PH)."
