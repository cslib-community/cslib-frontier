/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.Onto

/-! # Fenner, Fortnow, Naik and Rogers: inverting onto functions -/

register_result "ffnr-onto-functions" where
  title := "Q and Q′ as the invertibility of honest onto functions and of their first bit"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003,
      theorem := "Theorem 1, (1) ⇔ (2); Theorem 3, (1) ⇔ (2)",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), §3, pp. 4–5" }
  ]
  theorems := [
    Cslib.Complexity.propositionQ_iff_onto,
    Cslib.Complexity.propositionQ'_iff_onto
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12805 (issuecomment-7535234725) against the \
    6 Nov 1995 preliminary version."
  scope := "Stated relative to every oracle language; the source is unrelativized, which is the \
    case of an oracle in P. The functions are assumed honest: the 1995 version omits the word in \
    these two items but requires it in its introduction, and the 2003 journal version (where \
    Theorems 1 and 3 are Theorems 2 and 4) states it. The first bit of a preimage is its prefix \
    of length at most one, so an empty preimage has the empty first bit; the source does not \
    consider empty ones. Numbering follows the 6 Nov 1995 \
    preliminary version."
