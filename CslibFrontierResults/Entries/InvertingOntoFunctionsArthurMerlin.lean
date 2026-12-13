/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.ArthurMerlin

/-! # Fenner, Fortnow, Naik and Rogers: Q′ and Arthur–Merlin games -/

register_result "ffnr-q-prime-arthur-merlin" where
  title := "Under Q′, AM ∩ coAM = BPP and NP ∩ coAM = RP"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := "Theorem 12 (a), (b)",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), §5, pp. 8–9" }
  ]
  theorems := [
    Cslib.Complexity.PropositionQ'.AM_inter_coAM_eq_BPP,
    Cslib.Complexity.PropositionQ'.NP_inter_coAM_eq_RP
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12833 (issuecomment-7535395928) against the \
    6 Nov 1995 preliminary version."
  scope := "Theorem 12 (a) and (b) of the 6 Nov 1995 version of the paper, for Q′ relative to an \
    oracle in P (which includes the unrelativized statement) and languages of words. The source's \
    proof (Appendix C, p. 15) invokes Q to obtain a whole computation, but only its first bit is \
    used, so the proof here assumes only Q′, as the statement requires."
