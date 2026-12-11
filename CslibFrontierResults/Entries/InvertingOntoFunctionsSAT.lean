/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.SAT

/-! # Fenner, Fortnow, Naik and Rogers: Q and satisfying assignments -/

register_result "ffnr-q-sat" where
  title := "Proposition Q through satisfying assignments of SAT"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := "Theorem 1, (1) ⇔ (4) and (1) ⇔ (6)",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), §3, p. 4" }
  ]
  theorems := [
    Cslib.Complexity.propositionQ_iff_SAT,
    Cslib.Complexity.propositionQ_iff_SAT_translate
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12836 (issuecomment-7535400893) against the \
    6 Nov 1995 preliminary version."
  scope := "Theorem 1, (1) ⇔ (4) and (1) ⇔ (6), of the 6 Nov 1995 version of the paper, for Q \
    relative to an oracle in P (which includes the unrelativized statement). Satisfying \
    assignments are witnesses of the library's NP relation of SAT, and an NP machine accepting \
    SAT is an NP relation with language SAT. The source uses that the range of Cook's reduction \
    is in P; here the formulas of the library's Cook–Levin Levin reduction are padded with their \
    input by SAT.pad, which makes the input recoverable."
