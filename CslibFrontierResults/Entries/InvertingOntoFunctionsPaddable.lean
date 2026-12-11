/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.Paddable

/-! # Fenner, Fortnow, Naik and Rogers: Q and paddable degrees -/

register_result "ffnr-q-paddable-degrees" where
  title := "Under Q, one-one reductions from paddable languages can be made length increasing"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := "Theorem 11",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), §5, p. 8" }
  ]
  theorems := [
    Cslib.Complexity.PropositionQ.polyTimeLengthIncreasingOneOneReducible
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12829 (issuecomment-7535847173) against the \
    6 Nov 1995 preliminary version."
  scope := "Theorem 11 of the 6 Nov 1995 version of the paper (every one-one paddable degree is a \
    one-one length-increasing degree), in the form used by its proof: a one-one reduction from a \
    paddable language becomes length increasing. Q is relative to an oracle in P, which includes \
    the unrelativized statement. Instances may be of any encoded type. The library's paddability \
    recovers only the padding word, while the source's padding is invertible in both arguments; \
    the padding word carries the instance's encoding instead."
