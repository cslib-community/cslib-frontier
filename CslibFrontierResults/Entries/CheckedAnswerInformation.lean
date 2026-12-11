/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.TwoProverGame.CheckedAnswerInformation

/-! # Collected results: coordinate information after a checked win -/

register_result "bvy-checked-win-coordinate-information" where
  title := "Coordinate information after a checked win"
  topic := "quantum information"
  sources := [
    { paper := BavarianVidickYuen2022, theorem := "Claim 5.13 (proof step)",
      locator := "arXiv:1509.07466v2, §5.2, printed pp. 23–24" }
  ]
  theorems := [Cslib.PCP.QuantumStrategy.exists_checkedWin_coordinateInformation_le]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent reviewer-neon-6a8b-pr6668 checked the proof of Claim 5.13 \
    in arXiv:1509.07466v2, §5.2, anchoring-arxiv.tex lines 1081–1161 against the checked-win \
    statement and the conditional states, filtering and resource conventions in \
    https://github.com/cslib-community/cslib-frontier/pull/6668#issuecomment-7364767455."
  scope := "For a finite tensor strategy, a shared label and a question tuple with a \
    conditional product prior, group the shared label and checked answers into a winning \
    transcript. Supported quantum blocks are normalized Alice marginals of the actual \
    branches. The transcript-averaged sum of coordinate mutual informations is at most \
    log |Z| − log Pr(W) nats, for the full checked-answer alphabet Z and positive actual win \
    probability. The anchored-sampler identification, opposite-player bound and full \
    Claim 5.13 remain open in #6149."
