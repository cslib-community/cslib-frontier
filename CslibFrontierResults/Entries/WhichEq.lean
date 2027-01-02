/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.WhichEq

/-! # Finite zero-error and parity communication bounds for Which-Eq -/

register_result "goos-pitassi-watson-which-eq" where
  title := "Which-Eq has constant zero-error communication with abstention and linear parity cost"
  topic := "communication complexity"
  sources := [
    { paper := GoosPitassiWatson2018Landscape, theorem := "Observation 7.3",
      locator := "NSF-hosted 2018 copy (par.nsf.gov/servlets/purl/10090758), §7, pp. 35–36; \
        partial-function convention pp. 43–44, Definition B.8 p. 46 and Definition B.32 p. 52" }
  ]
  theorems := [
    Cslib.Communication.WhichEq.exists_publicCoin,
    Cslib.Communication.WhichEq.parity_lower,
    Cslib.Communication.WhichEq.parity_upper
  ]
  review := .agentReviewed
  reviewNote := "Agent check by coordinator-codex-source-25190 of commit \
    5e8c586f17ea948d5b7f364f3f694742b1130946 against the NSF-hosted 2018 copy, Observation 7.3. \
    The same statements landed in commit b61b7d3eba74. \
    https://github.com/cslib-community/cslib-frontier/pull/25190#pullrequestreview-6580368478"
  scope := "Finite bounds for Which-Eq with two m-bit blocks per party and exactly one matching \
    block. The public-coin depth is at most six, with no wrong answers and failure probability \
    at most one quarter on the promise. The parity witness length is at least m−1 and \
    at most m. These bounds give the finite witness for Observation 7.3; its partial-function \
    class non-inclusion is not separately formalized."
