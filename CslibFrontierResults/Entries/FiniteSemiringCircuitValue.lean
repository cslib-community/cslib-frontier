/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.FiniteSemiringCircuitValue

/-!
# Collected results: circuit value over finite semirings with local identities
-/

register_result "finite-semiring-circuit-value" where
  title := "P-complete closed circuit value on finite semirings with distinct local identities"
  topic := "structural complexity"
  sources := [
    { paper := GanardiHuckeKoenigLohrey2016, theorem := "Lemma 4.5",
      locator := "arXiv:1602.04560v2, pp. 7–8; §2 p. 3, §3.2 pp. 4–5, §4 p. 6" }
  ]
  theorems := [Cslib.Complexity.FiniteSemiringCircuitValue.logSpaceComplete]
  review := .agentReviewed
  reviewNote := "Separate non-author Copilot agent pt-semiring-source-audit, 2026-12-31 \
    (not human review), checked https://arxiv.org/pdf/1602.04560v2#page=7 against the Lean \
    definitions. Deterministic logspace many-one reductions, no randomness; membership and \
    hardness concern the same closed circuit and supplied target. The semiring and encoding \
    are fixed. The identities need only hold on a closed subset; no absorption is assumed. \
    The Lean proof also drops additive commutativity and multiplicative associativity."
  scope := "Given a well-formed arithmetic circuit in dependency order with binary wire numbers \
    and no external inputs, decide whether its designated output equals a given element. \
    Constants and targets use any fixed injective bit encoding. Sharing and unused gates are \
    allowed. This is the non-{0,1}-free case, not a reduction from arbitrarily numbered DAG \
    encodings or the full classification."
