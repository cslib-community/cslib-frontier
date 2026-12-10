/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.USTCON.AdviceLogSpace

/-!
# Collected results: undirected s–t connectivity in `L/poly` via Universal Traversal Sequences
-/

open Cslib.Complexity in
register_result "akllr-ustcon-in-l-poly" where
  title := "Undirected s–t connectivity in L/poly via Universal Traversal Sequences"
  topic := "space complexity"
  sources := [
    { paper := AleliunasEtAl1979,
      theorem := "§1 and §4, Theorem 8 (USTCON ∈ L/poly from polynomial-length UTS)",
      locator := "UC Berkeley Memo UCB/ERL M79/54 (Aug 1979), §1 p. 1, §4 pp. 3–4" }
  ]
  theorems := [
    USTCON_image_mem_LPoly_of_universalTraversal
  ]
  corollaries := [
    USTCON_mem_LWithAdvice_of_universalTraversal
  ]
  review := .recorded
  scope := "Proves encUSTCON '' USTCON ∈ LPoly directly from polynomial-length component-universal \
    traversal sequences (exists_componentUniversalTraversalSequence) and an explicit 8-register \
    deterministic log-space CounterProgram verifier reading framed unary-encoded port advice \
    together with the unary-header adjacency-matrix encoding encUSTCON, without invoking \
    Reingold's USTCON ∈ L. General randomized log-space inclusions (RL, BPL) are outside this \
    module (#459)."
