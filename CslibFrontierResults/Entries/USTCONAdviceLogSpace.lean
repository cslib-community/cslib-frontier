/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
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
      theorem := "§1, §4 Theorem 8, and §6 (polynomial-length UTS and non-uniform log-space for \
        undirected reachability)",
      locator := "UC Berkeley Memo UCB/ERL M79/54 (22 Aug 1979, SHA-256 f29765eb), §1 p. 1 \
        (PDF p. 3), §4 pp. 3–4 (PDF pp. 5–6), §6 p. 6 (PDF p. 8)" }
  ]
  theorems := [
    USTCON_image_mem_LPoly_of_universalTraversal
  ]
  corollaries := [
    USTCON_mem_LWithAdvice_of_universalTraversal
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against UC Berkeley Memo UCB/ERL M79/54 \
    (https://www2.eecs.berkeley.edu/Pubs/TechRpts/1979/Archive/ERL-m-79-54.pdf, 22 Aug 1979, \
    SHA-256 f29765eb, §1 p. 1 / PDF p. 3, §4 Theorem 8 pp. 3–4 / PDF pp. 5–6, §6 p. 6 / \
    PDF p. 8). Checked USTCON_image_mem_LPoly_of_universalTraversal, \
    USTCON_mem_LWithAdvice_of_universalTraversal, LPoly, LWithAdvice, USTCONInstance, USTCON, \
    encUSTCON, and exists_componentUniversalTraversalSequence; paywalled IEEE FOCS 1979 \
    proceedings pagination (pp. 218–223) was not inspected."
  scope := "Proves encUSTCON '' USTCON ∈ LPoly directly from polynomial-length component-universal \
    traversal sequences (exists_componentUniversalTraversalSequence) and an explicit 8-register \
    deterministic log-space CounterProgram verifier reading framed unary-encoded port advice \
    together with the unary-header adjacency-matrix encoding encUSTCON, without invoking \
    Reingold's USTCON ∈ L. Matches AKLLR's non-uniform log-space complexity (2^{O(log n)}-state \
    two-way deterministic finite automata on length-n inputs, §1 and §6 of UCB/ERL M79/54) under \
    the standard Karp–Lipton L/poly advice formulation (LWithAdvice with exact polynomial advice \
    length, cf. AroraBarak09 §21.4). Paywalled IEEE FOCS 1979 proceedings pagination (pp. 218–223) \
    is unverified. General randomized log-space inclusions (RL, BPL) are outside this module \
    (#459)."
