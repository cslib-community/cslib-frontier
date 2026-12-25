/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.UGAP

/-!
# Collected results: edge-list undirected connectivity (`UGAP`) in logarithmic space
-/

open Cslib.Complexity in
register_result "reingold-ugap-logspace" where
  title := "Edge-list undirected connectivity (UGAP) is logspace-equivalent to USTCON, in L, and \
    SL-complete"
  topic := "space complexity"
  sources := [
    { paper := Reingold2008, theorem := unverified, locator := unverified },
    { paper := LewisPapadimitriou1982, theorem := unverified, locator := unverified }
  ]
  theorems := [
    UGAP_logSpaceReducible_USTCON,
    USTCON_logSpaceReducible_UGAP,
    UGAP_mem_L
  ]
  corollaries := [
    UGAP_logSpaceHard_SL,
    UGAP_logSpaceComplete_SL,
    mem_SL_iff_UGAP,
    UGAP_logSpaceComplete_L
  ]
  scope := "Binary edge-list undirected s–t connectivity (UGAPInstance, encUGAP: framed \
    encEdgeList, framed binary s, binary t; SimpleGraph.fromRel on Nat with explicit terminals \
    s and t and no unary vertex-count padding). Proves bidirectional structural logspace many-one \
    reductions with adjacency-matrix USTCON (encUSTCON): UGAP ≤_L USTCON via 2*|E|+2 \
    endpoint-occurrence compression (UGAPInstance.toUSTCON) and USTCON ≤_L UGAP via \
    upper-triangular binary edge streaming (UGAPInstance.ofUSTCON, independent of Reingold). \
    Composes with USTCON_mem_L and native MultiTapeSTM SL (USTCON_logSpaceHard_SL) to place \
    UGAP in L and prove UGAP logspace-complete for native SL and L. Relative to \
    Lewis–Papadimitriou (1982), uses explicit binary terminals (s, t) rather than fixed \
    terminals 1 and p and uses native bi-infinite work tapes with summed visited-cell space."
