/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.Protocol.Balancing

/-!
# Deterministic two-party communication protocol balancing and depth-vs-leaf-count bound
-/

register_result "protocol-tree-balancing-and-depth-leaf-bound" where
  title := "Deterministic two-party communication protocol balancing and depth-vs-leaf-count bound"
  topic := "communication complexity"
  sources := [
    { paper := Spira1971,
      theorem := unverified,
      locator := unverified },
    { paper := BonetBuss1994,
      theorem := unverified,
      locator := unverified },
    { paper := KushilevitzNisan1997,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Communication.Protocol.exists_balanced,
    Cslib.Communication.Protocol.ecomplexity_toNat_le_two_add_six_mul_log_minLeafCount
  ]
  review := .recorded
  reviewNote := "Spira1971, BonetBuss1994 (IPL 49(3):151–155, paywalled), and \
    KushilevitzNisan1997 (Cambridge University Press, paywalled monograph) were not inspected \
    locally and remain unverified; awaits independent non-author source check."
  scope := "For arbitrary deterministic two-party communication protocols Protocol X Y Z on \
    arbitrary search relations R : X → Y → Z → Prop over A × B, proves simultaneous \
    (1 + ε)-leaf and O_ε(log L)-depth balancing (leafCount ≤ L ^ (1 + ε) and \
    depth ≤ K + 3 * K * Real.log L for every K ≥ 2 and real ε with 2 * (1 / K) ^ ε ≤ 1) and \
    derives the converse bound CC(R, A, B) ≤ 2 + 6 * Real.log PL(R, A, B)."
