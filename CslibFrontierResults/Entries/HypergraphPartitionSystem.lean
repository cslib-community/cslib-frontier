/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition

/-!
# Collected results: selected-size explicit hypergraph partition system
-/

register_result "explicit-hypergraph-partition-system" where
  title := "Selected-size explicit hypergraph partition system with polynomial-time materialization"
  topic := "hardness of approximation"
  original := true
  sources := [
    { paper := Moshkovitz2015,
      theorem := "Lemma 4.9 (selected-size explicit variant)",
      locator := "ToC 11(7), §4.2, p. 228" }
  ]
  theorems := [
    Cslib.PCP.explicitPartitionSystem_asymptotic
  ]
  corollaries := [
    Cslib.PCP.explicitParams_separates,
    Cslib.PCP.explicitPartitionSystem_log_lower,
    Cslib.PCP.explicitPartitionSystem_log_upper,
    Cslib.PCP.stage3_tuples_le_explicitSize,
    Cslib.PCP.stage3Size_le_explicitSize,
    Cslib.PCP.explicitPartitionSetSystemCapped_eq,
    Cslib.PCP.computableInPolyTime_explicitPartitionSetSystemCapped,
    Cslib.PCP.computableInPolyTime_explicitPartEval,
    Cslib.PCP.computableInPolyTime_explicitSize,
    Cslib.PCP.HypergraphPartitionSystem.toSetSystem_coverable,
    Cslib.PCP.HypergraphPartitionSystem.exists_same_partition_of_isCover_toSetSystem
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 2d41e2a57f4a87bd764fe604497ce9b2f5d7a121 \
    on https://github.com/cslib-community/cslib-frontier/pull/26045."
  scope := "Selected-size explicit variant of Moshkovitz (2015, Lemma 4.9; background definitions \
    in Feige 1998 and Dinur-Steurer 2014, arXiv:1305.1979v3, Definition 6.5) with executable \
    Stage 3 materialization bounds and multi-tape polynomial-time certificates. For every \
    L, D, s, ℓ : ℕ with 1 ≤ s, 8 * s ≤ D, and ℓ ≥ explicitThreshold L D s, setting \
    p := explicitParams L D s ℓ constructs the deterministic three-stage hypergraph partition \
    system explicitPartitionSystem p hD of universe size u = explicitSize p with L partitions \
    into D blocks each that separates ℓ partitions, satisfies (ℓ : ℝ) / D ≤ Real.log u and \
    (1 - 1 / s) * D * Real.log u ≤ ℓ, and discharges the Stage 3 materialization bounds \
    (r * D) ^ min r p.bucketCap ≤ u and stage3Size r D p.bucketCap ≤ u (where \
    r = stage1Bound L ℓ). Companion theorems in HypergraphPartition.PolyTime equate the \
    multi-tape polynomial-time fuel-capped materializer explicitPartitionSetSystemCapped p M with \
    (explicitPartitionSystem p hD).toSetSystem whenever M dominates u, L, and the Stage 3 bounds, \
    certify ComputableInPolyTime for explicitPartEval, explicitSize, and \
    explicitPartitionSetSystemCapped (under encPartitionParams with binary numPartitions and \
    unary small parameters and fuel cap M), and connect Cslib.Complexity.SetSystem.IsCover and \
    Coverable on P.toSetSystem to HypergraphPartitionSystem.exists_same_partition_of_covers and \
    optCoverSize ≤ P.numParts. Open: Moshkovitz (2015, Lemma 4.9) quantifies over every \
    sufficiently large prescribed universe size u, whereas explicitPartitionSystem_asymptotic \
    fixes the single selected size u = explicitSize (explicitParams L D s ℓ); the arbitrary \
    prescribed universe-size extension remains open, as do downstream (1 - α) ln N Set Cover \
    inapproximability reductions."
