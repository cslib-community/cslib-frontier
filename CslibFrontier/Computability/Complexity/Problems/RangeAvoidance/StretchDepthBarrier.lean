/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier.Model
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier.Compression
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier.LowerBounds
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier.Witnesses

/-!
# Black-Box Depth Lower Bounds for Stretch Amplification in Range Avoidance

Barrel re-exporting the four submodules of the adaptive-depth Range Avoidance stretch-amplification
barrier following [Korten2026Stretch]:

* `StretchDepthBarrier.Model`: adaptive black-box oracle circuits (`StretchOracleCircuit`),
  oracle live-set agreement (`AgreesOutside`), and witness-width-`w` `FP^{NP}` decision trees
  (`NPOracleTree`, `NPOracleTree.exists_locked_eval`).
* `StretchDepthBarrier.Compression`: transcript consistency, finite-product live-set sampling,
  and the core live-set range-union compression theorem (`exists_liveSet_rangeUnion_card_le`).
* `StretchDepthBarrier.LowerBounds`: oracle diagonalization and general, minimal-stretch
  (`N = n + 1`), and doubling-stretch (`N = 2 * n`) `FP^{NP}` depth lower bounds
  (`exists_oracle_defeating_npOracleReduction`, `avoid_stretch_depth_lb`,
  `avoid_stretch_depth_lb_explicit`, `avoid_depth_lb_minimal_stretch`,
  `avoid_depth_lb_doubling_stretch`).
* `StretchDepthBarrier.Witnesses`: explicit `d = 1` parallel, `d = 2` two-round GGM, and
  linear-depth minimal-stretch circuits with certified `NPOracleTree` avoidance reductions
  (`parallelStretchCircuit`, `ggmTwoRoundCircuit`, `iteratedMinimalStretchCircuit`).

## References

* [O. Korten, *Tight Depth Lower Bounds for Stretch Amplification*][Korten2026Stretch]
-/
