/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.ExactlyNMulti.MultiCorner
public import CslibFrontier.Computability.Communication.NOF.ExactlyNMulti.BehrendUpperBound

/-!
# `k`-player Exactly-N: multidimensional corners, converse, and Behrend upper bound

Barrel re-exporting `NOF.ExactlyNMulti.MultiCorner` (`exactlyNMulti`, `IsMultiCorner`,
`IsMultiCornerFree`, the `k`-player star-lemma leaf theorem, and the Hales–Jewett lower bound)
and `NOF.ExactlyNMulti.BehrendUpperBound` (the `k`-player CFL coloring converse, the
`k`-independent `O(√(log N))` Behrend upper bound, and the `k ≥ 3` vs. `k = 2` separation)
[Behrend1946], [ChandraFurstLipton1983], [RaoYehudayoff2020].

## Main definitions

* `Cslib.Communication.NOF.exactlyNMulti`: the `k`-player Exactly-N Boolean function.
* `Cslib.Communication.NOF.ExactlyN.IsMultiCorner`,
  `Cslib.Communication.NOF.ExactlyN.IsMultiCornerFree`: `d`-dimensional corners in `ℕ^d`.
* `Cslib.Communication.NOF.ExactlyN.multiPoint`: canonical yes-input in `Fin (d + 1) → Fin (N + 1)`.

## Main results

* `Cslib.Communication.NOF.ExactlyN.isMultiCornerFree_leaf`,
  `Cslib.Communication.NOF.ExactlyN.lt_ecomplexityFun_multi_of_cornerFree_bound`,
  `Cslib.Communication.NOF.ExactlyN.tendsto_ecomplexityFun_multi`: `k`-player lower bounds.
* `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_le_of_cube_coloring`,
  `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_le_of_simplex_coloring`,
  `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_le_behrend`: `k`-player CFL converse and
  Behrend upper bound.
* `Cslib.Communication.NOF.ExactlyN.clog_le_ecomplexityFun_multi_two`,
  `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_two_le`,
  `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_multi_lt_two`: `k = 2` bracket and `k ≥ 3` vs.
  `k = 2` separation.

## References

* [F. A. Behrend, *On Sets of Integers Which Contain No Three Terms in Arithmetical
  Progression*][Behrend1946]
* [A. K. Chandra, M. L. Furst, and R. J. Lipton, *Multi-Party Protocols*][ChandraFurstLipton1983]
* [A. Rao and A. Yehudayoff, *Communication Complexity and Applications*][RaoYehudayoff2020]
-/
