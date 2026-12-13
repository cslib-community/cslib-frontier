/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.PsdSandwich
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.RankOne
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.SchattenBounds
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.Triality
public import CslibFrontier.Init

/-!
# Choi, Partial-Transpose, and Realignment Crossing-Rank Barriers

Umbrella module re-exporting the standalone linear-algebraic, spectral, and positive-semidefinite
theory of two-cut matrix transpose decompositions via bipartite partial transposition and
Choi–Liouville realignment:

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.Triality`:
  bipartite partial transpose (`partialTransposeRight`, `partialTransposeLeft`), Choi–Liouville
  realignment (`realign`), `swapMatrix`, `vecMat`, the rank-1 partial-transpose barrier for `SWAP`
  (`rank_partialTransposeRight_swapMatrix`), and the exact four-way algebraic equivalence among
  `HasTransposeSplit`, `HasPartialTransposeSplit`, `HasRealignSwapSplit`, and the
  elementary-operator residual rank bound (`hasPartialTransposeSplit_iff_hasTransposeSplit`,
  `hasPartialTransposeSplit_iff_hasRealignSwapSplit`,
  `hasTransposeSplit_iff_exists_residual_finrank_le`).
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.RankOne`:
  exact all-field `RA ≤ 1` lower bound `d.choose 2 ≤ RB`
  (`choose_two_le_finrank_range_transposeResidual_one`,
  `choose_two_le_of_hasTransposeSplit_le_one`,
  `choose_two_le_of_hasPartialTransposeSplit_le_one`) and all-ring tightness witness
  (`hasTransposeSplit_one_choose_two`, `exact_min_RB_of_RA_one`).
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.SchattenBounds`:
  squared Frobenius norm (`frobSq`), Euclidean operator norm (`opNorm`), trace–norm inequalities
  (`norm_trace_le_rank_mul_opNorm`, `norm_trace_sq_le_rank_mul_frobSq`), Schatten-`∞` and Frobenius
  crossing lower bounds (`mul_le_rank_mul_opNorm_add`, `mul_le_max_mul_opNorm_add`,
  `sq_mul_le_add_mul_frobSq_add`), scaled orthogonal outer-product specification
  (`IsScaledProjectorSpec`, `scaledOrthogonalOuterSum_props`), and the exact Hermitian-projector
  saturation characterization (`IsHermitianProjector`, `sq_mul_eq_add_mul_frobSq_add_iff`).
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.PsdSandwich`:
  real, complex, and unscaled-integer PSD-to-SoS crossing sandwich bounds
  (`minBilinearSosRank_le_two_mul_minPsdCrossingRank_real`,
  `minPsdCrossingRank_real_le_minBilinearSosRank`,
  `minBilinearSosRank_le_four_mul_minPsdCrossingRank_complex`,
  `minPsdCrossingRank_complex_le_minBilinearSosRank`,
  `isBilinearSosDecomp_of_isIntPsdCrossingDecomp`,
  `minBilinearSosRank_int_le_of_isIntPsdCrossingDecomp`) together with exact saturation witnesses
  at `(2, 2; 1, 1)` (proving `minPsdCrossingRank 𝕜 2 = 1` and `minBilinearSosRank ℝ 2 = 2`),
  quaternion `(4, 4; 4, 4)`, and Koszul `(4, 6; 4, 4)` (`IsCrossingSaturation`).

## Main results

* `Cslib.Matrix.PartialTransposeCrossing.rank_partialTransposeRight_swapMatrix`
* `Cslib.Matrix.PartialTransposeCrossing.hasPartialTransposeSplit_iff_hasTransposeSplit`
* `Cslib.Matrix.PartialTransposeCrossing.hasPartialTransposeSplit_iff_hasRealignSwapSplit`
* `Cslib.Matrix.PartialTransposeCrossing.hasTransposeSplit_iff_exists_residual_finrank_le`
* `Cslib.Matrix.PartialTransposeCrossing.choose_two_le_of_hasTransposeSplit_le_one`
* `Cslib.Matrix.PartialTransposeCrossing.hasTransposeSplit_one_choose_two`
* `Cslib.Matrix.PartialTransposeCrossing.mul_le_max_mul_opNorm_add`
* `Cslib.Matrix.PartialTransposeCrossing.sq_mul_le_add_mul_frobSq_add`
* `Cslib.Matrix.PartialTransposeCrossing.sq_mul_eq_add_mul_frobSq_add_iff`
* `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_le_two_mul_minPsdCrossingRank_real`
* `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank_real_le_minBilinearSosRank`
* `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_le_four_mul_minPsdCrossingRank_complex`
* `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank_complex_le_minBilinearSosRank`
* `Cslib.Matrix.PartialTransposeCrossing.isBilinearSosDecomp_of_isIntPsdCrossingDecomp`
* `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_int_le_of_isIntPsdCrossingDecomp`

## Implementation notes

Splitting the theory across four layered submodules isolates purely algebraic crossing triality
(`Triality`) and the all-field rank-one barrier (`RankOne`) from Hilbert-space analysis
(`SchattenBounds`) and multivariate-polynomial PSD-to-SoS reductions (`PsdSandwich`), while
preserving the original `Cslib.Matrix.PartialTransposeCrossing` namespace for downstream callers.

## References

* [P. Hrubeš, A. Wigderson, and A. Yehudayoff, *Non-commutative Circuits and the Sum-of-Squares
  Problem*][HrubesWigdersonYehudayoff2010], §1
-/
