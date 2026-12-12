/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.BasisZeroing
public import CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.SpectralDiscrepancy
public import CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.MinorityContraction
public import CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.GavinskyLovett

/-!
# Log-Rank, Discrepancy, Minority Contraction, and Gavinsky–Lovett Protocol Bridges

Umbrella module re-exporting four public submodules around the log-rank conjecture
(`Cslib.Communication.LogRankConjecture`), backed by the shared internal Lovett–Sheppard
Gaussian hyperplane-rounding engine (`LogRankDiscrepancyProtocol.GaussianRounding`, also reused
by `CslibFrontier.Computability.Communication.LogRankUpperBound`), working directly on canonical
`Cslib.Communication.Protocol.ecomplexityFun`, `Cslib.Communication.PublicCoin.ecomplexityFun`,
`Cslib.Communication.PrivateCoin.ecomplexityFun`, `Cslib.Communication.discrepancy`,
`Cslib.Communication.gamma2Norm`, `Cslib.Communication.marginComplexity`, and `Matrix.rank`:

1. `CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.BasisZeroing`:
   real-density submatrix Nisan–Wigderson protocol compiler
   (`ecomplexityFun_le_of_submatrix_real_density`), exact basis-zeroing over any field
   (`exists_zero_rectangle_of_rank_mul_nnz_le`), and almost-monochromatic-to-monochromatic
   reductions (`exists_monochromatic_of_almost_monochromatic`,
   `exists_monochromatic_subrectangle_of_almost_monochromatic`).
2. `CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.SpectralDiscrepancy`:
   real singular value decomposition (`RealSVD`, `realSVD`), spectral and `γ₂`/margin rank bounds
   (`card_mul_card_le_rank_mul_l2_opNorm_sq`, `gamma2Norm_le_sqrt_rank`,
   `marginComplexity_le_sqrt_rank`), universal discrepancy lower bounds
   (`one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy`,
   `one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy`), `c`-heavy biased rectangles
   (`exists_heavy_biased_rectangle_of_discrepancy`, `exists_heavy_biased_rectangle_of_rank`), and
   the 2-bit weak-advantage public-coin protocol
   (`PublicCoin.ecomplexityFun_weak_advantage_le_two_of_rank`).
3. `CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.MinorityContraction`:
   `minorityCount`, `SubmatrixMinorityContraction`, iterated contraction to `SubmatrixMonoDensity`
   and Lovett-style `O(√r · log r)` compilation (`submatrixMonoDensity_of_minorityContraction`,
   `ecomplexityFun_le_lovett_sqrt_clog_of_minorityContraction`), the `ZMod 2` inner-product
   refutation (`rank_communicationMatrix_zmod_two_dotProduct_le`,
   `not_forall_submatrixMinorityContraction_zmod_two`), and the non-circular real Gaussian
   hyperplane-rounding discharge (`submatrixMinorityContraction_real`).
4. `CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.GavinskyLovett`:
   Gavinsky–Lovett deterministic-vs-randomized rank bridges
   (`submatrixMonoDensity_of_publicCoin_ecomplexityFun_le`,
   `ecomplexityFun_le_of_publicCoin_ecomplexityFun_le`, `ecomplexityFun_le_publicCoin_mul_clog_sq`,
   `ecomplexityFun_le_privateCoin_mul_clog_sq`) and exact Log-Rank Conjecture equivalences
   (`logRankConjecture_iff_randomizedLogRankConjecture`,
   `logRankConjecture_iff_polylogMonochromaticDensity`).

## Implementation notes

* The split isolates heavy analysis and probability dependencies (real spectral theory, SDP
  duality, and Gaussian measure theory) into `SpectralDiscrepancy` and the shared
  `GaussianRounding` engine, avoiding duplicate SVD/Sheppard proofs between
  `LogRankUpperBound` and `LogRankDiscrepancyProtocol`.
* All public declarations live in `Cslib.Communication`, so importing this umbrella module provides
  the full API surface.

## References

* [N. Nisan and A. Wigderson, *On Rank vs. Communication Complexity*][NisanWigderson1995]
* [L. Lovász and M. Saks, *Communication complexity and combinatorial lattice
  theory*][LovaszSaks1993]
* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
* [S. Lovett, *Communication is Bounded by Root of Rank*][Lovett2016]
* [B. Sudakov and I. Tomon, *Matrix Discrepancy and the Log-Rank Conjecture*][SudakovTomon2025]
* [D. Gavinsky and S. Lovett, *En Route to the Log-Rank Conjecture: New Reductions and Equivalent
  Formulations*][GavinskyLovett2014]
-/
