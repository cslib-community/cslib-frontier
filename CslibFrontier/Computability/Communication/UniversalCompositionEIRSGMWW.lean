/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.UniversalComposition.Adversary
public import CslibFrontier.Computability.Communication.UniversalComposition.CostModel
public import CslibFrontier.Computability.Communication.UniversalComposition.EIRS

/-!
# Unconditional KRW Universal-Relation and Function-with-Universal Composition Lower Bounds

Umbrella module re-exporting unconditional communication-complexity and protocol-leaf lower bounds
for the consistency-promised leaf-only KRW relations `KWUniversalCompose f n` (`KW_f ⋄_{KRW} U_n`),
`KRWUniversalCompose m n` (`U_m ⋄_{KRW} U_n`), and `KRWIterUniversalRel [m, n]` from
`CslibFrontier/Computability/Communication/KRWUniversal.lean`
[EdmondsImpagliazzoRudichSgall2001, HastadWigderson1993, GavinskyMeirWeinsteinWigderson2017,
KorothMeir2018]:

* `CslibFrontier.Computability.Communication.UniversalComposition.CostModel`: two-level carrier
  equivalences (`krwIterInputPairEquiv`, `krwIterOutputPairEquiv`,
  `ecomplexity_krwIterUniversalRel_pair_eq`) and submatrix splicing / leaf-bit averaging
  (`krwSplitSubMatrix`, `krwSplice`, `two_pow_mul_cost_le_of_bit_bound`).
* `CslibFrontier.Computability.Communication.UniversalComposition.Adversary`: Walsh–Fourier–Hoffman
  non-equality tensor bound (`card_mul_card_le_of_forall_exists_eq`), per-leaf fiber bounds, and
  unconditional derangement and Hamming-1 rectangle-tiling and communication-depth lower bounds
  (`two_pow_pred_le_relTilingNumber_krwUniversalCompose`,
  `mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose`,
  `pred_le_ecomplexity_krwUniversalCompose_left`,
  `clog_add_sub_one_le_ecomplexity_krwUniversalCompose`).
* `CslibFrontier.Computability.Communication.UniversalComposition.EIRS`: unconditional GMWW17 /
  Koroth–Meir `KW_f ⋄_{KRW} U_n` leaf-count and depth lower bounds
  (`two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose`,
  `two_pow_mul_formulaSize_le_mul_minLeafCount_kwUniversalCompose`,
  `clog_formulaSize_add_le_ecomplexity_kwUniversalCompose`,
  `formulaDepth_div_four_add_le_ecomplexity_kwUniversalCompose`,
  `exists_hard_function_formulaDepth_add_le_ecomplexity_kwUniversalCompose`) and EIRS01 /
  Håstad–Wigderson `U_m ⋄_{KRW} U_n` and `KRWIterUniversalRel [m, n]` lower bounds
  (`exists_add_le_ecomplexity_krwUniversalCompose`,
  `exists_add_le_ecomplexity_krwIterUniversalRel_pair`).

## References

* [J. Edmonds, R. Impagliazzo, S. Rudich, and J. Sgall, *Communication complexity towards lower
  bounds on circuit depth*][EdmondsImpagliazzoRudichSgall2001]
* [D. Gavinsky, O. Meir, O. Weinstein, and A. Wigderson, *Toward Better Formula Lower Bounds: The
  Composition of a Function and a Universal Relation*][GavinskyMeirWeinsteinWigderson2017]
* [J. Håstad and A. Wigderson, *Composition of the Universal Relation*][HastadWigderson1993]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [S. Koroth and O. Meir, *Improved Composition Theorems for Functions and
  Relations*][KorothMeir2018]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
-/
