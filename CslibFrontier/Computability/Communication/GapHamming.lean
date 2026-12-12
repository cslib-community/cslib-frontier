/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.GapHamming.Projection
public import CslibFrontier.Computability.Communication.GapHamming.SpectralCore
public import CslibFrontier.Computability.Communication.GapHamming.Corruption
public import CslibFrontier.Computability.Communication.GapHamming.BinomialMass
public import CslibFrontier.Computability.Communication.GapHamming.GapOrth
public import CslibFrontier.Computability.Communication.GapHamming.LowerBound
public import CslibFrontier.Computability.Communication.GapHamming.Streaming

/-!
# Interactive Gap-Hamming Distance and Multi-Pass Streaming Lower Bounds

Umbrella module re-exporting the unrestricted interactive (multi-round) public-coin communication
complexity lower bounds `R_{1/3}(GHD_N) = Ω(N)` and `R_{1/3}(GHD_{N, g}) = Ω(min(N, N² / g²))`
for **Gap-Hamming Distance** [ChakrabartiRegev2012][Vidick2012][Sherstov2012], together with the
resulting `Ω(ε⁻² / p)` space lower bounds for `p`-pass randomized streaming algorithms
`(1 ± ε)`-approximating distinct elements `F₀` and all frequency moments `F_k` (`k ≠ 1`)
[Woodruff2004]:

* `CslibFrontier.Computability.Communication.GapHamming.Projection`: Gaussian-linearized
  exponential subspace-projection moment and tail bounds on `{-1, +1}ⁿ`
  (`sum_exp_subspace_proj_le`, `card_subspace_proj_ge_le`, `card_orthonormal_sq_le_half_le`).
* `CslibFrontier.Computability.Communication.GapHamming.SpectralCore`: Gram–Schmidt and AM–GM
  spectral anti-concentration for near-orthogonal cores (`card_filter_forall_abs_signInner_le`).
* `CslibFrontier.Computability.Communication.GapHamming.Corruption`: Sherstov's rectangle
  anti-concentration (`card_mul_card_le_of_almost_orthogonal`) and uniform rectangle corruption
  (`gapOrth_rectangle_corrupted`).
* `CslibFrontier.Computability.Communication.GapHamming.BinomialMass`: central binomial lower
  bound on uniform near-orthogonal probability (`uniform_signInner_small_ge`).
* `CslibFrontier.Computability.Communication.GapHamming.GapOrth`: `GapOrthRel`, partial-relation
  amplification (`amplify_partial_rel`), and `R_{1/3}(GAPORT_n) = Ω(n)`
  (`PublicCoin.le_mul_ecomplexity_gapOrth_add`).
* `CslibFrontier.Computability.Communication.GapHamming.LowerBound`: `GapHammingRel`,
  `gapHammingRel_mono`, `R_{1/3}(GHD_N) = Ω(N)` (`PublicCoin.le_mul_ecomplexity_gapHamming_add`),
  and tight parametric `Ω(N² / g²)` / `Ω(N / t²)` bounds
  (`PublicCoin.gapHamming_parametric_lower_bound`,
  `PublicCoin.gapHamming_normalized_gap_lower_bound`), decoupled from `Streaming.*`.
* `CslibFrontier.Computability.Communication.GapHamming.Streaming`: canonical multi-pass
  streaming bridge (`PublicCoin.ecomplexity_gapHamming_le_of_multiPass_freqMoment`) and
  `Ω(ε⁻² / p)` space lower bounds
  (`Cslib.Streaming.MultiPass.inv_sq_le_of_approx_freqMoment_one_third`,
  `Cslib.Streaming.MultiPass.inv_sq_le_of_approx_distinctElements_one_third`).

## References

* [A. Chakrabarti and O. Regev, *An Optimal Lower Bound on the Communication Complexity of
  Gap-Hamming-Distance*][ChakrabartiRegev2012]
* [T. Vidick, *A Concentration Inequality for the Overlap of a Vector on a Large Set, with
  Application to the Communication Complexity of the Gap-Hamming-Distance Problem*][Vidick2012]
* [A. A. Sherstov, *The Communication Complexity of Gap Hamming Distance*][Sherstov2012]
* [D. P. Woodruff, *Optimal Space Lower Bounds for All Frequency Moments*][Woodruff2004]
-/
