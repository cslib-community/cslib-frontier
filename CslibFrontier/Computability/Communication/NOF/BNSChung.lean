/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.BNSChung.Criterion
public import CslibFrontier.Computability.Communication.NOF.BNSChung.Bounds

/-!
# The sharp `(k - 1)`-cube BNS–Chung discrepancy criterion

Barrel re-exporting the anchor `(k - 1)`-cube expectations and weighted correlation core
(`NOF.BNSChung.Criterion`) together with the `(k - 1)`-cube discrepancy criterion
(`discrepancy_pi_pow_pred_le`, `discrepancy_uniformOfFintype_pow_pred_le`), resulting
communication-complexity lower bounds, and sharper `4 ^ (k - 1)` bounds for `NOF.gip`
(`NOF.BNSChung.Bounds`) [Raz2000], [Jukna2012], [BabaiNisanSzegedy1992], [Chung1990].

## Main definitions

* `Cslib.Communication.NOF.anchorCubeExpectationPMF`: the sharp `(k - 1)`-cube expectation
  relative to an anchor player `i₀` under a product distribution `PMF.pi ν`.
* `Cslib.Communication.NOF.anchorCubeExpectation`: its uniform-distribution specialization.

## Main results

* `Cslib.Communication.NOF.discrepancy_pi_pow_pred_le`,
  `Cslib.Communication.NOF.discrepancy_uniformOfFintype_pow_pred_le`,
  `Cslib.Communication.NOF.anchorCubeExpectation_sq_le_cubeExpectation`: sharp `(k - 1)`-cube
  BNS–Chung discrepancy criterion refining `NOF.cubeExpectation`.
* `Cslib.Communication.NOF.PublicCoin.log_bound_of_anchorCubeExpectation_le`,
  `Cslib.Communication.NOF.Protocol.log_bound_of_anchorCubeExpectation_le`: logarithmic
  communication-complexity lower bounds sharpening [Raz, §3, Theorem 3.1][Raz2000].
* `Cslib.Communication.NOF.anchorCubeExpectation_gip`,
  `Cslib.Communication.NOF.Protocol.le_four_pow_pred_mul_of_ecomplexityFun_gip_le`,
  `Cslib.Communication.NOF.PublicCoin.lt_four_pow_pred_mul_of_ecomplexityFun_gip_le`: sharper
  `4 ^ (k - 1)` BNS lower bounds for `NOF.gip`.

## References

* [R. Raz, *The BNS–Chung criterion for multi-party communication complexity*, Computational
  Complexity 9(2), pp. 113–122][Raz2000]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
* [F. R. K. Chung, *Quasi-random classes of hypergraphs*][Chung1990]
-/
