/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.QuantumFingerprinting.SwapTest
public import CslibFrontier.Computability.Communication.QuantumFingerprinting.Fingerprinting
public import CslibFrontier.Computability.Communication.QuantumFingerprinting.PrivateCoinSMP

/-!
# Exponential quantum-vs.-classical SMP separation via quantum fingerprinting

Barrel re-exporting the unconditional exponential separation between quantum and classical
private-coin simultaneous-message-passing (SMP) communication complexity for the `n`-bit equality
function `Cslib.Communication.equality` (`O(log n)` qubits vs. `Ω(√n)` classical bits)
[BuhrmanCleveWatrousDeWolf2001], [BabaiKimmel1997], [deWolf2019], [Watrous2018],
[KushilevitzNisan1997]:

1. `QuantumFingerprinting.SwapTest`: exact quantum SWAP test (`swapTestCircuit`,
   `swapTestCircuit_eval_apply`, `norm_sq_swapInitState`).
2. `QuantumFingerprinting.Fingerprinting`: SWAP-test acceptance/rejection probabilities and
   Reed–Solomon basis-index quantum fingerprinting (`swapTest_acceptProb_eq`,
   `swapTest_rejectProb_eq`, `rsFingerprint`, `rsFingerprint_swapTest_completeness`,
   `rsFingerprint_swapTest_soundness`, `exists_prime_quantumFingerprint_equality`).
3. `QuantumFingerprinting.PrivateCoinSMP`: Babai–Kimmel `Ω(√n)` classical private-coin SMP lower
   bound (`PrivateCoinSMP`, `PrivateCoinSMP.card_image_le_two_pow_mul`,
   `PrivateCoinSMP.sqrt_lower_bound_equality`,
   `PrivateCoinSMP.sqrt_div_sub_one_le_of_computes_equality`).

## References

* [L. Babai, P. G. Kimmel, *Randomized Simultaneous Messages: Solution of a Problem of Yao in
  Communication Complexity*][BabaiKimmel1997]
* [H. Buhrman, R. Cleve, J. Watrous, R. de Wolf, *Quantum Fingerprinting*]
  [BuhrmanCleveWatrousDeWolf2001]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [E. Kushilevitz, N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
-/
