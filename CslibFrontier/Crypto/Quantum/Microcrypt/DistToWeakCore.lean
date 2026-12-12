/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore.HashPuzzle
public import CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore.FixedK
public import CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore.SelfEst

/-!
# Probability-Level `DistOWPuzz ⇒ Weak OWPuzz` Reduction Step

Umbrella module re-exporting the intermediate probability-level, black-box reduction step over
finite `PMF` distributions and unbounded `PMF` maps, turning any 1-bit distributional puzzle
sampler `S : PMF (P × Bool)` into a hashed weak one-way puzzle. It does **not** instantiate
uniform `BQP`/`QPT` machine classes or runtime/efficiency certificates (and is therefore not the
cited complexity-theoretic theorem of [ChungGoldinGray2024] §10.2 Theorem 33, which builds strong
one-way puzzles from QPT distributional one-way puzzles via KL hardness and security amplification;
lifting these probability-level steps to uniform machine classes is tracked in #12301).

## Sub-modules

* `CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore.HashPuzzle`: distributional and weak
  one-way puzzle interfaces, rare-bit-clipped typical answer sets (`IsTypicalAnswer`), the
  2-universal linear hash weak one-way puzzle (`hashWeakOWPuzz`), completeness and averaging
  bounds, and the exact-match phase transition (`exactMatchProb_le_of_low_k`,
  `exactMatchProb_ge_of_high_k`).
* `CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore.FixedK`: fixed-`k`, zero-verifier-call
  black-box inverter (`fixedKInverter`), conditioned KL divergence, product-reference KL
  superadditivity + coordinatewise Pinsker, leftover hash lemma (`hashLhlError`), and the
  non-asymptotic fixed-`k` reduction (`distOWPuzz_to_weakOWPuzz_fixedK`).
* `CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore.SelfEst`: advice-free,
  zero-verifier-call self-estimating inverter (`selfEstInverter`, `distOWPuzz_to_weakOWPuzz_core`),
  asymptotic hashed weak OWPuzz ensemble (`hashWeakOWPuzzEnsemble`), negligible completeness
  (`hashWeakOWPuzzEnsemble_negligible_completeness`), and asymptotic reduction + chaining with
  `SamplingOWPuzzCore` (`isWeakOWPuzz_of_selfEstInverter_fail`,
  `isWeakOWPuzz_of_zeroProbApproximator_fail`).

## Implementation notes

* Keeping `DistToWeakCore` as a clean re-export root preserves the single-import entry point for
  downstream clients while isolating the three layers of the proof: (1) puzzle definition,
  typicality, and exact-match phase transition; (2) fixed-`k` conditioned-KL + LHL inversion; and
  (3) advice-free threshold self-estimation and asymptotic schedule instantiation.
* Only `SelfEst` imports `SamplingOWPuzzCore` and `Cslib.Crypto.Negligible`, keeping the core
  non-asymptotic probability modules decoupled from the asymptotic chaining layer.

## References

* [K.-M. Chung, E. Goldin, M. Gray, *On Central Primitives for Quantum Cryptography with
  Classical Communication*][ChungGoldinGray2024], Section 4.1 (Definition 1) and Section 10.2
  (Definition 17, Theorem 33, `arXiv:2402.17715v2`).
* [R. Impagliazzo, M. Luby, *One-Way Functions are Essential for Complexity Based
  Cryptography*][ImpagliazzoLuby1989].
* [D. Khurana, K. Tomer, *Founding Quantum Cryptography on Quantum Advantage, or, Towards
  Cryptography from #P-Hardness*][KhuranaTomer2025].
-/
