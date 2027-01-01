/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Unconditional
public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Planting
public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.AIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Separation

/-!
# Salted Random-Oracle Wesolowski VDF in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted random-oracle Wesolowski-style Verifiable Delay Function
formalization over an abstract commutative group `G` (`vdfEval x t = x ^ (2 ^ t)`, Fiat-Shamir
prime challenge `l = lOf (H (a, (x, y, time)))`, proof `pi = x ^ (2 ^ t / l)`, verification
`pi ^ l * x ^ (2 ^ t % l) = y`):

* `CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Defs`: structured statement/claim records,
  exact completeness (`vdfVerify_eval`, `saltedVdfVerify_prove`), exact algebraic root-extraction
  characterization (`vdfVerify_iff_root`, `vdf_extract_root`), order/uniqueness lemmas
  (`vdfVerify_eq_eval_of_no_root`, `vdfVerify_eq_eval_of_card_dvd`, `vdfVerify_unique_proof`,
  `vdf_order_properties`, `card_prime_divisors_le_log2`, `card_vdfVerify_le_one_of_lt_orderOf`),
  adaptive soundness and prime-divisor hitting experiments/games, two-stage adaptive-root
  extraction game (`saltedVdfAdaptiveRootGame`), and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Unconditional`: unconditional `(P, T)`-`BF-ROM`
  sticky-latch bad-challenge bound (`bfrom_saltedVdfAnyBad_le`), prime-challenge order-divisor
  bounds (`bfrom_saltedVdfDivisorHit_le`, `bfrom_saltedVdfDivisorHit_le_of_prime_card`), and
  zero-RO-query group soundness bounds (`bfrom_saltedVdfSoundness_zero_queries_le`,
  `bfrom_saltedVdfSoundness_zero_queries_le_of_prime_card`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Planting`: per-index salt-slice cylinder-sum
  target-planting coupling (`vdfTrack_after_target_le_root`, `expected_saltedVdfTrack_le_root`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Reduction`: concrete `(P, T)`-`BF-ROM` adaptive
  root-extraction reduction (`bfrom_saltedVdfSoundness_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedVDF.AIROM`: concrete `(S, T)`-`AI-ROM`, balanced
  square-root, junk-free `S = 0` pure-`ROM`, and sharp `Filter.Eventually` asymptotic `Negligible`
  lifts for both unconditional prime-divisor hitting and conditional adaptive-root soundness
  reduction steps.
* `CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Separation`: zero-RO-query unsalted (`Salt = Unit`)
  preprocessing break (`succProbability_unsaltedVdfCheatAdversary_eq_one`), concrete separation
  witness (`salted_vs_unsalted_vdf_separation`: `= 1` unsalted vs `< 1 / 4` salted at `T = 0` and
  `T = 1`), closed `T = 1` non-vacuity examples, and a low-order group counterexample.
-/
