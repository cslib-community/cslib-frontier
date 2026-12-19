/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Falcon.QROM.GPVTrapdoor
public import CslibFrontier.Crypto.Computational.Falcon.QROM.FalconEUFCMA

/-!
# FALCON Hash-and-Sign Security in the Quantum Random Oracle Model

Umbrella module re-exporting the FALCON QROM formalization following [JacksonMiller2026]
(*Bounding the Security of the FALCON Signature Scheme in the Quantum Random Oracle Model*,
IACR ePrint 2026/3034 / `arXiv:2611.33666v2`, revised 2026-12-14):

* `CslibFrontier.Crypto.Computational.Falcon.QROM.GPVTrapdoor`: infinite-domain
  `PreimageTrapdoor` abstraction, salted `Sign` vs `Sign⁺` rejection-sampling analysis
  (`tsum_tsub_saltReuse_saltResample`, `closeTo_saltReuse_saltResample_of_closeTo_tail`,
  `closeTo_iid_saltReuse_saltResample`), and key-conditioned expectation
  (`keyConditioned_expect_le`).
* `CslibFrontier.Crypto.Computational.Falcon.QROM.FalconEUFCMA`: negacyclic `rotMatrix`
  invertibility and NTRU unimodular kernel equivalence (`NTRUTrapdoor`,
  `signingRelation_zero_iff_exists_coords`,
  `falconVerificationMatrix_mulVec_eq_zero_iff_exists_coords`, `coords_unique`,
  `exists_nonzero_coords_of_verify_collision`), single-target Hermite-form R-ISIS and NTRU learning
  (`FalconRISISRelation`, `verify_eq_true_iff_exists_risis`, `falconRISISGame`,
  `falconNTRUAdvantage`), axiom-free QROM reductions and Rényi sampler loss on canonical
  `Cslib.Crypto.Falcon.verify` (`falcon_qrom_unconditional_le`,
  `falcon_qrom_keyConditioned_unconditional_le`, `falcon_qrom_unconditional_keyAvg_le`,
  `falcon_qrom_renyi_sampler_loss`), and certified concrete parameters
  (`FalconQROMParams.{falcon512, falcon1024, jm26SL1, jm26SL45}`,
  `falcon_qrom_concrete_bound_of_params`, `jm26_computational_threshold`).

General scheme-independent foundations used by this directory live in their canonical homes:
`CslibFrontier.Probability.Renyi.TrapdoorLoss`, `CslibFrontier.Crypto.Game.Renyi`,
`CslibFrontier.Algorithms.LatticeReduction.SampleD.Renyi`,
`CslibFrontier.Crypto.Quantum.QROM.ProductMeasureReprogram`, and
`CslibFrontier.Crypto.Computational.SIS.ISIS`.

## References

* [K. A. Jackson and C. A. Miller, *Bounding the security of the FALCON signature scheme in the
  quantum random oracle model*][JacksonMiller2026], IACR ePrint 2026/3034 (`arXiv:2611.33666v2`,
  revised 2026-12-14).
-/
