/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Separation

/-!
# Salted Random-Oracle Deterministic PKE (Encrypt-with-Hash) in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted Bellare-Boldyreva-O'Neill Encrypt-with-Hash (`EwH`)
construction `saltedEwHEnc E H a pk m = E.enc pk m (H (a, pk, m))`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Defs`: abstract `BasePKE`, exact decryption
  correctness (`saltedEwHDec_enc`), determinism / injectivity (`saltedEwHEnc_eq_of_oracle_eq`,
  `saltedEwHEnc_injective_msg`, `saltedEwHEnc_eq_iff`), marginal min-entropy links to
  `Cslib.Probability.PMF.minEntropy`, multi-message (`q`-tuple) and `PRIV1-CDA` games, query
  bounds, and underlying randomized PKE `IND-CPA` games (`basePkeMultiIndCpaGame`,
  `basePkeIndCpaGame`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.BFROM`: unconditional `T = 0` bounds, explicit
  `ewhHitAdv` and `ewhFwdAdv` reductions, concrete `(P, T)`-`BF-ROM` real-vs-rand bounds, and
  multi-message distinct-tuple `PRIV-CDA` / single-message `PRIV1-CDA` reduction steps.
* `CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Bounds`: unconditional `T = 0` `AI-ROM` bounds,
  concrete `(S, T)`-`AI-ROM` reduction steps, and junk-free `S = 0` pure-ROM corollaries.
* `CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Asymptotic`: sharp `Filter.Eventually`
  `Negligible` lifts at the single balanced budget `balancedBudget`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing break (`= 1 / 2`) and unconditional `T = 0` separation against
  `Salt = BitString 12` (`< 1 / 4`).

**Scope disclosure (tracking issue #25914):** Conditional `*_of_pke_le` theorems assume bounds
directly on `basePkeMultiIndCpaGame` instantiated with the proof-built reductions `ewhHitAdv` and
`ewhFwdAdv` without an adversary efficiency class or reduction efficiency certificate; standalone
computational `IND-CPA` -> `PRIV-CDA` security remains open.
-/
