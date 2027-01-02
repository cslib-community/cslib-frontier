/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.PRF
public import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Combiner
public import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.DomSepCombiner
public import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Separation

/-!
# Salted Random-Oracle Dual-PRF and Key Combiner in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Defs`: salted dual-PRF
  `saltedDualPrf H a k1 k2 = H (a, k1, k2)`, domain-separated two-stage key combiner
  `saltedDomSepCombine H a ctx k1 k2 = H (a, Sum.inr (H (a, Sum.inl (k1, k2)), ctx))`,
  key-swap reindexing helpers, left/right PRF and combiner experiments and games, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.PRF`: unconditional adaptive `q`-query
  left-key PRF bounds in `(P, T)`-`BF-ROM`, `(S, T)`-`AI-ROM`, pure-ROM (`S = 0`), balanced
  square-root, and asymptotic `Negligible` regimes, plus right-key bounds via key-swap symmetry.
* `CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Combiner`: unconditional robust key-combiner
  IND$ security for `saltedDualPrf` (as `q = 1` corollaries) in both left-honest and right-honest
  regimes.
* `CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.DomSepCombiner`: unconditional robust
  key-combiner IND$ security for `saltedDomSepCombine` (two-hop resampling) in both left-honest
  and right-honest regimes.
* `CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Separation`: zero-RO-query preprocessing
  attacks on unsalted (`Salt = Unit`) left-key and right-key dual-PRF, concrete separation witness,
  and closed `T = 1` distinguishing and positive-bound witnesses.
-/
