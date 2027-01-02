/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.IndCpa
public import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.IndUpd
public import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.Separation

/-!
# Salted Random-Oracle Updatable Encryption in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the symmetric-epoch salted random-oracle updatable encryption
formalization:

* `CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.Defs`: oracle domain, ciphertexts,
  update tokens, exact single- and multi-epoch update correctness (`ueDec_enc`,
  `ueUpdate_tokGen_eq_enc`, `ueUpdatePath_eq_enc`, `ueDec_updatePath`), token-graph corruption
  boundary (`ueComponent`), adaptive `IND$-CPA` games, query bounds, and the exact `q = 0`
  zero-advantage edge case.
* `CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.IndCpa`: concrete `(P, T)`-`BF-ROM`,
  junk-free pure-`ROM` and `S = 0` `AI-ROM`, general and balanced square-root `(S, T)`-`AI-ROM`,
  and asymptotic `Negligible` adaptive `IND$-CPA` security bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.IndUpd`: adaptive `IND-UPD`
  (fresh-vs-updated ciphertext unlinkability) experiments, games, reduction to `IND$-CPA`, and
  matching `BF-ROM`, pure-`ROM`, `AI-ROM`, and asymptotic `Negligible` bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.Separation`: zero-RO-query preprocessing
  attacks breaking the unsalted (`Salt = Unit`) scheme on both `IND$-CPA` and `IND-UPD`, the
  concrete separation witness `salted_vs_unsalted_ue_separation`, and closed non-vacuity and
  edge-case examples.
-/
