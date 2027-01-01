/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.IntCtxt
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.IndCpa
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.IndCca
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Separation

/-!
# Salted Random-Oracle Deterministic Authenticated Key Wrapping in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Defs`: domain-separated synthetic-IV (SIV)
  salted deterministic key-wrapping scheme (`saltedKeyWrap`, `saltedKeyUnwrap`), exactness and
  injectivity (`saltedKeyUnwrap_wrap`, `saltedKeyWrap_injective`), adaptive `INT-CTXT`, `IND$-CPA`,
  and `IND-CCA` experiments and `AI-ROM` games, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.IntCtxt`: `(P, T)`-`BF-ROM` and
  `(S, T)`-`AI-ROM` `INT-CTXT` bounds (`bfrom_saltedKeyWrap_intCtxt_le`,
  `airom_saltedKeyWrap_intCtxt_le`) and asymptotic `Negligible` lift
  (`negligible_airom_saltedKeyWrap_intCtxt`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.IndCpa`: `(P, T)`-`BF-ROM` and
  `(S, T)`-`AI-ROM` `IND$-CPA` bounds (`bfrom_saltedKeyWrap_indCpa_le`,
  `airom_saltedKeyWrap_indCpa_le`), asymptotic lift (`negligible_airom_saltedKeyWrap_indCpa`), and
  shared blind-simulation helpers.
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.IndCca`: `(P, T)`-`BF-ROM` and
  `(S, T)`-`AI-ROM` `IND-CCA` bounds (`bfrom_saltedKeyWrap_indCca_le`,
  `airom_saltedKeyWrap_indCca_le`) and asymptotic lift (`negligible_airom_saltedKeyWrap_indCca`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Separation`: zero-RO-query preprocessing
  attacks on the unsalted (`Salt = Unit`) scheme, the concrete separation witness
  `salted_vs_unsalted_keyWrap_separation` (`>= 1/2` unsalted vs `< 1/4` salted across `INT-CTXT`,
  `IND$-CPA`, and `IND-CCA`), and non-vacuity and boundary witnesses.
-/
