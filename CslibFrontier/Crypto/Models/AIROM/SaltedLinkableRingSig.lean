/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Comp
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.SaltFresh
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Separation
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Examples

/-!
# Salted Random-Oracle Linkable Ring Signatures in `BF-ROM` and `AI-ROM`

This umbrella module re-exports a CryptoNote / LSAG-style linkable ring signature over a salted
random oracle, with deterministic key image `I = sk * h(pk)` for the tag point
`h(pk) = toPt (H (a, inl (tagImg pk)))` and salted ring challenges
`toSc (H (a, inr (ring, I, m, L, R)))`, from
`CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.{Defs,Comp,Games,SaltFresh,Bounds,
Asymptotic,Separation,Examples}`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedLRSSpec`, `Cslib.Crypto.AIROM.SaltedLRSSig`,
  `Cslib.Crypto.AIROM.saltedLrsVerify`, `Cslib.Crypto.AIROM.saltedLrsSign`,
  `Cslib.Crypto.AIROM.saltedLrsLink`: the scheme.
* `Cslib.Crypto.AIROM.saltedLrsForgeGame`, `Cslib.Crypto.AIROM.saltedLrsAnonGame`: adaptive
  `q`-signing-query unforgeability and signer-anonymity `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltFreshSearchBound`, `Cslib.Crypto.AIROM.SaltFreshDistBound`: salt-fresh
  `BF-ROM` premises.

## Main results

* `Cslib.Crypto.AIROM.saltedLrsVerify_sign`, `Cslib.Crypto.AIROM.saltedLrsLink_sign_sign`:
  exact verification and linkability correctness.
* `Cslib.Crypto.AIROM.saltedLrsLink_of_binds`: double-sign linkability soundness.
* `Cslib.Crypto.AIROM.bfrom_salted_search_le`, `Cslib.Crypto.AIROM.bfrom_salted_dist_le`: generic
  salt-freshness reduction losing `P / |Salt|`.
* `Cslib.Crypto.AIROM.airom_saltedLrsForge_le_two`, `Cslib.Crypto.AIROM.airom_saltedLrsAnon_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedLrsForge`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedLrsAnon`: concrete and asymptotic `AI-ROM` security.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_lrs_separation`: unsalted forging probability `1` versus
  salted forging probability below `1 / 2` for zero-query preprocessing adversaries.
-/
