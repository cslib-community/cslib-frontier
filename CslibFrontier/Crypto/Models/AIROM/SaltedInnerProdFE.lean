/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.ZeroQuery
public import CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.AIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.Separation

/-!
# Salted Random-Oracle Inner-Product Functional Encryption in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the Abdalla-Bourse-De Caro-Pointcheval-style salted random-oracle
DDH-based Inner-Product Functional Encryption (IPFE) formalization over an additive `F`-module
`(G, g)` with domain-separated salted RO mask `H : Salt x ((Fin ell -> G) x G) x Fin ell -> G`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.Defs`: scheme algorithms, exact
  inner-product decryption correctness (`saltedIPFEDecrypt_encrypt`), wrong-salt mismatch identity,
  selective IND-CPA experiments/games (with up to `q` adaptive pre- and post-challenge functional
  key queries), pre-challenge mask-hitting experiment/game, trapdoor-free DDH target games, and
  query-count bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.ZeroQuery`: unconditional `T = 0` `(P, 0)`-
  `BF-ROM` selective IND-CPA bound (`bfrom_saltedIPFE_zero_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.BFROM`: unconditional `(P, T)`-`BF-ROM`
  pre-challenge mask-hitting bound (`bfrom_saltedIPFEPreHit_le`), and conditional `#25914`
  `(P, T)`-`BF-ROM` selective IND-CPA reduction to the trapdoor-free DDH target games.
* `CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.AIROM`: unconditional `T = 0` and
  conditional `#25914` `(S, T)`-`AI-ROM` bounds, pre-challenge mask-hitting `AI-ROM` lift via
  `AIROM.airom_to_bfrom_search_two_of_le`, junk-free `S = 0` pure-ROM corollaries, sharp
  `Filter.Eventually` `Negligible` lifts via `AIROM.PolyLift`, and closed `T = 1` concrete and
  asymptotic non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing attack with exact advantage `1`, concrete `ZMod 2` (`ell = 2`,
  `S = 8`, `T = 0`) salted-vs-unsalted separation (`1` vs `< 1 / 4`), and negative witnesses for
  every game/experiment.
-/
