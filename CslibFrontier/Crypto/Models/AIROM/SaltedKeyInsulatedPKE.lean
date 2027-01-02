/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.QueryBounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.HitOWF
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.AIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Separation

/-!
# Salted Random-Oracle Key-Insulated PKE in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the Dodis-Katz-Xu-Yung-style period-indexed key-insulated public-key
encryption scheme over a domain-separated salted random oracle
`H : ((Salt x K x Period) + (Salt x Period x PKt x R)) -> BitString kLen`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs`: scheme primitives, exact
  key-update correctness, epoch independence, period decryption correctness, adaptive pre- and
  post-challenge period-compromise experiments, `AI-ROM` games, and trapdoor-free single-period
  OWF extraction experiments.
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.QueryBounds`: oracle query-count
  upper bounds for all loops and experiments.
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.BFROM`: concrete `(P, T)`-`BF-ROM`
  real-vs-ideal, IND$-CPA, and left-vs-right IND-CPA bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.HitOWF`: pre- and post-challenge split,
  trapdoor-free preimage extraction, exact `|Period|` reduction to `kiSinglePeriodOWFExp`, and
  unconditional `T = 0` bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.AIROM`: concrete `(S, T)`-`AI-ROM`
  bounds, balanced square-root `T = 0` bound, junk-free `S = 0` pure-ROM corollaries, and sharp
  `Filter.Eventually` `Negligible` lifts (with scope disclosure citing #25914).
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing breaks, concrete `Period = Fin 2` separation witness, and closed
  `T = 1` non-vacuity and winning witnesses.
-/
