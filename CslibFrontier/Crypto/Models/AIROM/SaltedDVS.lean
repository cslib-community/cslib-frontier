/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.NonTransfer
public import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.AIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.Separation

/-!
# Salted Random-Oracle Strong Designated-Verifier Signatures in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the salted Diffie-Hellman Strong Designated-Verifier Signature
(SDVS) formalization from
`CslibFrontier.Crypto.Models.AIROM.SaltedDVS.{Defs,NonTransfer,BFROM,AIROM,Separation}`:

* `Defs`: shared-DH signing (`sign`), designated-verifier simulation (`simSign`), designated
  verification (`verify`), exact correctness (`verify_sign`), exact pointwise non-transferability
  (`simSign_eq_sign`), adaptive third-party EUF-CMA, DH-slice hitting, query-extraction CDH, and
  strong DVS pseudorandomness experiments/games, and query bounds.
* `NonTransfer`: adaptive `AI-ROM` verifier-transcript simulation indistinguishability
  (`saltedDvsNonTransferRealExperiment_eq_sim`, `saltedDvsNonTransferRealGame_eq_sim`,
  `advantage_saltedDvsNonTransfer_eq_zero`) even when exposing `(a, pkS, skV)`.
* `BFROM`: concrete `(P, T)`-`BF-ROM` adaptive third-party EUF-CMA and strong DVS
  pseudorandomness reductions (for arbitrary `g` and injective `k -> k smul g`, in both DH-slice
  hitting and CDH query-extraction forms), valid unconditionally at all boundaries `P = 0`,
  `q = 0`, `T = 0`, and `|Salt| = 1`.
* `AIROM`: concrete `(S, T)`-`AI-ROM` reduction steps (`1 <= P`, `0 < slack`), junk-free
  `S = 0` pure-ROM corollaries, and sharp `Filter.Eventually` `Negligible` asymptotic reduction
  steps.
* `Separation`: zero-RO-query unsalted (`Salt = Unit`) preprocessing attacks (`1` EUF-CMA forgery
  probability and `1 - 1 / 2 ^ tagLen` PRF advantage), the concrete separation witness (`1` and
  `15 / 16` unsalted vs `< 1 / 4` salted), and closed `T = 1` non-vacuity witnesses for the
  DH-slice hitting bounds and adaptive non-transferability.
-/
