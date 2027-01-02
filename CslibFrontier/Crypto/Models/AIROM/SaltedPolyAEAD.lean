/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.IndCpa
public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.IntCtxt
public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.Separation

/-!
# Salted Random-Oracle Stream-Mask + Universal-Hash AEAD in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the nonce-based, domain-separated, salted random-oracle
stream-mask + universal-hash AEAD scheme (`SaltedPolyAEAD`) and all security bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.{Defs,IndCpa,IntCtxt,Bounds,Separation}`.

Unlike `SaltedAE` (generic Encrypt-then-MAC calling the random oracle directly on `(r, c)` with no
universal hash), `SaltedGCM` (a single long-term AXU key shared across all nonces over
`BitString mLen`), and `SaltedCWMAC` (MAC-only), `SaltedPolyAEAD` operates over arbitrary finite
additive commutative groups `Msg` and `Tag` (`INT-CTXT` requires only `[Add Msg]`) and derives a
fresh per-nonce one-time stream pad,
one-time universal-hash authentication key, and one-time additive tag mask via domain-separated
salted random-oracle queries `H (a, k, (role, iv))`.

## Summary of results

* **Correctness** (`Defs.lean`): `polyAEADDec_enc`.
* **`IND$-CPA`** (`IndCpa.lean`, `Bounds.lean`): unconditional `(P, T)`-`BF-ROM`, junk-free
  `S = 0` pure-`ROM`, exponential/linear/balanced square-root `(S, T)`-`AI-ROM`, and sharp
  `Filter.Eventually` asymptotic `Negligible` bounds (zero universal-hash assumption needed).
* **`INT-CTXT`** (`IntCtxt.lean`, `Bounds.lean`): unconditional `(P, T)`-`BF-ROM`, junk-free
  `S = 0` pure-`ROM`, exponential/linear/factor-2/balanced square-root `(S, T)`-`AI-ROM`, and sharp
  `Filter.Eventually` asymptotic `Negligible` bounds for any
  `IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash eps`.
* **Separation and non-vacuity** (`Separation.lean`): zero-RO-query unsalted table-lookup attacks
  breaking both `INT-CTXT` and `IND$-CPA`, the concrete `ZMod 37` separation witness using
  `polyAEADAxuHash` (`eps = 2 / 37`), and closed `T = 1` non-vacuity examples.
-/
