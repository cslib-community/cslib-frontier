/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.NonceHiding
public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Separation
public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.ZeroQuery

/-!
# Salted Random-Oracle Deterministic-Nonce EdDSA in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Defs`: domain-separated salted EdDSA over an
  additive `F`-module `(G, g)` with PRF-derived nonce `r = H_nonce(a, (skSeed, m))`, challenge
  `c = H_chal(a, (R, pk, m))`, exact correctness (`eddsaVerify_sign`), response uniqueness
  (`eddsaResponse_unique`), explicit nonce-reuse key recovery (`recoverSecretKey_of_nonce_reuse`),
  perfect HVZK, and commitment unpredictability over any finite field `F`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Games`: adaptive `q`-signing-query
  `EUF-CMA` / `SUF-CMA` experiments and games (deterministic and memoized randomized-nonce twins),
  nonce-distinguishing experiments/games, and exact oracle query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.NonceHiding`: unconditional `(P, T)`-`BF-ROM`
  deterministic-vs-randomized nonce indistinguishability
  (`<= P_nonce / (|Salt| * |Seed|) + ((q + 1) * T) / |Seed|`) and deterministic-to-randomized
  `EUF-CMA` / `SUF-CMA` reductions.
* `CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.ZeroQuery`: unconditional `T = 0` `(P, 0)`-`BF-ROM`
  bounds `<= P_chal / (|Salt| * |F^x|) + 1 / |F| <= P / |Salt| + 1 / |F|` for `EUF-CMA` and
  `SUF-CMA`, plus `bfrom_eddsaEufCma_le_eddsaSufCma`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Reduction`: conditional `#25914` `(P, T)`-`BF-ROM`
  reduction steps to randomized-nonce salted EdDSA, forking extraction soundness
  (`eddsa_fork_pair_recovers_sk`), and strong-unforgeability challenge freshness
  (`sufCma_challenge_point_fresh`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Bounds`: concrete `(S, T)`-`AI-ROM` bounds,
  junk-free `S = 0` pure-ROM corollaries, and sharp `Filter.Eventually` `Negligible` lifts without
  redundant `2 ^ n <= |Salt n|` hypotheses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Separation`: zero-RO-query unsalted (`Salt = Unit`)
  forgery attacks with exact probability `1`, negative witnesses for all six games, the concrete
  `ZMod 17` separation witness (`= 1` unsalted vs `< 1 / 4` with `Salt = BitString 13`), closed
  `T = 1` non-vacuity examples, and a concrete nonce-reuse key-recovery example.
-/
