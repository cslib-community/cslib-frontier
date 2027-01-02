/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.TargetGame
public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Separation

/-!
# Salted Random-Oracle Revocable IBE in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the public API for Boneh-Franklin-style salted random-oracle Revocable
Identity-Based Encryption (with per-identity private keys, epoch key updates, and revocation lists
over a bilinear pairing `pair : G1 ->_l[F] G2 ->_l[F] Gt`) in `(P, T)`-`BF-ROM` and
`(S, T)`-`AI-ROM`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Defs`: scheme algorithms (`revIbeMasterPK`,
  `revIbeExtract`, `revIbeKeyUpdate`, `revIbeDeriveDecKey`, `revIbeEncrypt`, `revIbeDecrypt`),
  exact decryption correctness for non-revoked identities (`revIbeDecrypt_encrypt`), revocation
  monotonicity (`revIbeIsRevoked_mono`), adaptive `IND-RID-CPA` Real-vs-Random and Left-vs-Right
  experiments and `AI-ROM` games, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.TargetGame`: trapdoor-free BDH reduction
  simulator (`revIbeBdhSim`), the BDH target game (`saltedRevIbeBDHGame`), and a constant-pad
  adversary sanity bound (`succProbability_saltedRevIbeBDHGame_const_pad_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.BFROM`: unconditional `T = 0` bounds
  (`<= P / |Salt|`) and conditional `(P, T)`-`BF-ROM` BDH reduction steps (charging `P / |Salt|`
  only once for Left-vs-Right).
* `CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Bounds`: `(S, T)`-`AI-ROM` lifts via
  bit-fixing presampling, unconditional `T = 0` bounds and exact pure-ROM `= 0` identities, and
  junk-free `S = 0` pure-ROM corollaries.
* `CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Asymptotic`: sharp `Filter.Eventually`
  `Negligible` lifts via `AIROM.negligible_of_airom_poly` along the polynomial-factor budget family
  `P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * revIbeExpQueries (q1 n) (q2 n) (T n)` without
  redundant `2 ^ n <= |Salt n|` hypotheses, and closed `T = 1` concrete and asymptotic non-vacuity
  witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing break achieving exact advantage `1 / 2` (Real-vs-Random) and `1`
  (Left-vs-Right), and the concrete salted-vs-unsalted separation witness
  `salted_vs_unsalted_revocable_ibe_separation`.
-/
