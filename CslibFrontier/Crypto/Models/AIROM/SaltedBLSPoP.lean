/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.CDHGame
public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.ZeroQuery
public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Separation

/-!
# Salted Random-Oracle Proof-of-Possession BLS Multi-Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the Ristenpart-Yilek / BDN-style pairing-based salted random-oracle
Proof-of-Possession (PoP) BLS multi-signature formalization over a finite field `F` and bilinear
pairing `pair : G0 ->_l[F] G1 ->_l[F] Gt` with domain-separated salted random oracle
`H : Salt x (M + G1) -> G0` (`H_sig(a, m) = H(a, Sum.inl m)` and `H_pop(a, pk) = H(a, Sum.inr pk)`):

* `CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Defs`: PoP generation and
  verification, partial signing, key/signature aggregation, exact correctness, aggregation
  robustness, signature/PoP uniqueness, adaptive `q`-signing-query `EUF-CMA` and key-only `EUF-KOA`
  multi-signature games (with and without PoP verification), and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.CDHGame`: trapdoor-free
  Bellare-Rogaway co-CDH target games (`saltedBLSPoPCDHGame`, `saltedBLSPoPKoaCDHGame`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.ZeroQuery`: unconditional zero-RO-query
  (`T = 0`) `BF-ROM` blind-MAC bounds (`bfrom_saltedBLSPoP_zero_le`,
  `bfrom_saltedBLSPoPKoa_zero_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Reduction`: conditional `(P, T)`-`BF-ROM`
  unforgeability reductions via `H_pop(a, pk) = r_pop(pk) * y` extraction (no rewinding, AGM, or
  KOSK assumption), keeping explicit-reduction lemmas private and exporting conditional
  `*_of_cdh_le` theorems.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Bounds`: conditional `(S, T)`-`AI-ROM`
  presampling reduction steps, junk-free `S = 0` pure-ROM corollaries, sharp `Filter.Eventually`
  `Negligible` lifts without a `2 ^ n <= |Salt n|` assumption, and closed `T = 1` concrete and
  asymptotic non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Separation`: exact probability-`1` rogue-key
  break without PoP (even with salting), zero-RO-query unsalted (`Salt = Unit`) preprocessing
  forgeries with PoP, and concrete `ZMod 17` separation witnesses.
-/
