/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Soundness
public import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Ind1Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Ind1
public import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Separation

/-!
# Salted Random-Oracle Publicly Verifiable Secret Sharing (`AIROM/SaltedPVSS`)

Umbrella module re-exporting the salted random-oracle Schoenmakers `(t + 1)`-out-of-`n` Publicly
Verifiable Secret Sharing (PVSS) formalization over a prime-order `ZMod q`-module `(G, g, h)`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Defs`: salted parallel dealing proofs and
  per-party decryption proofs (`saltedPvssDeal`, `saltedPvssVerifyOn`, `saltedPvssVerify`,
  `saltedPvssDecrypt`, `saltedPvssVerifyDec`, `saltedPvssReconstruct`), exact completeness
  (`saltedPvssVerify_deal`, `saltedPvssVerifyDec_decrypt`, `saltedPvssReconstruct_deal`), and
  algebraic special-soundness extraction (`saltedPvssVerifyOn_fork_extract`,
  `saltedPvssVerifyDec_fork_extract`, `saltedPvssReconstruct_of_forks`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Games`: `BF-ROM` / `AI-ROM` adversary interfaces,
  soundness and IND1-secrecy games, trapdoor-free DDH target games (`saltedPvssDDHRealGame`,
  `saltedPvssDDHRandGame`), and `T + 1` experiment query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Soundness`: unconditional concrete `(P, T)`-
  `BF-ROM`, `(S, T)`-`AI-ROM`, pure-ROM (`S = 0`), and asymptotic `Negligible` soundness bounds
  against malicious dealers (`bfrom_saltedPvssDealSound_le`, `airom_saltedPvssDealSound_le`,
  `negligible_airom_saltedPvssDealSound`) and malicious decryptors (`bfrom_saltedPvssDecSound_le`,
  `airom_saltedPvssDecSound_le`, `negligible_airom_saltedPvssDecSound`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Ind1Reduction`: concrete `P`-`BF-ROM`
  IND1-secrecy reduction to the trapdoor-free DDH target games (`bfrom_saltedPvssInd1_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Ind1`: concrete `(S, T)`-`AI-ROM` and junk-free
  `S = 0` pure-ROM IND1-secrecy reduction steps, and sharp `Filter.Eventually` `Negligible` lift
  via `Cslib.Crypto.AIROM.negligible_of_airom_poly` along
  `P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)` (intermediate reduction steps; see
  #25914 for the open computational-efficiency gap).
* `CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Separation`: zero-RO-query unsalted (`Salt = Unit`)
  preprocessing soundness forgers (`unsaltedDealSoundAdversary`, `unsaltedDecSoundAdversary`),
  concrete 2-out-of-3 `ZMod 17` salted-vs-unsalted separation witnesses (`> 1 / 2` unsalted vs
  `< 1 / 4` salted at `S = 5`, `T = 0`), and exact discrete-log IND1 / DDH distinguishers.
-/
