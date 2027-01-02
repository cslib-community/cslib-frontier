/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Separation

/-!
# Salted Random-Oracle IKNP OT Extension in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the public API for salted random-oracle IKNP oblivious transfer
extension (`k` base OTs of `m`-bit strings to `m` extended 1-out-of-2 OTs of `msgLen`-bit strings
via `H(a, (j, q_j xor b * s))`, laid out as `Salt x BitString k x Fin m -> BitString msgLen`):

* `CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Defs`: protocol definitions
  (`saltedIKNPColumns`, `saltedIKNPRows`, `saltedIKNPSend`, `saltedIKNPReceive`), exact decryption
  correctness (`saltedIKNP_correct`), exact information-theoretic receiver privacy against
  malicious senders in the base-OT hybrid model (`saltedIKNP_receiver_privacy`,
  `saltedIKNP_receiver_privacy_adv`, `saltedOTExt_malicious_receiver_privacy_adv`), adaptive
  salted correlation-robustness and extended-sender hiding games, and query-count bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Bounds`: unconditional `(P, T)`-`BF-ROM`,
  `(S, T)`-`AI-ROM` (exponential, linear, balanced square-root), and junk-free `S = 0` pure-ROM
  bounds for salted correlation robustness, extended-sender real-vs-random hiding, and
  extended-sender left-vs-right message hiding.
* `CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Asymptotic`: sharp `Filter.Eventually`
  `Negligible` lifts (without redundant `2^n <= |Salt n|` hypotheses).
* `CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Separation`: unsalted (`Salt = Unit`) 1-bit
  majority preprocessing adversaries, concrete salted-vs-unsalted separation witnesses
  (`salted_vs_unsalted_cr_separation`, `salted_vs_unsalted_ot_ext_msg_separation`), negative
  witnesses for every game, and closed `T = 1` non-vacuity examples.
-/
