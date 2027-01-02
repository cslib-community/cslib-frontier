/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.ReceiverPrivacy
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.BothKeys
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.IdealOT
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Simulator
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Separation

/-!
# Salted Random-Oracle Chou-Orlandi 1-out-of-2 Oblivious Transfer in `AI-ROM` and `BF-ROM`

Umbrella module re-exporting the salted Chou-Orlandi / Simplest-OT 1-out-of-2 Oblivious Transfer
formalization over a `ZMod q`-module `G`:

* `Defs`: protocol definitions, exact correctness (`saltedCoOtDecrypt_encrypt`), both-key recovery
  and real-vs-simulator experiments/games, query bounds, and Square-DH experiment.
* `ReceiverPrivacy`: exact information-theoretic receiver privacy (advantage `0` against unbounded
  malicious senders and arbitrary `(S, T)`-`AI-ROM` malicious senders).
* `BothKeys`: concrete `(P, T)`-`BF-ROM` and junk-free `S = 0` pure-ROM both-key recovery
  reductions to `saltedCoOtBothKeysSqDHGame` via `coOtBothKeysToSqDH`.
* `IdealOT`: message-independent single-query Ideal-OT simulator factorization (`<= 1` OT query).
* `Simulator`: concrete `(P, T)`-`BF-ROM` and junk-free `S = 0` pure-ROM real-vs-simulator
  sender-security reductions to `saltedCoOtSimSqDHGame` via the 5-mode `2 * T`-query extractor
  `coOtSimToSqDH` (backed by `SimulatorResample`, `SimulatorCoupling`, `SimulatorExtractDefs`,
  `SimulatorIntercept`, and `SimulatorExtract`).
* `Bounds`: concrete `(S, T)`-`AI-ROM` presampling lifts (general, factor-2, balanced square-root)
  and sharp `Filter.Eventually` `Negligible` lifts.
* `Separation`: unconditional `T = 0` unsalted-vs-salted `AI-ROM` separation witnesses for both
  both-key recovery (`= 1` vs `< 1 / 4`) and real-vs-simulator distinguishing (`= 1 / 2` vs
  `< 1 / 4`), plus closed `T = 1` genuine 1-query non-vacuity witnesses.
-/
