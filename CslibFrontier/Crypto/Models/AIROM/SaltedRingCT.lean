/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Hiding
public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceDefs
public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceFork
public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonDefs
public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Anon
public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Separation

/-!
# Salted Random-Oracle Ring Confidential Transactions in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted RingCT formalization (Pedersen-commitment balance
preservation and hiding plus salted two-row MLSAG linkable ring signatures with key image
`I = x * H_p(a, P)`) over a prime-order additive `ZMod q`-module `G` with bijection
`e : G Equiv ZMod q`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Defs`: Pedersen commitments, balance
  preservation and DLOG extraction, multi-input pseudo-commitment balance preservation, salted
  MLSAG cyclic chain / signing / verification / linkability, special-soundness extraction,
  pigeonhole double-spend prevention, and oracle verification program (`2 * n` queries).
* `CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Hiding`: exact information-theoretic Pedersen
  amount hiding (`Game.advantage = 0` for `h != 0`) and `h = 0` sharpness witnesses (`= 1`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceDefs`,
  `CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceFork`: balance-inflation and ring-spend
  unforgeability games and concrete `(P, T)`-`BF-ROM` bounds reducing to trapdoor-free DLOG target
  games (`ringCTBalanceDlogGame`, `ringCTSpendDlogGame`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonDefs`,
  `CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Anon`: two-stage signer-anonymity game and
  concrete `(P, T)`-`BF-ROM` reduction to the trapdoor-free DDH target game (`ringCTDDHGame`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Bounds`: concrete `(S, T)`-`AI-ROM` presampling
  reduction steps, junk-free `S = 0` pure-ROM specializations, sharp `Filter.Eventually`
  `Negligible` lifts (without redundant `2 ^ n <= |Salt n|` hypotheses), and closed `T = 1`
  non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Separation`: unsalted (`Salt = Unit`) zero-query
  preprocessing balance-inflation attack (`= 1`), concrete `ZMod 17` salted-vs-unsalted separation
  witness (`= 1` unsalted vs `< 1 / 4` salted), and closed winning/distinguishing witnesses for
  every security game.
-/
