/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Planting
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.LazyUnlock
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.EndpointGuess
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROMStage
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROMQuery
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Separation

/-!
# Salted Random-Oracle Verifiable Delay Encryption in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the unconditional pre-depth-`d` security formalization of salted
random-oracle iterated-hash verifiable delay encryption / time-lock puzzles:

* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Defs`: domain-separated salted
  oracles `H1(a, (i, x))` and `H2(a, x)`, sequential encryption/decryption, direct transcript
  verification with completeness and exact soundness, monadic oracle evaluators, two-stage IND-CPA /
  IND$-CPA games, `Solve` / `Key` games, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Planting`: chain-planting
  marginal law and point-update invariance lemmas.
* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.LazyUnlock`: stateful
  lazy-unlocking handlers coupled via `OracleComp.withLatch` and sharp `T / |X|` pre-depth-`d`
  decoupling (no factor of `d`, no collision term).
* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.EndpointGuess`: pre-depth-`d`
  chain-endpoint guessing bound `(T + 1) / |X|` for `T < d`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROMHelpers`,
  `BFROMStage`, `BFROM`, and `BFROMQuery`: unconditional `(P, T)`-`BF-ROM` bounds for
  left-vs-right IND-CPA, real-vs-ideal IND$-CPA, `Solve` (`T < d`), and `Key` (`T <= d`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Bounds`: unconditional
  `(S, T)`-`AI-ROM` bounds, junk-free `S = 0` pure-ROM corollaries, and sharp `Filter.Eventually`
  `Negligible` lifts via `AIROM.PolyLift`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Separation`: zero-query unsalted
  (`Salt = Unit`) preprocessing attacks, concrete salted-vs-unsalted separation witnesses, closed
  `T = 1` non-vacuity witnesses, and tightness negative witnesses at `T = d` / `T = d + 1`.
-/
