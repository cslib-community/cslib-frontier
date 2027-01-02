/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.TargetGame
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Blindness
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.ZeroQuery
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Separation

/-!
# Salted Random-Oracle Blind Schnorr Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the formalization of salted random-oracle Blind Schnorr signatures over
an additive `F`-module `(G, g)` with salted key-prefixed challenge `H (a, (pk, R', m))`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Defs`: scheme algorithms, exact
  correctness, unique blinding-factor linking, adaptive concurrent `q`-session `OMUF` experiment
  and `AI-ROM` game, and tight `(2 * q + 1) * T + (q + 1)` query bound.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.TargetGame`: trapdoor-free One-More
  Schnorr target game `blindSchnorrOmGame`, query bound, and exact `1 / |F|` constant-adversary
  sanity witness.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Blindness`: exact single-session
  uniformity and parallel two-session perfect blindness against malicious stateful signers.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.ZeroQuery`: unconditional `T = 0`
  `(P, 0)`-`BF-ROM` bound `P / |Salt| + 1 / |F|` for all `q`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Reduction`: zero-loss `(P, T)`-`BF-ROM`
  reduction to `blindSchnorrOmGame`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Bounds`: unconditional `T = 0` and
  conditional `#25914` `(S, T)`-`AI-ROM` bounds, junk-free `S = 0` pure-ROM corollaries, sharp
  `Filter.Eventually` `Negligible` lifts via `AIROM.PolyLift`, and closed `T = 1` witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Separation`: information-theoretic unsalted
  (`Salt = Unit`) preprocessing attack and concrete `ZMod 5` separation witness.
-/
