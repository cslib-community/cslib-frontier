/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDaviesMeyer.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedDaviesMeyer.Preimage
public import CslibFrontier.Crypto.Models.AIROM.SaltedDaviesMeyer.Collision
public import CslibFrontier.Crypto.Models.AIROM.SaltedDaviesMeyer.Separation

/-!
# Salted Davies-Meyer Compression Function in the `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted Davies-Meyer compression function
`dmCompress H a (h, m) = H (a, m, h) + h` over `BitString n`.

## Model Scope

Here `H` is modeled as a forward-only random function `Salt x Msg x BitString n -> BitString n`
in the `BF-ROM` / `AI-ROM` (with no inverse block-cipher oracle `E^-1`, distinct from ideal-cipher /
`AI-ICM` Davies-Meyer such as `CslibFrontier.Crypto.Primitives.IdealCipher.Compression`).
In this forward-only model, `+ h` acts as an involutive relabeling (`dmShift`) of a salted
random oracle rather than an inverse-query defense.

## Submodules

* `SaltedDaviesMeyer.Defs`: compression function, XOR-shift involution `dmShift`,
  `BitFixingOracle` pushforward `dmShiftOracle`, `ProbOracleComp.simulate` transport `dmSim`,
  and iterated Merkle-Damgard definitions `dmIter` / `dmIterM`.
* `SaltedDaviesMeyer.Preimage`: concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` random-target
  preimage bounds (free-IV, fixed-IV, and bounded-length Merkle-Damgard) plus an asymptotic
  `Negligible` corollary.
* `SaltedDaviesMeyer.Collision`: concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` collision
  resistance bounds (free-IV, fixed-IV, and length-strengthened Merkle-Damgard) plus an
  asymptotic `Negligible` corollary.
* `SaltedDaviesMeyer.Separation`: zero-query unsalted (`Salt = Unit`) preimage and collision
  attacks, `salted_vs_unsalted_daviesMeyer_separation`, and non-vacuity / cheating witnesses.
-/
