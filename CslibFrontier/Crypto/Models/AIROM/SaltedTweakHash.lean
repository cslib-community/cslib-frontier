/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Preimage
public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.SecondPreimageBFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.SecondPreimage
public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Separation

/-!
# Salted Tweakable Random-Oracle Hash Function Multi-Target Security in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Defs`: multi-target preimage and
  second-preimage experiments (with and without precomputed digests) and `AI-ROM` games over
  `H : Salt × Tweak × X → R` and `tw : Fin m → Tweak`, query bounds, and the zero-advice
  pure-ROM bridge `airomGame_zero_advice_eq_bfromGame`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Preimage`: `m`-free concrete
  `(P, T)`-`BF-ROM` bound `P / (|Salt| * |R|) + (T + 1) / |R|` (and exact `0` at `m = 0`),
  `(S, T)`-`AI-ROM` presampling bounds (`hP : 1 ≤ P` and standard regime), junk-free `S = 0`
  pure-ROM corollary, and asymptotic `Negligible` lift without `PolynomiallyBounded m` or
  `|Salt n|` lower bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.SecondPreimageBFROM`: generic oracle-point
  interception helpers and `m`-free concrete `(P, T)`-`BF-ROM` second-preimage bounds
  `P / (|Salt| * |X|) + P / (|Salt| * |R|) + (T + 1) / |R|` (and exact `0` at `m = 0`) for both
  challenge formulations.
* `CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.SecondPreimage`: `(S, T)`-`AI-ROM`
  presampling bounds, junk-free `S = 0` pure-ROM corollaries, and asymptotic `Negligible` lifts
  for both multi-target second-preimage formulations.
* `CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Separation`: tweak-independence separation
  (repeated vs. distinct tweaks even at `Salt = Unit`), salted-vs-unsalted separations for both
  multi-target preimage and second-preimage resistance (`≥ 1 / 2` vs `< 1 / 4`), and closed
  non-vacuity and boundary witnesses.
-/
