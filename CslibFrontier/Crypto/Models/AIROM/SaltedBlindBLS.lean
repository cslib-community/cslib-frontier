/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Blindness
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.ZeroQuery
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Separation

/-!
# Salted Random-Oracle Blind BLS Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the Boldyreva-style pairing-based salted random-oracle Blind BLS
formalization over a finite field `F`, bilinear pairing `pair : G0 ->_l[F] G1 ->_l[F] Gt`,
generators `g0 : G0`, `g1 : G1`, blinding factor `r <- F`, and salted hash `H (a, m)`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Defs`: scheme algorithms, exact correctness,
  one-more unforgeability experiment/game, query bounds, and trapdoor-free One-More CDH / CDH
  target games.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Blindness`: exact single-session uniform view
  and perfect two-session blindness against unbounded malicious stateful signers.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.ZeroQuery`: unconditional `T = 0` `(P, 0)`-
  `BF-ROM` bound `P / |Salt| + 1 / |G0|` for all `q`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Reduction`: concrete `(P, T)`-`BF-ROM`
  reductions to One-More CDH (general `q`) and single-target CDH (`q = 0`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Bounds`: conditional `(S, T)`-`AI-ROM`
  bounds, junk-free `S = 0` pure-ROM corollaries, sharp `Filter.Eventually` `Negligible` lifts, and
  closed `T = 1` non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Separation`: zero-query unsalted preprocessing
  attack, concrete salted-vs-unsalted separation witness, and closed winning witnesses.
-/
