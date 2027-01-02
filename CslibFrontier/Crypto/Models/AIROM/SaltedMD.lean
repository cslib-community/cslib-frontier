/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Collision
public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.PRF
public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.MAC
public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Separation

/-!
# Salted Random-Oracle Merkle-Damgard Security in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedMD.Defs`: domain-separated compression blocks
  (`MDBlock`), bounded variable-length messages (`MDMsg`), salted compression oracle
  (`OracleDom`, `saltedMDCompress`), prefix-free and suffix-free length-padded encoding
  (`saltedMDPad`, `saltedMDPad_injective`, `saltedMDPad_prefixFree`, `saltedMDPad_suffixFree`),
  pure and oracle-program iterative evaluation (`mdFold`, `mdFoldM`, `saltedMDEval`,
  `saltedMDEvalM`), collision, keyed-PRF, and EUF-CMA experiments and `AI-ROM` games for
  prefix-free length-padded salted Merkle-Damgard, query bounds, and the zero-query PRF edge case.
* `CslibFrontier.Crypto.Models.AIROM.SaltedMD.Collision`: deterministic `(2 * (L + 1))`-query
  Merkle-Damgard collision-to-compression-collision extractor (`extractMDCollision`,
  `extractMDCollisionM`, `extractMDCollision_spec`, `saltedMD_collision_of_eval_eq`), concrete
  `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` collision bounds, junk-free `S = 0` corollary, and
  sharp asymptotic `Negligible` lift without a redundant `2 ^ n <= |Salt n|` assumption.
* `CslibFrontier.Crypto.Models.AIROM.SaltedMD.PRF`: lazy-table coupling proof of unconditional
  `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` secret-IV keyed-PRF bounds, balanced square-root bound,
  junk-free `S = 0` corollary, and sharp asymptotic `Negligible` lift via `AIROM.PolyLift`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedMD.MAC`: adaptive `q`-signing-query EUF-CMA
  unforgeability bounds for prefix-free length-padded salted Merkle-Damgard in `(P, T)`-`BF-ROM`
  and `(S, T)`-`AI-ROM` derived via `AdaptivePRF.bfrom_mac_of_prf_le`, junk-free `S = 0` corollary,
  and sharp asymptotic `Negligible` lift.
* `CslibFrontier.Crypto.Models.AIROM.SaltedMD.Separation`: zero-query unsalted (`Salt = Unit`)
  preprocessing breaks for collision resistance, keyed PRF, and prefix-free MAC, concrete
  salted-vs-unsalted separation witnesses, negative witnesses for every game and experiment, and
  closed non-vacuity examples exercising `T = 1`, `P = 0`, `L = 0`, and `q = 0`.
-/
