/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCTR.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedCTR.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedCTR.Separation

/-!
# Salted Random-Oracle Multi-Block CTR-Mode Encryption in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting definitions, concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM`
IND$-CPA and left-vs-right IND-CPA bounds, asymptotic `Negligible` security for canonical `n`-bit
parameters, and the unsalted preprocessing attack and separation witness for salted multi-block
counter-mode encryption `Enc(a, k, iv, ms) = (iv, fun i => ms i + H (a, k, iv, i))`.

* `CslibFrontier.Crypto.Models.AIROM.SaltedCTR.Defs`: encryption/decryption correctness,
  `List.mapM ProbOracleComp.query` experiments, `AI-ROM` games, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedCTR.Bounds`: `BF-ROM` and `AI-ROM` IND$-CPA and
  LR IND-CPA bounds (via `ProbOracleComp.simulate` reduction to `SaltedSymEnc`) and asymptotic
  `Negligible` corollaries.
* `CslibFrontier.Crypto.Models.AIROM.SaltedCTR.Separation`: zero-RO-query full-table unsalted
  preprocessing attack and concrete separation witness (`>= 1 / 2` unsalted vs `< 1 / 4` salted).
-/
