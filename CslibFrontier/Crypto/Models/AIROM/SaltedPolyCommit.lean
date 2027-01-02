/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Algebra
public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Separation

/-!
# Salted Random-Oracle KZG Batch Polynomial Commitments in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted random-oracle pairing-based KZG polynomial commitment and
Fiat-Shamir random linear combination batch opening formalization over a finite field `F` and
bilinear pairing `e : G1 ->_l[F] G2 ->_l[F] GT` with generators `g1 : G1`, `g2 : G2`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Defs`: SRS, scheme algorithms
  (`polyCommit`, `polyOpen`, `polyBatchOpen`, `polyBatchVerify`), batching-soundness and
  evaluation-binding experiments/games, and query-count bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Algebra`: exact single and batch opening
  completeness, linearity, common-point single-pairing equivalence, 1-SDH trapdoor extraction from
  single-opening equivocation, and the algebraic Schwartz-Zippel batching error bound `<= m / |F|`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Reduction`: unconditional `(P, T)`-`BF-ROM`
  batching-soundness bound `P / |Salt| + (T + 1) * m / |F|` and reduction from batch evaluation
  binding to single-opening evaluation binding.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Bounds`: unconditional and conditional
  `(S, T)`-`AI-ROM` bounds, junk-free `S = 0` pure-ROM corollaries, sharp `Filter.Eventually`
  `Negligible` lifts, and closed `T = 1` non-vacuity examples.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Separation`: exact `1 / |F|` negative
  witnesses for every game, zero-query unsalted (`Salt = Unit`) preprocessing attack, and concrete
  unsalted vs salted separation witness (`> 3 / 4` vs `< 1 / 4` over `ZMod 31`).
-/
