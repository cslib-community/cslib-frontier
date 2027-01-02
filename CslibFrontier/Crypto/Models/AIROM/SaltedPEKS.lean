/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.FalsePositive
public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.HitReduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Separation
public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.TargetGame
public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.ZeroQuery

/-!
# Salted Random-Oracle Public-Key Encryption with Keyword Search (`AIROM/SaltedPEKS`)

Umbrella module re-exporting the public API of the salted random-oracle BDOP04 PEKS formalization
(while hiding internal coupling and planting proof scaffolding):

* `Defs`: domain-separated salted BDOP04 PEKS construction (`peksH1`, `peksH2`, `peksTrapdoor`,
  `peksEnc`, `peksTest`), exact search correctness (`peksTest_peksEnc_eq_true`), adaptive
  `q`-trapdoor-query `IND$-CKA` / left-vs-right `IND-CKA` / pairing-hitting experiments and
  `AI-ROM` games, and per-experiment query bounds `((q + 2) * (T + 1))`.
* `FalsePositive`: `peksFalsePositiveGame` and exact non-matching keyword false-positive probability
  `1 / |G1| + (1 - 1 / |G1|) * (1 / |Tag|) <= 1 / |G1| + 1 / |Tag|`.
* `TargetGame`: trapdoor-free BDH target game `saltedPEKSBDHGame`, its `T = 0` vanishing lemma
  `succProbability_saltedPEKSBDHGame_zero_queries`, and its exact single-query sanity/non-triviality
  witness.
* `ZeroQuery`: exact `T = 0` pairing-hitting vanishing theorem.
* `HitReduction`: concrete `(P, T)`-`BF-ROM` `IND$-CKA` and `IND-CKA` reductions to
  `saltedPEKSHitExp` charging `P / |Salt|` once.
* `Reduction`: concrete `(P, T)`-`BF-ROM` reductions to `saltedPEKSBDHGame` and unconditional
  `T = 0` `BF-ROM` bounds.
* `Bounds`: concrete `(S, T)`-`AI-ROM` reduction steps, junk-free `S = 0` pure-ROM corollaries,
  asymptotic `Filter.Eventually` `Negligible` lifts along polynomial-factor bit-fixing budgets via
  `negligible_of_airom_poly`, and closed `T = 1` non-vacuity and game witnesses (tracking issue
  #25914).
* `Separation`: zero-RO-query preprocessing break against unsalted (`Salt = Unit`) BDOP04 PEKS and
  concrete unsalted-vs-salted separation witness `salted_vs_unsalted_peks_separation`.
-/
