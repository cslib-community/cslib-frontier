/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Unlinkability
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.ZeroQuery
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Coron
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Derandomize
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.MemoFork
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Coupling
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.CoronFork
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Separation

/-!
# Salted Random-Oracle Anonymous Credentials in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted random-oracle anonymous credential formalization
(bilinear-group Pointcheval-Sanders-style credential issuance combined with a randomized
re-randomization and salted Fiat-Shamir proof of credential possession):

* `CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Defs`: scheme types, issuance/show/verify
  algorithms, exact correctness (`anonCredVerifyCred_issue`, `anonCredVerifyShow_show`),
  algebraic special-soundness co-CDH extraction (`anonCredExtractCoCDH_eq`), adaptive
  `q`-issuance unforgeability experiment/game, and query bound.
* `CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Unlinkability`: perfect information-theoretic
  unlinkability of single presentations and corrupt-issuer adaptive `k`-presentation unlinkability
  in `BF-ROM`, `AI-ROM`, and `S = 0` pure-ROM (`bfrom_anonCredUnlink_advantage_eq_zero`,
  `airom_anonCredUnlink_advantage_eq_zero`, `rom_anonCredUnlink_advantage_eq_zero`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.ZeroQuery`: `BF-ROM` salt-slice resampling
  and unconditional `T = 0` unforgeability (`bfrom_anonCredForge_zero_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Coron`: Coron hash programming bijection and
  good-coin counting lower bound.
* `CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Derandomize`: `ProbComp`-based coin
  pre-sampling and coupling helpers.
* `CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.MemoFork`: memoized challenge oracle and
  forking-lemma acceptance equivalence.
* `CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Coupling`: real-vs-simulated issuance-loop
  coupling with Coron coin tables.
* `CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.CoronFork`: trapdoor-free Coron+Forking
  co-CDH target game, deterministic soundness transfer, good-coin counting, and coupled transfer
  bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Reduction`: resampled-slice equivalence, Coron
  body reindexing, and the concrete `(P, T)`-`BF-ROM` conditional unforgeability reduction step
  (`bfrom_anonCredForge_le_of_coCdh_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Bounds`: concrete `(S, T)`-`AI-ROM`,
  factor-2, unconditional `T = 0`, junk-free `S = 0` pure-ROM, and sharp `Filter.Eventually`
  `Negligible` bounds, plus closed `T = 1` non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Separation`: unsalted preprocessing attack,
  concrete salted-vs-unsalted separation, and closed game-winning witnesses.
-/
