/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Scheme
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Asymptotics
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Separation

/-!
# Salted Random-Oracle Burmester-Desmedt Group Key Agreement in `BF-ROM` and `AI-ROM`

Public umbrella re-exporting the salted multi-party Burmester-Desmedt cyclic-ring Diffie-Hellman
group key agreement formalization (hiding internal proof scaffolding in
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Internal`):

* `CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Scheme`: multi-party Burmester-Desmedt protocol
  over an additive `F`-module `(G, g)` with `m` participants (`ZMod m`), salted key derivation
  `K = H(a, (transcript, sharedKey))`, exact multi-party correctness (`bdDeriveShared_transcript`,
  `bdDeriveKey_transcript`, `bdDeriveKey_eq_all`), and round-2 telescoping consistency.
* `CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Defs`: adaptive multi-session real-vs-random
  and left-vs-right session-key indistinguishability experiments and `AI-ROM` games, standalone
  trapdoor-free BD-CDH game, blind query-hitting and query-extraction BD-CDH experiments, and
  query-count bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.BFROM`: unconditional `T = 0` `(P, 0)`-`BF-ROM`
  bounds `<= P / |Salt|` and conditional `#25914` `(P, T)`-`BF-ROM` hitting and BD-CDH reduction
  steps.
* `CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Bounds`: unconditional `T = 0` `AI-ROM` bounds,
  conditional `#25914` `(S, T)`-`AI-ROM` reduction steps, and junk-free `S = 0` pure-ROM
  corollaries.
* `CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Asymptotics`: sharp `Filter.Eventually`
  `Negligible` lifts via `AIROM.PolyLift` (without redundant `2 ^ n <= |Salt n|` hypotheses) and
  closed `T = 1` concrete and asymptotic non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing attacks (`= 1 / 2`), concrete 3-party `ZMod 3` salted-vs-unsalted
  separation (`= 1 / 2` unsalted vs `< 1 / 4` salted), and checked negative witnesses for all
  public games and experiments.

**Scope disclosure (tracking issue #25914):** Conditional `*_of_hit_le` and `*_of_cdh_le` theorems
are intermediate reduction steps for computationally unbounded query-bounded adversaries without
an adversary efficiency class or reduction efficiency certificate; standalone computational BD-CDH
security of salted group key agreement remains open.
-/
