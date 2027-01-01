/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Separation

/-!
# Salted Random-Oracle Unique-Output VRF in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the salted random-oracle unique-output Verifiable Random Function
(VRF) definitions, completeness and strong uniqueness theorems, adaptive `q`-query `BF-ROM` and
`AI-ROM` pseudorandomness bounds (linear, balanced square-root, and asymptotic `Negligible`), and
the zero-RO-query unsalted lookup-table attack and concrete separation witness from
`CslibFrontier.Crypto.Models.AIROM.SaltedVRF.{Defs,Security,Separation}`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVRFDomain`, `Cslib.Crypto.AIROM.SaltedVRFSpec`,
  `Cslib.Crypto.AIROM.saltedVrfEval`, `Cslib.Crypto.AIROM.saltedVrfVerify`: abstract unique-proof
  salted VRF construction.
* `Cslib.Crypto.AIROM.SaltedVRFAction`, `Cslib.Crypto.AIROM.SaltedVRFInput`,
  `Cslib.Crypto.AIROM.SaltedVRFOnline`, `Cslib.Crypto.AIROM.SaltedVRFAdversary`: adaptive
  evaluation and challenge-distinguishing adversary interface.
* `Cslib.Crypto.AIROM.saltedVrfRealExp`, `Cslib.Crypto.AIROM.saltedVrfIdealExp`,
  `Cslib.Crypto.AIROM.saltedVrfRealGame`, `Cslib.Crypto.AIROM.saltedVrfIdealGame`: adaptive
  `q`-query evaluation plus fresh-challenge pseudorandomness experiments and `AI-ROM` games.
* `Cslib.Crypto.AIROM.unsaltedVrfTableAdversary`: zero-RO-query preprocessing table-lookup
  adversary against the unsalted (`Salt = Unit`) VRF.

## Main results

* `Cslib.Crypto.AIROM.saltedVrfVerify_eval`, `Cslib.Crypto.AIROM.saltedVrfVerify_unique`:
  completeness and strong (output and proof) uniqueness of the salted VRF.
* `Cslib.Crypto.AIROM.bfrom_saltedVrf_le`: concrete `(P, T)`-`BF-ROM` adaptive pseudorandomness
  bound `2 * P / (|Salt| * |K|) + 2 * (q + 2) * T / |K|`.
* `Cslib.Crypto.AIROM.airom_saltedVrf_le`, `Cslib.Crypto.AIROM.airom_saltedVrf_le_sqrt`: concrete
  `(S, T)`-`AI-ROM` linear and balanced square-root pseudorandomness bounds.
* `Cslib.Crypto.AIROM.negligible_airom_saltedVrf`: asymptotic `AI-ROM` adaptive pseudorandomness
  without redundant lower bounds on `|Salt n|`.
* `Cslib.Crypto.AIROM.advantage_unsaltedVrfTableAdversary_ge`,
  `Cslib.Crypto.AIROM.salted_vs_unsalted_vrf_separation`: unsalted preprocessing attack and
  concrete salted-vs-unsalted separation (`>= 1/2` vs `< 1/4`).
-/
