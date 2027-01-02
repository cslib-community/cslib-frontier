/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Protocol
public import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Separation

/-!
# Salted Random-Oracle Threshold Feldman/Pedersen DKG in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted random-oracle `t`-out-of-`n` Feldman/Pedersen Distributed
Key Generation (DKG) formalization over a finite field `F`, additive `F`-module `(G, g)` (with
optional Pedersen generator `h : G`), and `params : Shamir.Params F Party` (quorum size
`t = params.threshold + 1`, static corrupt coalition `I.card <= params.threshold`):

* `CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Protocol`: Feldman and Pedersen dealer rounds,
  complaint handling, honest completeness under spurious complaints, honest-complaint verification,
  exact qualified-set share verification, secret reconstruction, public-key consistency,
  cross-coalition uniqueness, Pedersen DLog witness extraction, and combined Pedersen-Feldman
  consistency (honest-dealer hiding comes directly from `Shamir.Pedersen.coalitionViewDist_eq`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Defs`: salted RO domain `Salt x F x Info`, DKG
  transcript views, trapdoor-free DLog transcript simulator, real/ideal/blind-hit/DLog experiments
  and `AI-ROM` games, and query-count bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedDKG.BFROM`: concrete `(P, T)`-`BF-ROM` derived-key
  secrecy bounds (`P / (|Salt| * |F|) + Pr[Hit]` with no factor-of-2 loss), exact zero-loss DLog
  equivalence, and unconditional `T = 0` bounds (`<= P / (|Salt| * |F|) <= P / |Salt|`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Bounds`: unconditional `T = 0` `(S, 0)`-`AI-ROM`
  and `S = 0, T = 0` pure-ROM bounds, conditional `#25914` `(S, T)`-`AI-ROM` and junk-free `S = 0`
  pure-ROM reduction steps (`airom_saltedDKG_pure_le_dlog`), sharp `Filter.Eventually` `Negligible`
  lift, and closed `T = 1` non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Separation`: checked negative witnesses for all four
  public `AI-ROM` games, zero-RO-query unsalted (`Salt = Unit`) table attack (`1 - 1 / |Out|`), and
  concrete 2-out-of-3 `ZMod 5` salted-vs-unsalted separation witness (`3 / 4` vs `< 1 / 4`).
-/
