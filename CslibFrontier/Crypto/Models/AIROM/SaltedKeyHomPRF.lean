/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.DDH
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.RelatedKey
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.MultiKey
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Hashed
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedBound
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Separation

/-!
# Salted Random-Oracle Key-Homomorphic PRFs in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted random-oracle Naor-Pinkas-Reingold /
Boneh-Lewi-Montgomery-Raghunathan key-homomorphic PRF formalization
`saltedKhPrf H a k x = k * H (a, x)` over an additive `ZMod q`-module `(G, g)` and the hashed
variant `saltedKhPrfHashed H a k x = H (a, x, some (k * H (a, x, none)))`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Defs`: core definitions, exact
  key-homomorphism, linear-combination / threshold evaluation, and proxy re-key / re-encryption
  identities with minimal algebraic typeclasses, plus single-key, related-key (ideal oracle
  `f x + delta * H (a, x)`), and shared-salt multi-key experiments, games, and query-count bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.DDH`: trapdoor-free DDH and non-DDH tuple
  target games reusing `FiniteMultiDDH`, exact `((q - 1) / q)` scaling between standard and
  non-DDH tuple advantages, concrete `(P, T)`-`BF-ROM` single-key PRF reduction, and unconditional
  `T = 0` bound (`P / |Salt| + 1 / q`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.RelatedKey`: zero-advantage-loss related-key
  adapter (`bfrom_saltedKhPrfRk_eq_single`, `bfrom_saltedKhPrfRk_le`, adding 1 RO query per round;
  ideal oracle returns `f x + delta * H (a, x)`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.MultiKey`: factor-`nKeys` shared-salt
  multi-key hybrid reduction using the lazy probabilistic adapter `mkToSingleLazy`
  (`bfrom_saltedKhPrfMk_le_sum_single`, `bfrom_saltedKhPrfMk_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Hashed`: hashed-output variant
  `saltedKhPrfHashed`, query bounds, slice-decomposition and `patchH2` helpers, and unconditional
  `T = 0` bound (`P / |Salt|`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedBound`: unconditional concrete
  `(P, T)`-`BF-ROM` bound for `saltedKhPrfHashed` (`bfrom_saltedKhPrfHashed_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Bounds`: concrete `(S, T)`-`AI-ROM` bounds,
  junk-free `S = 0` pure-ROM corollaries, and unconditional `T = 0` bounds (with `#25914` caveat
  for the DDH-conditioned unhashed theorems; hashed-output theorems are unconditional).
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Asymptotic`: sharp `Filter.Eventually`
  `Negligible` lifts at a single balanced budget `P_d` and closed `T = 1` non-vacuity witnesses
  (DDH-conditioned unhashed lifts track `#25914`; `negligible_airom_saltedKhPrfHashed` is
  unconditional).
* `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing distinguisher, concrete `ZMod 17` salted-vs-unsalted separation
  witness (`salted_vs_unsalted_khprf_separation`), and closed non-vacuity witnesses.
-/
