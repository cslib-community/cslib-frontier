/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Oracles
public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.TargetGames
public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Immutability
public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SanitizerAccountability
public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SignerAccountability
public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Transparency
public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Separation

/-!
# Salted Random-Oracle Sanitizable Signatures in `AI-ROM` and `BF-ROM`

Public API umbrella for the modular formalization of salted random-oracle sanitizable signatures
following Ateniese-Chou-de Medeiros-Tsudik (ESORICS 2005) and Brzuska et al. (PKC 2009):

* `Defs`: message and block-admissibility model (`SanitMsg`, `BlockFixedPart`,
  `AdmissibleBlockMod`), domain-separated salted RO chameleon hash (`saltedRoChameleonHash`
  instantiating `Cslib.Crypto.ChameleonHash`), deterministic and randomized algorithms (`Sign`,
  `Sanit`, `Verify`, `Proof`, `Judge`), exact verification and accountability correctness, and
  fresh-vs.-sanitized distribution identity `eval_sanit_sign_eq_signFreshTag`.
* `Oracles` and `Games`: stateful oracle subroutines and adaptive `BF-ROM` / `AI-ROM` security
  games for Immutability, Sanitizer-Accountability, Signer-Accountability, and Transparency.
* `TargetGames`: trapdoor-free Bellare-Rogaway target-inversion games `sanitSignTargetInvertGame`
  and `sigAccTargetInvertGame` with closed constant-adversary `1 / |R|` sanity witnesses.
* `Immutability`, `SanitizerAccountability`, `SignerAccountability`: concrete `(P, T)`-`BF-ROM`,
  concrete `(S, T)`-`AI-ROM`, junk-free `S = 0` pure-ROM, and sharp `Filter.Eventually` `Negligible`
  reduction steps (see module docstrings for scope disclosures).
* `Transparency`: unconditional `(P, T)`-`BF-ROM`, `(S, T)`-`AI-ROM`, pure-ROM, and asymptotic
  `Negligible` Transparency bounds.
* `Separation`: zero-query preprocessing attacks against unsalted (`Salt = Unit`) sanitizable
  signatures and concrete salted-vs.-unsalted separation theorems for all four properties.
-/
