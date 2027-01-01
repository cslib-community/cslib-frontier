/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Separation

/-!
# Salted Random-Oracle Hashed-ElGamal / ECIES in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Defs`: salted hashed-ElGamal / ECIES encryption
  and decryption over a cyclic `ZMod q`-module `(G, g)`, exact decryption correctness, single-
  challenge `IND$-CPA` and left-vs-right `IND-CPA` experiments and `AI-ROM` games, the salted `CDH`
  experiment `saltedCDHExperiment`, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Security`: black-box `2 * T`-query `CDH`
  reduction `eciesToCDH`, query-extraction wrapper `saltedECIESExtractCDHExperiment`, and concrete
  `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Asymptotic`: asymptotic `Negligible` lifts using
  a polynomial-factor bit-fixing budget family.
* `CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing attack using `|G| * |G|` advice bits with exact advantage `1 / 2`
  (`IND$-CPA`) and `1` (`IND-CPA`), and the concrete separation witness against
  `Salt = BitString 12` (`< 1 / 4` in both games).
-/
