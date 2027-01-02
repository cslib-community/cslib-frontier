/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Separation

/-!
# Salted Random-Oracle Tag-Puncturable PKE in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Defs`: tag-puncturable hashed-ElGamal
  public-key encryption over a cyclic `ZMod q`-module `(G, g)` and finite tag space `Tag`,
  exact unpunctured decryption correctness (`saltedPunPKEDecrypt_encrypt_of_not_mem`), exact
  punctured-tag rejection soundness (`saltedPunPKEDecrypt_of_mem`), algebraic puncturing lemmas,
  adaptive forward-secret `PUN-IND$-CPA` and left-vs-right `PUN-IND-CPA` experiments and games,
  and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Security`: concrete `(P, T)`-`BF-ROM`
  bounds, intermediate `(S, T)`-`AI-ROM` reduction steps, and junk-free `S = 0` pure-ROM
  corollaries via a tag-guessing reduction to `SaltedECIES` over `Salt x Tag` (zero presampling
  loss in `P / (|Salt| * q ^ 2)`, and a `|Tag|` factor on the CDH extraction term).
* `CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Asymptotic`: sharp `Filter.Eventually`
  `Negligible` lifts at the single balanced budget `punPKEBudget`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing table attack using `|G| * |G|` bits (independent of `|Tag|`),
  concrete salted-vs-unsalted separation (`q = 3`, `Tag = Bool`, `S = 9`, `T = 0`, `Salt = Unit`
  vs `BitString 20`), and closed `T = 1` non-vacuity and winning/distinguishing witnesses.

The internal module `CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Reduction` is not
re-exported by this umbrella module.
-/
