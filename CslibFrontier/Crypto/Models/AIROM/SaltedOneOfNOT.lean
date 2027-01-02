/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.SqDH
public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Extractor
public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.CoreBound
public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Separation

/-!
# Salted Random-Oracle 1-out-of-n Oblivious Transfer in BF-ROM and AI-ROM

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Defs`: Naor-Pinkas / Chou-Orlandi-style salted
  RO 1-out-of-`n` OT over an additive `ZMod q`-module `(G, g)` with receiver choice `c : Fin n`,
  exact decryption correctness, exact information-theoretic receiver privacy against unbounded
  malicious senders, multi-message hiding experiments (`IND$-CPA` except `c` and left-vs-right
  `IND-CPA` agreeing at `c`), malicious-receiver two-index extraction, salted Square-DH and CDH
  target experiments, their `AI-ROM` games, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.SqDH`: zero-loss two-index extraction to
  salted Square-DH, quantitative polarization reduction `sqDH^2 <= CDH` over prime `q` (covering
  both `q = 2` and odd primes), and constant-zero sanity bounds over `ZMod p`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Extractor`: uniform pad sampler, query tracer,
  black-box `(2 * T + 1)`-query Square-DH extractor `oneOfNOTToSqDH`, and extraction experiments.
* `CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.CoreBound`: fixed-challenge real-vs-ideal
  reduction connecting unfixed challenges to `oneOfNOTToSqDH`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Security`: concrete `(P, T)`-`BF-ROM`
  sender-security bounds (charging fixed challenge coordinates once in both `IND$-CPA` and
  left-vs-right `IND-CPA`, plus CDH square-root corollaries).
* `CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Bounds`: concrete `(S, T)`-`AI-ROM`
  intermediate reduction steps (#25914), junk-free `S = 0` pure-ROM corollaries, and sharp
  `Filter.Eventually` `Negligible` lifts without `2 ^ lam <= |Salt lam|`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing attack using `|G| * |G|` advice bits (`1 / 2` and `1` unsalted vs
  `< 1 / 4` against `Salt = BitString 12`), closed `T = 1` non-vacuity witnesses, and closed
  winning witnesses for every public security game.
-/
