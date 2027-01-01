/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SecrecyBFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SoundnessBFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Separation
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Examples

/-!
# Salted Random-Oracle Verifiable Encryption of Discrete Logarithms in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted random-oracle verifiable encryption of discrete logarithms
over a `ZMod q`-module `(G, g)` with security parameter `kappa` and associated-data labels `Lbl`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Defs`: scheme algorithms (two-branch
  additive secret sharing encrypted under salted random-oracle DH masks
  `H (a, .enc pkT eph dh lbl i b)` plus salted Fiat-Shamir Schnorr + cut-and-choose consistency
  proof), exact decryption and verification correctness, and the underlying `SigmaProtocol`
  completeness and special soundness with decryption-extractability bridge.
* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Games`: `IND$-CPA` and left-vs-right
  `IND-CPA` ciphertext secrecy experiments and `AI-ROM` games, the explicit `2 * T`-query
  random-self-reducible `CDH` extraction reduction `vencToCDH` and game `saltedVEncExtractCDHGame`,
  decryption-extractability and false-statement soundness experiments and games, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SecrecyBFROM`: concrete `(P, T)`-`BF-ROM`
  `IND$-CPA` and left-vs-right `IND-CPA` bounds with zero `kappa` or `|Lbl|` fixed-set loss
  (`P / (|Salt| * q ^ 2)` charged once).
* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SoundnessBFROM`: unconditional
  `(P, T)`-`BF-ROM` decryption-extractability (`P / (|Salt| * q) + (T + 1) / 2 ^ kappa`) and
  prime-order false-statement soundness (`P / (|Salt| * q) + (T + 1) / (q * 2 ^ kappa)`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Bounds`: concrete `(S, T)`-`AI-ROM`,
  junk-free `S = 0` pure-ROM, and asymptotic `Negligible` lifts for secrecy (conditional on
  `saltedVEncExtractCDHGame`) and soundness (unconditional).
* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Separation`: zero-query unsalted
  preprocessing attacks and concrete salted-vs-unsalted separations for both secrecy (`1 / 2` and
  `1` unsalted vs `< 1 / 4` salted) and soundness (`>= 3 / 5` unsalted vs `< 1 / 4` salted).
* `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Examples`: cheating-satisfiability
  witness and closed `T = 1` non-vacuity witnesses (`< 1`) for the concrete `BF-ROM`, `AI-ROM`,
  and pure-ROM secrecy and soundness bounds.
-/
