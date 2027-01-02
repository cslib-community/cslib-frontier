/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Scheme
public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.TargetBDH
public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Sim
public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.SimTrace
public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Adaptive
public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.AdaptiveReduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Asymptotics
public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Separation

/-!
# Salted Random-Oracle Hierarchical Identity-Based Encryption in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted random-oracle Gentry-Silverberg depth-`L` Hierarchical
Identity-Based Encryption (`SaltedHIBE`) formalization over an asymmetric (or symmetric) bilinear
pairing `pair : G1 ->_l[F] G2 ->_l[F] Gt` with per-level identity hash `H1(a, (lvl, id))` and
pairing-output mask `H2(a, e(...))`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Scheme`: unified domain-separated salted random
  oracle types, depth-`0 .. L` hierarchical identities (`HibeId`), secret keys (`HibeSK`),
  ciphertexts (`HibeCT`), root extraction, single-step and multi-hop delegation, encryption,
  decryption, and exact algebraic and distributional delegation correctness across depths `0 .. L`
  (`hibeDelegate_extract`, `hibeDelegateChain_extract`, `hibeDecrypt_encrypt`,
  `hibeDecrypt_delegate_encrypt`, `hibeDecrypt_delegateChain_encrypt`,
  `eval_hibeDelegateComp_extract_eq`, `eval_hibeDelegateChainComp_extract_eq`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Games`: selective-ID adaptive `q`-extraction-query
  `IND$-CPA` and left-vs-right `IND-CPA` experiments, `AI-ROM` games, and exact experiment query
  bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.TargetBDH`: trapdoor-free bilinear Diffie-Hellman
  (`BDH`) target games (`saltedHibeBDHGameAt`, `saltedHibeBDHGame`) and exact single-query probe
  evaluation.
* `CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Sim` and
  `CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.SimTrace`: `H1` programming, zero-trapdoor
  delegation/challenge simulation, `runLog`-to-`traceHandler` trace equivalence, and trace-length
  bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Reduction`: concrete `(P, T)`-`BF-ROM` selective-ID
  conditional security reduction steps to `saltedHibeBDHGame`
  (`bfrom_saltedHibeRealRand_le_of_bdh_le`, `bfrom_saltedHibeLR_le_of_bdh_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Adaptive` and
  `CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.AdaptiveReduction`: full adaptive-ID `IND$-CPA` and
  left-vs-right `IND-CPA` experiments, `AI-ROM` games, trapdoor-free adaptive `BDH` target game
  `saltedHibeAdaptBDHGame`, exact identity-guessing decomposition, and `(P, T)`-`BF-ROM` adaptive
  conditional reduction steps (`bfrom_saltedHibeAdaptRealRand_le_of_bdh_le`,
  `bfrom_saltedHibeAdaptLR_le_of_bdh_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Bounds` and
  `CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Asymptotics`: concrete `(S, T)`-`AI-ROM`
  presampling reduction steps (linear and balanced square-root forms), junk-free `S = 0` pure-ROM
  specializations, sharp `Filter.Eventually` `Negligible` asymptotic lifts without redundant
  `2 ^ n <= |Salt n|` hypotheses, unconditional `T = 0` square-root `Negligible` lift, and closed
  `T = 1` concrete and asymptotic non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Separation`: zero-RO-query `|F|`-bit unsalted
  (`Salt = Unit`) preprocessing distinguishers (selective and adaptive), concrete depth-`2`
  salted-vs-unsalted separation witness (`salted_vs_unsalted_hibe_separation`), and closed negative
  witnesses for all public security games.

**Scope disclosure (intermediate reduction steps, #25914):** Every positive computational theorem
in this hierarchy is conditioned directly on `saltedHibeBDHGame` or `saltedHibeAdaptBDHGame` without
an adversary efficiency class or reduction efficiency certificate; standalone computational BDH
security of salted HIBE remains open.
-/
