/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonBFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.TraceBFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.UnsaltedAttacks
public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Separation

/-!
# Salted Random-Oracle Group Signatures in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the salted random-oracle Group Signature scheme (group-manager-
issued member certificates, anonymous signing, public verification, and selective opening by the
group opener), exact verification and opening correctness/soundness/completeness theorems,
concrete `(P, T)`-`BF-ROM`, junk-free `S = 0` pure-ROM, concrete `(S, T)`-`AI-ROM`, and sharp
asymptotic `Negligible` full-key-exposure signer-anonymity and adaptive `q`-query outsider
traceability theorems, together with unsalted zero-RO-query preprocessing breaks and a concrete
salted-vs-unsalted separation witness.

Traceability is proved against outsiders holding the opener secret key and an adaptive signing
oracle, but without a member-corruption oracle. Insider framing is out of scope: the
membership-proof relation of `SaltedGroupSigSpec` is random-oracle free while the signer identity
is only random-oracle masked, so a member holding a valid certificate can always produce a valid
signature opening to another identity. Binding identities against corrupt insiders requires a
relation-bound standard-model PKE/KEM for the identity ciphertext.

## Main definitions

* `Cslib.Crypto.AIROM.OpenerCiphertext`, `Cslib.Crypto.AIROM.SaltedGroupSig`,
  `Cslib.Crypto.AIROM.SaltedGroupSigInput`, `Cslib.Crypto.AIROM.SaltedGroupSigDomain`,
  `Cslib.Crypto.AIROM.SaltedGroupSigSpec`, `Cslib.Crypto.AIROM.saltedGroupSigSign`,
  `Cslib.Crypto.AIROM.saltedGroupSigVerify`, `Cslib.Crypto.AIROM.saltedGroupSigOpen`.
* `Cslib.Crypto.AIROM.SaltedGroupSigAnonChallenge`, `Cslib.Crypto.AIROM.SaltedGroupSigAnonOnline`,
  `Cslib.Crypto.AIROM.SaltedGroupSigAnonAdversary`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonRealExperiment`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonIdealExperiment`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonHitExperiment`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonInvertExperiment`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonRealGame`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonIdealGame`.
* `Cslib.Crypto.AIROM.SaltedGroupSigTraceAction`,
  `Cslib.Crypto.AIROM.SaltedGroupSigTraceOnline`,
  `Cslib.Crypto.AIROM.SaltedGroupSigTraceAdversary`,
  `Cslib.Crypto.AIROM.saltedGroupSigTraceExperiment`,
  `Cslib.Crypto.AIROM.saltedGroupSigTraceExtractExperiment`,
  `Cslib.Crypto.AIROM.saltedGroupSigTraceGame`.
* `Cslib.Crypto.AIROM.bitStringGroupSigSpec`,
  `Cslib.Crypto.AIROM.unsaltedGroupSigAnonTableAdversary`,
  `Cslib.Crypto.AIROM.unsaltedGroupSigTraceTableAdversary`.

## Main results

* `Cslib.Crypto.AIROM.saltedGroupSigVerify_sign`, `Cslib.Crypto.AIROM.saltedGroupSigOpen_sign`,
  `Cslib.Crypto.AIROM.saltedGroupSigVerify_of_open_eq_some`,
  `Cslib.Crypto.AIROM.saltedGroupSigOpen_eq_some_iff`,
  `Cslib.Crypto.AIROM.saltedGroupSigOpen_isSome_of_verify`.
* `Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonRealIdeal_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonLR_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonHit_eq_invert`,
  `Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonRealIdeal_le_invert`,
  `Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonLR_le_invert`,
  `Cslib.Crypto.AIROM.bfrom_saltedGroupSigTrace_le_of_mpkProb`,
  `Cslib.Crypto.AIROM.bfrom_saltedGroupSigTrace_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedGroupSigTrace_le_of_injective`.
* `Cslib.Crypto.AIROM.airom_saltedGroupSigAnonRealIdeal_le_of_zero_advice`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigAnonLR_le_of_zero_advice`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_of_zero_advice`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigAnonRealIdeal_le`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigAnonLR_le`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_of_mpkProb`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_of_injective`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_two`,
  `Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_two_of_injective`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigAnonRealIdeal`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigAnonRealIdeal_of_invert`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigAnonLR`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigAnonLR_of_invert`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigTrace`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigTrace_of_injective`.
* `Cslib.Crypto.AIROM.advantage_unsaltedGroupSigAnonLR_eq`,
  `Cslib.Crypto.AIROM.advantage_unsaltedGroupSigAnonRealIdeal_eq`,
  `Cslib.Crypto.AIROM.succProbability_unsaltedGroupSigTraceTableAdversary_eq`,
  `Cslib.Crypto.AIROM.salted_vs_unsalted_groupSig_separation`.
-/
