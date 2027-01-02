/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonBFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.TraceBFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Asymptotic
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.UnsaltedAttacks
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Separation

/-!
# Collected results: Salted random-oracle Group Signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-group-sig-correctness" where
  title := "Exact verification and selective-opening correctness for salted group signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltedGroupSigVerify_sign,
    Cslib.Crypto.AIROM.saltedGroupSigOpen_sign
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedGroupSigVerify_of_open_eq_some,
    Cslib.Crypto.AIROM.saltedGroupSigOpen_eq_some_iff,
    Cslib.Crypto.AIROM.saltedGroupSigOpen_isSome_of_verify
  ]
  review := .recorded
  scope := "Library-original formalization of a salted random-oracle Group Signature scheme \
    (group-manager certificate issuance, anonymous signing, public verification, and selective \
    opening by a trapdoor opener) over an abstract specification SaltedGroupSigSpec in \
    CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Defs. Exact public verification correctness, \
    exact selective-opening correctness, opener soundness, exact opening characterization, and \
    completeness on surjective headers hold unconditionally for arbitrary keys and oracles. \
    Traceability is stated against outsiders only (no member-corruption oracle)."

register_result "airom-salted-group-sig-anon-bfrom" where
  title := "BF-ROM full-key-exposure signer-anonymity reduction steps for salted group signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonRealIdeal_le,
    Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonLR_le,
    Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonHit_eq_invert
  ]
  corollaries := [
    Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonRealIdeal_le_invert,
    Cslib.Crypto.AIROM.bfrom_saltedGroupSigAnonLR_le_invert,
    Cslib.Crypto.AIROM.succProbability_saltedGroupSigAnonHit_eq_zero_of_zero_queries
  ]
  review := .recorded
  scope := "Conditional (P, T)-BF-ROM full-key-exposure signer-anonymity intermediate reduction \
    steps (not standalone computational anonymity theorems; for T >= 1 these are purely \
    query-bounded reductions over computationally unbounded online adversaries without a \
    certified reduction efficiency witness, tracked in #25914) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonBFROM (for all P, T >= 0 and arbitrary \
    key generators, exposing the full manager secret key msk). Real-vs-ideal anonymity reduces to \
    blind opener-seed hitting with error P / (|Salt| * |Rnd|) + P / (|Salt| * 2 ^ kLen) + \
    T / 2 ^ kLen, left-vs-right anonymity charges fixed opener coordinates only once, and \
    opener-seed hitting equals opener-header preimage inversion unconditionally via \
    spec.decHead_encHead."

register_result "airom-salted-group-sig-trace-bfrom" where
  title := "BF-ROM adaptive outsider traceability reduction steps for salted group signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedGroupSigTrace_le_of_mpkProb,
    Cslib.Crypto.AIROM.bfrom_saltedGroupSigTrace_le,
    Cslib.Crypto.AIROM.bfrom_saltedGroupSigTrace_le_of_injective
  ]
  corollaries := [
    Cslib.Crypto.AIROM.succProbability_saltedGroupSigTraceExtract_eq_zero_of_zero_queries
  ]
  review := .recorded
  scope := "Conditional (P, T)-BF-ROM adaptive q-query outsider traceability intermediate \
    reduction steps (not standalone computational traceability theorems; for T >= 1 these are \
    purely query-bounded reductions over computationally unbounded online adversaries without a \
    certified reduction efficiency witness, tracked in #25914) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.TraceBFROM (with an adaptive signing oracle \
    and full opener-key exposure osk, but no member-corruption oracle). By planting the \
    (a, mpk)-sig slice while keeping opener queries on the base oracle, traceability reduces to \
    logged verification-coordinate extraction with error P * pMax / |Salt| + 1 / 2 ^ kLen \
    (specializing to P / |Salt| for arbitrary mskGen and P / (|Salt| * |MSK|) for uniform msk \
    with injective spec.mpkOf). Insider framing by corrupt members is out of scope: the \
    membership-proof relation is random-oracle free while the signer identity is only \
    random-oracle masked, so a certificate holder can always make a valid signature open to \
    another identity; binding identities against corrupt insiders needs a relation-bound \
    standard-model PKE/KEM for the identity ciphertext."

register_result "airom-salted-group-sig-airom" where
  title := "Pure-ROM and concrete AI-ROM anonymity and traceability reduction steps for salted \
    group signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.airom_saltedGroupSigAnonRealIdeal_le_of_zero_advice,
    Cslib.Crypto.AIROM.airom_saltedGroupSigAnonLR_le_of_zero_advice,
    Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_of_zero_advice,
    Cslib.Crypto.AIROM.airom_saltedGroupSigAnonRealIdeal_le,
    Cslib.Crypto.AIROM.airom_saltedGroupSigAnonLR_le,
    Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_of_mpkProb,
    Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le,
    Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_of_injective
  ]
  corollaries := [
    Cslib.Crypto.AIROM.airom_saltedGroupSigAnonRealIdeal_le_invert,
    Cslib.Crypto.AIROM.airom_saltedGroupSigAnonLR_le_invert,
    Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_two,
    Cslib.Crypto.AIROM.airom_saltedGroupSigTrace_le_two_of_injective
  ]
  review := .recorded
  scope := "Conditional pure-ROM (S = 0, free of P and slack terms) and concrete (S, T)-AI-ROM \
    intermediate reduction steps (not standalone computational security theorems; for T >= 1 \
    these are purely query-bounded reductions over computationally unbounded AIROMAdversary \
    without an adversary efficiency class or certified reduction witness, tracked in #25914) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AIROM for all 1 <= P and 0 < slack, \
    including standard-regime <= 2 traceability bounds. Every AI-ROM bound is conditional on an \
    adversary-indexed BF-ROM premise (opener-seed hitting / header inversion for anonymity, or \
    logged challenge-coordinate extraction for traceability) assumed rather than derived from a \
    concrete trapdoor or proof-of-knowledge assumption."

register_result "airom-salted-group-sig-asymptotic" where
  title := "Conditional sharp asymptotic AI-ROM anonymity and traceability reduction steps for \
    salted group signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigAnonRealIdeal,
    Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigAnonLR,
    Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigTrace,
    Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigTrace_of_injective
  ]
  corollaries := [
    Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigAnonRealIdeal_of_invert,
    Cslib.Crypto.AIROM.negligible_airom_saltedGroupSigAnonLR_of_invert
  ]
  review := .recorded
  scope := "Conditional Filter.Eventually asymptotic Negligible AI-ROM intermediate reduction \
    steps (not standalone computational security theorems; for T >= 1 they assume \
    adversary-indexed BF-ROM premises over computationally unbounded AIROMAdversary without an \
    adversary efficiency class or certified reduction witness, tracked in #25914) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Asymptotic. Signer-anonymity distinguishing \
    uses the polynomial-factor budget family P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * \
    (2 * T n + 2) via PolyLift, while adaptive traceability uses the single sharp search-game \
    budget P(n) = (S n + n + 1) * ((q n + 1) * (T n + 2)) with no d or (n + 1) ^ (d + 1) \
    inflation, and covers the zero-advice regime S n = 0 without any extra salt-size hypothesis. \
    Bounds remain conditional on the corresponding adversary-indexed BF-ROM premises."

register_result "airom-salted-group-sig-unsalted-attacks" where
  title := "Unsalted zero-RO-query preprocessing attacks against random-oracle group signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedGroupSigAnonLR_eq,
    Cslib.Crypto.AIROM.advantage_unsaltedGroupSigAnonRealIdeal_eq,
    Cslib.Crypto.AIROM.succProbability_unsaltedGroupSigTraceTableAdversary_eq
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedGroupSigAnonTableAdversary,
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedGroupSigTraceTableAdversary
  ]
  review := .recorded
  scope := "Library-original zero-RO-query preprocessing lookup-table attacks against unsalted \
    (Salt = Unit) group signatures in \
    CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.UnsaltedAttacks: exact Left-vs-Right \
    signer-anonymity advantage 1 and exact Real-vs-Ideal advantage 1 / 2 for arbitrary \
    SaltedGroupSigSpec with 0 < kLen and |OPK x CTHead -> Bool| <= 2 ^ S, and exact adaptive \
    traceability probability 1 on bitStringGroupSigSpec rLen kLen whenever \
    |Bool -> BitString kLen| <= 2 ^ S for every q."

register_result "airom-salted-group-sig-separation" where
  title := "Salted vs. unsalted AI-ROM separation for random-oracle group signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.salted_vs_unsalted_groupSig_separation
  ]
  corollaries := []
  review := .recorded
  scope := "Library-original concrete separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Separation instantiating \
    bitStringGroupSigSpec 4 6 with S = 32 and q = 1 to contrast unsalted Salt = Unit \
    (exact LR anonymity 1, Real-vs-Ideal anonymity 1 / 2, traceability 1 at 0 RO queries) against \
    salted Salt = BitString 24 (< 1 / 4 for both LR anonymity and traceability unconditionally at \
    T = 0 and at T = 1 under P = 8192 opener-inversion <= 1 / 64 and P = 216 extraction <= 1 / 32)."
