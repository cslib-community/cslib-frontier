/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST

/-!
# Collected results: Salted random-oracle FROST threshold Schnorr signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-frost-defs" where
  title := "Salted FROST correctness, share soundness, robustness, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFROST.verifyShare_partialSign,
    Cslib.Crypto.AIROM.SaltedFROST.verifyShare_iff_eq_partialSign,
    Cslib.Crypto.AIROM.SaltedFROST.recoverShare_of_verifyShare_two,
    Cslib.Crypto.AIROM.SaltedFROST.verify_aggregate_of_verifyShare,
    Cslib.Crypto.AIROM.SaltedFROST.verify_aggregate_iff_verifyShare_of_others,
    Cslib.Crypto.AIROM.SaltedFROST.verify_aggregate_shamir,
    Cslib.Crypto.AIROM.SaltedFROST.verify_aggregate_coalition_indep
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedFROST.isQueryBounded_frostExp,
    Cslib.Crypto.AIROM.SaltedFROST.isQueryBounded_frostKoaExp
  ]
  review := .recorded
  scope := "Library-original formalization of Komlo-Goldberg salted random-oracle t-out-of-n \
    threshold Schnorr (FROST) over an additive F-module (G, g) with Shamir-shared signing key \
    (quorum size t = params.threshold + 1, static corrupt coalition I with I.card <= \
    params.threshold), salted binding factor H_rho(a, (i, m, B)), and salted signature challenge \
    H_sig(a, (pk, R, m)). Covers share verification completeness and uniqueness (g != 0), \
    share extraction from reused effective nonces, unconditional robustness for arbitrary Feldman \
    commitments, single-fault identifiable abort, exact coalition-independent verification \
    correctness, single-round sequential q-signing-query EUF-CMA (corrupt commitments fixed \
    before honest nonces are sampled, without concurrent Round-1/Round-2 interleaving) and \
    key-only EUF-KOA experiments/games with master secret key sk uniform over F^* (nonzero \
    scalars), and query bounds ((q + 1) * T + q * (|Party| + 1) + 1 and T + 1)."

register_result "airom-salted-frost-zero-query" where
  title := "Unconditional zero-query (T = 0) BF-ROM bounds for salted FROST"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFROST.bfrom_frost_zero_le,
    Cslib.Crypto.AIROM.SaltedFROST.bfrom_frostKoa_zero_le
  ]
  review := .recorded
  scope := "Unconditional (P, 0)-BF-ROM adaptive EUF-CMA and key-only EUF-KOA bounds \
    P / |Salt| + 1 / |F| for salted FROST over any additive F-module (G, g) with g != 0, with \
    no discrete-log assumption: good-salt decoupling removes the at most P salts touched by the \
    bit-fixing oracle, and a cylinder-mass induction shows that a fresh forgery message faces a \
    uniform challenge. The key-only bound is the adaptive bound for an adversary that forges \
    immediately. Valid at P = 0, q = 0, and |Salt| = 1."

register_result "airom-salted-frost-target-games" where
  title := "Trapdoor-free forking DLog target games for salted FROST"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFROST.succProbability_frostDLogGame_guess,
    Cslib.Crypto.AIROM.SaltedFROST.succProbability_frostKoaDLogGame_guess
  ]
  review := .recorded
  scope := "Defines the proof-built Bellare-Rogaway forking discrete-log target games \
    frostDLogGame / frostKoaDLogGame: given only pk = sk * g (never sk), they run the \
    trapdoor-free signing simulator around the online adversary, fork it at the named challenge \
    query, and check the extracted (z1 - z2) / (h j - h' j). Both games are pure false at T = 0. \
    The stated theorems are exact 1 / |F| non-vacuity witnesses at T = 1 for a guessing \
    adversary (g != 0). These games carry no efficiency class (issue #25914)."

register_result "airom-salted-frost-bfrom-reduction" where
  title := "Concrete BF-ROM forking reductions for salted FROST"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFROST.bfrom_frost_le,
    Cslib.Crypto.AIROM.SaltedFROST.bfrom_frostKoa_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM adaptive EUF-CMA and key-only EUF-KOA reductions for salted \
    FROST against static corruptions I subset J with J.card = params.threshold and g != 0. For \
    T = 0 they are the unconditional zero-query bounds. For T >= 1 they prove P / |Salt| + \
    q * (q * (T + |Party| + 1)) / |F| + Q / |F| + sqrt(Q * Pr[frostDLogGame]) with \
    Q = (q + 1) * T + 1 (EUF-CMA) and P / |Salt| + (T + 1) / |F| + \
    sqrt((T + 1) * Pr[frostKoaDLogGame]) (EUF-KOA), via good-salt decoupling, a lazy-table \
    Real-to-Sim hop with exact change of variables for the honest nonces, the forking lemma \
    Cslib.OracleComp.toReal_le_add_sqrt_fork_of_le, and Jensen's inequality. Conditional \
    (issue #25914): the bound is stated against the proof-built target game, not against an \
    independent computational DLog assumption with an efficiency class."

register_result "airom-salted-frost-airom-bounds" where
  title := "AI-ROM reduction steps and pure-ROM corollaries for salted FROST"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFROST.airom_frost_le_two_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedFROST.airom_frostKoa_le_two_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedFROST.airom_frost_zero_le,
    Cslib.Crypto.AIROM.SaltedFROST.airom_frostKoa_zero_le,
    Cslib.Crypto.AIROM.SaltedFROST.negligible_airom_frost_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedFROST.negligible_airom_frostKoa_of_dlog_le
  ]
  review := .recorded
  scope := "Intermediate reduction steps (not standalone computational DLog security theorems, \
    issue #25914). Concrete (S, T)-AI-ROM bounds lift the BF-ROM reductions through \
    airom_to_bfrom_search_two_of_le; the S = 0 pure-ROM corollaries are stated directly against \
    frostRomDLogGame / frostKoaRomDLogGame with no presampling budget. The Negligible lifts use \
    negligible_of_airom_poly along P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n, with \
    zero-advice indices handled by the pure-ROM corollaries, under exactly: PolynomiallyBounded \
    q, T, and |Party n| (EUF-CMA; only T for EUF-KOA), Negligible (S n / |Salt n|), Negligible \
    (1 / |F n|), and for every d an eventual bound eps d n on the target game at budget P_d(n) \
    with each eps d negligible. No lower bound on |Salt n| is assumed. A bit-fixing oracle can \
    embed discrete-log table entries for about |F| - 1 keys, which an adversary with T >= 2 \
    online queries can read, so small target-game bounds require P / |F| small."

register_result "airom-salted-frost-unsalted-separation" where
  title := "Unsalted preprocessing forgery attack and salted separation for FROST"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFROST.succProbability_unsaltedFrostForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedFROST.succProbability_unsaltedFrostKoaForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedFROST.salted_vs_unsalted_frost_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedFROST.isQueryBounded_unsaltedFrostForgeAdversary,
    Cslib.Crypto.AIROM.SaltedFROST.isQueryBounded_unsaltedFrostKoaForgeAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing forgers break unsalted (Salt = Unit) FROST with exact \
    probability 1 whenever |G -> F| <= 2 ^ S, by storing pk |-> H((), .sig pk 0 m0) in the advice \
    string. Concrete 2-out-of-3 separation over ZMod 17 (degree t = 1, quorum size 2, k = 3, \
    I = {0}, M = Unit, S = 70, q = 1, T = 0): probability 1 unsalted versus < 1 / 4 for every \
    (70, 0)-AI-ROM adversary with Salt = BitString 80, with no DLog assumption."
