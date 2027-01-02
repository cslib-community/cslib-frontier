/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Scheme
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Blindness
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHGame
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.ThresholdCDH
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Separation

/-!
# Collected results: Salted random-oracle threshold OPRF in AI-ROM and BF-ROM
-/

register_result "airom-salted-threshold-oprf-scheme" where
  title := "Salted t-out-of-n threshold OPRF correctness, Feldman share soundness, and DLEQ"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFClientEval_partialEval,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFCombine_of_shareValid,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFClientEval_of_shareValid_commit,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFClientEval_eq_of_shareValid_two,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFCombine_update_ne,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFClientEval_of_chaumPedersen_forks
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFUnblind_combine_partialEval,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.shareValid_partialEval,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.chaumPedersen_partialEval_complete,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.shareValid_of_chaumPedersen_fork,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.chaumPedersen_partialEval_hvzk
  ]
  review := .recorded
  scope := "Library-original formalization of a salted random-oracle t-out-of-n threshold OPRF \
    over a finite field F, Shamir.Params F Party (quorum size t = params.threshold + 1, static \
    corrupt coalition I of size < t), and F-module group G with domain-separated salted RO \
    H(a, .hashIn x) in G and H(a, .hashOut x N) in Out. Covers client blinding \
    M = rho * H_in(a, x), partial evaluation Z_i = sk_i * M, Lagrange interpolation Z = sk * M, \
    unblinding N = rho^-1 * Z, finalization H_out(a, (x, N)), exact coalition- and \
    blinding-independent correctness, unconditional Feldman share soundness for arbitrary \
    commitment vectors C, single-share corruption sensitivity without verification, and \
    Chaum-Pedersen DLEQ completeness, special soundness, and HVZK integration."

register_result "airom-salted-threshold-oprf-blindness" where
  title := "Unconditional malicious-server perfect blindness and RO-averaged OPRF blindness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFBlindView_eq,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.advantage_singleSessionBlindness_eq_zero,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFBlindnessGame_false_eq_true,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.advantage_threshOPRFBlindnessGame_eq_zero,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.advantage_roSingleSessionBlindness_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFBlindView_apply_of_ne_zero,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFBlindView_apply_zero
  ]
  review := .recorded
  scope := "Unconditional (information-theoretic) blindness against arbitrary malicious and \
    all-corrupt servers (arbitrary commitment vector C and arbitrary distinguisher D). Proves \
    exact zero advantage in single-session and two-session malicious-server blindness games (with \
    verified canonical output reveal) whenever hashIn H a x != 0 (with a closed private example \
    witnessing the necessity of hashIn != 0), plus unconditional random-oracle-averaged \
    single-session blindness <= 2 / |G| with no nonzero-hash precondition."

register_result "airom-salted-threshold-oprf-bfrom-hit" where
  title := "BF-ROM evaluation-hitting and zero-query bounds for salted threshold OPRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.bfrom_saltedThreshOPRF_hit_le,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.bfrom_saltedThreshOPRF_zero_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.succProbability_saltedThreshOPRFHit_zero_queries
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM adaptive pseudorandomness bounds for salted t-out-of-n \
    threshold OPRF with up to q pre- and post-challenge known-input / honestly-blinded \
    partial-evaluation queries (blind * H_in(a, x) for x != xStar, as in Defs.lean) \
    and static corrupt coalition I. Proves direct evaluation-hitting bound \
    P / |Salt| + Pr[Hit] via SaltedVRF.SliceTrack cylinder-acceptance coupling on the salt-a \
    .hashOut slice, collapsing unconditionally to P / |Salt| when T = 0. For T >= 1, downstream \
    conditional CDH/target-hitting bounds are intermediate reduction steps without an adversary \
    efficiency class; standalone computational CDH hardness is tracked separately in #25914."

register_result "airom-salted-threshold-oprf-bfrom-cdh" where
  title := "BF-ROM threshold-CDH reduction for salted threshold OPRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.bfrom_saltedThreshOPRFHit_cdh_le,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.bfrom_saltedThreshOPRF_cdh_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM reduction against static corrupt coalition I subset J \
    (J.card = params.threshold < t) with up to q pre- and post-challenge known-input / \
    honestly-blinded partial-evaluation queries (blind * H_in(a, x) for x != xStar, as in \
    Defs.lean), factoring any bit-fixing oracle O into H_aux + restrictHashIn \
    O and reducing evaluation-hitting via zero-loss Shamir/Feldman share simulation and \
    SaltedFDH.bfrom_saltedFdh_le to the trapdoor-free Bellare-Rogaway target game \
    saltedThreshOPRFCDHGame (receiving only (sk * g, y), never sk). Handles P = 0, T = 0, q = 0, \
    |Salt| = 1, and empty X cleanly. Scope disclosure: this reduction and its conditional \
    AI-ROM / pure-ROM / asymptotic lifts are intermediate reduction steps without an adversary \
    efficiency class or reduction efficiency certificate; standalone computational CDH hardness \
    is tracked separately in #25914."

register_result "airom-salted-threshold-oprf-airom-bounds" where
  title := "AI-ROM presampling bounds, pure-ROM corollaries, and asymptotic OPRF lifts"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.airom_saltedThreshOPRF_le_of_hit_le,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.airom_saltedThreshOPRF_zero_queries_le,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.airom_saltedThreshOPRF_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.airom_saltedThreshOPRF_zero_advice_le_of_hit_le,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.airom_saltedThreshOPRF_zero_advice_zero_queries_eq_zero,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.airom_saltedThreshOPRF_zero_advice_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.negligible_airom_saltedThreshOPRF_of_hit_le,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.negligible_airom_saltedThreshOPRF_of_cdh_le
  ]
  review := .recorded
  scope := "Lifts the BF-ROM evaluation-hitting, T = 0, and threshold-CDH bounds via \
    airom_to_bfrom_distinguish_of_le (1 <= P, 0 < slack), airomGame_zero_advice_eq_bfromGame \
    (junk-free S = 0 pure-ROM corollaries without P or slack), and \
    PolyLift.negligible_of_airom_poly (sharp Filter.Eventually Negligible lifts requiring only \
    PolynomiallyBounded q, T, Negligible (S n / |Salt n|), and Negligible ((|G n|)⁻¹) for \
    CDH, with no size bounds on Party n, X n, or Out n). Scope disclosure: the CDH-conditioned \
    theorems are intermediate reduction steps rather than standalone computational CDH security \
    theorems: conditional AI-ROM / pure-ROM / asymptotic bounds assume bounds directly on the \
    proof-built saltedThreshOPRFCDHGame for unbounded AIROMAdversary without an adversary \
    efficiency class or reduction efficiency certificate (and for T >= 1 require P < |G|). \
    Standalone computational CDH hardness is tracked separately in #25914. Closed T = 1 concrete \
    (2-out-of-3 ZMod 257 BF-ROM and S = 0 pure-ROM, ZMod 2053 \
    AI-ROM with P = 1024 < 2053) and asymptotic (prime-order ZMod (p n)) non-vacuity witnesses \
    exercising the 1-query adversary constOutQueryOnline appear in AIROM.lean."

register_result "airom-salted-threshold-oprf-unsalted-separation" where
  title := "Unsalted preprocessing break and concrete salted separation for threshold OPRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.advantage_unsaltedThreshOPRFTableAdversary_eq,
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.salted_vs_unsalted_threshold_oprf_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedThresholdOPRF.isQueryBounded_unsaltedThreshOPRFTableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing adversary unsaltedThreshOPRFTableAdversary encodes the \
    per-key evaluation lookup table (F* -> Out) in S advice bits whenever |F* -> Out| <= 2 ^ S, \
    recovers sk from C 0 online, and breaks unsalted (Salt = Unit) threshold OPRF \
    pseudorandomness with exact advantage 1 - 1 / |Out| for any q : Nat. Yields the concrete \
    2-out-of-3 (t = 2, n = 3, I = {0}) ZMod 5 separation witness \
    salted_vs_unsalted_threshold_oprf_separation (= 3 / 4 unsalted vs < 1 / 4 salted with \
    Salt = BitString 20, X = Bool, Out = BitString 2, S = 8, q = 1 at both T = 0 \
    unconditionally and T = 1 with P = 2048)."
