/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit

/-!
# Collected results: Salted random-oracle KZG batch polynomial commitments in AI-ROM and BF-ROM
-/

register_result "airom-salted-poly-commit-algebra" where
  title := "KZG batch completeness, Schwartz-Zippel error, and 1-SDH extraction"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPolyCommit.polyVerify_polyOpen,
    Cslib.Crypto.AIROM.SaltedPolyCommit.polyBatchVerify_polyBatchOpen,
    Cslib.Crypto.AIROM.SaltedPolyCommit.card_polyBatchVerify_true_le,
    Cslib.Crypto.AIROM.SaltedPolyCommit.prob_polyBatchVerify_true_le,
    Cslib.Crypto.AIROM.SaltedPolyCommit.extractTrapdoor_of_singleEvalEquivocation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPolyCommit.polyCommit_setup,
    Cslib.Crypto.AIROM.SaltedPolyCommit.polyOpen_sum_smul,
    Cslib.Crypto.AIROM.SaltedPolyCommit.polyBatchVerify_eq_true_iff_sum_discrepancy_eq_zero,
    Cslib.Crypto.AIROM.SaltedPolyCommit.polyBatchVerify_const_points,
    Cslib.Crypto.AIROM.SaltedPolyCommit.card_batchEvalCheck_true_le
  ]
  review := .recorded
  scope := "Library-original algebraic formalization of pairing-based KZG polynomial commitments \
    and 2-pairing random linear combination batch verification over a finite field F and bilinear \
    pairing e : G1 ->_l[F] G2 ->_l[F] GT with generators g1 : G1, g2 : G2. Proves linearity, \
    exact single and multi-point batch completeness, common-point single-pairing equivalence, \
    algebraic Schwartz-Zippel batching error <= m / |F| over any F-vector space GT (without \
    assuming dim GT = 1), and 1-SDH trapdoor extraction from single-opening equivocation."

register_result "airom-salted-poly-commit-query-bounds" where
  title := "Query-count bounds for salted KZG batching and evaluation-binding experiments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPolyCommit.isQueryBounded_polyBatchSoundExp,
    Cslib.Crypto.AIROM.SaltedPolyCommit.isQueryBounded_polyBatchBindExp,
    Cslib.Crypto.AIROM.SaltedPolyCommit.isQueryBounded_polySingleBindExp,
    Cslib.Crypto.AIROM.SaltedPolyCommit.isQueryBounded_polySingleEvalExp
  ]
  review := .recorded
  scope := "Exact random-oracle query-count bounds for polyBatchSoundExp (T + 1), \
    polyBatchBindExp (T + 1), polySingleBindExp (T), and polySingleEvalExp (T) with Fiat-Shamir \
    challenge gamma = H(a, stmt) binding (commits, points, evals, proofs)."

register_result "airom-salted-poly-commit-bfrom-reduction" where
  title := "Unconditional BF-ROM KZG batching soundness and evaluation-binding reduction"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPolyCommit.bfrom_polyBatchSound_le,
    Cslib.Crypto.AIROM.SaltedPolyCommit.bfrom_polyBatchBind_le,
    Cslib.Crypto.AIROM.SaltedPolyCommit.bfrom_polyBatchBind_le_of_singleBind_le
  ]
  review := .recorded
  scope := "Unconditional (P, T)-BF-ROM bounds for salted Fiat-Shamir KZG batch verification \
    with gamma = H(a, stmt) binding (commits, points, evals, proofs): \
    bfrom_polyBatchSound_le proves P / |Salt| + (T + 1) * m / |F| for any fixed SRS (honest or \
    malformed), and bfrom_polyBatchBind_le reduces polyBatchBindExp directly to polySingleBindGame \
    with the same loss. bfrom_polyBatchBind_le_of_singleBind_le is a conditional intermediate \
    reduction step under #25914 (no adversary efficiency class or reduction efficiency \
    certificate)."

register_result "airom-salted-poly-commit-airom-bounds" where
  title := "AI-ROM, pure-ROM, and Negligible KZG batching-soundness and batch-binding bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPolyCommit.airom_polyBatchSound_le,
    Cslib.Crypto.AIROM.SaltedPolyCommit.airom_polyBatchSound_le_two,
    Cslib.Crypto.AIROM.SaltedPolyCommit.rom_polyBatchSound_le,
    Cslib.Crypto.AIROM.SaltedPolyCommit.negligible_airom_polyBatchSound,
    Cslib.Crypto.AIROM.SaltedPolyCommit.airom_polyBatchBind_le_of_singleBind_le,
    Cslib.Crypto.AIROM.SaltedPolyCommit.airom_polyBatchBind_le_two_of_singleBind_le,
    Cslib.Crypto.AIROM.SaltedPolyCommit.rom_polyBatchBind_le_of_singleBind_le,
    Cslib.Crypto.AIROM.SaltedPolyCommit.negligible_airom_polyBatchBind_of_singleBind_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPolyCommit.concrete_T1_polyBatchSound_lt_quarter,
    Cslib.Crypto.AIROM.SaltedPolyCommit.asymptotic_T1_polyBatchSound_negligible
  ]
  review := .recorded
  scope := "Unconditional (S, T)-AI-ROM batching soundness, junk-free S = 0 pure-ROM bound \
    (T + 1) * m / |F|, sharp Filter.Eventually Negligible lift requiring only \
    Negligible ((S n + 1) / |Salt n|) and Negligible (1 / |F n|) (no 2 ^ n <= |Salt n| or \
    PolynomiallyBounded S hypotheses), and closed T = 1 concrete (ZMod 257) and asymptotic prime \
    field non-vacuity examples. The polyBatchBind theorems are conditional intermediate reduction \
    steps under #25914 (not standalone computational t-SDH security theorems): each assumes a \
    bound directly on polySingleBindGame without an adversary efficiency class or reduction \
    efficiency certificate."

register_result "airom-salted-poly-commit-unsalted-separation" where
  title := "Negative witnesses, unsalted preprocessing attack, and salted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPolyCommit.succProbability_unsaltedBatchSoundAdversary_ge,
    Cslib.Crypto.AIROM.SaltedPolyCommit.salted_vs_unsalted_polyBatchSound_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPolyCommit.isQueryBounded_unsaltedBatchSoundAdversary,
    Cslib.Crypto.AIROM.SaltedPolyCommit.succProbability_polyBatchSoundGame_const,
    Cslib.Crypto.AIROM.SaltedPolyCommit.succProbability_polyBatchBindGame_const,
    Cslib.Crypto.AIROM.SaltedPolyCommit.succProbability_polySingleBindGame_const,
    Cslib.Crypto.AIROM.SaltedPolyCommit.succProbability_polySingleEvalGame_const
  ]
  review := .recorded
  scope := "Exact 1 / |F| constant-adversary negative witnesses for polyBatchSoundGame, \
    polyBatchBindGame, polySingleBindGame, and polySingleEvalGame, plus an elementary \
    zero-RO-query preprocessing attack against unsalted (Salt = Unit) batching soundness winning \
    with probability >= 1 - (1 - 1 / |F|) ^ (2 * |F|) whenever 2 * |F| <= 2 ^ S. Concrete \
    ZMod 31 separation witness achieves > 3 / 4 unsalted vs < 1 / 4 for every (6, 0)-AI-ROM \
    adversary with Salt = BitString 12, d = 2, and m = 2."
