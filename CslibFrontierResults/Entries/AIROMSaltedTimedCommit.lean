/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit

/-!
# Collected results: Salted random-oracle verifiable timed commitments in AI-ROM and BF-ROM
-/

register_result "airom-salted-timed-commit-binding" where
  title := "Binding-to-root reduction steps and divisor-hit soundness for salted verifiable timed \
    commitments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedTcBind_le_root,
    Cslib.Crypto.AIROM.airom_saltedTcBind_le_root,
    Cslib.Crypto.AIROM.airom_saltedTcBind_zero_le_of_root_le,
    Cslib.Crypto.AIROM.airom_saltedTcBind_le_of_root_le,
    Cslib.Crypto.AIROM.airom_saltedTcBind_le_two_of_root_le,
    Cslib.Crypto.AIROM.airom_saltedTcBind_balanced_of_root_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedTcBind_of_root_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedTcVerify_open,
    Cslib.Crypto.AIROM.saltedTcForceOpen_commit,
    Cslib.Crypto.AIROM.saltedTcForceOpen_eq_of_verify,
    Cslib.Crypto.AIROM.saltedTcRootWin_of_verify_of_ne,
    Cslib.Crypto.AIROM.saltedTcRootWin_eq_false_of_card_dvd,
    Cslib.Crypto.AIROM.bfrom_saltedTcRoot_eq_zero_of_card_dvd,
    Cslib.Crypto.AIROM.saltedTcBindGame_eq_zero_of_card_dvd
  ]
  review := .recorded
  scope := "Library-original formalization in CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit \
    of a Wesolowski-style verifiable timed commitment over a commutative group G whose single \
    salted random oracle H (a, tag, x, y) derives both the Fiat-Shamir challenge (tag chal) and \
    the message mask (tag mask at y = eval x t), reusing PietrzakVDF.eval and \
    WesolowskiVDF.prove/verify. Correctness of fast and forced opening is exact. Binding \
    (an accepted fast opening disagreeing with forced opening) reduces exactly, against every \
    oracle and with no presampling loss, to the Fiat-Shamir non-interactive Wesolowski soundness \
    experiment saltedTcRootExperiment (an accepted proof for y != eval x t under the \
    oracle-derived challenge, distinct from interactive prime-challenge Adaptive Root). The \
    pure-ROM (S = 0), AI-ROM (1 <= P, 0 < slack; factor-two and balanced P = (S + k) * (T + 1) \
    regimes), and Filter.Eventually Negligible theorems are conditional reduction steps that \
    assume a bound on saltedTcRootExperiment against bit-fixing oracles; that computational \
    hardness assumption on G is not derived. Divisor-hit soundness (every challenge a multiple of \
    |G|) gives unconditional binding."

register_result "airom-salted-timed-commit-hiding-bfrom" where
  title := "BF-ROM hiding-to-mask-hitting reduction and zero-query hiding for salted verifiable \
    timed commitments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedTcHide_le,
    Cslib.Crypto.AIROM.bfrom_saltedTcHideCpa_le,
    Cslib.Crypto.AIROM.bfrom_saltedTcHide_zero_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.bfrom_saltedTcHideHit_eq_zero
  ]
  review := .recorded
  scope := "Library-original IND$-CPA and IND-CPA hiding-to-mask-hitting reductions in \
    CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.HidingBFROM. Against every P-bit-fixing \
    oracle and arbitrary online adversary, the real commitment (x, m + H (a, mask, x, eval x t)) \
    and a uniformly masked commitment are distinguishable with advantage at most \
    P / (|Salt| * |G|) plus the probability that the adversary queries the mask point \
    (a, mask, x, eval x t) (and twice that probability for two-message IND-CPA), proved by \
    single-point resampling and sticky-latch hit bounds and valid for all P and t. The \
    random-oracle model does not capture the sequentiality of t squarings, so the hitting term \
    stays explicit, except for zero-query adversaries, where it vanishes unconditionally."

register_result "airom-salted-timed-commit-hiding-airom" where
  title := "Concrete and asymptotic AI-ROM hiding-to-mask-hitting reduction steps and zero-query \
    hiding for salted verifiable timed commitments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.airom_saltedTcHide_le_of_hit_le,
    Cslib.Crypto.AIROM.airom_saltedTcHide_zero_le,
    Cslib.Crypto.AIROM.airom_saltedTcHide_zero_advice_le_of_hit_le,
    Cslib.Crypto.AIROM.airom_saltedTcHide_balanced_of_hit_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedTcHide_of_hit_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.airom_saltedTcHideCpa_le_of_hit_le
  ]
  review := .recorded
  scope := "Library-original AI-ROM lift in \
    CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.HidingAIROM combining the BF-ROM hiding \
    bound with airom_to_bfrom_distinguish_of_le for every 1 <= P and 0 < slack (experiment query \
    count T + 1), the single balanced square-root budget \
    P* = floor (sqrt ((S + slack) * (T + 1) * (|Salt| * |G|))) + 1, the zero-advice transfer \
    advantage_airomGame_le_of_advice_eq_zero, and negligible_of_airom_poly along \
    P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1). The zero-query bound is \
    unconditional; every other theorem is an intermediate step that assumes a bound on the \
    mask-point hitting probability of the same online adversary against bit-fixing oracles (the \
    time-lock premise), which is not derived."

register_result "airom-salted-timed-commit-separation" where
  title := "Salted vs. unsalted AI-ROM separation for random-oracle timed commitments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedTcHideTableAdversary_eq,
    Cslib.Crypto.AIROM.salted_vs_unsalted_tc_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedTcHideTableAdversary
  ]
  review := .recorded
  scope := "Library-original separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.Separation. Without a salt, the \
    zero-query preprocessing adversary unsaltedTcHideTableAdversary stores the mask table \
    x |-> H ((), mask, x, eval x t) (including the t sequential squarings) whenever \
    |G -> R| <= 2 ^ S and breaks hiding with exact advantage 1 - 1 / |R| for every delay t. On \
    G = Multiplicative (ZMod 2), R = ZMod 2, S = 2, this is 1 / 2, while with Salt = BitString 20 \
    every zero-query adversary has advantage < 1 / 8 unconditionally and every one-query \
    adversary with P = 256 mask-point hitting probability <= 1 / 16 has advantage < 1 / 4."
