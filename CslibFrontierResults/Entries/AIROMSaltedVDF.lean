/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedVDF

/-!
# Collected results: Salted random-oracle Wesolowski VDF in AI-ROM and BF-ROM
-/

register_result "airom-salted-vdf-algebra" where
  title := "Completeness, root extraction, and order obstructions for salted Wesolowski VDF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVDF.vdfVerify_eval,
    Cslib.Crypto.AIROM.SaltedVDF.vdfVerify_iff_root,
    Cslib.Crypto.AIROM.SaltedVDF.vdf_extract_root,
    Cslib.Crypto.AIROM.SaltedVDF.card_prime_divisors_le_log2,
    Cslib.Crypto.AIROM.SaltedVDF.card_vdfVerify_le_one_of_lt_orderOf
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedVDF.saltedVdfVerify_prove,
    Cslib.Crypto.AIROM.SaltedVDF.vdfVerify_eq_eval_of_no_root,
    Cslib.Crypto.AIROM.SaltedVDF.vdfVerify_eq_eval_of_card_dvd,
    Cslib.Crypto.AIROM.SaltedVDF.vdfVerify_unique_proof,
    Cslib.Crypto.AIROM.SaltedVDF.vdf_order_properties,
    Cslib.Crypto.AIROM.SaltedVDF.isQueryBounded_saltedVdfSoundnessExperiment,
    Cslib.Crypto.AIROM.SaltedVDF.isQueryBounded_saltedVdfDivisorHitExperiment,
    Cslib.Crypto.AIROM.SaltedVDF.succProbability_saltedVdfAdaptiveRootGame_const
  ]
  review := .recorded
  scope := "Library-original definitions and algebraic characterization of salted random-oracle \
    Wesolowski-style VDF (vdfEval x t = x ^ (2 ^ t), Fiat-Shamir prime challenge l = lOf (H (a, \
    (x, y, time))), proof pi = x ^ (2 ^ t / l), verify pi ^ l * x ^ (2 ^ t % l) = y) over an \
    abstract commutative group G in CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Defs. Establishes \
    exact completeness (valid for all l including l = 0), exact root-extraction equivalence \
    vdfVerify_iff_root, group-order obstructions and proof uniqueness for challenges coprime to \
    |G|, prime-divisor count bound <= Nat.log 2 n, fixed-claim collision bound <= 1 under \
    2 ^ t < lOf c < orderOf g (g != 1), query bounds, and the two-stage adaptive-root game."

register_result "airom-salted-vdf-bfrom-unconditional" where
  title := "Unconditional BF-ROM prime-divisor and zero-query soundness bounds for salted VDF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVDF.bfrom_saltedVdfAnyBad_le,
    Cslib.Crypto.AIROM.SaltedVDF.bfrom_saltedVdfDivisorHit_le,
    Cslib.Crypto.AIROM.SaltedVDF.bfrom_saltedVdfDivisorHit_le_of_prime_card,
    Cslib.Crypto.AIROM.SaltedVDF.bfrom_saltedVdfSoundness_zero_queries_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedVDF.bfrom_saltedVdfSoundness_zero_queries_le_of_prime_card
  ]
  review := .recorded
  scope := "Library-original unconditional (P, T)-BF-ROM bounds in \
    CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Unconditional via OracleComp.latchHandler, \
    ProbOracleComp.simulateState, PMF.map_true_mono, and cylinderAcc: any T-query prover hits a \
    <= D-bad salt-a challenge with probability <= P / |Salt| + T * D / |Chall|, hits a prime \
    challenge l dividing orderOf (y * (x ^ (2 ^ t))^-1) for y != x ^ (2 ^ t) with probability \
    <= P / |Salt| + (T + 1) * Nat.log 2 |G| / |Chall| (<= P / |Salt| + (T + 1) / |Chall| for \
    prime |G|, requiring only injective lOf with lOf c != 1), and any zero-RO-query prover cheats \
    under 2 ^ (steps time) < lOf c < orderOf g \
    (g != 1) with probability <= P / |Salt| + 1 / |Chall|. Valid at all boundaries P = 0, T = 0, \
    and |Salt| = 1."

register_result "airom-salted-vdf-bfrom-reduction" where
  title := "BF-ROM adaptive-root extraction reduction for salted Wesolowski VDF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVDF.bfrom_saltedVdfSoundness_le
  ]
  review := .recorded
  scope := "Library-original concrete (P, T)-BF-ROM adaptive-root extraction reduction in \
    CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Reduction (backed by the per-index cylinder-sum \
    target-planting coupling in CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Planting). Proves \
    Pr[bfromGame O (saltedVdfSoundnessExperiment steps lOf) B] <= P / |Salt| + (T + 1) * \
    Pr[saltedVdfAdaptiveRootGame steps lOf T O B] at all boundaries P = 0, T = 0, |Salt| = 1 by \
    decoupling unfixed salt slices via toPMF_bind_bind_extend, partitioning over Fin (T + 1) \
    distinct salt-a queries via runState + PMF.map_true_le_sum, and coupling each target \
    index to the two-stage game vdfRootStage1 >>= vdfRootStage2 (which commits to \
    u = y * (x ^ (2 ^ t))^-1 before sampling independent lStar <- Chall)."

register_result "airom-salted-vdf-airom" where
  title := "AI-ROM prime-divisor bounds and adaptive-root reduction steps for salted Wesolowski VDF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfDivisorHit_le,
    Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfDivisorHit_sqrt_le,
    Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfDivisorHit_zero_le,
    Cslib.Crypto.AIROM.SaltedVDF.negligible_airom_saltedVdfDivisorHit,
    Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfSoundness_le_of_root_le,
    Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfSoundness_zero_advice_le_of_root_le,
    Cslib.Crypto.AIROM.SaltedVDF.negligible_airom_saltedVdfSoundness_of_root_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfDivisorHit_le_two,
    Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfSoundness_zero_queries_le,
    Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfSoundness_zero_queries_le_two,
    Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfSoundness_zero_queries_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedVDF.airom_saltedVdfSoundness_le_two_of_root_le
  ]
  review := .recorded
  scope := "Library-original concrete (S, T)-AI-ROM (hP : 1 <= P, 0 < slack), balanced \
    square-root, junk-free S = 0 pure-ROM, and Filter.Eventually Negligible lifts in \
    CslibFrontier.Crypto.Models.AIROM.SaltedVDF.AIROM via Core.airom_to_bfrom_search_of_le, \
    SaltedSlice.airom_sqrt_of_two_mul_le, and PolyLift.negligible_of_airom_poly. Unconditional \
    negligible_airom_saltedVdfDivisorHit uses positive sufficient hypotheses: PolynomiallyBounded \
    T, Negligible (S n / |Salt n|), Negligible (Nat.log 2 |G n| / |Chall n|), and eventually \
    injective prime lOf n and T n-query-bounded A n. The conditional adaptive-root AI-ROM \
    theorems and negligible_airom_saltedVdfSoundness_of_root_le (at the direct presampling budget \
    P(n) := (S n + n + 1) * (T n + 1) under PolynomiallyBounded T, Negligible (S n / |Salt n|), \
    Negligible eps, eventually T n-query-bounded A n, and hRoot) are intermediate reduction steps, \
    not standalone computational VDF soundness theorems: hRoot bounds the proof-built \
    saltedVdfAdaptiveRootGame directly without an adversary efficiency class or inverter \
    efficiency witness (computational Adaptive Root VDF soundness remains open)."

register_result "airom-salted-vdf-separation" where
  title := "Salted vs. unsalted AI-ROM soundness separation for Wesolowski VDF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVDF.succProbability_unsaltedVdfCheatAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedVDF.salted_vs_unsalted_vdf_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedVDF.isQueryBounded_unsaltedVdfCheatAdversary,
    Cslib.Crypto.AIROM.SaltedVDF.vdfPrimes16_injective,
    Cslib.Crypto.AIROM.SaltedVDF.vdfPrimes16_prime,
    Cslib.Crypto.AIROM.SaltedVDF.vdfPrimes16_gt_one,
    Cslib.Crypto.AIROM.SaltedVDF.vdfPrimes16_lt_61
  ]
  review := .recorded
  scope := "Library-original separation in CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Separation. \
    For any finite commutative group G with |G| <= 2 ^ S and challenges coprime to |G|, the \
    zero-RO-query preprocessing prover unsaltedVdfCheatAdversary breaks unsalted (Salt = Unit) \
    Wesolowski VDF soundness with exact probability 1 by storing the coprime l-th root proof pi in \
    S advice bits. Instantiating with G = Multiplicative (ZMod 61), Time = Unit, steps _ = 0, \
    Chall = Fin 16, lOf = vdfPrimes16 (16 odd primes < 61), and S = 6 yields \
    salted_vs_unsalted_vdf_separation: exact probability 1 (>= 1 / 2) unsalted vs < 1 / 4 salted \
    (Salt = BitString 12) both unconditionally at T = 0 and at T = 1 for all adversaries with \
    P = 20 adaptive-root probability <= 1 / 32 (witnessed non-vacuously by a closed T = 1 prover \
    with exact adaptive-root probability 1 / 32)."
