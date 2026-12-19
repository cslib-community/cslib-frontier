/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE

/-!
# Collected results: CKKS `IND-CPA^D`, Li–Micciancio separation, and TFHE noise variance
-/

register_result "ckks-ind-cpad-noise-flooding" where
  title := "IND-CPA^D game for approximate HE, passive IND-CPA equivalence at q_D = 0, and \
    noise-flooding restoration"
  topic := "cryptography"
  sources := [
    { paper := LiMicciancio2021,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADRealGame_eq_passive_of_decQueryBounded_zero,
    Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADSimGame_eq_indCPAGame_toPassiveAdversary,
    Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_le_sim_add_two_mul,
    Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADGuessAdvantage_le_sim_add_mul,
    Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_ckksFloodedFreshScheme_le
  ]
  corollaries := [
    Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_liftPassiveAdversary,
    Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADSimGuessGame_eq_indCPAGuessGame,
    Cslib.Crypto.RLWE.CKKSAndTFHE.closeTo_indCPADRealGame_indCPADSimGame,
    Cslib.Crypto.RLWE.CKKSAndTFHE.closeTo_ckksFloodedDec_ideal
  ]
  scope := "Formalizes the stateful IND-CPA^D game for approximate homomorphic encryption with \
    Enc(m₀, m₁), Eval(op, idxs), and restricted Dec(idx) allowed only when m₀ = m₁. Proves exact \
    game-law equivalence with passive IND-CPA at q_D = 0 decryption queries, proves exact \
    game-law equivalence between plaintext-simulated IND-CPA^D and passive IND-CPA for \
    toPassiveAdversary, bounds q_D-query IND-CPA^D advantage by indCPADSimAdvantage + 2 * q_D * δ \
    (and single-world guessing advantage by + q_D * δ) for arbitrary homomorphic operation sets \
    Op whenever each valid decryption query is within statistical distance δ of a key-independent \
    simulator, and instantiates the bound for fresh CKKS encryptions only (ckksFloodedFreshScheme \
    with Op = Empty) via ThresholdFHE.polySmudging_closeTo with δ = (d * B_e) / (2 * B_sm + 1). \
    Primary paper PDFs were not locally inspected for theorem or page locators."

register_result "ckks-li-micciancio-key-recovery-separation" where
  title := "Li–Micciancio key recovery on CKKS and one-time passive indistinguishability vs. \
    IND-CPA^D advantage-1 separation"
  topic := "cryptography"
  sources := [
    { paper := LiMicciancio2021,
      theorem := unverified,
      locator := unverified },
    { paper := CheonKimKimSong2017,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.CKKSAndTFHE.recoverSecret_encrypt_eq,
    Cslib.Crypto.RLWE.CKKSAndTFHE.recoverSecret_of_decrypt_eq,
    Cslib.Crypto.RLWE.CKKSAndTFHE.unitMask_oneTime_indistinguishable_of_moduleLWEWith,
    Cslib.Crypto.RLWE.CKKSAndTFHE.unitMask_oneTime_indistinguishable_of_moduleLWEWith_prime,
    Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_unitMaskCKKSScheme_eq_one,
    Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_unitMaskCKKSDecodedScheme_eq_one,
    Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_standardCKKSScheme_eq,
    Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_standardCKKSScheme_prime_eq
  ]
  corollaries := [
    Cslib.Crypto.RLWE.CKKSAndTFHE.encode_decode_eq_self,
    Cslib.Crypto.RLWE.CKKSAndTFHE.encode_decrypt_eq_centerLiftPoly,
    Cslib.Crypto.RLWE.CKKSAndTFHE.closeTo_unitMaskLaw_uniform_prime,
    Cslib.Crypto.RLWE.CKKSAndTFHE.unitMaskCiphertextLaw_uniformSecret_eq,
    Cslib.Crypto.RLWE.CKKSAndTFHE.unitMask_oneTime_advantage_le_prime
  ]
  scope := "Proves exact algebraic secret-key recovery over Negacyclic (ZMod q) d from an \
    invertible-mask no-wrap CKKS ciphertext and either its centered-lift phase or complex-slot \
    CKKS.decrypt output re-encoded via CKKS.encode. Establishes one-time (single-ciphertext) \
    passive indistinguishability of unit-mask CKKS for arbitrary/short secret distributions \
    directly from rank-1 DecisionModuleLWEWith (zero novel assumptions; statistical distance \
    1 / q at d = 1 for prime q; and notes that a single unit-mask ciphertext under a uniform \
    secret is already an unconditional one-time pad), simultaneously with explicit 1-decryption-\
    query IND-CPA^D adversaries (noncomputable typed ProbOracleComp programs, not certified \
    IsOraclePPT) achieving exact advantage 1 on unit-mask CKKS (for both centered-lift and \
    complex-slot oracles) and exact advantage card R_qˣ / card R_q (= 1 - 1 / q at d = 1 for \
    prime q) on unmodified CKKS.ciphertextLaw. Primary paper PDFs were not locally inspected for \
    theorem or page locators."

register_result "tfhe-blind-rotation-additive-noise-variance" where
  title := "TFHE external-product and n-step adaptive blind-rotation additive noise-variance \
    bounds with Chebyshev PBS decoding links"
  topic := "cryptography"
  sources := [
    { paper := ChillottiGamaGeorgievaIzabachene2016,
      theorem := unverified,
      locator := unverified },
    { paper := GentrySahaiWaters2013,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.CKKSAndTFHE.variance_negacyclicMonomial_mul,
    Cslib.Crypto.RLWE.CKKSAndTFHE.phase_blindRotate_eq_blindRotateNoise,
    Cslib.Crypto.RLWE.CKKSAndTFHE.variance_rgswExtNoise_le,
    Cslib.Crypto.RLWE.CKKSAndTFHE.variance_blindRotateNoise_le,
    Cslib.Crypto.RLWE.CKKSAndTFHE.blindRotateNoise_chebyshev_coeff_le,
    Cslib.Crypto.RLWE.CKKSAndTFHE.succProbability_pbsDecodeErrorGame_le_of_variance,
    Cslib.Crypto.RLWE.CKKSAndTFHE.succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance
  ]
  corollaries := [
    Cslib.Crypto.RLWE.CKKSAndTFHE.coeffs_negacyclicMonomial_mul,
    Cslib.Crypto.RLWE.CKKSAndTFHE.phase_blindRotate_testPoly_coeff0_eq,
    Cslib.Crypto.RLWE.CKKSAndTFHE.expect_rgswExtNoise_eq_zero,
    Cslib.Crypto.RLWE.CKKSAndTFHE.expect_blindRotateNoise_eq_zero,
    Cslib.Crypto.RLWE.CKKSAndTFHE.blindRotateNoise_chebyshev_linf_le,
    Cslib.Crypto.RLWE.CKKSAndTFHE.pbs_decode_correct_of_blindRotateNoise
  ]
  scope := "Formalizes the monomial-rotation second-moment isometry, the exact additive per-step \
    noise polynomial blindRotateNoise for TFHE.blindRotate, the external-product variance bound \
    ≤ 2 * ℓ * d * (2^b - 1)^2 * σ^2, and by Fin.snoc induction the strictly additive n-step \
    variance bound ≤ n * (2 * ℓ * d * (2^b_g - 1)^2 * σ^2) for the genuine adaptive \
    TFHE.blindRotate under finite-support independent zero-mean RGSW error coefficients of \
    variance ≤ σ^2 (base-2^b gadget polyDecomp). Links Chebyshev tail bounds both to \
    TFHE.pbsNoiseMarginOK / TFHE.succProbability_pbsDecodeErrorGame_le and directly to a \
    square-root-scaling blind-rotation budget in TFHE.pbsDecodeErrorGame. Primary paper PDFs were \
    not locally inspected for theorem or page locators."
