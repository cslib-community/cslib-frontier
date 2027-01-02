/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.DecryptionHardness

/-!
# Collected results: cryptographic decryption and inversion hardness of uniform PAC learning
-/

open Cslib.MachineLearning.UniformLearning

register_result "uniform-pac-indcpa-decryption-hardness" where
  title := "IND-CPA decryption and quadratic-residuosity P/poly weak uniform PAC unlearnability"
  topic := "statistical learning"
  sources := [
    { paper := KlivansSherstov2009,
      theorem := "Section 3, Lemma 3.1",
      locator := "ECCC TR06-057 (SHA-256 022b0d0d), Section 3, Lemma 3.1, pp. 6-8" },
    { paper := KearnsValiant1994,
      theorem := "Sections 4-5 (cryptographic weak-learning hardness from quadratic residuosity)",
      locator := "Official author PDF (SHA-256 7a902c7d), Sections 4-5, pp. 15-26" }
  ]
  theorems := [
    not_weakUniformPACLearnable_of_indcpa,
    QuadraticResiduosityHard.exists_not_weakUniformPACLearnable
  ]
  corollaries := [
    isPPT_indcpaLearnerAdversary,
    exists_circuitSize_of_polyTime_keyed
  ]
  review := .recorded
  scope := "Weak representation-independent uniform strict-PPT distribution-free PAC learning \
    (WeakUniformPACLearnable) on BitString n. not_weakUniformPACLearnable_of_indcpa reduces \
    single-bit IND-CPA security of (keyGen, encrypt) to weak PAC learning of any concept family C \
    eventually containing the decryption functions on inLen κ-bit normalized ciphertexts via the \
    strict-PPT holdout-validated adversary indcpaLearnerAdversary (isPPT_indcpaLearnerAdversary). \
    This formalizes the zero-decryption-error (eps = 0, exact decryption on the full support of \
    keyGen and encrypt) polynomial-time specialization of KlivansSherstov2009 Lemma 3.1 (ECCC \
    TR06-057, pp. 6-8), which is stated there for arbitrary time t(n) and nonzero decryption \
    error eps(n) satisfying t(n) * eps(n) = 1 / n^(omega(1)). \
    QuadraticResiduosityHard.exists_not_weakUniformPACLearnable instantiates this with \
    Blum-modulus Goldwasser-Micali (GoldwasserMicali.indcpa_blumGoldwasserMicali) under a \
    polynomially bounded prime bit-length upper bound B to show weak unlearnability of \
    unbounded-depth P/poly De Morgan circuits (circuitSizeClass n (s n)) for polynomially bounded \
    s. Contrasts with KearnsValiant1994 Sections 4-5 (pp. 15-26): Section 5 constructs \
    logarithmic-depth NC^1 learning problems (via precomputed powers) and Section 5.2 (pp. 21-24) \
    handles general odd-prime moduli N = pq, whereas Lean proves unbounded-depth P/poly \
    (circuitSizeClass) weak unlearnability and restricts the QR instantiation to Blum moduli \
    (IsBlumModulus). Specializations to Boolean formulae, DFAs, and constant-depth threshold \
    circuits (KearnsValiant1994 Theorems 4-6) and halfspace intersections (KlivansSherstov2009 \
    Theorems 1.1-1.3) are not claimed here."

register_result "kearns-valiant-trapdoor-owf-rsa-strong-pac-hardness" where
  title := "Strong uniform PAC unlearnability from trapdoor one-way functions and RSA"
  topic := "statistical learning"
  sources := [
    { paper := KearnsValiant1994,
      theorem := "Section 7, Theorem 7",
      locator := "Official author PDF (SHA-256 7a902c7d), Section 7, Theorem 7, pp. 29-30" }
  ]
  theorems := [
    not_uniformPACLearnable_of_trapdoorOneWay,
    RSAOneWay.not_uniformPACLearnable,
    RSAOneWay.exists_not_uniformPACLearnable
  ]
  corollaries := [
    isPPTOn_bitInvInverter,
    bitByBit_reconstruct_prob_ge,
    bitInvInverter_prob_ge_of_learnsAt
  ]
  review := .recorded
  scope := "Strong representation-independent uniform strict-PPT distribution-free PAC learning \
    (UniformPACLearnable) on BitString n. not_uniformPACLearnable_of_trapdoorOneWay reduces \
    inverting any strong trapdoor one-way function family (trapdoorInversionGame) to strongly PAC \
    learning its bit-inversion concepts bitInvConcept via the strict-PPT bit-by-bit inverter \
    bitInvInverter (isPPTOn_bitInvInverter). Deviations from KearnsValiant1994 Section 7 \
    Theorem 7 (pp. 29-30): (i) Theorem 7 in the paper assumes only weak alpha(n) >= 1 / p(n) \
    trapdoor schemes (inversion failure probability >= 1 / p(n)), whereas Lean specializes \
    Theorem 7 to strong (Negligible inversion probability) trapdoor one-way functions, invoking \
    the learner at fixed confidence 1 / 2 to achieve inversion probability converging to 3 / 8; \
    (ii) rather than defining n separate fixed-bit-index concepts c_i and running the learner n \
    times, bitInvConcept bundles (y, i) into one (imgLen + idxLen)-bit indexed concept so \
    bitInvInverter runs the learner once at accuracy 1 / (4 * bitLen κ) and confidence 1 / 2 and \
    reconstructs all bitLen κ bits by a union bound. RSAOneWay.not_uniformPACLearnable (with a \
    polynomial-time modulus bit-length bound B) and RSAOneWay.exists_not_uniformPACLearnable \
    (with a polynomially bounded modulus bit-length upper bound B) instantiate this directly on \
    RSAOneWay gen, yielding strong unlearnability of De Morgan circuitSizeClass n (s n) with no \
    noisy-LSB assumption."

register_result "uniform-pac-trapdoor-hardcore-rabin-factoring-hardness" where
  title := "Weak uniform PAC unlearnability of P/poly from trapdoor hard-core predicates, Rabin, \
    and factoring"
  topic := "statistical learning"
  sources := [
    { paper := KearnsValiant1994,
      theorem := "Sections 4-5 (cryptographic weak-learning hardness from factoring and Rabin)",
      locator := "Official author PDF (SHA-256 7a902c7d), Sections 4-5, pp. 15-26" }
  ]
  theorems := [
    not_weakUniformPACLearnable_of_trapdoorHardCore,
    RabinOneWay.exists_not_weakUniformPACLearnable,
    FactoringHard.exists_not_weakUniformPACLearnable
  ]
  corollaries := [
    isPPTOn_trapdoorLearnerPredictor,
    exists_circuitSize_rabinParityConcept
  ]
  review := .recorded
  scope := "Weak representation-independent uniform strict-PPT distribution-free PAC learning \
    (WeakUniformPACLearnable) on BitString n. not_weakUniformPACLearnable_of_trapdoorHardCore \
    reduces predicting a trapdoor hard-core predicate (trapdoorHardCoreGame) to weak PAC learning \
    via trapdoorLearnerPredictor. RabinOneWay.exists_not_weakUniformPACLearnable and \
    FactoringHard.exists_not_weakUniformPACLearnable instantiate this on BlumGen with \
    κ ≤ d.p.size, d.q.size ≤ B κ for a polynomially bounded upper bound B using the Rabin \
    principal-square-root Goldreich-Levin inner-product predicate rabinParityConcept, \
    BlumGoldwasser.RabinOneWay.negligible_rabinParityGame, and rabinOneWay_iff_factoringHard to \
    show weak unlearnability of unbounded-depth P/poly De Morgan circuits (circuitSizeClass n \
    (s n)). Contrasts with KearnsValiant1994 Sections 4-5 (pp. 15-26): this uses the \
    Goldreich-Levin inner-product hard-core predicate of Rabin squaring rather than the \
    modified-Rabin Alexi-Chor-Goldreich-Schnorr LSB predicate (KearnsValiant1994 Sections 4-5, \
    pp. 17-18, 24-25, using modified Rabin MR(x, N) with Theorem 3 citing \
    Alexi-Chor-Goldreich-Schnorr, SIAM J. Comput. 1988), and proves unbounded-depth P/poly \
    (circuitSizeClass) weak unlearnability rather than KearnsValiant1994 Section 5's \
    logarithmic-depth NC^1 learning problems (via precomputed powers). Boolean formula, DFA, and \
    TC0 specializations (Theorems 4-6) are not claimed here."
