/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.Falcon.NTRUTrapdoorQROM
import CslibFrontier.Crypto.Computational.SIS.MLKEM.QROMINDCCA
import CslibFrontier.Crypto.Primitives.HQC.QROMINDCCA
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight
import CslibFrontier.Crypto.Protocols.McEliece.QROMINDCCA

/-!
# Collected results: End-to-End Post-Quantum QROM Security Bridges

Checked result registry entries accompanying:
- `CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`
- `CslibFrontier.Crypto.Computational.SIS.MLKEM.QROMINDCCA`
- `CslibFrontier.Crypto.Computational.Falcon.NTRUTrapdoorQROM`
- `CslibFrontier.Crypto.Protocols.McEliece.QROMINDCCA`
- `CslibFrontier.Crypto.Primitives.HQC.QROMINDCCA`
-/

open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
open Cslib.Crypto.MLKEM
open Cslib.Crypto.Falcon
open Cslib.Crypto.Protocols.McEliece
open Cslib.Crypto.HQC

register_result "fo-notbot-qrom-tight" where
  title := "Tight semi-classical O2H FO-notbot KEM IND-CCA security bound in the QROM"
  topic := "cryptography"
  sources := [
    { paper := HofheinzHoevelmannsKiltz2017,
      theorem := unverified,
      locator := unverified },
    { paper := AHU2019,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    advantage_foQrom_le_semiclassical
  ]
  corollaries := [
    advantage_foQrom_keyless_real_ideal_le,
    foQromFindProb_le_keylessCpaGame_advantage,
    foQromFindProb_le_cpaAdvantage_of_approx,
    advantage_foQromBrokenConst_eq_one,
    advantage_foQrom_singletonMsg
  ]
  review := .recorded
  scope := "Proves the concrete tight semi-classical O2H IND-CCA security bound for the \
    implicit-rejection Fujisaki-Okamoto transform FO-notbot over finite ExplicitCoinPKE schemes \
    in canonical Game.advantage (ℝ≥0) spelling: Adv(foQromRealGame, foQromIdealGame) <= \
    4q / sqrt(|M|) + 8q * sqrt(delta) + 2 * sqrt(q * foQromFindProb), avoiding the loose q^2 \
    extraction penalty. Models sequential single-query unitary QROM adversaries \
    (FOQromAdversary built on QuantumOracleAlg) making at most q coherent post-challenge queries \
    to the joint oracle (G, H, Decaps_{!=c*}) where Decaps_{!=c*} is punctured at the challenge \
    ciphertext c*; pre-challenge adaptive oracle queries and quantum-circuit runtime bounds are \
    out of scope. Also proves exact keyless-IND-CPA and dyadic-precision two-stage ProbComp \
    IND-CPA reductions for foQromFindProb, plus two checked failure witnesses (constant-key \
    advantage 1 and singleton-message advantage 1 - |K|^-1). Internal theorem numbers and page \
    locators in HofheinzHoevelmannsKiltz2017 and AHU2019 are marked unverified pending \
    firsthand PDF inspection."

register_result "mlkem-fo-qrom-indcca" where
  title := "End-to-end ML-KEM FO-notbot QROM IND-CCA bound from Decision Module-LWE"
  topic := "cryptography"
  sources := [
    { paper := NISTFIPS203,
      theorem := unverified,
      locator := unverified },
    { paper := AvanziEtAl2021,
      theorem := unverified,
      locator := unverified },
    { paper := AlmeidaEtAl2024,
      theorem := unverified,
      locator := unverified },
    { paper := HofheinzHoevelmannsKiltz2017,
      theorem := unverified,
      locator := unverified },
    { paper := AHU2019,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    mlkem_foQrom_advantage_le
  ]
  corollaries := [
    mlkem_foQrom_advantage_le_semiclassical,
    mlkem512_foQrom_advantage_le,
    mlkemToyParams_foQrom_advantage_le
  ]
  review := .recorded
  scope := "Instantiates advantage_foQrom_le_semiclassical with MLKEM.toExplicitCoinPKE P, \
    MLKEM.Correctness.deltaCorrect_coreNoiseFailureProbability, and \
    MLKEM.Security.cpaAdvantage_le to bound the FO-notbot QROM IND-CCA Game.advantage (ℝ≥0) \
    explicitly in terms of the four Decision Module-LWE advantages of mlweKeyReduction and \
    mlweReduction, coreNoiseFailureProbability P T, and dyadic precision 2^-d. Inherits the \
    idealized K-PKE core model of MLKEM.Security (explicit uniform public matrix A and ideal \
    centered-binomial coin sampling without XOF/PRF seed expansion or byte-level serialization \
    from FIPS 203) and the post-challenge sequential unitary QROM oracle model of QROMTight; no \
    asymptotic runtime certificate is claimed. Parameter and correctness-guard non-vacuity is \
    checked on both mlkemToyParams and FIPS 203 mlkem512."

register_result "falcon-ntru-trapdoor-qrom-ell2sis" where
  title := "Falcon NTRU trapdoor signing verification and salted QROM forgery-to-ell2-SIS bridge"
  topic := "cryptography"
  sources := [
    { paper := Falcon2020,
      theorem := unverified,
      locator := unverified },
    { paper := GentryPeikertVaikuntanathan2008,
      theorem := unverified,
      locator := unverified },
    { paper := DFMS2019,
      theorem := unverified,
      locator := unverified },
    { paper := AHU2019,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    NTRUTrapdoor.verify_trapdoorPreimage,
    falcon_qrom_forgery_to_ell2SIS_le,
    falcon_salted_qrom_forgery_to_ell2SIS_le
  ]
  corollaries := [
    NTRUTrapdoor.falconVerificationMatrix_mulVec_latticeVec,
    NTRUTrapdoor.ntru_babai_exact_identity,
    advantage_falconForge_trivialNorm_eq_one,
    advantage_falconForge_qShift_zeroTarget_eq_one
  ]
  review := .recorded
  scope := "Formalizes (1) NTRU trapdoor bases (f, g, F, G) in Negacyclic ℤ P.n satisfying \
    f * G - g * F = q with h = g * f^-1 mod q, proving kernel membership in \
    falconVerificationMatrix P h, deterministic acceptance of short shifted trapdoor preimages \
    by Falcon.verify, and the exact Babai coordinate identity (with a checked n = 2, q = 17 \
    witness falconToyTrapdoor); (2) canonical Game.advantage (ℝ≥0) QROM forgery-to-ell2-SIS \
    reductions combining O2H.o2h_salted_embedded_hiding (2q / sqrt(|Salt|), zero sqrt(tau) loss \
    over tau distinct salted messages), MeasureReprogram.dfms19_measure_and_reprogram \
    ((2q + 1)^2 loss), and \
    Falcon.Concrete.isEll2Solution_falconVerificationMatrix_of_verify_collision at norm bound \
    2 * sqrt(P.squaredNormBound), parameterized by syndrome TV distance eps_syn \
    and conditional preimage collision probability p_coll; and (3) two checked 0-query \
    parameter-failure witnesses achieving Game.advantage = 1. Does not formalize FFT/LDL* \
    discrete Gaussian sampling, adaptive signing-query transcripts, or runtime certificates."

register_result "mceliece-fo-qrom-indcca" where
  title := "Classic McEliece zero-DFR FO-notbot QROM IND-CCA security bound"
  topic := "cryptography"
  sources := [
    { paper := LiDengWang1994,
      theorem := unverified,
      locator := unverified },
    { paper := HofheinzHoevelmannsKiltz2017,
      theorem := unverified,
      locator := unverified },
    { paper := AHU2019,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    mcEliece_foQrom_advantage_le_semiclassical
  ]
  corollaries := [
    deltaCorrect_mcEliecePKE_zero,
    mcEliece_foQrom_advantage_le_keylessCpa,
    mcEliece_foQrom_advantage_le_cpa
  ]
  review := .recorded
  scope := "Instantiates the tight FO-notbot QROM IND-CCA bridge with FiniteOW.FiniteCode \
    wrapped as ExplicitCoinPKE (mcEliecePKE code ht), proving exact perfection (DeltaCorrect 0) \
    and hence a canonical Game.advantage (ℝ≥0) FO-QROM bound with identically zero \
    decryption-failure penalty: Adv <= 4q / sqrt(2^k) + 2 * sqrt(q * foQromFindProb), together \
    with exact keyless IND-CPA and dyadic two-stage IND-CPA corollaries. Models fixed-code \
    masked public keys (S, P) over a single FiniteCode k r n (not Goppa code sampling or \
    Niederreiter/ISO byte encodings) and post-challenge sequential unitary QROM queries; checked \
    non-vacuous on the [3, 1, 3] repetition code repetitionCode3."

register_result "hqc-fo-qrom-indcca" where
  title := "End-to-end HQC FO-notbot QROM IND-CCA bound from 2-DQCSD and 3-DQCSD"
  topic := "cryptography"
  sources := [
    { paper := HQC2026,
      theorem := unverified,
      locator := unverified },
    { paper := HofheinzHoevelmannsKiltz2017,
      theorem := unverified,
      locator := unverified },
    { paper := AHU2019,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    hqc_foQrom_advantage_le
  ]
  corollaries := [
    hqc_foQrom_advantage_le_semiclassical,
    pkeDeltaCorrect_zero_of_weight_bound,
    hqc_foQrom_advantage_le_zero_dfr
  ]
  review := .recorded
  scope := "Combines HQC.Correctness.pkeDeltaCorrect_fullNoiseFailureProbability, \
    HQC.Concrete.cpaAdvantage_toExplicitCoinPKE_idealCore_le (2 * (twoDQCSDAdvantage + \
    threeDQCSDAdvantage)), and FujisakiOkamoto.QROMTight.advantage_foQrom_le_semiclassical to \
    prove an end-to-end concrete FO-notbot QROM IND-CCA bound in canonical Game.advantage (ℝ≥0) \
    spelling, together with a zero-DFR (DeltaCorrect 0) specialization whenever \
    2 * omega * omegaR + omegaE <= delta. Inherits the ideal-core HQC PKE model (exact uniform \
    fixed-weight sampling without XOF/PRF expansion, rejection sampling, or byte-level FO \
    encodings) and the post-challenge sequential unitary QROM oracle model of QROMTight; checked \
    non-vacuous on hqcToyParams (n = 7, k = 1, omega = omegaR = omegaE = 1, delta = 3)."
