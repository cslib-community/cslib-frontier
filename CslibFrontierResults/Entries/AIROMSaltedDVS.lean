/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedDVS

/-!
# Collected results: Salted random-oracle Strong Designated-Verifier Signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-dvs-defs" where
  title := "Exact correctness and pointwise simulation for salted DH-based SDVS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDVS.verify_sign,
    Cslib.Crypto.AIROM.SaltedDVS.simSign_eq_sign
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDVS.verify_simSign,
    Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_saltedDvsEufExperiment,
    Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_saltedDvsHitExperiment,
    Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_saltedDvsExtractCDHExperiment,
    Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_saltedDvsPrfRealExperiment
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle Diffie-Hellman Strong \
    Designated-Verifier Signatures (SDVS) over a ZMod qMod-module (G, g) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedDVS.Defs: sign(a, skS, pkV, m) = \
    H(a, (skS smul g, pkV, skS smul pkV), m), verifier simulation simSign(a, skV, pkS, m) = \
    H(a, (pkS, skV smul g, skV smul pkS), m), and designated verification verify. Proves exact \
    verification correctness (verify_sign, verify_simSign), exact pointwise simulation equality \
    (simSign_eq_sign), and exact adaptive query bounds for the third-party EUF-CMA, DH-slice \
    hitting, query-extraction CDH, and strong DVS pseudorandomness experiments."

register_result "airom-salted-dvs-nontransfer" where
  title := "Perfect adaptive AI-ROM non-transferability for salted DH-based SDVS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDVS.saltedDvsNonTransferRealGame_eq_sim,
    Cslib.Crypto.AIROM.SaltedDVS.advantage_saltedDvsNonTransfer_eq_zero
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDVS.saltedDvsNonTransferRealExperiment_eq_sim
  ]
  review := .recorded
  scope := "Library-original adaptive AI-ROM non-transferability theorem in \
    CslibFrontier.Crypto.Models.AIROM.SaltedDVS.NonTransfer: proves exact experiment equality \
    (saltedDvsNonTransferRealExperiment_eq_sim), exact game PMF equality \
    (saltedDvsNonTransferRealGame_eq_sim), and exact zero distinguishing advantage \
    (advantage_saltedDvsNonTransfer_eq_zero) between signer-generated and verifier-simulated \
    signatures against arbitrary computationally unbounded distinguishers holding (a, pkS, skV) \
    and S bits of preprocessing advice."

register_result "airom-salted-dvs-bfrom" where
  title := "BF-ROM adaptive third-party EUF-CMA and strong pseudorandomness bounds for salted SDVS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsEuf_le,
    Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsEuf_le_of_injective,
    Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsHit_le_extractCDH,
    Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsEuf_le_cdh_of_injective,
    Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsPrf_le,
    Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsPrf_le_of_injective
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDVS.bfrom_saltedDvsEuf_le_cdh,
    Cslib.Crypto.AIROM.SaltedDVS.succProbability_saltedDvsHitExperiment_eq_zero_of_zero_queries,
    Cslib.Crypto.AIROM.SaltedDVS.succProbability_saltedDvsPrfHitExperiment_eq_zero_of_zero_queries
  ]
  review := .recorded
  scope := "Library-original (P, T)-BF-ROM reductions in \
    CslibFrontier.Crypto.Models.AIROM.SaltedDVS.BFROM for adaptive q-signing-query third-party \
    EUF-CMA unforgeability and strong DVS pseudorandomness (IND$-DVS) against adversaries holding \
    neither skS nor skV. Reusing SaltedSlice.plantOracle, SaltedSlice.cylinderAcc_blindMacLoop_le, \
    Oracle.Latch.abs_run_agree_sub_le, Oracle.SimulateState.logHandler, and Probability.PMF.Bool, \
    proves P / |Salt| + 1 / |Tag| + Pr[Hit] (arbitrary g) and P / (|Salt| * qMod^2) + 1 / |Tag| \
    + Pr[Hit] (injective k -> k smul g) for EUF-CMA, the black-box query-extraction CDH bridge \
    Pr[Hit] <= ((q + 1) * T) * Pr[ExtractCDH], and P / (|Salt| * qMod^2) + Pr[PrfHit] for \
    strong DVS pseudorandomness, valid unconditionally at all boundaries P = 0, q = 0, T = 0, \
    and |Salt| = 1."

register_result "airom-salted-dvs-airom" where
  title := "Concrete, pure-ROM, and asymptotic AI-ROM reduction steps for salted DH-based SDVS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_le_of_injective_of_hit_le,
    Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_le_two_of_injective_of_hit_le,
    Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_zero_le,
    Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsPrf_le_of_injective_of_hit_le,
    Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsPrf_zero_le,
    Cslib.Crypto.AIROM.SaltedDVS.negligible_airom_saltedDvsEuf_of_injective_of_hit_le,
    Cslib.Crypto.AIROM.SaltedDVS.negligible_airom_saltedDvsEuf_of_injective_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedDVS.negligible_airom_saltedDvsPrf_of_injective_of_hit_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_le_of_hit_le,
    Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_le_two_of_hit_le,
    Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_le_of_injective_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_le_two_of_injective_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_zero_le_cdh,
    Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsPrf_le_of_hit_le,
    Cslib.Crypto.AIROM.SaltedDVS.negligible_airom_saltedDvsEuf_of_hit_le,
    Cslib.Crypto.AIROM.SaltedDVS.negligible_airom_saltedDvsPrf_of_hit_le
  ]
  review := .recorded
  scope := "Library-original conditional AI-ROM reduction steps (requiring 1 <= P and 0 < slack), \
    junk-free S = 0 pure-ROM corollaries (no P or slack), and sharp Filter.Eventually asymptotic \
    Negligible reduction steps in CslibFrontier.Crypto.Models.AIROM.SaltedDVS.AIROM (reusing \
    AIROM.PolyLift.negligible_of_airom_poly for strong DVS pseudorandomness). Positive sufficient \
    asymptotic hypotheses for injective EUF-CMA: eventually injective k -> k smul g n, \
    PolynomiallyBounded q, PolynomiallyBounded T, Negligible (S n / (|Salt n| * qMod n ^ 2)), \
    Negligible (1 / |Tag n|), Negligible eps, eventually (A n).IsQueryBounded (T n), and \
    eventually BF-ROM hitting/CDH bound <= eps n at P n = (S n + n + 1) * ((q n + 1) * (T n + 1)) \
    (no redundant |Salt n| lower bound). Positive sufficient hypotheses for injective PRF: \
    eventually injective, PolynomiallyBounded q and T, Negligible (S n / (|Salt n| * qMod n ^ 2)), \
    per-degree Negligible (eps d), eventually query-bounded A n, and eventually BF-ROM hitting \
    bound <= eps d n along P_d(n) = (n + 1)^(d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 1)). \
    Every conditional AI-ROM and asymptotic theorem is a reduction step conditioned on an \
    adversary-indexed BF-ROM hitting or query-extraction CDH premise assumed directly on the \
    proof-built experiment for a computationally unbounded AIROMAdversary without an efficiency \
    class or reduction efficiency certificate; standalone computational CDH security in AI-ROM \
    remains open (tracked in #25914). For general adaptive T >= 1 (q >= 1) online adversaries, \
    hHit / hCdh requires \
    P < |G| (at P >= |G| with |Tag| >= qMod, O can encode a discrete-log table on an auxiliary \
    salt)."

register_result "airom-salted-dvs-separation" where
  title := "Unsalted SDVS preprocessing break and concrete salted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedDVS.succProbability_unsaltedDvsTableAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedDVS.advantage_unsaltedDvsPrfTableAdversary_eq,
    Cslib.Crypto.AIROM.SaltedDVS.salted_vs_unsalted_dvs_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_unsaltedDvsTableAdversary,
    Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_unsaltedDvsPrfTableAdversary
  ]
  review := .recorded
  scope := "Library-original separation in CslibFrontier.Crypto.Models.AIROM.SaltedDVS.Separation. \
    For Salt = Unit and S >= |G| * |G| * tagLen (no injectivity hypothesis), the zero-RO-query \
    preprocessing adversaries unsaltedDvsTableAdversary and unsaltedDvsPrfTableAdversary achieve \
    exact EUF-CMA forgery probability 1 and exact strong DVS PRF advantage 1 - 1 / 2 ^ tagLen. \
    Instantiating at qMod = 3, G = ZMod 3, g = 1, M = Bool, Tag = BitString 4, S = 36, and q = 1 \
    yields salted_vs_unsalted_dvs_separation: exact 1 (EUF-CMA) and 15 / 16 (PRF) unsalted versus \
    strictly < 1 / 4 salted (Salt = BitString 20) unconditionally at T = 0 in both EUF-CMA and \
    strong DVS PRF. Includes closed T = 1 non-vacuity witnesses (with P < |G| and |Tag| < qMod \
    in the concrete and eventually in the exponential-group ZMod (2 ^ (n + 2)) asymptotic \
    witnesses, querying honest-slice dh = 1 with 0 < Pr[Hit] <= 1 / |G| and \
    0 < Pr[ExtractCDH] <= 1 / (2 * |G|)) for both DH-slice hitting and CDH-extraction forms \
    (including airom_saltedDvsEuf_le_two_of_injective_of_cdh_le and \
    negligible_airom_saltedDvsEuf_of_injective_of_cdh_le) across BF-ROM, AI-ROM, pure-ROM \
    (S = 0), and asymptotic Negligible EUF-CMA and PRF bounds, plus adaptive non-transferability."
