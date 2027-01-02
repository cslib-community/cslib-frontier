/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.TFHE.PBSVariantINDCPAD

/-!
# Collected results: Zero-slack `IND-CPA^D = IND-CPA` for modern TFHE/FHEW PBS variants
-/

section
open Cslib.Crypto.RLWE.TFHE

register_result "tfhe-pbs-variant-indcpad" where
  title := "Unbounded-depth zero-slack IND-CPA^D = IND-CPA for modern TFHE/FHEW PBS variants"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    autGatePBSScheme_dec_enc_eq,
    indCPADRealGame_autGatePBSScheme_eq_indCPAGame,
    indCPADAdvantage_autGatePBSScheme_eq_indCPAAdvantage,
    indCPADGuessAdvantage_autGatePBSScheme_eq_sim,
    windowedAutGatePBSScheme_dec_enc_eq,
    indCPADRealGame_windowedAutGatePBSScheme_eq_indCPAGame,
    indCPADAdvantage_windowedAutGatePBSScheme_eq_indCPAAdvantage,
    indCPADGuessAdvantage_windowedAutGatePBSScheme_eq_sim,
    multiBitGatePBSScheme_dec_enc_eq,
    indCPADRealGame_multiBitGatePBSScheme_eq_indCPAGame,
    indCPADAdvantage_multiBitGatePBSScheme_eq_indCPAAdvantage,
    indCPADGuessAdvantage_multiBitGatePBSScheme_eq_sim,
    apGatePBSScheme_dec_enc_eq,
    indCPADRealGame_apGatePBSScheme_eq_indCPAGame,
    indCPADAdvantage_apGatePBSScheme_eq_indCPAAdvantage,
    indCPADGuessAdvantage_apGatePBSScheme_eq_sim
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/PBSVariantINDCPAD.lean. Specializes the generic \
    exact-PBS Boolean-gate engine BoolPBSEngine (defined in \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/GateINDCPAD.lean, reusing EncryptsBoolMod and \
    decodeBoolMod from CslibFrontier/Crypto/Computational/RLWE/TFHE/Gates.lean and GateOp, \
    evalGatePlain, BootBinGate, boolPhase, and signLUT) via integer-secret affine signLUT \
    flatness to all four modern PBS variants: Automorphic TFHE (autGatePBSScheme, n ≠ 0 → guards \
    on gadgets and keys), Windowed Automorphic TFHE (windowedAutGatePBSScheme, n ≠ 0 → guards on \
    w, gadgets, and keys), Multi-Bit TFHE (multiBitGatePBSScheme, k ≠ 0 → guards on gadgets and \
    keys over grouped binary secrets), and FHEW/AP Blind Rotation (apGatePBSScheme, n ≠ 0 → \
    guards on radix coverage, gadgets, and keys). Proves exact (δ = 0) statistical \
    IND-CPA^D-to-passive-IND-CPA game and advantage equalities via toPassiveAdversary for \
    arbitrary adaptive adversaries of unbounded gate depth and unbounded query count under \
    bounded-support fresh and evaluation-key errors and bootGateMarginOKInt. Does not claim an \
    IsOraclePPT witness for toPassiveAdversary, unbounded or sub-Gaussian error tails, or passive \
    RLWE/LWE/circular-security reductions."

end
