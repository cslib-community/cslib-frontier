/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.RNSEvalKeys

/-!
# Collected results: Full-RNS evaluation-key IND-CPA and CKKS decryption-error games
-/

section
open Cslib.Crypto.RLWE.PublicKey

register_result "public-key-rns-eval-keys" where
  title := "Full-RNS evaluation-key PPT key generation, conditional IND-CPA, and CKKS \
    decryption-error games"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    rnsEncodeKSKWord_eq,
    rnsDecodeKSKWord_eq,
    rnsDecodeKSKWord_rnsEncodeKSKWord,
    computableInPolyTime_rnsEncodeKSKWord,
    computableInPolyTime_rnsDecodeKSKWord,
    eval_rnsEncryptWithAuxKey,
    isPPTOn_rnsEncryptWithAuxKey,
    eval_rnsBFVKeyGenWithRelin,
    rnsBFVKeyGenWithRelin_map_pk_sk,
    isPPTOn_rnsBFVKeyGenWithRelin,
    eval_rnsBGVKeyGenWithEvalKeys,
    rnsBGVKeyGenWithEvalKeys_map_pk_sk,
    isPPTOn_rnsBGVKeyGenWithEvalKeys,
    rnsBFV_indCPAOn_withRelin_of_circularSecure,
    rnsBGV_indCPAOn_withEvalKeys_of_circularSecure,
    rnsCKKSPhaseWord_eq,
    computableInPolyTime_rnsCKKSPhaseWord,
    ckksDecodePhaseWord_rnsCKKSPhaseWord,
    rnsBFVDecryptErrorGameWithRelin_eq,
    rnsBGVDecryptErrorGameWithEvalKeys_eq,
    rnsCKKSDecryptErrorGameWithEvalKeys_eq,
    rnsCKKSDecryptErrorGame_eq_ckksPK,
    succProbability_rnsCKKSDecryptErrorGame_le,
    succProbability_rnsCKKSDecryptErrorGame_eq_one
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, and background references cited in the defining module are context only, including \
    [BajardEynardHasanZucca2017], [BrakerskiGentryVaikuntanathan2014], [CheonKimKimSong2017], \
    [FanVercauteren2012], [HaleviPolyakovShoup2019], and [LyubashevskyPeikertRegev2010]). In \
    CslibFrontier/Crypto/Computational/RLWE/PublicKey/RNSEvalKeys.lean, rnsEncodeKSKWord and \
    rnsDecodeKSKWord convert encoded key-switching keys row-by-row in uniform polynomial time \
    (unary d, binary qs). rnsBFVKeyGenWithRelin and rnsBGVKeyGenWithEvalKeys (covering BGV at \
    η = t and CKKS at η = 1 with rotation or conjugation keys) wrap bfvKeyGenWithRelin and \
    bgvKeyGenWithEvalKeys with RNS encodings, preserving (rpk, rsk) marginals (BFV under the \
    guard F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1, while BGV/CKKS are unconditional). The \
    conditional Encryption.INDCPAOn F.validMessages theorems introduce no new named hardness \
    assumption: they reduce directly to bfv_indCPAOn_withRelin_of_circularSecure (under \
    F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1) and bgv_indCPAOn_withEvalKeys_of_circularSecure \
    (under F.d κ ≠ 0 → Nat.Coprime (F.η κ) (F.q κ)) via PPT adversary lifting, deriving \
    ComputableInPolyTime F.q from hqs, hqs_eq, and hQ_eq while \
    keeping CircularSecure strictly separate from rank-1 two-sample DecisionModuleLWEWith. \
    rnsCKKSPhaseWord computes modular phase residues in uniform polynomial time in (1^κ, rsk, rct) \
    and bridges via noncomputable ckksDecodePhaseWord (using mathematical CKKS.decode over ℂ, not \
    claimed bit-level computable) to CKKS.rnsDecrypt. Evaluation-key decryption-error games \
    preserve the fresh game laws, and succProbability_rnsCKKSDecryptErrorGame_le / _eq_one drop \
    hs_valid via padSampleSFamily and guard hη, hΔ, hm_bd, hq, hbudget, and all five tail bounds \
    on 2 ≤ F.d κ → (for the upper bound, and j₀ : Fin (F.d κ / 2) forces 2 ≤ F.d κ in the = 1 \
    failure witness). Does not formalize multi-level key chains, IND-CPA^D security, or \
    bootstrapping."

end
