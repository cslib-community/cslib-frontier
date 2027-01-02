/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Collision
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.PRF
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.MAC
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Separation

/-!
# Collected results: Salted random-oracle Merkle-Damgard in `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-md-defs" where
  title := "Salted random-oracle Merkle-Damgard definitions and prefix-free length padding"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedMD.saltedMDPad_injective,
    Cslib.Crypto.AIROM.SaltedMD.saltedMDPad_prefixFree,
    Cslib.Crypto.AIROM.SaltedMD.saltedMDPad_suffixFree,
    Cslib.Crypto.AIROM.SaltedMD.run_mdFoldM,
    Cslib.Crypto.AIROM.SaltedMD.run_saltedMDEvalM,
    Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_saltedMDCollExp,
    Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_saltedMDRealExp,
    Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_saltedMDIdealExp,
    Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_saltedMDMacExp,
    Cslib.Crypto.AIROM.SaltedMD.saltedMD_prf_advantage_eq_zero_of_queries_zero
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_saltedMDEvalM,
    Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_saltedMDEvalM_le
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) defining a salted \
    random-oracle Merkle-Damgard iterative hash over H : Salt x (CV x MDBlock B L) -> CV with \
    domain-separated length padding saltedMDPad m = m.map data ++ [len |m|], proving injectivity, \
    prefix-freeness, suffix-freeness, deterministic oracle evaluation, and exact query bounds \
    for collision, secret-IV keyed-PRF, and EUF-CMA experiments and AI-ROM games for prefix-free \
    length-padded salted Merkle-Damgard."

register_result "airom-salted-md-collision" where
  title := "Salted Merkle-Damgard collision resistance in BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_extractMDCollisionM,
    Cslib.Crypto.AIROM.SaltedMD.extractMDCollision_spec,
    Cslib.Crypto.AIROM.SaltedMD.saltedMD_collision_of_eval_eq,
    Cslib.Crypto.AIROM.SaltedMD.bfrom_saltedMDColl_le,
    Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDColl_le,
    Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDColl_le_two,
    Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDColl_le_of_advice_zero,
    Cslib.Crypto.AIROM.SaltedMD.negligible_airom_saltedMDColl
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedMD.run_extractMDCollisionM
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving a deterministic \
    2 * (L + 1)-query Merkle-Damgard collision-to-compression-collision extractor and reducing \
    privately to SaltedCollision.bfrom_saltedRoCollision_le for concrete (P, T)-BF-ROM and \
    (S, T)-AI-ROM bounds, a junk-free S = 0 pure-ROM corollary, and a sharp asymptotic Negligible \
    lift assuming Negligible (S n / |Salt n|) and Filter.Eventually 2^n <= |CV n| with no \
    redundant 2^n <= |Salt n| hypothesis."

register_result "airom-salted-md-prf" where
  title := "Secret-IV salted Merkle-Damgard keyed-PRF security in BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedMD.bfrom_saltedMDPRF_le,
    Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDPRF_le,
    Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDPRF_le_sqrt,
    Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDPRF_le_of_advice_zero,
    Cslib.Crypto.AIROM.SaltedMD.negligible_airom_saltedMDPRF
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving unconditional \
    (P, T)-BF-ROM and (S, T)-AI-ROM PRF bounds for secret-IV salted length-padded Merkle-Damgard \
    via a lazy-table coupling with deferred chaining-value sampling, a balanced square-root \
    AI-ROM bound, a junk-free S = 0 pure-ROM corollary, and a sharp asymptotic Negligible lift \
    via AIROM.PolyLift with no redundant 2^n <= |Salt n| hypothesis."

register_result "airom-salted-md-mac" where
  title := "EUF-CMA bounds for prefix-free length-padded salted Merkle-Damgard in BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedMD.bfrom_saltedMDMac_le,
    Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDMac_le,
    Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDMac_le_two,
    Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDMac_le_of_advice_zero,
    Cslib.Crypto.AIROM.SaltedMD.negligible_airom_saltedMDMac
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) deriving unconditional \
    (P, T)-BF-ROM and (S, T)-AI-ROM EUF-CMA forgery bounds for secret-IV prefix-free \
    length-padded salted Merkle-Damgard via AdaptivePRF.bfrom_mac_of_prf_le applied to \
    bfrom_saltedMDPRF_le, a junk-free S = 0 pure-ROM corollary, and a sharp asymptotic Negligible \
    lift with no redundant 2^n <= |Salt n| hypothesis."

register_result "airom-salted-md-separation" where
  title := "Unsalted Merkle-Damgard preprocessing breaks and salted-vs-unsalted separations"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_unsaltedMDCollAdversary,
    Cslib.Crypto.AIROM.SaltedMD.succProbability_unsaltedMDColl_eq_one,
    Cslib.Crypto.AIROM.SaltedMD.salted_vs_unsalted_md_coll_separation,
    Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_unsaltedMDPrfAdversary,
    Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_unsaltedMDMacAdversary,
    Cslib.Crypto.AIROM.SaltedMD.advantage_unsaltedMDPrfAdversary_ge,
    Cslib.Crypto.AIROM.SaltedMD.succProbability_unsaltedMDMacAdversary_ge,
    Cslib.Crypto.AIROM.SaltedMD.salted_vs_unsalted_md_prf_mac_separation
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) constructing zero-RO-query \
    preprocessing adversaries breaking unsalted (Salt = Unit) Merkle-Damgard collision resistance \
    (probability 1), keyed PRF (advantage >= 1 - (1 - 1/|CV|)^|CV| - 1/|CV|), and prefix-free \
    EUF-CMA for prefix-free length-padded salted Merkle-Damgard (forgery probability >= 1 - \
    (1 - 1/|CV|)^|CV|), together with concrete \
    salted-vs-unsalted separations (>= 1/2 unsalted vs < 1/4 salted)."
