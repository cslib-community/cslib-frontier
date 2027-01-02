/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc

/-!
# Collected results: Salted random-oracle updatable encryption in AI-ROM and BF-ROM
-/

register_result "airom-salted-updatable-enc-defs" where
  title := "Salted random-oracle updatable encryption correctness, token graph, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueDec_enc,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueUpdate_tokGen_eq_enc,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueUpdate_tokGen_enc,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueDec_update_tokGen,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueUpdatePath_eq_enc,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueDec_updatePath,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueComponent_mem_iff_of_mem_tokSet,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueComponent_disjoint_corrupt_iff,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueCpa_advantage_eq_zero_of_queries_zero
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.isQueryBounded_ueCpaRealExp,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.isQueryBounded_ueCpaIdealExp,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.isQueryBounded_ueIndUpdExp
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) defining symmetric-epoch \
    salted random-oracle updatable encryption over H : Salt x K x N -> BitString mLen with \
    server-side ciphertext update tokens Delta = H(a, kSrc, rSrc) + H(a, kDst, rDst). Proves \
    exact decryption, re-encryption equivalence, and multi-epoch update-path correctness \
    (ueUpdatePath_eq_enc, ueDec_updatePath), undirected token-graph reachability and component \
    isolation (ueComponent), adaptive IND$-CPA and IND-UPD games, query bounds, and the exact \
    q = 0 zero-advantage edge case."

register_result "airom-salted-updatable-enc-ind-cpa" where
  title := "BF-ROM, pure-ROM, and AI-ROM IND$-CPA bounds for salted updatable encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.bfrom_saltedUE_indCpa_le,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.rom_saltedUE_indCpa_le,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.airom_saltedUE_indCpa_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.airom_saltedUE_indCpa_le,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.airom_saltedUE_indCpa_sqrt_le,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.negligible_airom_saltedUE_indCpa
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving adaptive IND$-CPA \
    confidentiality in the presence of statically corrupted epochs and revealed update-token edges \
    whenever no corrupted epoch is reachable from eStar along tokSet. Combines per-epoch slice \
    decoupling (via SaltedSlice.bfrom_slice_avg_le) with a lazy-table nonce-collision argument to \
    prove the unconditional (P, T)-BF-ROM bound |U| * P / (|Salt| * |K|) + |U| * ((q + 1) * T + \
    2 * q) / |K| + q ^ 2 / |N|, junk-free pure-ROM and S = 0 AI-ROM corollaries, general \
    (1 <= P, 0 < slack) and balanced square-root AI-ROM bounds, and a sharp Filter.Eventually \
    Negligible lift with no redundant Salt lower bound."

register_result "airom-salted-updatable-enc-ind-upd" where
  title := "BF-ROM, pure-ROM, and AI-ROM IND-UPD bounds for salted updatable encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.bfrom_saltedUE_indUpd_le,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.rom_saltedUE_indUpd_le,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.airom_saltedUE_indUpd_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.airom_saltedUE_indUpd_le,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.airom_saltedUE_indUpd_sqrt_le,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.negligible_airom_saltedUE_indUpd
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving adaptive IND-UPD \
    unlinkability between an honestly updated ciphertext and a fresh encryption in eStar (for any \
    source epoch srcEpoch, including corrupted epochs, with up to q post-challenge encryption and \
    update-token queries) by reducing directly to IND$-CPA at q + 2 queries via \
    ueUpdate_tokGen_enc. Yields unconditional BF-ROM, junk-free pure-ROM and S = 0 AI-ROM, \
    general and balanced square-root AI-ROM, and sharp Filter.Eventually Negligible bounds."

register_result "airom-salted-updatable-enc-separation" where
  title := "Unsalted preprocessing breaks and salted separation for updatable encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.isQueryBounded_unsaltedUECpaTableAdversary,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.advantage_unsaltedUECpaTableAdversary_ge,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.isQueryBounded_unsaltedUEUpdTableAdversary,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.advantage_unsaltedUEUpdTableAdversary_ge,
    Cslib.Crypto.AIROM.SaltedUpdatableEnc.salted_vs_unsalted_ue_separation
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) constructing zero-RO-query \
    preprocessing table adversaries against the unsalted (Salt = Unit) scheme for both IND$-CPA \
    (q = 1) and IND-UPD (q = 0, arbitrary srcEpoch), each achieving advantage at least 1 - |K| / \
    2 ^ mLen whenever |K| * |N| * mLen <= S (via BitString.fintypeEncodingOfCardLe). Proves the \
    concrete separation witness salted_vs_unsalted_ue_separation on E = 2, corrupt = {0}, tokSet = \
    empty, eStar = 1, K = BitString 7, N = BitString 7, mLen = 9, S = 147456, T = 0 (>= 1 / 2 \
    unsalted vs < 1 / 4 with Salt = BitString 32 across both IND$-CPA and IND-UPD)."
