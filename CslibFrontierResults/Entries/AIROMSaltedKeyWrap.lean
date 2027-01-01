/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap

/-!
# Collected results: Salted random-oracle deterministic authenticated key wrapping
-/

register_result "airom-salted-keywrap-int-ctxt" where
  title := "BF-ROM and AI-ROM INT-CTXT security of salted deterministic SIV key wrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedKeyWrap_intCtxt_le,
    Cslib.Crypto.AIROM.airom_saltedKeyWrap_intCtxt_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedKeyWrap_intCtxt
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedKeyUnwrap_wrap,
    Cslib.Crypto.AIROM.saltedKeyWrap_injective
  ]
  review := .recorded
  scope := "Library-original INT-CTXT proof for domain-separated salted SIV key wrapping \
    (H : Salt x K x (BitString kLen + BitString kLen) -> BitString kLen, siv = H(a, wk, inl sk), \
    body = sk + H(a, wk, inr siv)). Reusing SaltedSlice, bfrom_saltedKeyWrap_intCtxt_le proves \
    P / (|Salt| * |K|) + q * T / |K| + q / 2 ^ kLen for all P, q, T; \
    airom_saltedKeyWrap_intCtxt_le is unconditional in slack; \
    negligible_airom_saltedKeyWrap_intCtxt needs only S lam * 2 ^ lam <= |Salt lam| * |K lam|, \
    2 ^ lam <= |K lam|, and lam <= kLen lam."

register_result "airom-salted-keywrap-ind-cpa" where
  title := "BF-ROM and AI-ROM IND$-CPA security of salted deterministic SIV key wrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedKeyWrap_indCpa_le,
    Cslib.Crypto.AIROM.airom_saltedKeyWrap_indCpa_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedKeyWrap_indCpa
  ]
  review := .recorded
  scope := "Library-original real-vs-random wrapped-key indistinguishability (IND$-CPA on \
    distinct inputs) in SaltedKeyWrap.IndCpa. Concrete BF-ROM bound \
    P / (|Salt| * |K|) + (q + 1) * T / |K| + q.choose 2 / 2 ^ kLen for all P, q, T, AI-ROM lift, \
    and asymptotic Negligible corollary without a separate |Salt| floor or polynomial bound on S."

register_result "airom-salted-keywrap-ind-cca" where
  title := "BF-ROM and AI-ROM IND-CCA security of salted deterministic SIV key wrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedKeyWrap_indCca_le,
    Cslib.Crypto.AIROM.airom_saltedKeyWrap_indCca_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedKeyWrap_indCca
  ]
  review := .recorded
  scope := "Library-original IND-CCA security in SaltedKeyWrap.IndCca, bridging blind IND-CCA \
    to blind IND$-CPA via saltedKeyWrap_blindIntCtxt_avg_le. Concrete BF-ROM bound \
    P / (|Salt| * |K|) + (q + 1) * T / |K| + q / 2 ^ kLen + q.choose 2 / 2 ^ kLen for all P, q, T, \
    AI-ROM lift, and asymptotic Negligible corollary without a separate |Salt| floor or polynomial \
    bound on S."

register_result "airom-salted-keywrap-separation" where
  title := "Salted vs. unsalted AI-ROM separation for deterministic SIV key wrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.succProbability_unsaltedKeyWrap_intCtxt_ge,
    Cslib.Crypto.AIROM.advantage_unsaltedKeyWrap_indCpa_ge,
    Cslib.Crypto.AIROM.advantage_unsaltedKeyWrap_indCca_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_keyWrap_separation
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing adversaries break unsalted Salt = Unit SIV key wrapping \
    in INT-CTXT, IND-CCA (q = 2, 2 * kLen * 2 ^ kLen <= S), and IND$-CPA (q = 1, \
    kLen * 2 ^ kLen <= S). At K = BitString 3, kLen = 5, S = 320, q = 2, T = 0, unsalted reaches \
    >= 1/2 while salted (Salt = BitString 30) stays < 1/4 across all three notions."
