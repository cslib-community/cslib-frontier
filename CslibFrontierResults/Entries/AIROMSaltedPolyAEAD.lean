/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD

/-!
# Collected results: Salted stream-mask + universal-hash AEAD in AI-ROM and BF-ROM
-/

register_result "airom-salted-poly-aead-ind-cpa" where
  title := "BF-ROM IND$-CPA security of salted stream-mask + universal-hash AEAD"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPolyAEAD.bfrom_saltedPolyAEAD_indCpa_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPolyAEAD.rom_saltedPolyAEAD_indCpa_le,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.polyAEADDec_enc
  ]
  review := .recorded
  scope := "Library-original formalization and nonce-respecting IND$-CPA proof for salted \
    random-oracle stream-mask + universal-hash AEAD (SaltedPolyAEAD) over arbitrary finite \
    additive commutative groups Msg and Tag in \
    CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.{Defs,IndCpa}. A single domain-separated \
    salted random oracle H : Salt x K x (PolyAEADRole x N) -> PolyAEADOut Msg HK Tag derives a \
    fresh per-nonce stream pad, one-time universal-hash authentication key, and one-time additive \
    tag mask (exact correctness polyAEADDec_enc). Fresh nonces yield identically zero blind \
    IND$-CPA advantage for every hash function hash, giving the unconditional (P, T)-BF-ROM bound \
    P / (|Salt| * |K|) + ((q + 1) * T) / |K| (bfrom_saltedPolyAEAD_indCpa_le) and junk-free \
    S = 0 pure-ROM bound (rom_saltedPolyAEAD_indCpa_le)."

register_result "airom-salted-poly-aead-int-ctxt" where
  title := "BF-ROM INT-CTXT security of salted stream-mask + universal-hash AEAD"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPolyAEAD.bfrom_saltedPolyAEAD_intCtxt_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPolyAEAD.rom_saltedPolyAEAD_intCtxt_le
  ]
  review := .recorded
  scope := "Library-original nonce-respecting ciphertext-integrity (INT-CTXT) proof for \
    SaltedPolyAEAD in CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.IntCtxt. Parameterized \
    over any eps-almost-Delta-universal hash family \
    IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash eps over an arbitrary finite additive \
    type Msg (with Add) and finite additive commutative group Tag (distinct from SaltedGCM's \
    shared long-term key over \
    BitString mLen and SaltedAE's generic RO EtM), per-nonce key resampling yields the \
    unconditional (P, T)-BF-ROM bound P / (|Salt| * |K|) + (q * T) / |K| + q * max eps (1 / |Tag|) \
    (bfrom_saltedPolyAEAD_intCtxt_le) and junk-free S = 0 pure-ROM bound \
    (rom_saltedPolyAEAD_intCtxt_le)."

register_result "airom-salted-poly-aead-bounds" where
  title := "AI-ROM and asymptotic IND$-CPA and INT-CTXT bounds for SaltedPolyAEAD"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPolyAEAD.rom_saltedPolyAEAD_indCpa_le,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_indCpa_exp_le,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_indCpa_le,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_indCpa_sqrt_le,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.negligible_airom_saltedPolyAEAD_indCpa,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.rom_saltedPolyAEAD_intCtxt_le,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_intCtxt_exp_le,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_intCtxt_le,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_intCtxt_two_le,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_intCtxt_sqrt_le,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.negligible_airom_saltedPolyAEAD_intCtxt
  ]
  review := .recorded
  scope := "Library-original (S, T)-AI-ROM lifts (1 <= P, 0 < slack) and sharp Filter.Eventually \
    asymptotic Negligible bounds for both IND$-CPA and INT-CTXT of SaltedPolyAEAD in \
    CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.Bounds, including exponential, linear, \
    factor-2 (INT-CTXT via AdaptivePRF.airom_search_le_two_of_le), and balanced square-root \
    (via SaltedSlice.airom_sqrt_of_exp_le / airom_sqrt_of_two_mul_le) regimes, junk-free S = 0 \
    pure-ROM corollaries, and polynomial-advice lifts via PolyLift.negligible_of_airom_poly."

register_result "airom-salted-poly-aead-separation" where
  title := "Salted vs. unsalted AI-ROM separation for stream-mask + universal-hash AEAD"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPolyAEAD.succProbability_unsaltedPolyAEAD_intCtxt_ge,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.advantage_unsaltedPolyAEAD_indCpa_ge,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.isDeltaUniversalHash_polyAEADAxuHash,
    Cslib.Crypto.AIROM.SaltedPolyAEAD.salted_vs_unsalted_polyAEAD_separation
  ]
  review := .recorded
  scope := "Library-original separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.Separation. Zero-RO-query preprocessing \
    adversaries encoded via BitString.fintypeEncodingOfCardLe break both INT-CTXT (q = 2) and \
    IND$-CPA (q = 1) of the unsalted (Salt = Unit) scheme whenever |Msg -> Tag| <= 2 ^ S. \
    Instantiated on the non-binary group ZMod 37 with polyAEADAxuHash \
    (k * coeffPolyHash k ![ad, c], 2 / 37-almost-Delta-universal via \
    isDeltaUniversalHash_mul_coeffPolyHash), K = Msg = HK = Tag = AD = ZMod 37, N = Bool, \
    S = 193, and T = 1: unsalted achieves >= 1 / 2 in both INT-CTXT and IND$-CPA, while every \
    (193, 1)-AI-ROM adversary against Salt = BitString 24 achieves strictly below 1 / 4 in both."
