/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.AEAD.SIV
import CslibFrontier.Crypto.Protocols.AEAD.SIV.Efficiency
import CslibFrontier.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV

/-!
# Collected results: Synthetic-IV (SIV) MRAE, commitment, and C2SP ChaCha20-Poly1305-SIV
-/

open Cslib.Crypto.Protocols.AEAD.SIV in
register_result "rogaway-shrimpton-siv-mrae" where
  title := "Generic Synthetic-IV (SIV) encryption achieves MRAE-CPA and single-forgery MRAE \
    INT-CTXT"
  topic := "cryptography"
  sources := [
    { paper := RogawayShrimpton2006,
      theorem := "Theorems 2–3",
      locator := "Sections 3–5, pp. 377–385" },
    { paper := C2SPChaCha20Poly1305SIV,
      theorem := "Security Considerations",
      locator := "lines 180–239" }
  ]
  theorems := [
    correct_sivCipher,
    mraeCPAAdvantage_sivCipher_le,
    mraeIntCtxtAdvantage_sivCipher_le
  ]
  corollaries := [
    isQueryBounded_sivCPAToPRF,
    isQueryBounded_sivCPAToIV,
    isQueryBounded_sivIntCtxtToPRF,
    isOraclePPTOn_sivCPAToIV,
    isOraclePPTOn_sivCPAToPRF,
    isOraclePPTOn_sivIntCtxtToPRF
  ]
  review := .recorded
  scope := "For every finite key/tag/message SIV construction sivCipher s2v enc dec built from a \
    deterministic S2V function s2v and an invertible IV-based encryption scheme (enc, dec), \
    correct_sivCipher proves perfect decryption correctness, mraeCPAAdvantage_sivCipher_le proves \
    a concrete misuse-resistant IND-CPA bound (allowing arbitrary nonce reuse up to duplicate \
    (nonce, ad, msg) triples) as the sum of two PRF advantages against s2v and one IV-CPA \
    advantage against enc, and mraeIntCtxtAdvantage_sivCipher_le proves a concrete single-forgery \
    MRAE INT-CTXT bound (one final candidate forgery after q adaptive encryption queries, \
    distinguished from multi-verification-query INT-CTXT) as PRF advantage plus (Fintype.card T)⁻¹ \
    over the finite tag space T. All three reductions carry exact query-count preservation and \
    fixed-parameter syntactic word-level strict oracle-PPT certificates (IsOraclePPTOn) in \
    CslibFrontier.Crypto.Protocols.AEAD.SIV.Efficiency."

open Cslib.Crypto.Protocols.AEAD.SIV in
register_result "bellare-hoang-siv-hte-commitment" where
  title := "Commitment collision extraction for SIV and Hash-then-Encrypt (HtE) CMT-4 lifting"
  topic := "cryptography"
  sources := [
    { paper := BellareHoang2022,
      theorem := "Sections 3 & 5 (CMT-1, CMT-4, HtE)",
      locator := "Sections 3 and 5, pp. 850–866" }
  ]
  theorems := [
    isCMT4Break_iff_ne_claim,
    sivCipher_cmt4_extract,
    singleKeySIVCipher_twoStage_cmt2_extract,
    succProbability_cmt1Experiment_le_twoStage_collision,
    succProbability_cmt4Experiment_le_collision,
    hteCipher_cmt4_extract,
    succProbability_cmt4Experiment_hteCipher_le
  ]
  review := .recorded
  scope := "For any NonceCipher, isCMT4Break_iff_ne_claim characterizes Bellare–Hoang CMT-4 breaks \
    as two distinct (key, nonce, ad, msg) tuples decrypting the same ciphertext. For generic \
    single-key and split-key SIV constructions, deterministic extraction theorems turn any CMT-1, \
    CMT-2, or CMT-4 break into an explicit collision on the S2V or outer-tag map (noting that in \
    sivCipher_cmt4_extract only (k₁, n, d, m) is committed: k₂ is unconstrained on empty \
    plaintexts), and the probabilistic bounds express CMT-1 and CMT-4 success probabilities in \
    ℝ≥0 via Game.succProbability. For Bellare–Hoang Hash-then-Encrypt (hteCipher), \
    hteCipher_cmt4_extract and succProbability_cmt4Experiment_hteCipher_le lift CMT-1 security \
    of the underlying cipher plus collision resistance of the context key-derivation hash hCtx to \
    CMT-4 context commitment."

open Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV in
register_result "c2sp-chacha20-poly1305-siv-security" where
  title := "C2SP ChaCha20-Poly1305-SIV framing injectivity, key commitment, HtE CMT-4, and \
    split-key MRAE"
  topic := "cryptography"
  sources := [
    { paper := C2SPChaCha20Poly1305SIV,
      theorem := "Algorithm, Security Considerations & Test Vectors",
      locator := "lines 65–239 and 298–401" },
    { paper := RFC8439,
      theorem := "Sections 2.3–2.6 & 2.8",
      locator := "Sections 2.3–2.6, 2.8, and Appendix A.3" }
  ]
  theorems := [
    poly1305AeadInput_injective_of_spec_bounds,
    correct_ccpSivCipher,
    ccpSivCipher_cmt1_extract,
    succProbability_cmt1Experiment_ccpSivCipher_le,
    ccpSivCipher_cmt4_extract,
    exists_cmt4Break_of_weakPoly1305,
    hteCcpSivCipher_cmt4_extract,
    succProbability_cmt4Experiment_hteCcpSivCipher_le,
    mraeCPAAdvantage_ccpSivSplitCipher_le,
    mraeIntCtxtAdvantage_ccpSivSplitCipher_le
  ]
  review := .recorded
  scope := "Formalizes the exact C2SP ChaCha20-Poly1305-SIV byte framing, subkey derivation, \
    16-byte padding, and tag/ciphertext wire format (ccpSivCipher) parameterized by ChaCha20 \
    block and Poly1305 functions, with deliberate totalization beyond maxAdLen = 2^64 - 1 and \
    maxPlaintextLen = 2^38 - 64 bytes (reducing lengths modulo 2^64 in writeLE64 and counters \
    modulo 2^32). Proves strict framing injectivity under the spec bounds, exact correctness, \
    CMT-1 and CMT-4 collision extraction, an explicit weak-Poly1305 witness showing the bare \
    construction is not unconditionally CMT-4 without subkey collision resistance, and HtE CMT-4 \
    context-commitment lifting. For MRAE security, mraeCPAAdvantage_ccpSivSplitCipher_le and \
    mraeIntCtxtAdvantage_ccpSivSplitCipher_le prove concrete MRAE-CPA and single-forgery MRAE \
    INT-CTXT bounds (with 256-bit forgery floor (2^256)⁻¹) for the key-split fixed-length \
    instantiation ccpSivSplitCipher, where ccpSivEncFixed uses k₂ directly as the static tagKey \
    (omitting per-nonce ccpSivTagKey derivation); a full single-key multi-nonce MRAE reduction \
    for ccpSivCipher remains open (tracked in #18171). Pure executable RFC 8439 ChaCha20 block \
    and Poly1305 implementations (rfc8439ChaChaBlock, rfc8439Poly1305) verify Official C2SP Test \
    Vectors 1, 5 (114 bytes, exercising ctr = 0 and ctr = 1), and 6 plus single-bit tamper \
    rejection across all five parameters end-to-end by kernel decide."
