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
      theorem := "Definition 1, Theorem 2, Definition 5, Propositions 8–9",
      locator := "Sections 3–4, 7, Appendix B (full version pp. 5–9, 12–13, 23–24)" }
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
    a concrete left-or-right misuse-resistant IND-CPA bound (allowing arbitrary nonce reuse up to \
    duplicate (nonce, ad, msg) triples) as the sum of two PRF advantages against s2v and one \
    IV-CPA advantage against enc, and mraeIntCtxtAdvantage_sivCipher_le proves a concrete \
    single-forgery MRAE INT-CTXT bound over canonical NonceCipher.EncQuery and NonceCipher.Forgery \
    (one final candidate forgery after q adaptive encryption queries, distinguished from \
    multi-verification-query INT-CTXT and from two-channel real-or-random NonceCipher.MRAE) as PRF \
    advantage plus (Fintype.card T)⁻¹ over the finite tag space T. All three reductions carry \
    exact query-count preservation and fixed-parameter syntactic word-level strict oracle-PPT \
    certificates (IsOraclePPTOn) in CslibFrontier.Crypto.Protocols.AEAD.SIV.Efficiency. Motivated \
    by C2SP ChaCha20-Poly1305-SIV (whose Security Considerations, line 238, defer formal security \
    analysis to future work); Rogaway–Shrimpton Theorem 3 (the concrete S2V[f] PRF construction) \
    is not formalized here."

open Cslib.Crypto.Protocols.AEAD.SIV in
register_result "bellare-hoang-siv-hte-commitment" where
  title := "Commitment collision extraction for SIV and Hash-then-Encrypt (HtE) CMT-4 lifting"
  topic := "cryptography"
  sources := [
    { paper := BellareHoang2022,
      theorem := "Section 3 (Figure 4, Figure 6, Theorem 3.1 at s = 2)",
      locator := "Section 3, pp. 10–13 (July 23, 2024 full version, ePrint 2022/268)" }
  ]
  theorems := [
    sivCipher_cmt4_extract,
    singleKeySIVCipher_twoStage_cmt2_extract,
    succProbability_cmt1Experiment_le_twoStage_collision,
    succProbability_cmt4Experiment_le_collision,
    hteCipher_cmt4_extract,
    succProbability_cmt4Experiment_hteCipher_le
  ]
  review := .recorded
  scope := "Built directly on the canonical NonceCipher committing AEAD API \
    (NonceCipher.CMTClaim, NonceCipher.CMTCollision, NonceCipher.IsCMT1Collision, \
    NonceCipher.IsCMT4Collision, NonceCipher.isCMT4Collision_iff_ne_claim, \
    NonceCipher.cmt1Experiment, and NonceCipher.cmt4Experiment, matching Bellare–Hoang's \
    decryption-based CMTD-1 and CMTD-4 games in Figure 4, p. 11). For Bellare–Hoang \
    Hash-then-Encrypt (hteCipher, Figure 6, p. 13), hteCipher_cmt4_extract and \
    succProbability_cmt4Experiment_hteCipher_le formalize the s = 2 decryption-based (CMTD-4 to \
    CMTD-1) version of Theorem 3.1 (p. 13, Appendix L p. 48) in ℝ≥0 via Game.succProbability, \
    generalized over domain predicates validKey/validKey'/validNonce without requiring tidiness \
    (multi-input s > 2 and HtE MRAE/UNAE preservation Theorem 3.2 are not formalized here). The \
    companion generic SIV collision-extraction theorems (sivCipher_cmt4_extract, \
    singleKeySIVCipher_twoStage_cmt2_extract, \
    succProbability_cmt1Experiment_le_twoStage_collision, and \
    succProbability_cmt4Experiment_le_collision) are library-original lemmas built on the same \
    CMTD-1/CMTD-4 games together with the intermediate key-and-nonce predicate IsCMT2Collision \
    (Bellare–Hoang defines only ℓ ∈ {1, 3, 4}), noting that in sivCipher_cmt4_extract only \
    (k₁, n, d, m) is committed since k₂ is unconstrained on empty plaintexts."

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
    exists_cmt4Collision_of_weakPoly1305,
    hteCcpSivCipher_cmt4_extract,
    succProbability_cmt4Experiment_hteCcpSivCipher_le,
    mraeCPAAdvantage_ccpSivSplitCipher_le,
    mraeIntCtxtAdvantage_ccpSivSplitCipher_le
  ]
  review := .recorded
  scope := "Formalizes the exact C2SP ChaCha20-Poly1305-SIV byte framing, subkey derivation, \
    16-byte padding, and tag/ciphertext wire format (ccpSivCipher) parameterized by ChaCha20 \
    block and Poly1305 functions, with deliberate totalization beyond maxAdLen = 2^38 and \
    maxPlaintextLen = 2^38 bytes (reducing lengths modulo 2^64 in writeLE64 and counters \
    modulo 2^32). Proves strict framing injectivity under the spec bounds, exact correctness, \
    canonical NonceCipher CMT-1 and CMT-4 collision extraction, an explicit weak-Poly1305 witness \
    (exists_cmt4Collision_of_weakPoly1305, same (k, n) with distinct AD [] ≠ [0]) showing the bare \
    construction is not unconditionally CMT-4 without keyed Poly1305 collision resistance, and HtE \
    CMT-4 context-commitment lifting over canonical NonceCipher.cmt4Experiment. For MRAE security, \
    mraeCPAAdvantage_ccpSivSplitCipher_le and mraeIntCtxtAdvantage_ccpSivSplitCipher_le prove \
    concrete MRAE-CPA and single-forgery MRAE INT-CTXT bounds (with 256-bit forgery floor \
    (2^256)⁻¹) for the key-split fixed-length instantiation ccpSivSplitCipher, where \
    ccpSivEncFixed uses k₂ directly as the static tagKey (omitting per-nonce ccpSivTagKey \
    derivation); a full single-key multi-nonce MRAE reduction for ccpSivCipher remains open \
    (tracked in #18171). Pure executable RFC 8439 ChaCha20 block and Poly1305 implementations \
    (rfc8439ChaChaBlock, rfc8439Poly1305) verify Official C2SP Test Vectors 1, 5 (114 bytes, \
    exercising ctr = 0 and ctr = 1), and 6 plus tampered-parameter rejection across all five \
    parameters (single-bit flips on key, nonce, ciphertext, and tag, and empty-AD substitution on \
    associated data) end-to-end by kernel decide."
