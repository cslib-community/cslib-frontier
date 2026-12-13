/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PKE.NaorYung.Word

/-!
# Collected results: Naor–Yung transform (IND-CCA1 and malleable-NIZK separation)
-/

register_result "naor-yung-cca1" where
  title := "Double encryption with adaptive single-theorem NIZK is IND-CCA1 secure"
  topic := "cryptography"
  sources := [
    { paper := NaorYung1990,
      theorem := "Theorem 4.1",
      locator := "1995 journal manuscript (jour.dvi), §3.3, printed pp. 12–13, and §4, \
        printed pp. 13–16" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.NaorYung.word_indcca1On,
    Cslib.Crypto.Protocols.NaorYung.word_correct
  ]
  corollaries := [
    Cslib.Crypto.Protocols.NaorYung.cca1On_advantage_le
  ]
  review := .agentReviewed
  reviewNote := "Non-author agent 6-point primary-source check by reviewer-jetski-a29a-13164-r2 \
    on PR #13164 against archived 1995 Naor–Yung journal manuscript (jour.dvi, PS SHA-256 \
    bb810cc105cf29036221d9cd8f6b21af0ef1f94e1df594e60bafe6c1182bfe17) and 11-page MIT Sahai \
    author PDF (NMNIZK.pdf, SHA-256 \
    df2133670e67672aed1570ac92f72b37b97762ce34ac00c0e47966e175a46ded); paywalled STOC '90 \
    (pp. 427–437) and FOCS '99 (pp. 543–553) proceedings printings not directly inspected."
  scope := "For every efficient word-level explicit-coin encryption family P : WordPKE that is \
    IND-CPA secure and perfectly correct on generated keys, messages of length P.msgLen n, and \
    coins of length P.coinLen n, and every efficient word-level NIZK family N : WordCRSNIZK that \
    is zero knowledge (WordCRSNIZK.IsZK) and adaptively sound (WordCRSNIZK.IsSound) for the \
    equal-plaintext relation wordRel P, the word-level Naor–Yung scheme (wordKeyGen, wordEncrypt, \
    wordDecrypt) is INDCCA1On for challenge pairs satisfying P.IsMessagePair under both component \
    public keys (wordValid P.IsMessagePair). The underlying six-hop per-instance advantage bound \
    (cca1On_advantage_le) proves the concrete sum of two zkAdvantage terms, two cpaExperiment \
    terms, and 2 * (crsAdvantage + soundnessExperiment) with no factor in the number of decryption \
    queries. Venue: preliminary version in STOC '90, pp. 427–437 (not directly inspected); \
    multi-bit formulation and adaptive single-theorem NIZK definitions follow Sahai 1999 \
    (FOCS '99, pp. 543–553; MIT author PDF §2 Definitions 2.1–2.2 PDF p. 3 and §4 construction \
    PDF p. 8, section PDF pp. 7–10 — note Sahai Theorem 4.1 proves CCA2 from simulation-sound \
    NIZK rather than CCA1). Deviations from Naor–Yung 1990 Theorem 4.1: multi-bit encryption via \
    WordPKE rather than bit-by-bit encryption; adaptive single-theorem NIZK with \
    statement-independent simSetup and arbitrary PPT setup against uniform strict PPT adversaries \
    rather than non-adaptive certifying NIZK; uniform strict PPT adversaries throughout; and \
    reference-string indistinguishability derived via IsZK.isCRSIndist by encrypting all-zero \
    messages of length P.msgLen n."

register_result "naor-yung-malleable-nizk-separation" where
  title := "Zero-knowledge and sound NIZK yields IND-CCA1 but not IND-CCA2 Naor–Yung"
  topic := "cryptography"
  sources := [
    { paper := Sahai1999,
      theorem := "Section 1, Footnote 3",
      locator := "MIT author PDF (NMNIZK.pdf), Section 1, Footnote 3, PDF p. 3" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.NaorYung.malleable_not_indcca2On
  ]
  review := .agentReviewed
  reviewNote := "Non-author agent 6-point primary-source check by reviewer-jetski-a29a-13164-r2 \
    on PR #13164 against 11-page MIT Sahai author PDF (NMNIZK.pdf, SHA-256 \
    df2133670e67672aed1570ac92f72b37b97762ce34ac00c0e47966e175a46ded); paywalled FOCS '99 \
    (pp. 543–553) proceedings printing not directly inspected."
  scope := "For every efficient P : WordPKE with 1 <= P.msgLen n and perfectly correct on \
    messages of length P.msgLen n and coins of length P.coinLen n, and every efficient, complete, \
    zero-knowledge, and adaptively sound N : WordCRSNIZK for wordRel P, wrapping N in \
    padBitNIZK N (prepending false to every proof and ignoring the leading bit when verifying) \
    preserves WordCRSNIZK efficiency, zero knowledge, and adaptive soundness—hence \
    word_indcca1On still holds—while flipping the dummy leading proof bit of the challenge \
    ciphertext produces a distinct valid ciphertext of the same message that violates INDCCA2On \
    in one post-challenge decryption query. Adaptation from Sahai 1999 (FOCS '99, pp. 543–553; \
    MIT author PDF §1 Footnote 3, PDF p. 3): Footnote 3 ignores and flips the last bit of a \
    proof, whereas padBitNIZK prepends and flips a dummy leading bit (an equivalent list-order \
    adaptation)."
