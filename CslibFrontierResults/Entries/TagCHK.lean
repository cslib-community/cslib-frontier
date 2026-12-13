/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PKE.TagCHK
import CslibFrontier.Crypto.Protocols.PKE.TagCHK.Word

/-!
# Collected results: Canetti–Halevi–Katz / Kiltz IND-CCA2 transform
-/

register_result "tag-chk-ind-cca2" where
  title := "Canetti–Halevi–Katz / Kiltz IND-CCA2 transform from selective-tag weak CCA and \
    strong one-time signatures"
  topic := "cryptography"
  sources := [
    { paper := Kiltz2006,
      theorem := "Section 3.2 (Exp^{tbe-stag-cca}) and Section 4.1 Theorem 1 (selective-tag \
        weak CCA TBE + strong OTS implies IND-CCA2 PKE, single-bit message specialization)",
      locator := "LNCS 3876 (TCC 2006) Springer Open Archive PDF (SHA-256 99b385aa), §3.2 \
        printed pp. 586–588 (PDF pp. 6–8, experiment p. 587) and §4.1 Theorem 1 printed p. 591 \
        (PDF p. 11)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.TagPKE.word_indcca2,
    Cslib.Crypto.Protocols.TagPKE.word_correct
  ]
  corollaries := [
    Cslib.Crypto.Protocols.TagPKE.cca2Advantage_le
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-wave2b on 2026-12-11 at \
    commit 8af21ca6d5a, independently verified firsthand by non-author reviewer-a29a-15280-r1 \
    on PR #15280 (not human review). Checked word_indcca2, word_correct, cca2Advantage_le, \
    WordTagPKE.SelTagCCA, WordTagPKE.selTagGame, WordTagPKE.selTagOracle, \
    WordSignatureScheme.OneTimeSUFCMA, wordCca2ToSelTag, wordCca2ToForger, assumptions.md, and \
    CslibFrontierTests/Crypto/PKECHK.lean against Kiltz2006 official Springer Open Archive PDF \
    (https://link.springer.com/content/pdf/10.1007%2F11681878_30.pdf, 20 pp., SHA-256 \
    99b385aa, §3.2 pp. 586–588 & §4.1 Thm. 1 p. 591); also checked CanettiHaleviKatz2004 \
    EUROCRYPT 2004 PDF (https://www.cs.umd.edu/~jkatz/papers/id-cca.pdf, 16 pp., SHA-256 \
    1267a620, §3 Thm. 1 PDF pp. 9–10) as originating-paper context in scope."
  scope := "For every efficient word-level tag-based public-key bit encryption family \
    T : WordTagPKE that is selective-tag weak CCA secure (WordTagPKE.SelTagCCA), every strongly \
    unforgeable one-time word signature scheme OTS : WordSignatureScheme \
    (WordSignatureScheme.OneTimeSUFCMA), and every polynomial-time verification-key-to-tag \
    encoding encodeVK injective at every security parameter, the word-level CHK scheme \
    (wordKeyGen T, wordEncrypt T OTS encodeVK, wordDecrypt T OTS encodeVK) is \
    Encryption.INDCCA2-secure against uniform strict oracle-PPT adversaries, and word_correct \
    proves decryption correctness from WordTagPKE.Correct and OTS.verify_sign. The underlying \
    concrete per-instance step cca2Advantage_le bounds cca2Advantage by selTagAdvantage of \
    cca2ToSelTag plus the strong one-time forging probability of cca2ToForger. Originating-paper \
    context: Canetti–Halevi–Katz (CanettiHaleviKatz2004, EUROCRYPT 2004, Section 3, Theorem 1, \
    id-cca.pdf PDF pp. 9–10) formulated the transform from selective-ID CPA-secure IBE \
    (Setup, Der, E', D' with key-derivation oracle Der_msk(ID)) and strong one-time signatures \
    before Kiltz abstracted it to tag-based encryption; selective-ID IBE and Der are not \
    formalized here (WordTagPKE formalizes Kiltz's TBE abstraction). Deviations from Kiltz2006 \
    Theorem 1 (p. 591): specialized to single-bit messages (Bool, so Encryption.INDCCA2 is \
    Boneh–Shoup Definition 12.2 single-challenge 1CCA, implying multi-challenge CCA via \
    INDCCA2On.indcca2InterleavedOn, and WordTagPKE.selTagGame encrypts a uniform bit rather than \
    adversary-chosen equal-length messages), uniform strict oracle-PPT adversaries, explicit \
    polynomial-time injective encodeVK generalizing Kiltz's identity tag map, and canonical \
    framing checks on CHK ciphertext words in wordDecrypt."
