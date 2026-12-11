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
      theorem := "Theorem 1",
      locator := "Section 4.1, p. 591, LNCS 3876 (definitions in Section 3.2, pp. 586–588)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.TagPKE.word_indcca2,
    Cslib.Crypto.Protocols.TagPKE.word_correct
  ]
  corollaries := [
    Cslib.Crypto.Protocols.TagPKE.cca2Advantage_le
  ]
  review := .recorded
  scope := "For every efficient word-level tag-based public-key bit encryption family \
    T : WordTagPKE that is selective-tag weak CCA secure (WordTagPKE.SelTagCCA), every strongly \
    unforgeable one-time word signature scheme OTS : WordSignatureScheme \
    (WordSignatureScheme.OneTimeSUFCMA), and every polynomial-time verification-key-to-tag \
    encoding encodeVK injective at every security parameter, the word-level CHK scheme \
    (wordKeyGen T, wordEncrypt T OTS encodeVK, wordDecrypt T OTS encodeVK) is \
    Encryption.INDCCA2-secure against uniform strict oracle-PPT adversaries, and word_correct \
    proves decryption correctness from WordTagPKE.Correct and OTS.verify_sign. The underlying \
    concrete per-instance step cca2Advantage_le bounds cca2Advantage by selTagAdvantage of \
    cca2ToSelTag plus the strong one-time forging probability of cca2ToForger. Also corresponds \
    to Canetti–Halevi–Katz (CanettiHaleviKatz2004, Section 3, Theorem 1, pp. 7–8 in IACR ePrint \
    2003/182), which formulated the transform from selective-ID IBE and strong one-time \
    signatures before Kiltz abstracted it to tag-based encryption. Deviations from Kiltz2006 \
    Theorem 1 (p. 591): specialized to single-bit messages (Bool, so Encryption.INDCCA2 is \
    Boneh–Shoup Definition 12.2 single-challenge 1CCA, implying multi-challenge CCA via \
    INDCCA2On.indcca2InterleavedOn, and WordTagPKE.selTagGame encrypts a uniform bit rather than \
    adversary-chosen equal-length messages), uniform strict oracle-PPT adversaries, explicit \
    polynomial-time injective encodeVK generalizing Kiltz's identity tag map, and canonical \
    framing checks on CHK ciphertext words in wordDecrypt."
