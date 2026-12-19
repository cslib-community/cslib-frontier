/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.Subversion.ReverseFirewall
import CslibFrontier.Crypto.Protocols.Subversion.DeniableEncryption

/-!
# Collected results: subversion-resistant reverse firewalls and sender-deniable encryption
-/

register_result "elgamal-reverse-firewall" where
  title := "ElGamal re-randomization cryptographic reverse firewall: exact sanitization, \
    zero exfiltration advantage, and zero-loss LR-CPA security preservation"
  topic := "cryptography"
  sources := [
    { paper := MironovStephensDavidowitz2015, theorem := unverified, locator := unverified },
    { paper := BellarePatersonRogaway2014, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Subversion.elGamalFirewall_exactSanitizing,
    Cslib.Crypto.Protocols.Subversion.elGamalFirewall_keyExfiltration_advantage_eq_zero,
    Cslib.Crypto.Protocols.Subversion.elGamalFirewall_lr_indistinguishable_iff
  ]
  corollaries := [
    Cslib.Crypto.Protocols.Subversion.elGamalFirewall_functionalityMaintaining,
    Cslib.Crypto.Protocols.Subversion.elGamalFirewall_subversionDetect_advantage_eq_zero,
    Cslib.Crypto.Protocols.Subversion.elGamalFirewall_bitRecovery_eq_half,
    Cslib.Crypto.Protocols.Subversion.elGamalFirewall_primeOrder_exactSanitizing
  ]
  review := .recorded
  scope := "Single-ciphertext public-key ElGamal re-randomization reverse firewall built directly \
    on ElGamalMixnet.reEncDist over an additive ZMod q-module G with surjective scalar \
    multiplication c ↦ c • g (and prime-order specialization with g ≠ 0). Exfiltration resistance \
    (advantage = 0, bit-recovery probability = 1 / 2) and subversion undetectability \
    (advantage = 0) hold unconditionally against computationally unbounded distinguishers \
    (even knowing sk) for every functionality-maintaining stateless subverted implementation; \
    LR-CPA preservation transfers any Game.Indistinguishable guarantee for any admitted adversary \
    class with zero advantage loss."

register_result "elgamal-bit-leak-asa" where
  title := "Functionality-maintaining ElGamal algorithm substitution attack with advantage 1"
  topic := "cryptography"
  sources := [
    { paper := BellarePatersonRogaway2014, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Subversion.elGamalBitLeakASA_functionalityMaintaining,
    Cslib.Crypto.Protocols.Subversion.elGamalBitLeakASA_exfiltration_advantage_eq_one
  ]
  corollaries := [
    Cslib.Crypto.Protocols.Subversion.elGamalBitLeakASA_bitRecovery_eq_one
  ]
  review := .recorded
  scope := "Stateless bit-leaking ElGamal ASA over any ZMod q-module G with g ≠ 0 choosing \
    ephemeral randomness r = 0 or r = 1: maintains exact decryption correctness on all keys and \
    messages while enabling public-only extraction (ct.c₁ ≠ 0) with exact Game.advantage = 1 and \
    uniform bit-recovery probability 1 without a reverse firewall."

register_result "cdno-translucent-set-sender-deniable" where
  title := "CDNO translucent-set parity sender-deniable bit encryption: decryption error, \
    unconditional 1 / n hybrid and consistency bounds, and single-slot translucency reduction"
  topic := "cryptography"
  sources := [
    { paper := CanettiDworkNaorOstrovsky1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Subversion.Deniable.cdnoScheme_correctWithError,
    Cslib.Crypto.Protocols.Subversion.Deniable.cdnoScheme_hybrid_advantage_le,
    Cslib.Crypto.Protocols.Subversion.Deniable.cdnoScheme_advantage_le_inv_add_hybrid,
    Cslib.Crypto.Protocols.Subversion.Deniable.cdnoScheme_consistencyCheck_advantage_le
  ]
  corollaries := [
    Cslib.Crypto.Protocols.Subversion.Deniable.translucentChallengeGame_false_cdnoSlotDistinguisher,
    Cslib.Crypto.Protocols.Subversion.Deniable.translucentChallengeGame_true_cdnoSlotDistinguisher
  ]
  review := .recorded
  scope := "The 2 * n-slot translucent-set parity bit-encryption construction over a finite \
    TranslucentSet with false-positive density δ. Proves decryption error ≤ (2 * n) * δ, \
    unconditional count-shift hybrid advantage ≤ 1 / n against all unbounded coercers, the \
    triangle-inequality decomposition to the single-slot hybrid gap, exact single-slot black-box \
    translucency reduction identities for cdnoSlotDistinguisher, and consistency-check advantage \
    ≤ 1 / n for every translucent set. Computational PPT translucent-set instantiations, PPT \
    certification of cdnoSlotDistinguisher, and interactive receiver/bi-deniability remain open."

register_result "sender-deniable-impossibility-and-otp" where
  title := "Impossibility of zero-error public-key sender-deniability and exact zero-advantage \
    one-time-pad sender-deniability"
  topic := "cryptography"
  sources := [
    { paper := CanettiDworkNaorOstrovsky1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Subversion.Deniable.advantage_consistencyCheck_eq_one_of_perfectCorrect,
    Cslib.Crypto.Protocols.Subversion.Deniable.otpDeniableScheme_correct,
    Cslib.Crypto.Protocols.Subversion.Deniable.otpDeniableScheme_deniability_advantage_eq_zero
  ]
  corollaries := [
    Cslib.Crypto.Protocols.Subversion.Deniable.not_senderDeniable_of_perfectCorrect,
    Cslib.Crypto.Protocols.Subversion.Deniable.deterministicBinding_advantage_eq_one,
    Cslib.Crypto.Protocols.Subversion.Deniable.elGamalDeniableScheme_deniability_advantage_eq_one
  ]
  review := .recorded
  scope := "Proves that every worst-case zero-error public-key SenderDeniableScheme fails \
    sender-deniability with exact Game.advantage = 1 against the public consistency check \
    enc pk m_fake r* == ct for every faking algorithm (instantiated for binding encryption and \
    ElGamal), and proves exact correctness and Game.advantage = 0 sender-deniability for the \
    symmetric group-mask / one-time-pad scheme over any finite additive commutative group G."
