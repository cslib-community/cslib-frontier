/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE

/-!
# Collected results: RFC 9807 OPAQUE Asymmetric PAKE, Security, Attack Witnesses, and UC Bridge
-/

register_result "opaque-salted-authenticated-envelope" where
  title := "RFC 9807 salted authenticated OPAQUE envelope round-trip and tampering rejection"
  topic := "cryptography"
  sources := [
    { paper := BourdrezKrawczykLewiWood2025,
      theorem := "Section 4 (Client Credential Storage and Key Recovery: Store and Recover)",
      locator := "Section 4 and Section 4.1 (Key Recovery), RFC 9807" },
    { paper := JareckiKrawczykXu2018,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PAKE.OPAQUE.recoverEnvelope_createEnvelope,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.recoverEnvelope_eq_none_iff,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.recoverEnvelope_tampered_authTag_eq_none,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.recoverEnvelope_tampered_serverPk_eq_none,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.recoverEnvelope_tampered_nonce_eq_none,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.recoverEnvelope_tampered_serverId_eq_none,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.recoverEnvelope_tampered_clientId_eq_none,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.recoverEnvelope_wrong_randomizedPwd_eq_none
  ]
  scope := "Abstracted over an additive ZMod q-module G with generator g and EnvelopeParams \
    specifying key derivation (deriveAuthKey, deriveExportKey, deriveMaskingKey, deriveClientSk) \
    and MAC tag computation over (nonce, CleartextCredentials). Exact round-trip holds \
    unconditionally; tampering rejections for serverPk, nonce, identities, and randomizedPwd \
    hold under explicit injectivity hypotheses on mac and deriveAuthKey (rather than \
    computational MAC unforgeability or concrete byte serialization)."

register_result "opaque-3dh-registration-and-ake-correctness" where
  title := "RFC 9807 OPAQUE-3DH registration, honest key agreement, and wrong-password abort \
    over RFC 9497 OPRF"
  topic := "cryptography"
  sources := [
    { paper := BourdrezKrawczykLewiWood2025,
      theorem := "Sections 5–6 (Registration and Online Authenticated Key Exchange / 3DH Protocol)",
      locator := "Sections 5.1–5.2 and Sections 6.1–6.4, RFC 9807" },
    { paper := DavidsonFazHernandezSullivanWood2023,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PAKE.OPAQUE.finalizeRegistration_eq_some,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaque_honest_key_agreement,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.generateKE3_wrong_password_aborts,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.serverFinish_eq_none_iff,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.offlineVerifyRecord_honest_eq_true
  ]
  scope := "Modeled over an additive prime-order ZMod q-module G ([Fact q.Prime]) directly \
    invoking Cslib.Crypto.Protocols.OPRF.RFC9497.{blind, blindEvaluate, finalize, evaluate, \
    finalize_blindEvaluate_eq_evaluate}. Honest registration and end-to-end OPAQUE-3DH key \
    agreement (sessionKey and exportKey) hold for all nonzero generator, password hash, and \
    derived OPRF key. Wrong-password abort holds unconditionally under injectivity of \
    deriveClientSk, deriveKeys.km2 in the third DH share, and serverMacFn in km2. Wire-level \
    byte framing and key-stretching cost models are abstracted into OPAQUEParams."

register_result "opaque-pre-and-post-compromise-security" where
  title := "Pre-compromise password hiding, KE2 masking uniformity, cross-user isolation, and \
    post-compromise offline dictionary bounds for OPAQUE"
  topic := "cryptography"
  sources := [
    { paper := BourdrezKrawczykLewiWood2025,
      theorem := "Sections 1, 5.2.1, 6.2.1, 6.3.2.2, 10.1, 10.9, and 10.11 (Password Hiding, \
        Masking, Client Enumeration, and Salted Offline Resistance)",
      locator := "Sections 1, 5.2.1, 6.2.1, 6.3.2.2, 10.1, 10.9, and 10.11, RFC 9807" },
    { paper := JareckiKrawczykXu2018,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PAKE.OPAQUE.registrationRequestLaw_distrib_eq_of_ne_zero,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.ke1Law_distrib_eq_of_ne_zero,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.maskedResponse_uniform,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.cross_user_compromise_isolation,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaque_postCompromise_offline_dictionary_bound,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaque_postCompromise_offline_recovery_bound
  ]
  scope := "Pre-compromise password hiding of RegistrationRequest and KE1 is unconditional \
    information-theoretic distribution equality derived directly from \
    RFC9497.blind_distrib_eq_of_ne_zero under uniform unit blinds and ephemeral scalars. KE2 \
    masking uniformity holds under a uniform one-time Mask pad; cross-user compromise isolation \
    holds under independent per-user (oprfKey, envelopeNonce) tuples (note RFC 9807 Section 10.9: \
    compromising a shared oprf_seed compromises all derived keys). Post-compromise offline \
    dictionary bounds (Q / |D| and (Q + 1) / |D|) hold against adaptive Q-query probabilistic \
    oracle programs querying offlineVerifyRecord under tag/key injectivity, in an idealized \
    offline-oracle model rather than the computational random-oracle model."

register_result "opaque-unsalted-and-unauthenticated-attacks" where
  title := "Exact advantage-1 pre-computation break of unsalted OPAQUE and active server-key \
    substitution MITM break of unauthenticated OPAQUE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.PAKE.OPAQUE.unsalted_precomputation_recovery_eq_one,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.unsalted_precomputation_distinguishing_adv_eq_one,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.unauthenticated_opaque_mitm_impersonation_eq_one,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.authenticated_opaque_rejects_mitm,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.authenticated_vs_unauthenticated_mitm_gap_eq_one
  ]
  scope := "Library-original concrete attack separations witnessing why both per-user salting \
    and envelope authTag verification are load-bearing in RFC 9807 (Sections 1, 4, 4.1, 10.6, \
    10.11, and 10.12): omitting per-user OPRF key / nonce salting yields a 0-query \
    post-compromise lookup table in offlineOracle with exact recovery probability 1 and \
    distinguishing Game.advantage = 1 across arbitrary users; omitting authTag verification lets \
    an active MITM substitute its own server public key and establish its chosen session key with \
    exact probability 1, whereas authenticated RFC 9807 generateKE3 rejects the identical tampered \
    KE2 with none (exact Game.advantage = 1 separation)."

register_result "opaque-uc-fapake-bridge" where
  title := "Pull-based UC protocol wrapper for RFC 9807 OPAQUE-3DH sharing fapake's party interface"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUCProtocol_polyBounded,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUCOnInput_storePwdFile_reject_of_oprfH1_zero,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUCOnInput_toAPAKEState,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_honest_key_agreement,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_mismatch_aborts_matches_fapake,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_tampered_ke2_aborts,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_unrestricted_net_preserves_uncompromised,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_compromise_isolation_matches_fapake,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_session_outcome_writeOnce,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_deliverKE2_writeOnce,
    Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_deliverKE3_writeOnce
  ]
  scope := "Library-original pull-based static-corruption UC protocol wrapper opaqueUCProtocol \
    for RFC 9807 OPAQUE-3DH sharing fapake's exact (Fin 2, APAKEInput, APAKEOutput Key) party \
    port. Server files store only cryptographic RegistrationRecord and per-user oprfKey (never \
    plaintext passwords), and deliverKE2/deliverKE3 output the actual cryptographically derived \
    OPAQUE-3DH sessionKey (or abort). Proves constant Polynomial.C 0 call budget under \
    deterministic schedule cfg, clean rejection of oprfH1 pw = 0 registrations, ghost party-port \
    commutation under toAPAKEState pwOf, real-key honest agreement paired with fapake's \
    matching-key output shape, exact mismatch/tampering abort agreement with fapake, \
    pre-compromise protection, cross-user compromise isolation, and write-once \
    single-online-attempt session terminalization. Full computational UC realization of fapake \
    in the random-oracle model is future work."
