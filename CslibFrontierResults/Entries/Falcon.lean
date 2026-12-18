/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.Falcon.VerificationFrontend

/-!
# Collected results: Falcon v1.2 byte-encoded verification frontend and public-key decoding
-/

register_result "falcon-v12-encoded-verification" where
  title := "Falcon v1.2 byte-encoded verification frontend decodes canonical public keys and \
    characterizes acceptance"
  topic := "cryptography"
  sources := [
    { paper := Falcon2020,
      theorem := unverified,
      locator := "Sections 3.7, 3.10 and 3.11" }
  ]
  theorems := [
    Cslib.Crypto.Falcon.verifyNistWithEncodedKey_eq_true_iff,
    Cslib.Crypto.Falcon.decodePublicKey_spec
  ]
  scope := "Byte-level verification frontend for the NIST Round 3 Falcon v1.2 submission \
    (parameterized by an external SHAKE-256 prefix function xof applied to salt ++ message; does \
    not claim agreement with still-developing Draft FIPS 206 / FN-DSA). decodePublicKey_spec \
    establishes canonical public-key format (q = 12289, exact length 1 + ⌈14n / 8⌉, header byte \
    ℓ ∈ [1, 10] with 2 ^ ℓ = n, and big-endian 14-bit modq_decode payload); \
    verifyNistWithEncodedKey_eq_true_iff characterizes acceptance as canonical public-key \
    decoding followed by algebraic verification verifyNistWithXof. Companion tests check the \
    897-byte public key from falcon512-KAT.rsp (count = 0)."
