/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomnessBinary
import CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomness.ThresholdEntropy
import CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomness.TwoPartyTightness

/-! # Collected results on threshold secret sharing with nonextractable randomness -/

open Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness

register_result "aggarwal-imperfect-randomness-two-out-of-two-statistical" where
  title := "Statistical separation for two-out-of-two sharing"
  topic := "cryptography"
  sources := [
    { paper := Aggarwal2026STOC, theorem := "Theorem 1.1, statistical clauses",
      locator := "STOC 2027 submission 886, PDF p. 2 and Section 3" }
  ]
  theorems := [binary_string_separation]
  corollaries := [binary_padded_extraction_tight]
  scope := "The existential literal-bit scheme has flat sources, perfect correctness and privacy, \
    and the 1/6 extraction lower bound for every positive output length. The corollary establishes \
    one-bit attainment on PaddedKey, before transport to the literal-bit alphabet. The constant \
    field-operation bound remains open in \
    https://github.com/cslib-community/cslib-frontier/issues/2524."
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent rev-subcoord-14847-r1 checked the November 3 release PDF of \
    STOC 2027 submission 886 (automated agent review, not human review), including \
    the statistical existence claim and the \
    padded-key attainment at \
    https://github.com/cslib-community/cslib-frontier/pull/14847#issuecomment-7641779412. \
    The paper tags the unsupported central copy in Section 3.2. Lean uses ordinary central shares \
    on that branch."

register_result "aggarwal-imperfect-randomness-two-out-of-n" where
  title := "Two-out-of-n sharing despite non-extractable randomness"
  topic := "cryptography"
  sources := [
    { paper := Aggarwal2026STOC, theorem := "Theorem 4.1",
      locator := "STOC 2027 submission 886, Section 4, PDF pp. 8–9" }
  ]
  theorems := [TwoOutOfN.binary_theorem4_1, TwoOutOfN.authorized_correctness,
    TwoOutOfN.unauthorized_privacy]
  scope := "Existence of a literal-bit message and share scheme with the alphabet, support, \
    min-entropy and sharp extraction bounds of Theorem 4.1. The accompanying correctness and \
    joint privacy theorems concern the concrete field-share maps of equation (5) and the uniform \
    sources of equation (6)."
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent rev-subcoord-14847-r1 checked the November 3 release PDF of \
    STOC 2027 submission 886 (automated agent review, not human review), including \
    the existential guarantees and the \
    corresponding concrete correctness and privacy statements at \
    https://github.com/cslib-community/cslib-frontier/pull/14847#issuecomment-7641779412."

register_result "aggarwal-imperfect-randomness-all-out-of-r" where
  title := "All-out-of-r sharing despite non-extractable randomness"
  topic := "cryptography"
  sources := [
    { paper := Aggarwal2026STOC, theorem := "Theorem 5.1",
      locator := "STOC 2027 submission 886, Section 5, PDF p. 11" }
  ]
  theorems := [AllOutOfR.binary_separation, AllOutOfR.reconstruct_shares,
    AllOutOfR.coalition_privacy]
  scope := "Existence of a literal-bit message and share scheme with the alphabet, support, \
    min-entropy and sharp extraction bounds of Theorem 5.1. The accompanying reconstruction and \
    proper-coalition privacy theorems concern the concrete field-share maps of equation (7) and \
    the uniform sources of equation (8)."
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent rev-subcoord-14847-r1 checked the November 3 release PDF of \
    STOC 2027 submission 886 (automated agent review, not human review), including \
    the existential guarantees and the \
    corresponding concrete correctness and privacy statements at \
    https://github.com/cslib-community/cslib-frontier/pull/14847#issuecomment-7641779412."

register_result "aggarwal-imperfect-randomness-threshold-entropy" where
  title := "Key-relative min-entropy in threshold sharing"
  topic := "cryptography"
  sources := [
    { paper := Aggarwal2026STOC, theorem := "Theorem 1.2",
      locator := "STOC 2027 submission 886, PDF p. 3, min-entropy clause" }
  ]
  theorems := [TwoOutOfN.minEntropy_key_relative, AllOutOfR.minEntropy_key_relative]
  scope := "The min-entropy clause for the two threshold families on their actual unpadded keys. \
    The correctness, privacy and extraction clauses are given by the separate Theorem 4.1 and \
    Theorem 5.1 endpoints."
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent rev-subcoord-14847-r1 checked the November 3 release PDF of \
    STOC 2027 submission 886 (automated agent review, not human review), including \
    the key-relative entropy clause at \
    https://github.com/cslib-community/cslib-frontier/pull/14847#issuecomment-7641779412."
