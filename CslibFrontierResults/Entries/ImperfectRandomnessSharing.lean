/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomness.ThresholdEntropy

/-! # Collected results on threshold secret sharing with nonextractable randomness -/

open Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness

register_result "aggarwal-imperfect-randomness-two-out-of-n" where
  title := "Two-out-of-n sharing despite non-extractable randomness"
  topic := "cryptography"
  sources := [
    { paper := Aggarwal2026STOC, theorem := "Theorem 4.1",
      locator := "STOC 2027 submission 886, Section 4, PDF pp. 8–9" }
  ]
  theorems := [TwoOutOfN.binary_theorem4_1]
  scope := "Two or more parties with a field of cardinality 2^b exceeding the party count. \
    The same scheme gives correctness for every key and joint privacy for every unauthorized \
    coalition. The exact support bounds, min-entropy and sharp extraction error concern the \
    uniform sources used by that scheme."
  reviewNote := "Original submission PDF checked in the independent source review at \
    https://github.com/cslib-community/cslib-frontier/pull/2525#issuecomment-7621528131. \
    Independent review of the revised AccessScheme statement remains pending."

register_result "aggarwal-imperfect-randomness-all-out-of-r" where
  title := "All-out-of-r sharing despite non-extractable randomness"
  topic := "cryptography"
  sources := [
    { paper := Aggarwal2026STOC, theorem := "Theorem 5.1",
      locator := "STOC 2027 submission 886, Section 5, PDF p. 11" }
  ]
  theorems := [AllOutOfR.binary_separation]
  scope := "At least two parties and at least as many message bits. The literal-bit scheme \
    reconstructs for every key and hides the message from every proper coalition on each allowed \
    uniform source. The extraction bound covers every positive output length and is attained \
    for one bit."
  reviewNote := "Original submission PDF checked in the independent source review at \
    https://github.com/cslib-community/cslib-frontier/pull/2525#issuecomment-7621528131. \
    Independent review of the revised AccessScheme statement remains pending."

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
  reviewNote := "Original submission PDF checked in the independent source review at \
    https://github.com/cslib-community/cslib-frontier/pull/2525#issuecomment-7621528131."
