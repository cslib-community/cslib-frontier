/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedVRF

/-!
# Collected results: Salted random-oracle unique-output VRF in AI-ROM and BF-ROM
-/

register_result "airom-salted-vrf-pseudorandomness" where
  title := "BF-ROM and AI-ROM adaptive pseudorandomness of a salted random-oracle unique-output VRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedVrf_le,
    Cslib.Crypto.AIROM.airom_saltedVrf_le,
    Cslib.Crypto.AIROM.airom_saltedVrf_le_sqrt,
    Cslib.Crypto.AIROM.negligible_airom_saltedVrf
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedVrfVerify_eval,
    Cslib.Crypto.AIROM.saltedVrfVerify_unique
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive q-query pseudorandomness for a salted \
    random-oracle unique-output VRF H(a, k, (x, prove k x)) over an abstract deterministic \
    unique-proof structure (pk, prove, verify) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedVRF.{Defs,Security}. Completeness \
    (saltedVrfVerify_eval) and strong uniqueness (saltedVrfVerify_unique) follow from the \
    underlying proof uniqueness. Using slice-planting and key-hit flagging from \
    CslibFrontier.Crypto.Models.AIROM.SaltedSlice together with an exact blind cylinder-acceptance \
    coupling between real and ideal fresh challenges, bfrom_saltedVrf_le proves the (P, T)-BF-ROM \
    advantage bound 2 * P / (|Salt| * |K|) + 2 * (q + 2) * T / |K| valid at all boundaries \
    P = 0, q = 0, T = 0. Lifting via airom_to_bfrom_distinguish_of_le yields the linear AI-ROM \
    bound airom_saltedVrf_le, the balanced square-root bound airom_saltedVrf_le_sqrt, and the \
    asymptotic corollary negligible_airom_saltedVrf requiring only PolynomiallyBounded q, \
    PolynomiallyBounded T, eventually 2 ^ n <= |K n|, and Negligible (S n / (|Salt n| * |K n|))."

register_result "airom-salted-vrf-separation" where
  title := "Salted vs. unsalted AI-ROM separation for random-oracle unique-output VRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedVrfTableAdversary_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_vrf_separation
  ]
  review := .recorded
  scope := "Library-original separation in CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Separation. \
    The zero-RO-query, one-evaluation-query preprocessing adversary unsaltedVrfTableAdversary \
    stores a lookup table mapping H((), k, (x0, prove k x0)) to H((), k, (x1, prove k x1)) and \
    breaks the unsalted Salt = Unit VRF whenever x0 != x1 and |Out -> Out| <= 2 ^ S with \
    advantage at least (|Out| / |K|) * (1 - (1 - 1 / |Out|) ^ |K|) - 1 / |Out| \
    (advantage_unsaltedVrfTableAdversary_ge). Instantiating at K = Out = BitString 3, X = Bool, \
    PK = Proof = Unit, S = 24, q = 1, T = 0 yields salted_vs_unsalted_vrf_separation (>= 1/2 \
    unsalted vs < 1/4 salted with Salt = BitString 30)."
