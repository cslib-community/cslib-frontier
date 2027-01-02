/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST

/-!
# Collected results: Salted random-oracle FROST threshold Schnorr signatures (checkpoint)
-/

register_result "airom-salted-frost-defs" where
  title := "Salted FROST correctness, share soundness, robustness, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFROST.verifyShare_partialSign,
    Cslib.Crypto.AIROM.SaltedFROST.verifyShare_iff_eq_partialSign,
    Cslib.Crypto.AIROM.SaltedFROST.recoverShare_of_verifyShare_two,
    Cslib.Crypto.AIROM.SaltedFROST.verify_aggregate_of_verifyShare,
    Cslib.Crypto.AIROM.SaltedFROST.verify_aggregate_iff_verifyShare_of_others,
    Cslib.Crypto.AIROM.SaltedFROST.verify_aggregate_shamir,
    Cslib.Crypto.AIROM.SaltedFROST.verify_aggregate_coalition_indep
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedFROST.isQueryBounded_frostExp,
    Cslib.Crypto.AIROM.SaltedFROST.isQueryBounded_frostKoaExp
  ]
  review := .recorded
  scope := "Library-original formalization of Komlo-Goldberg salted random-oracle t-out-of-n \
    threshold Schnorr (FROST) over an additive F-module (G, g) with Shamir-shared signing key \
    (quorum size t = params.threshold + 1, static corrupt coalition I with I.card <= \
    params.threshold), salted binding factor H_rho(a, (i, m, B)), and salted signature challenge \
    H_sig(a, (pk, R, m)). Covers share verification completeness and uniqueness (g != 0), \
    share extraction from reused effective nonces, unconditional robustness for arbitrary Feldman \
    commitments, single-fault identifiable abort, exact coalition-independent verification \
    correctness, adaptive q-signing-query EUF-CMA and key-only EUF-KOA experiments/games, and \
    query bounds ((q + 1) * T + q * (|Party| + 1) + 1 and T + 1)."

register_result "airom-salted-frost-zero-query" where
  title := "Unconditional zero-query (T = 0) BF-ROM bounds for salted FROST"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFROST.bfrom_frost_zero_le,
    Cslib.Crypto.AIROM.SaltedFROST.bfrom_frostKoa_zero_le
  ]
  review := .recorded
  scope := "Unconditional (P, 0)-BF-ROM adaptive EUF-CMA and key-only EUF-KOA bounds \
    P / |Salt| + 1 / |F| for salted FROST over any additive F-module (G, g) with g != 0, with \
    zero discrete-log assumption, via good-salt decoupling and cylinder-mass induction."
