/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPRF

/-!
# Collected results: AI-ROM and BF-ROM salted keyed PRF bounds and unsalted separation
-/

section
open Cslib.Crypto.AIROM

register_result "airom-salted-prf-bounds" where
  title := "BF-ROM and AI-ROM distinguishing bounds for keyed salted random-oracle PRFs and \
    unsalted fixed-advice separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    bfrom_saltedPRF_le,
    airom_saltedPRF_le,
    negligible_airom_saltedPRF,
    negligible_airom_saltedPRF_zeroRO,
    advantage_unsaltedTableAdversary_ge,
    unsalted_salted_prf_separation
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) over finite types \
    Salt, Key, X, R using the bit-fixing presampling engine in \
    CslibFrontier.Crypto.Models.AIROM.Core. Models a salted keyed random-oracle PRF \
    saltedPRFEval H a k x = H (a, k, x) against an adaptive (Q + 1)-round distinguisher B \
    receiving the public salt a and query-reply transcript hist : List (X x R) and returning \
    X + Bool (up to Q PRF queries plus a final decision round), with deterministic offline \
    preprocessing A.preprocess : ((Salt x Key x X) -> R) -> BitString S and per-round online \
    random-oracle query bound T. Covers: (1) unconditional (P, T)-BF-ROM bound \
    P / (|Salt| * |Key|) + ((Q + 1) * T) / |Key| (bfrom_saltedPRF_le); (2) unconditional \
    (S, T)-AI-ROM presampling lift via airom_to_bfrom_distinguish_of_le (airom_saltedPRF_le); \
    (3) asymptotic Negligible PRF security for polynomially bounded (S, T, Q) whenever \
    2^n <= |Key n| (negligible_airom_saltedPRF), and for zero-RO-query adversaries (T = 0) \
    whenever 2^n <= |Salt n| * |Key n| even if |Key n| is small \
    (negligible_airom_saltedPRF_zeroRO); \
    and (4) an unsalted (Salt = Unit) fixed-advice table attack achieving advantage at least \
    1 - |Key| / |R| when |Key -> R| <= 2^S (advantage_unsaltedTableAdversary_ge), separated \
    concretely at (Key, X, R, S, T, Q) = (BitString 2, Unit, BitString 4, 16, 0, 1) where \
    unsalted has advantage >= 3/4 while salted (Salt = BitString 16) has advantage < 1/8 \
    (unsalted_salted_prf_separation)."

end
