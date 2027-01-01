/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC

/-!
# Collected results: Salted Carter-Wegman-Shoup MAC PRF and EUF-CMA in AI-ROM and BF-ROM
-/

register_result "airom-salted-cwmac-composition" where
  title := "Adaptive UHF-then-RO and AXU-then-RO composition switching bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedCWMAC.advantage_compose_uhf_le,
    Cslib.Crypto.AIROM.SaltedCWMAC.advantage_compose_axu_le
  ]
  review := .recorded
  scope := "Library-original adaptive q-query switching bound between fOut . h_{kh} (with \
    kh <- seed and fOut <- uniformOracle Digest Tag independent) and a uniform random function \
    rf <- uniformOracle M Tag, yielding distinguishing advantage at most q.choose 2 * eps for any \
    eps-almost-universal hash family (seed, h) (advantage_compose_uhf_le) and any eps-AXU / \
    eps-Delta-universal hash family (advantage_compose_axu_le, via \
    IsDeltaUniversalHash.isUniversalHash). Reuses \
    CslibFrontier.Probability.HashFamily.Collisions (IsUniversalHash.toOuterMeasure_not_injOn_le) \
    and CslibFrontier.Languages.Probabilistic.Oracle.Latch. Valid for all q : Nat (including \
    q = 0) and eps : NNReal (including eps = 0)."

register_result "airom-salted-cwmac-prf" where
  title := "BF-ROM and AI-ROM PRF bounds for salted Carter-Wegman-Shoup MAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedCWMAC.bfrom_saltedCwmacPRF_le,
    Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacPRF_le,
    Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacPRF_le_pure,
    Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacPRF_le_sqrt,
    Cslib.Crypto.AIROM.SaltedCWMAC.negligible_airom_saltedCwmacPRF
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedCWMAC.airomGame_zero_eq_bfrom_empty
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive PRF security for the salted \
    Carter-Wegman-Shoup universal-hash-then-RO MAC over a salted random oracle \
    H : Salt x (K + (K x Digest)) -> KH x Tag and a keyed hash family h : KH -> M -> Digest, \
    defined by k_h = (H (a, Sum.inl k)).1 and tag = (H (a, Sum.inr (k, h k_h m))).2. Built on \
    CslibFrontier.Crypto.Models.AIROM.Core, CslibFrontier.Crypto.Models.AIROM.SaltedSlice, \
    CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Planting (toPMF_emptyOracle), and \
    advantage_compose_uhf_le. bfrom_saltedCwmacPRF_le yields the unconditional (P, T)-BF-ROM PRF \
    bound P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 * eps for all P, q, T : Nat, \
    |Salt| >= 1, and eps : NNReal. Lifting through Core yields airom_saltedCwmacPRF_le \
    (requiring 1 <= P and 0 < slack), the balanced square-root bound airom_saltedCwmacPRF_le_sqrt \
    (requiring 0 < slack), and the junk-free S = 0 pure-ROM corollary \
    airom_saltedCwmacPRF_le_pure (no P or slack). negligible_airom_saltedCwmacPRF lifts under the \
    positive sufficient hypotheses PolynomiallyBounded q, PolynomiallyBounded T, \
    Negligible (fun n => (S n : NNReal) / (|Salt n| * |K n|)), \
    Negligible (fun n => (|K n| : NNReal)^(-1)), eventually eps n-universality of h n, \
    Negligible eps, and eventually (A n).IsQueryBounded (T n)."

register_result "airom-salted-cwmac-eufcma" where
  title := "BF-ROM and AI-ROM EUF-CMA bounds for salted Carter-Wegman-Shoup MAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedCWMAC.bfrom_saltedCwmacMac_le,
    Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacMac_le,
    Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacMac_le_two,
    Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacMac_le_pure,
    Cslib.Crypto.AIROM.SaltedCWMAC.negligible_airom_saltedCwmacMac
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive EUF-CMA (equivalently SUF-CMA for \
    deterministic MACs) security for the salted Carter-Wegman-Shoup universal-hash-then-RO MAC \
    via a PRF-to-MAC reduction from bfrom_saltedCwmacPRF_le at PRF query budget q + 1 and the \
    ideal random-function forgery bound 1 / |Tag| via cylinderAcc_blindMacLoop_le. \
    bfrom_saltedCwmacMac_le proves the unconditional (P, T)-BF-ROM EUF-CMA bound \
    P / (|Salt| * |K|) + ((q + 2) * T) / |K| + (q + 1).choose 2 * eps + 1 / |Tag| for all \
    P, q, T : Nat, |Salt| >= 1, and eps : NNReal. Lifting through Core yields \
    airom_saltedCwmacMac_le (requiring 1 <= P and 0 < slack), the multiplicative-factor-2 bound \
    airom_saltedCwmacMac_le_two (requiring 0 < slack and (S + slack) * ((q + 1) * (T + 2)) <= P), \
    and the junk-free S = 0 pure-ROM corollary airom_saltedCwmacMac_le_pure (no P or slack). \
    negligible_airom_saltedCwmacMac lifts under the positive sufficient hypotheses \
    PolynomiallyBounded q, PolynomiallyBounded T, \
    Negligible (fun n => (S n : NNReal) / (|Salt n| * |K n|)), \
    Negligible (fun n => (|K n| : NNReal)^(-1)), Negligible (fun n => (|Tag n| : NNReal)^(-1)), \
    eventually eps n-universality of h n, Negligible eps, and \
    eventually (A n).IsQueryBounded (T n)."

register_result "airom-salted-cwmac-separation" where
  title := "AI-ROM preprocessing separation between salted and unsalted Carter-Wegman-Shoup MAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedCWMAC.advantage_unsaltedCwmacPrfAdversary_ge,
    Cslib.Crypto.AIROM.SaltedCWMAC.succProbability_unsaltedCwmacMacAdversary_ge,
    Cslib.Crypto.AIROM.SaltedCWMAC.isDeltaUniversalHash_cwmacAxuHash,
    Cslib.Crypto.AIROM.SaltedCWMAC.salted_vs_unsalted_cwmac_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedCWMAC.isQueryBounded_unsaltedCwmacPrfAdversary,
    Cslib.Crypto.AIROM.SaltedCWMAC.isQueryBounded_unsaltedCwmacMacAdversary
  ]
  review := .recorded
  scope := "Library-original preprocessing attack and concrete AI-ROM separation showing that \
    salting is necessary for Carter-Wegman-Shoup MAC. Whenever |Tag -> Tag| <= 2 ^ S and m0 != m1, \
    zero-RO-query table-lookup preprocessing adversaries (q = 2 for PRF, q = 1 for EUF-CMA) break \
    unsalted (Salt = Unit) MAC with PRF advantage at least \
    (|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|) - 1 / |Tag| and EUF-CMA forgery probability at \
    least (|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|). Instantiating with the 1 / 37-AXU family \
    cwmacAxuHash (k * coeffPolyHash k x over ZMod 37), K = Tag = BitString 5, S = 160, and T = 0 \
    yields salted_vs_unsalted_cwmac_separation: unsalted PRF advantage >= 1 / 2 and EUF-CMA \
    forgery probability >= 1 / 2, versus < 1 / 4 for both games with Salt = BitString 32. Closed \
    non-vacuity examples also verify T = 1 bounds strictly below 1 (BF-ROM, AI-ROM, and S = 0 \
    pure-ROM) and asymptotic Negligible instantiation with multiplyShift."
