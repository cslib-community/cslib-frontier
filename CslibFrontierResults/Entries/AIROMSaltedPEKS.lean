/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.FalsePositive
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.HitReduction
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Separation
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.TargetGame
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.ZeroQuery

/-!
# Collected results: Salted random-oracle BDOP04 PEKS in AI-ROM and BF-ROM
-/

register_result "airom-salted-peks-defs" where
  title := "Salted BDOP04 PEKS correctness, adaptive CKA games, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPEKS.peksTest_peksEnc_eq_true,
    Cslib.Crypto.AIROM.SaltedPEKS.peksTest_peksEnc_iff
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPEKS.isQueryBounded_saltedPEKSRealSelExp,
    Cslib.Crypto.AIROM.SaltedPEKS.isQueryBounded_saltedPEKSIdealForbidExp,
    Cslib.Crypto.AIROM.SaltedPEKS.isQueryBounded_saltedPEKSRealExp,
    Cslib.Crypto.AIROM.SaltedPEKS.isQueryBounded_saltedPEKSIdealExp,
    Cslib.Crypto.AIROM.SaltedPEKS.isQueryBounded_saltedPEKSLRExp,
    Cslib.Crypto.AIROM.SaltedPEKS.isQueryBounded_saltedPEKSHitExp
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle BDOP04 Public-Key Encryption \
    with Keyword Search over an abstract bilinear pairing pair : G1 ->_F G1 ->_F Gt with \
    domain-separated salted oracles H1(a, w) and H2(a, t), proving exact matching-keyword \
    correctness (peksTest_peksEnc_eq_true), exact search predicate characterization \
    (peksTest_peksEnc_iff), adaptive q-trapdoor-query IND$-CKA / left-vs-right IND-CKA / \
    pairing-hitting experiments and AI-ROM games, and per-experiment query bounds \
    ((q + 2) * (T + 1))."

register_result "airom-salted-peks-false-positive" where
  title := "Exact non-matching keyword false-positive probability for salted BDOP04 PEKS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPEKS.prob_peksTest_peksEnc_ne_eq,
    Cslib.Crypto.AIROM.SaltedPEKS.prob_peksTest_peksEnc_ne_le
  ]
  review := .recorded
  scope := "Exact non-matching keyword false-positive characterization under a uniform random \
    oracle for distinct keywords w1 != w2 and injective x |-> pair x g: \
    Pr[peksTest = true] = 1 / |G1| + (1 - 1 / |G1|) * (1 / |Tag|) <= 1 / |G1| + 1 / |Tag|."

register_result "airom-salted-peks-reduction" where
  title := "Concrete BF-ROM BDOP04 PEKS reductions to a trapdoor-free BDH target game"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSRealSel_le,
    Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSRealIdeal_le,
    Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSLR_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSRealIdeal_zero_queries_le,
    Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSLR_zero_queries_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM reductions for adaptive q-trapdoor-query IND$-CKA and \
    left-vs-right IND-CKA of salted BDOP04 PEKS to the trapdoor-free BDH target game \
    saltedPEKSBDHGame (receiving only (sk * g, r * g, y) and never sk or r): \
    P / |Salt| + ((q + 2) * T + 1) * ((q + 2) * T) * Pr[saltedPEKSBDHGame] (IND$-CKA) and \
    P / |Salt| + 2 * ((q + 2) * T + 1) * ((q + 2) * T) * Pr[saltedPEKSBDHGame] (IND-CKA, \
    charging P / |Salt| once by splitting fixed salts before the triangle inequality). Also \
    includes unconditional T = 0 bounds <= P / |Salt| requiring no bijectivity assumption."

register_result "airom-salted-peks-bounds" where
  title := "Concrete AI-ROM, pure-ROM, and asymptotic Negligible lifts for salted BDOP04 PEKS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPEKS.airom_saltedPEKSRealIdeal_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedPEKS.airom_saltedPEKSLR_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedPEKS.negligible_airom_saltedPEKSRealIdeal_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedPEKS.negligible_airom_saltedPEKSLR_of_bdh_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPEKS.airom_saltedPEKSRealIdeal_zero_queries_le,
    Cslib.Crypto.AIROM.SaltedPEKS.airom_saltedPEKSLR_zero_queries_le,
    Cslib.Crypto.AIROM.SaltedPEKS.airom_saltedPEKSRealIdeal_zero_advice_le_of_bdh_le,
    Cslib.Crypto.AIROM.SaltedPEKS.airom_saltedPEKSLR_zero_advice_le_of_bdh_le
  ]
  review := .recorded
  scope := "Intermediate (S, T)-AI-ROM reduction steps (for every 1 <= P and 0 < slack), \
    junk-free S = 0 pure-ROM corollaries, and sharp Filter.Eventually Negligible lifts at the \
    single balanced presampling budget saltedPEKSBalancedBudget. Honest scope disclosure \
    (tracking issue #25914): these are intermediate reduction steps rather than standalone \
    computational security theorems, since hBdh directly bounds the proof-built target game \
    saltedPEKSBDHGame for computationally unbounded AIROMAdversary without an adversary \
    efficiency class or reduction efficiency certificate. Closed T = 1 concrete, pure-ROM, \
    asymptotic, and positive-success game witnesses are verified in Bounds.lean."

register_result "airom-salted-peks-separation" where
  title := "Unsalted BDOP04 PEKS preprocessing break and concrete salted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPEKS.advantage_unsaltedPEKSTableAdversary_realIdeal_eq,
    Cslib.Crypto.AIROM.SaltedPEKS.advantage_unsaltedPEKSTableAdversary_lr_eq,
    Cslib.Crypto.AIROM.SaltedPEKS.salted_vs_unsalted_peks_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPEKS.isQueryBounded_unsaltedPEKSTableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing break against unsalted (Salt = Unit) BDOP04 PEKS using \
    |G1| * 2 ^ |Gt| <= 2 ^ S advice bits (encoded via fintypeEncodingOfCardLe, requiring no \
    injectivity of k |-> k * g), achieving exact advantage 1 / 2 (IND$-CKA) and \
    (1 - 1 / |G1|) / 2 (left-vs-right IND-CKA for injective x |-> pair x g), yielding the \
    concrete separation witness salted_vs_unsalted_peks_separation on ZMod 3, W = Bool, \
    Tag = BitString 1, S = 5, q = 1, T = 0, Salt = Unit vs Salt = BitString 16 (1 / 2 and \
    1 / 3 unsalted versus < 1 / 4 salted in both games)."
