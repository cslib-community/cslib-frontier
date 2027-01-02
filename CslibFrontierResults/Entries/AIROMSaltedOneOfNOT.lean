/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.SqDH
import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Extractor
import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.CoreBound
import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Security
import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Separation

/-!
# Collected results: Salted random-oracle 1-out-of-n OT in BF-ROM and AI-ROM
-/

register_result "airom-salted-one-of-n-ot-defs" where
  title := "Salted 1-out-of-n OT correctness, exact receiver privacy, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTSenderKey_receiverMsg,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTSenderKey_sub,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTDecrypt_encrypt,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOT_receiver_privacy_of_mem_span,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOT_receiver_privacy,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOT_receiver_privacy_adv
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedOneOfNOTRealExp,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedOneOfNOTRandExp,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedOneOfNOTLRExp,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedOneOfNOTTwoIndexExp,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedSqDHExperiment,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedCDHExperiment
  ]
  review := .recorded
  scope := "Library-original formalization of Naor-Pinkas / Chou-Orlandi-style salted \
    random-oracle 1-out-of-n OT over an additive ZMod q-module (G, g) with receiver choice \
    c : Fin n and RO domain Salt x G x G x Fin n x G. Proves exact decryption correctness for \
    every choice c (oneOfNOTDecrypt_encrypt), exact information-theoretic receiver privacy \
    against unbounded malicious senders (for every pk in the span of g, and for all pk : G when \
    k |-> k smul g is surjective), algebraic Square-DH difference identity \
    (oneOfNOTSenderKey_sub), and query bounds for all multi-message hiding, two-index extraction, \
    Square-DH, and CDH experiments."

register_result "airom-salted-one-of-n-ot-sqdh" where
  title := "Conditional two-index extraction and Square-DH to CDH reduction steps in BF-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_saltedOneOfNOTTwoIndex_of_sqdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_saltedOneOfNOTTwoIndex_of_sqdh_le_of_prime,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTTwoIndex_of_sqdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.sq_succProbability_saltedSqDH_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.succProbability_saltedSqDH_of_cdh_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_twoIndexToSqDH,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedSqDHToCDH,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.isUnit_sub_of_prime,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.prob_const_zero_sqdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.prob_const_zero_cdh_le
  ]
  review := .recorded
  scope := "Intermediate reduction steps (not standalone computational security theorems, #25914): \
    exact zero-loss, query-preserving reduction twoIndexToSqDH from malicious-receiver two-index \
    extraction to salted Square-DH whenever distinct indices have unit difference in ZMod q (in \
    particular prime q with n <= q), plus quantitative polarization reduction saltedSqDHToCDH \
    proving succProbability(Square-DH)^2 <= eps given CDH <= eps over every prime q (both q = 2 \
    and odd primes) against every bit-fixing oracle O, with no adversary efficiency class or \
    reduction efficiency certificate."

register_result "airom-salted-one-of-n-ot-security" where
  title := "Conditional BF-ROM multi-message hiding steps for salted 1-out-of-n OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_saltedOneOfNOTRealRand_of_sqdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_saltedOneOfNOTLR_of_sqdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_saltedOneOfNOTRealRand_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_saltedOneOfNOTLR_of_cdh_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_oneOfNOTToSqDH
  ]
  review := .recorded
  scope := "Intermediate reduction steps (not standalone computational security theorems, #25914): \
    concrete (P, T)-BF-ROM multi-message hiding bounds via the (2 * T + 1)-query Square-DH \
    extractor oneOfNOTToSqDH (sampling receiver randomness internally and picking a uniform \
    logged query across 2 * T slots). Splits fixed challenge coordinates before the left-vs-right \
    triangle inequality so both IND$-CPA (except c) and IND-CPA (agreeing at c) charge \
    (n - 1) * P / (|Salt| * q^2) once, plus 2 * T respectively 4 * T times eps (or sqrt eps for \
    CDH via saltedSqDHToCDH), assuming explicit bounds on saltedOneOfNOTExtractSqDHExp / \
    saltedOneOfNOTExtractCDHExp with no adversary efficiency class or reduction efficiency \
    certificate."

register_result "airom-salted-one-of-n-ot-bounds" where
  title := "AI-ROM intermediate reduction steps, S = 0 corollaries, and sharp Negligible lifts"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTRealRand_of_sqdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTLR_of_sqdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTRealRand_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTLR_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTRealRand_zero_of_sqdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTLR_zero_of_sqdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTTwoIndex_zero_of_sqdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.negligible_airom_saltedOneOfNOTRealRand_of_sqdh_le,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.negligible_airom_saltedOneOfNOTLR_of_sqdh_le
  ]
  review := .recorded
  scope := "Intermediate reduction steps (not standalone computational security theorems, #25914): \
    lifts bfrom_saltedOneOfNOTRealRand_of_sqdh_le and bfrom_saltedOneOfNOTLR_of_sqdh_le through \
    airom_to_bfrom_distinguish_of_le assuming bounds directly on the proof-built \
    saltedOneOfNOTExtractSqDHExp / saltedOneOfNOTExtractCDHExp for a computationally unbounded \
    AIROMAdversary without an adversary efficiency class or reduction efficiency certificate. \
    Includes junk-free S = 0 pure-ROM corollaries (no P or slack) and sharp Filter.Eventually \
    Negligible lifts via PolyLift.negligible_of_airom_poly without any 2^lam <= |Salt lam| \
    hypothesis. Standalone computational Square-DH / CDH security remains open."

register_result "airom-salted-one-of-n-ot-separation" where
  title := "Unsalted preprocessing attack and salted separation for 1-out-of-n OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedOneOfNOT.advantage_unsaltedOneOfNOTTableAdversary_realRand_eq,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.advantage_unsaltedOneOfNOTTableAdversary_lr_eq,
    Cslib.Crypto.AIROM.SaltedOneOfNOT.salted_vs_unsalted_oneOfNOT_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_unsaltedOneOfNOTTableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing distinguisher unsaltedOneOfNOTTableAdversary against \
    unsalted (Salt = Unit) 1-out-of-n OT using S >= |G| * |G| advice bits (no injectivity needed \
    on k |-> k smul g), achieving exact advantage 1 / 2 (IND$-CPA except c) and 1 (IND-CPA). \
    Yields salted_vs_unsalted_oneOfNOT_separation at q = 3, G = ZMod 3, g = 1, n = 2, c = 0, \
    i0 = 1, mLen = 1, S = 9, T = 0 (1 / 2 and 1 unsalted vs < 1 / 4 against Salt = BitString 12). \
    Also contains closed T = 1 non-vacuity witnesses and closed winning witnesses for every \
    public security game."
