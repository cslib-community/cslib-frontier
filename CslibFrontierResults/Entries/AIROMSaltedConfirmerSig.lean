/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig

/-!
# Collected results: Salted random-oracle designated-confirmer signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-confirmer-sig-defs" where
  title := "Salted designated-confirmer signature correctness, HVZK, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedConfirmerSig.confirmerSigValid_iff_verifyConverted,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerConvert_sign,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerVerifyConverted_convert_sign,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerVerifyConfirm_proveConfirm,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerVerifyConfirm_proveConfirm_sign,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerVerifyDisavow_proveDisavow,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.confirm_unique_challenge,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.disavow_unique_challenge,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.eval_confirmRealTranscript_eq_sim,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.eval_disavowRealTranscript_eq_sim
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_saltedConfirmerConfirmSoundExp,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_saltedConfirmerDisavowSoundExp,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_saltedConfirmerForgeExp,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_saltedConfirmerInvisRealExp,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_saltedConfirmerInvisIdealExp,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_saltedConfirmerInvisLRExp
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle Chaum / Camenisch-Michels-style \
    designated-confirmer signatures over a finite field F and pairing-equipped F-vector spaces \
    (G0, G1, Gt) with domain-separated salted RO H(a, .msg / .confirm / .disavow) in G0 x F. \
    Covers blinded BLS-style signing (a, r * g0, skS * H_msg(a, m) + r * pkC), selective \
    conversion to ordinary public BLS signatures (sig.masked - skC * sig.ephem), Chaum-Pedersen \
    confirmation and disavowal proofs with Fiat-Shamir salted RO challenges, exact correctness \
    for confirmation/disavowal/conversion, unique bad-challenge lemmas, exact special \
    honest-verifier zero-knowledge for both protocols, and per-experiment query bounds."

register_result "airom-salted-confirmer-sig-bfrom-soundness" where
  title := "Unconditional BF-ROM confirmation and disavowal soundness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerConfirmSound_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerDisavowSound_le
  ]
  review := .recorded
  scope := "Unconditional (P, T)-BF-ROM confirmation and disavowal soundness upper bounds \
    P / |Salt| + (T + 1) / |F| against a malicious confirmer knowing skC, proved via unique \
    bad-challenge cylinder accounting on the unfixed salt's .confirm and .disavow RO slices."

register_result "airom-salted-confirmer-sig-airom-soundness" where
  title := "Unconditional AI-ROM, pure-ROM, and asymptotic confirmation and disavowal soundness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerConfirmSound_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerConfirmSound_le_two,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerConfirmSound_zero_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerDisavowSound_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerDisavowSound_le_two,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerDisavowSound_zero_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.negligible_airom_saltedConfirmerConfirmSound,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.negligible_airom_saltedConfirmerDisavowSound
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedConfirmerSig.succProbability_confirmSoundGuess_eq,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.succProbability_disavowSoundGuess_eq
  ]
  review := .recorded
  scope := "Concrete (S, T)-AI-ROM lifts, junk-free S = 0 pure-ROM bounds (T + 1) / |F|, and \
    sharp Filter.Eventually Negligible confirmation and disavowal soundness lifts requiring only \
    PolynomiallyBounded T, Negligible (S n / |Salt n|), and Negligible (1 / |F n|) (with no \
    2 ^ n <= |Salt n| hypothesis), plus tight 1 / |F| zero-query guessing witnesses and closed \
    T = 1 non-vacuity examples."

register_result "airom-salted-confirmer-sig-bfrom-forge" where
  title := "BF-ROM malicious-confirmer EUF-CMA unforgeability reduction steps"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerForge_zero_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerForge_le_of_cdh_le
  ]
  review := .recorded
  scope := "Adaptive q-signing-query malicious-confirmer EUF-CMA unforgeability in BF-ROM via \
    direct embedding of the unfixed salt's .msg .1 : G0 slice into single-salt \
    SaltedFDH.bfrom_saltedFdh_le. Yields unconditional T = 0 bound P / |Salt| + 1 / |G0| (no \
    co-CDH term or bijectivity hypothesis) and conditional (P, T)-BF-ROM reduction step \
    P / |Salt| + 1 / |G0| + ((q + 1) * T) * eps_cdh. Per #25914, the T >= 1 bound is a \
    conditional reduction step rather than a standalone computational co-CDH security theorem, \
    bounding the proof-built trapdoor-free target game saltedConfirmerForgeCDHGame without an \
    adversary efficiency class or reduction efficiency certificate."

register_result "airom-salted-confirmer-sig-airom-forge" where
  title := "AI-ROM, pure-ROM, and asymptotic malicious-confirmer unforgeability bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerForge_zeroQuery_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerForge_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerForge_le_two_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerForge_zero_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.negligible_airom_saltedConfirmerForge_of_cdh_le
  ]
  review := .recorded
  scope := "Unconditional T = 0 AI-ROM malicious-confirmer unforgeability plus conditional \
    (S, T)-AI-ROM, junk-free S = 0 pure-ROM (1 / |G0| + ((q + 1) * T) * eps_cdh), and sharp \
    Filter.Eventually Negligible reduction steps (requiring no 2 ^ n <= |Salt n| hypothesis). Per \
    #25914, the T >= 1 theorems are conditional reduction steps rather than standalone \
    computational co-CDH security theorems, because hCdh / hCdhBound bounds \
    saltedConfirmerForgeCDHGame directly without an adversary efficiency class or reduction \
    efficiency certificate; moreover, for T >= 2, hCdhBound requires P < |F| (at P >= |G1| with \
    |Salt| >= 2, O can encode dlog tables on an auxiliary salt via .confirm tags)."

register_result "airom-salted-confirmer-sig-bfrom-invis-zero" where
  title := "Unconditional zero-query BF-ROM invisibility and opacity bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerInvisRealIdeal_zero_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerInvisLR_zero_le
  ]
  review := .recorded
  scope := "Unconditional (P, 0)-BF-ROM real-vs-random and left-vs-right invisibility / opacity \
    bounds Adv <= P / |Salt| (factor 1 in both games via exact per-salt indistinguishability on \
    unfixed salts) against adaptive q-signing-query distinguishers without skC."

register_result "airom-salted-confirmer-sig-bfrom-invis-ddh" where
  title := "Conditional BF-ROM DDH invisibility and opacity reduction steps"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerInvisRealIdeal_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerInvisLR_le_of_ddh_le
  ]
  review := .recorded
  scope := "Conditional (P, T)-BF-ROM real-vs-random (Adv <= eps_ddh) and left-vs-right \
    (Adv <= 2 * eps_ddh) invisibility reduction steps against adaptive q-signing-query \
    distinguishers without skC. Per #25914, these are conditional reduction steps rather than \
    standalone computational DDH security theorems, bounding the proof-built trapdoor-free games \
    (saltedConfirmerInvisDDHRealGame, saltedConfirmerInvisDDHRandGame) without an adversary \
    efficiency class or reduction efficiency certificate."

register_result "airom-salted-confirmer-sig-airom-invis" where
  title := "AI-ROM, pure-ROM, and asymptotic invisibility and opacity bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerInvisRealIdeal_zeroQuery_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerInvisLR_zeroQuery_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerInvisRealIdeal_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerInvisRealIdeal_zero_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerInvisLR_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerInvisLR_zero_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.negligible_airom_saltedConfirmerInvisRealIdeal_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.negligible_airom_saltedConfirmerInvisLR_of_ddh_le
  ]
  review := .recorded
  scope := "Unconditional T = 0 AI-ROM real-vs-random and left-vs-right invisibility bounds plus \
    conditional (S, T)-AI-ROM, junk-free S = 0 pure-ROM, and sharp Negligible DDH reduction steps \
    via PolyLift.negligible_of_airom_poly (requiring no |Salt n| lower bound). Per #25914, the \
    T >= 1 DDH theorems are conditional reduction steps rather than standalone computational DDH \
    security theorems, because hDdh / hDdhBound bounds (saltedConfirmerInvisDDHRealGame, \
    saltedConfirmerInvisDDHRandGame) without an adversary efficiency class or reduction efficiency \
    certificate; moreover, for T >= 2, hDdhBound requires P < |F| (at P >= |G0| with |Salt| >= 2, \
    O can encode dlog tables on an auxiliary salt via .confirm tags)."

register_result "airom-salted-confirmer-sig-separation" where
  title := "Unsalted preprocessing attacks and concrete 3-way salted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedConfirmerSig.succProbability_unsaltedConfirmerForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.advantage_unsaltedConfirmerInvisRealIdealAdversary_eq,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.advantage_unsaltedConfirmerInvisLRAdversary_eq,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.salted_vs_unsalted_confirmer_sig_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_unsaltedConfirmerForgeAdversary,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_unsaltedConfirmerInvisRealIdealAdversary,
    Cslib.Crypto.AIROM.SaltedConfirmerSig.isQueryBounded_unsaltedConfirmerInvisLRAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing adversaries storing only (H((), .msg m0)).1 in S advice \
    bits whenever |G0| <= 2 ^ S break unsalted (Salt = Unit) designated-confirmer signatures with \
    exact forgery probability 1 (no injectivity on g1 or pair) and exact real-vs-random and \
    left-vs-right invisibility advantage 1 - 1 / |G0| (for injective k |-> k * g1). Yields the \
    concrete 3-way ZMod 17 separation witness salted_vs_unsalted_confirmer_sig_separation (= 1 \
    and = 16 / 17 unsalted vs < 1 / 4 across all three games with Salt = BitString 14, M = \
    BitString 8, S = 5, q = 1, T = 0)."
