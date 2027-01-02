/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS

/-!
# Collected results: Salted random-oracle Blind BLS signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-blind-bls-correctness" where
  title := "Salted Blind BLS correctness, uniqueness, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsUnblind_sign_blind,
    Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsVerify_unblind_sign,
    Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsVerify_iff_eq_smul
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBlindBLS.isQueryBounded_blindBlsExp,
    Cslib.Crypto.AIROM.SaltedBlindBLS.isQueryBounded_blindBlsOmCdhLoop,
    Cslib.Crypto.AIROM.SaltedBlindBLS.succProbability_blindBlsOmCdhGame_const,
    Cslib.Crypto.AIROM.SaltedBlindBLS.succProbability_blindBlsCdhGame_const
  ]
  review := .recorded
  scope := "Library-original formalization of Boldyreva-style pairing-based salted random-oracle \
    Blind BLS signatures over a finite field F, bilinear pairing pair : G0 ->_l[F] G1 ->_l[F] Gt, \
    generators g0 : G0 and g1 : G1, blinding factor r : F, and salted hash H(a, m) in G0. \
    Covers blinding (H(a, m) + r * g0), blind signing (sk * y), unblinding (s' - r * pk0), \
    pairing verification (reusing Threshold.BLS.verifySig), exact correctness, signature \
    uniqueness, experiment query bounds ((q + 1) * (T + 1) and (rem + 1) * T + rem), and exact \
    1 / |G0| constant-adversary sanity checks for the trapdoor-free One-More CDH and CDH target \
    games."

register_result "airom-salted-blind-bls-blindness" where
  title := "Exact information-theoretic blindness for salted Blind BLS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindBLS.eval_blindBlsView_eq_uniform,
    Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsBlindnessGame_false_eq_true,
    Cslib.Crypto.AIROM.SaltedBlindBLS.advantage_blindBlsBlindnessGame_eq_zero
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsVerify_unblind_iff,
    Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsUnblind_eq_of_pair_eq,
    Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsUnblind_eq_smul_of_pair_eq,
    Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsBlindnessGame_honest_eq_pure_true
  ]
  review := .recorded
  scope := "Exact information-theoretic blindness against unbounded malicious stateful signers for \
    any pairing-consistent key pair pair pk0 g1 = pair g0 pk1 (no secret key assumed) and \
    surjective scalar map k |-> k * g0: the single-session view is exactly uniform on G0, accepted \
    malicious signer responses unblind to the unique valid signature, and two-session blindness \
    has exact distinguishing advantage 0. Includes an honest-signer non-vacuity witness \
    outputting true with exact probability 1."

register_result "airom-salted-blind-bls-zero-query" where
  title := "Unconditional zero-RO-query BF-ROM bound for salted Blind BLS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindBLS.bfrom_blindBls_zero_le
  ]
  review := .recorded
  scope := "Unconditional (P, 0)-BF-ROM bound P / |Salt| + 1 / |G0| for adaptive \
    q-blind-signing-query salted Blind BLS forgers making zero random-oracle queries per round, \
    valid for all P, q, and |Salt| under [Nonempty Salt] and the non-degeneracy hypothesis \
    Function.Injective (fun sigma => pair sigma g1), with no One-More CDH or CDH term."

register_result "airom-salted-blind-bls-bfrom-reduction" where
  title := "BF-ROM one-more unforgeability reductions for salted Blind BLS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindBLS.bfrom_blindBls_le,
    Cslib.Crypto.AIROM.SaltedBlindBLS.bfrom_blindBls_zero_sign_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBlindBLS.bfrom_blindBls_le_of_omCdh_le,
    Cslib.Crypto.AIROM.SaltedBlindBLS.bfrom_blindBls_zero_sign_le_of_cdh_le
  ]
  review := .recorded
  scope := "Concrete BF-ROM reductions: (1) zero-loss bridge into \
    SaltedBlindSig.bfrom_blindSig_le_of_cti_le valid for all P, q, and |Salt| (with no query bound \
    T or IsQueryBounded hypothesis), giving P / |Salt| + Pr[blindBlsOmCdhGame] against the \
    trapdoor-free One-More CDH target game; and (2) q = 0 zero-loss bridge into \
    SaltedFDH.bfrom_saltedFdh_le valid for all P, T, and |Salt| under a surjective scalar map \
    k |-> k * g0, giving P / |Salt| + 1 / |G0| + T * Pr[blindBlsCdhGame] against the \
    trapdoor-free single-target CDH game. Explicit reduction adapters remain private, and \
    exported theorems bound the target games directly (conditional computational steps under \
    #25914; no adversary efficiency class or reduction efficiency certificate)."

register_result "airom-salted-blind-bls-airom-bounds" where
  title := "AI-ROM presampling reduction steps, pure-ROM bounds, and Negligible lifts for Blind BLS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindBLS.airom_blindBls_le_of_omCdh_le,
    Cslib.Crypto.AIROM.SaltedBlindBLS.airom_blindBls_le_two_of_omCdh_le,
    Cslib.Crypto.AIROM.SaltedBlindBLS.rom_blindBls_le_of_omCdh_le,
    Cslib.Crypto.AIROM.SaltedBlindBLS.airom_blindBls_zero_sign_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedBlindBLS.airom_blindBls_zero_sign_le_two_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedBlindBLS.rom_blindBls_zero_sign_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedBlindBLS.airom_blindBls_zero_ro_le,
    Cslib.Crypto.AIROM.SaltedBlindBLS.airom_blindBls_zero_ro_le_two,
    Cslib.Crypto.AIROM.SaltedBlindBLS.negligible_airom_blindBls_of_omCdh_le,
    Cslib.Crypto.AIROM.SaltedBlindBLS.negligible_airom_blindBls_zero_sign_of_cdh_le
  ]
  review := .recorded
  scope := "Conditional intermediate reduction steps under #25914 (not standalone computational \
    One-More CDH / CDH security theorems), except for the unconditional T = 0 bounds \
    airom_blindBls_zero_ro_le and airom_blindBls_zero_ro_le_two. Covers concrete (S, T)-AI-ROM \
    bounds via airom_to_bfrom_search_of_le, junk-free S = 0 pure-ROM corollaries (no P or slack), \
    and sharp Filter.Eventually Negligible lifts requiring only Negligible ((S n + 1) / |Salt n|) \
    (plus Negligible (1 / |G0 n|) for the q = 0 CDH lift), with no 2 ^ n <= |Salt n| or \
    2 ^ n <= |G0 n| hypotheses. Closed T = 1 concrete (ZMod 257) and asymptotic (prime ZMod (p n)) \
    non-vacuity witnesses appear in Bounds.lean."

register_result "airom-salted-blind-bls-unsalted-separation" where
  title := "Unsalted preprocessing attack and salted separation for Blind BLS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindBLS.succProbability_unsaltedBlindBlsForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedBlindBLS.salted_vs_unsalted_blindBls_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBlindBLS.isQueryBounded_unsaltedBlindBlsForgeAdversary
  ]
  review := .recorded
  scope := "Purely information-theoretic AI-ROM separation (not an efficient preprocessing \
    attack): the computationally unbounded noncomputable adversary unsaltedBlindBlsForgeAdversary \
    solves discrete logarithm on pk1 unconditionally via Function.invFun (recoverDlog) without \
    using the blind-signing oracle, breaking unsalted (Salt = Unit) Blind BLS with exact \
    probability 1 for all q whenever |G0| <= 2 ^ S (storing H((), m0) in S advice bits, with no \
    injectivity assumptions on g1 or pair). The concrete ZMod 17 witness \
    salted_vs_unsalted_blindBls_separation shows exact probability 1 unsalted versus < 1 / 4 for \
    every (even unbounded) (5, 0)-AI-ROM adversary with Salt = BitString 12, M = BitString 8, and \
    q = 1 blind-signing query."
