/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred

/-!
# Collected results: Salted random-oracle anonymous credentials in BF-ROM and AI-ROM
-/

register_result "airom-salted-anon-cred-correctness" where
  title := "Correctness and special soundness for salted anonymous credentials"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAnonCred.anonCredVerifyCred_issue,
    Cslib.Crypto.AIROM.SaltedAnonCred.anonCredVerifyShow_of_verifyCred,
    Cslib.Crypto.AIROM.SaltedAnonCred.anonCredVerifyShow_show,
    Cslib.Crypto.AIROM.SaltedAnonCred.anonCredExtractCoCDH_eq
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAnonCred.anonCredIssue_ne_of_ne,
    Cslib.Crypto.AIROM.SaltedAnonCred.isQueryBounded_anonCredForgeExp
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle anonymous credentials over a \
    bilinear map pair : G0 -> G1 -> Gt on finite F-vector spaces (Pointcheval-Sanders-style \
    salted issuance elem = (skX + u * skY) * H(a, issue attr) paired with randomized \
    re-randomization and salted Fiat-Shamir proof of credential possession). Every honestly issued \
    credential verifies (anonCredVerifyCred_issue), every presentation of any valid credential \
    verifies (anonCredVerifyShow_of_verifyCred, anonCredVerifyShow_show), distinct user secrets \
    receive distinct credentials whenever skY != 0 (anonCredIssue_ne_of_ne), any two accepting \
    presentations sharing (sig1, sig2, commit1, commit2) under distinct challenges c1 != c2 \
    deterministically yield skX * h via anonCredExtractCoCDH (anonCredExtractCoCDH_eq), and the \
    adaptive q-issuance forgery experiment uses at most (q + 1) * T + q + 2 queries \
    (isQueryBounded_anonCredForgeExp)."

register_result "airom-salted-anon-cred-unlinkability" where
  title := "Perfect information-theoretic unlinkability of salted anonymous credentials"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAnonCred.eval_anonCredShowProg_eq,
    Cslib.Crypto.AIROM.SaltedAnonCred.bfrom_anonCredUnlink_false_eq_true,
    Cslib.Crypto.AIROM.SaltedAnonCred.bfrom_anonCredUnlink_advantage_eq_zero,
    Cslib.Crypto.AIROM.SaltedAnonCred.airom_anonCredUnlink_advantage_eq_zero,
    Cslib.Crypto.AIROM.SaltedAnonCred.rom_anonCredUnlink_advantage_eq_zero
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAnonCred.airom_anonCredUnlink_false_eq_true,
    Cslib.Crypto.AIROM.SaltedAnonCred.isQueryBounded_anonCredUnlinkExp
  ]
  review := .recorded
  scope := "Unconditional perfect information-theoretic unlinkability against an unbounded \
    corrupt issuer choosing its own key pair (skX, skY), salt a, attribute attr, and two \
    distinct user secrets (u0, u1). An explicit bijection on ShowCoins proves that the single-show \
    distribution is identical for any two credentials of the same attribute \
    (eval_anonCredShowProg_eq), lifting by induction to adaptive k-presentation unlinkability with \
    exact distribution equality and exact 0 distinguishing advantage in BF-ROM, AI-ROM, and \
    S = 0 pure-ROM (bfrom_anonCredUnlink_advantage_eq_zero, \
    airom_anonCredUnlink_advantage_eq_zero, rom_anonCredUnlink_advantage_eq_zero), with query \
    bound (k + 2) * T + 2 * k + 1 (isQueryBounded_anonCredUnlinkExp)."

register_result "airom-salted-anon-cred-zero-query-bfrom" where
  title := "Unconditional zero-RO-query BF-ROM bound for salted anonymous credentials"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAnonCred.bfrom_anonCredForge_zero_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAnonCred.abs_evalAgainstOracle_sub_resampleSaltSlice_le
  ]
  review := .recorded
  scope := "Unconditional (P, 0)-BF-ROM unforgeability bound P / |Salt| + 1 / |F| against \
    adaptive q-issuance forgers making T = 0 online random-oracle queries per round, proved \
    without any computational hardness assumption via BF-ROM salt-slice resampling \
    (abs_evalAgainstOracle_sub_resampleSaltSlice_le, bfrom_anonCredForge_zero_le)."

register_result "airom-salted-anon-cred-bfrom-reduction" where
  title := "BF-ROM unforgeability reduction step for salted anonymous credentials"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAnonCred.bfrom_anonCredForge_le_of_coCdh_le
  ]
  review := .recorded
  scope := "Conditional (P, T)-BF-ROM reduction step (not a standalone computational security \
    theorem; tracked in #25914): takes an explicit upper bound eps on the trapdoor-free \
    Coron+Forking co-CDH target game anonCredCoCdhGame without supplying an adversary complexity \
    class or concrete pairing-group co-CDH hardness assumption. Salt-slice resampling, \
    derandomized Coron real-vs-simulated loop coupling, and the General Forking Lemma yield \
    P / |Salt| + ((q + 1) * T + 1) / |F| + sqrt(((q + 1) * T + 1) * (3 * (2 * q + 1)) * eps) \
    (bfrom_anonCredForge_le_of_coCdh_le)."

register_result "airom-salted-anon-cred-airom-bounds" where
  title := "AI-ROM and pure-ROM unforgeability bounds for salted anonymous credentials"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAnonCred.airom_anonCredForge_le_of_coCdh_le,
    Cslib.Crypto.AIROM.SaltedAnonCred.airom_anonCredForge_le_two_of_coCdh_le,
    Cslib.Crypto.AIROM.SaltedAnonCred.airom_anonCredForge_zero_ro_le,
    Cslib.Crypto.AIROM.SaltedAnonCred.airom_anonCredForge_zero_ro_le_two,
    Cslib.Crypto.AIROM.SaltedAnonCred.rom_anonCredForge_le_of_coCdh_le,
    Cslib.Crypto.AIROM.SaltedAnonCred.rom_anonCredForge_zero_ro_le,
    Cslib.Crypto.AIROM.SaltedAnonCred.negligible_airom_anonCredForge_of_coCdh_le
  ]
  review := .recorded
  scope := "Lifts bfrom_anonCredForge_le_of_coCdh_le and bfrom_anonCredForge_zero_le through \
    airom_to_bfrom_search_of_le to concrete (S, T)-AI-ROM, factor-2, unconditional T = 0, \
    junk-free S = 0 pure-ROM (no P, slack, or |Salt|), and sharp Filter.Eventually Negligible \
    bounds (requiring only PolynomiallyBounded q and T, Negligible ((S n + 1) / |Salt n|), \
    Negligible (1 / |F n|), and Negligible eps, with no 2^n <= |Salt n| hypothesis). The T >= 1 \
    results are conditional reduction steps (not standalone computational security theorems; \
    tracked in #25914) assuming an explicit bound eps on anonCredCoCdhGame without an adversary \
    complexity class or concrete co-CDH hardness assumption (for unrestricted T >= 1 adversaries, \
    the finite-P bounds are intended for the nontrivial regime P < |F|); the T = 0 bounds are \
    unconditional."

register_result "airom-salted-anon-cred-unsalted-separation" where
  title := "Unsalted preprocessing attack and salted separation for anonymous credentials"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAnonCred.succProbability_unsaltedAnonCredForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedAnonCred.salted_vs_unsalted_anonCred_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAnonCred.isQueryBounded_unsaltedAnonCredForgeAdversary
  ]
  review := .recorded
  scope := "The noncomputable zero-RO-query preprocessing forger unsaltedAnonCredForgeAdversary \
    uses unbounded Function.invFun discrete-log recovery on pkX (without querying the issuance \
    oracle) to break unsalted (Salt = Unit) anonymous credentials with exact probability 1 \
    whenever |NonZero G0| * |F| <= 2 ^ S and k |-> k * g1 is injective \
    (succProbability_unsaltedAnonCredForgeAdversary_eq_one). The concrete witness \
    salted_vs_unsalted_anonCred_separation over ZMod 17 with Attr = BitString 8, Ctx = Unit, \
    S = 9, q = 1, and T = 0 achieves exact probability 1 unsalted versus strictly below 1 / 4 \
    for every (9, 0)-AI-ROM adversary when Salt = BitString 12, proved unconditionally via \
    airom_anonCredForge_zero_ro_le_two (a purely information-theoretic AI-ROM separation)."
