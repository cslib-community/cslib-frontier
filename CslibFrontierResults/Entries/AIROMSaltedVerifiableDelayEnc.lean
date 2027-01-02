/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc

/-!
# Collected results: salted random-oracle verifiable delay encryption in the `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-verifiable-delay-enc-defs" where
  title := "Salted random-oracle verifiable delay encryption: definitions, correctness, and \
    transcript verification"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeDecrypt_encrypt,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeVerify_evalProof,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeVerify_eq_true_iff
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_vdeChainM,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.run_vdeChainM,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_vdeEncryptM,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.run_vdeEncryptM,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_saltedVdeLRExp,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_saltedVdeIdealExp,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_saltedVdeSolveExp,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_saltedVdeKeyExp
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of salted random-oracle \
    iterated-hash verifiable delay encryption / time-lock puzzles over step-indexed \
    H1(a, (i, x)) and mask oracle H2(a, x) bundled into VdeDomain Salt X d -> VdeRange X mLen. \
    Proves exact sequential decryption correctness (vdeDecrypt_encrypt), completeness and exact \
    unconditional soundness/uniqueness of direct full-trajectory verification \
    (vdeVerify_evalProof, vdeVerify_eq_true_iff; not a succinct VDF proof), monadic evaluation \
    and query bounds for two-stage LR IND-CPA, real-vs-ideal IND$-CPA, Solve, and Key games."

register_result "airom-salted-verifiable-delay-enc-bfrom-bounds" where
  title := "Unconditional BF-ROM pre-depth-d confidentiality bounds for \
    salted verifiable delay encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeLR_le,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeRealIdeal_le
  ]
  corollaries := []
  review := .recorded
  scope := "Proves unconditional (zero computational assumptions) (P, T)-BF-ROM bounds via \
    chain-planting marginals (Planting.lean: sum_toReal_plantChain_eq), stateful lazy-unlocking \
    handlers coupled with OracleComp.withLatch (LazyUnlock.lean: abs_plantChain_sub_stubNoY_le), \
    and stage-1 salt decoupling via Oracle.Latch.sum_predHitProb_le. Achieves \
    (P + 2 * T1) / |Salt| + 2 * T2 / |X| for two-stage LR IND-CPA and real-vs-ideal IND$-CPA \
    whenever T2 <= d (with no factor of d and no collision term)."

register_result "airom-salted-verifiable-delay-enc-bfrom-query-bounds" where
  title := "Unconditional BF-ROM pre-depth-d Solve and Key unpredictability bounds for \
    salted verifiable delay encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeSolve_le,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.bfrom_saltedVdeKey_le
  ]
  corollaries := []
  review := .recorded
  scope := "Proves unconditional (zero computational assumptions) (P, T)-BF-ROM bounds using \
    chain-planting marginals (Planting.lean: sum_toReal_plantChain_eq), lazy-unlocking \
    decoupling (LazyUnlock.lean: abs_plantChain_sub_stubNoY_le), and endpoint guessing \
    (EndpointGuess.lean: prob_plantChain_eq_last_le). Achieves P / |Salt| + (T + 1) / |X| for \
    Solve whenever T < d, and P / |Salt| + T / |X| + 1 / 2 ^ mLen for Key whenever T <= d."

register_result "airom-salted-verifiable-delay-enc-airom-bounds" where
  title := "Unconditional AI-ROM, pure-ROM, and asymptotic Negligible pre-depth-d security for \
    salted verifiable delay encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeLR_le,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeLR_zero_le,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeRealIdeal_le,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeRealIdeal_zero_le,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeSolve_le,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeSolve_le_two,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeSolve_zero_le,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeKey_le,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeKey_le_two,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.airom_saltedVdeKey_zero_le,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.negligible_airom_saltedVdeLR,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.negligible_airom_saltedVdeRealIdeal,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.negligible_airom_saltedVdeSolve,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.negligible_airom_saltedVdeKey
  ]
  corollaries := []
  review := .recorded
  scope := "Lifts the unconditional BF-ROM bounds to concrete (S, T)-AI-ROM bounds (including \
    factor-2 specializations via AIROM.airom_to_bfrom_search_two_of_le), junk-free S = 0 pure-ROM \
    corollaries with no P or slack parameters, and sharp Filter.Eventually Negligible asymptotic \
    security theorems via AIROM.negligible_of_airom_poly with zero computational assumptions."

register_result "airom-salted-verifiable-delay-enc-separation" where
  title := "Unsalted separation and query-depth tightness attacks for salted verifiable delay \
    encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.advantage_unsaltedVdeLR_eq_one,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.advantage_unsaltedVdeRealIdeal_eq,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.succProbability_unsaltedVdeSolve_eq_one,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.salted_vs_unsalted_vde_lr_separation,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.salted_vs_unsalted_vde_solve_separation,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.advantage_saltedVdeSeqLR_eq_one,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.succProbability_saltedVdeSeqSolve_eq_one,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.succProbability_saltedVdeSeqKey_eq_one
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBoundedTwo_unsaltedVdeLRAdversary,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_unsaltedVdeSolveAdversary,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBoundedTwo_saltedVdeSeqLRAdversary,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_saltedVdeSeqSolveAdversary,
    Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_saltedVdeSeqKeyAdversary
  ]
  review := .recorded
  scope := "Constructs zero-query unsalted (Salt = Unit) preprocessing attacks achieving exact \
    LR advantage 1, real-vs-ideal advantage 1 / 2, and Solve probability 1; proves concrete \
    d = 2, T = 1 separations (= 1 unsalted vs < 1 / 4 salted); and proves tightness of the \
    pre-depth-d thresholds via S = 0 sequential attacks succeeding with exact advantage / \
    probability 1 at T2 = d + 1 (LR), T = d (Solve), and T = d + 1 (Key)."
