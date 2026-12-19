/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Impossibilities.GoldreichKrawczyk

/-!
# Collected results: Goldreich–Krawczyk 3-round black-box ZK impossibility
-/

register_result "goldreich-krawczyk-three-round-bbzk-impossibility" where
  title := "Goldreich–Krawczyk impossibility: 3-round public-coin black-box zero-knowledge \
    interactive proofs exist only for languages in BPP"
  topic := "cryptography"
  sources := [
    { paper := GoldreichKrawczyk1996, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Impossibilities.goldreichKrawczyk_mem_BPP,
    Cslib.Crypto.Impossibilities.goldreichKrawczyk_mem_BPP_of_eventually_gap
  ]
  corollaries := [
    Cslib.Crypto.Impossibilities.not_exists_threeRoundBBZK_of_not_mem_BPP,
    Cslib.Crypto.Impossibilities.NP_subset_BPP_of_forall_threeRoundBBZK
  ]
  review := .recorded
  scope := "Model: 3-round public-coin (Arthur–Merlin / commit-challenge-response) interactive \
    proofs (ThreeRoundProof enc L c s) with uniform polytime challenge length V.chalLen, \
    deterministic polytime verification V.verify, and unbounded provers. Hypotheses: \
    BlackBoxZeroKnowledge providing a uniform strict oracle-PPT simulator S (query-bounded by \
    a polynomial q(n)) and indistinguishable real/simulated transcripts against every oracle-PPT \
    distinguisher and every length-preserving deterministic cheating verifier oracle f; \
    goldreichKrawczyk_mem_BPP assumes constant completeness c > 0 and negligible soundness \
    π.NegligibleSoundness, while goldreichKrawczyk_mem_BPP_of_eventually_gap handles any \
    asymptotic gap q(n)·s(n) + 1/2^(chalLen n) ≤ s₀ < c. Conclusion: constructs the explicit \
    uniform PPT lazy-random-challenge decider gkDecider and proves L ∈ Cslib.Complexity.BPP \
    enc, yielding non-existence for L ∉ BPP and NP ⊆ BPP if every NP language admits such a \
    proof. Quantitative bounds: gkDecider_soundness_le_add_inv_card proves Pr[gkDecider x] ≤ \
    q·s + 1/2^(chalLen n) and gkDecider_soundness_le_succ_mul proves Pr[gkDecider x] ≤ \
    (q + 1)·s via the fresh-query splitting provers gkCheatingProverAt and gkUnqueriedProver; \
    exists_challengeOracle_gkDecider_completeness_gap exhibits a worst-case deterministic \
    challenge oracle bounding completeness via lazy-to-eager random-oracle equivalence. \
    Witnesses: non-vacuity via trivialThreeRoundProof and blackBoxZeroKnowledge_trivial; \
    boundary tightness prob_gkDecider_unqueried_eq_inv_card (= 1/2^k); negative witnesses \
    not_threeRoundSound_alwaysAccept and not_blackBoxZeroKnowledge_nonBPP. Limitations: covers \
    3-round public-coin proofs with strict PPT black-box simulation; non-black-box simulation, \
    expected-polynomial-time simulators, and ≥ 4-round protocols are outside scope."
