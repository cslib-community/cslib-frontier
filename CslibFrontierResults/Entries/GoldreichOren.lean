/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Impossibilities.GoldreichOren

/-!
# Collected results: Goldreich–Oren 2-round auxiliary-input ZK impossibility
-/

register_result "goldreich-oren-two-round-zk-impossibility" where
  title := "Goldreich–Oren impossibility: 2-round auxiliary-input zero-knowledge interactive \
    proofs exist only for languages in BPP"
  topic := "cryptography"
  sources := [
    { paper := GoldreichOren1994, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Impossibilities.goldreichOren_mem_BPP
  ]
  corollaries := [
    Cslib.Crypto.Impossibilities.not_exists_twoRoundAuxInputZK_of_not_mem_BPP
  ]
  review := .recorded
  scope := "Model: 2-round (verifier-first, private- or public-coin) interactive proofs \
    (TwoRoundProof enc L c s) with a uniform strict PPT two-phase verifier (V.firstRound, \
    V.decide) and an unbounded honest prover, connected to Cslib.Complexity.IP via \
    TwoRoundProof.mem_IP. Hypotheses: constant completeness-soundness gap s < c (soundness \
    against all unbounded provers) and uniform strict-PPT auxiliary-input computational zero \
    knowledge AuxInputZeroKnowledge (matching Goldreich's Foundations of Cryptography Definition \
    4.3.8, pp. 151–152, and strict-PPT convention on p. 145, with uniform strict PPT verifiers, \
    simulators IsPPTWithAux, and distinguishers clocked in |(enc x)| sharing auxiliary input z). \
    Conclusion: goldreichOren_mem_BPP constructs an explicit uniform strict PPT decider \
    goDecider that runs the simulator S on padWord (padBound |(enc x)|) out.msg alone (without \
    out.state, which is essential for soundness via goCheatingProver), while the ZK reduction \
    passes z := padWord (padBound |(enc x)|) out.msg ++ out.state to goAuxVerifier, S, and \
    goDistinguisher and uses prefix locality (IsPPTWithAux.exists_eval_take) to show S ignores \
    out.state, concluding L ∈ Cslib.Complexity.BPP enc; \
    not_exists_twoRoundAuxInputZK_of_not_mem_BPP rules out such proofs for every L ∉ BPP enc. \
    Quantitative bounds: goDecider_soundness_le proves exact soundness Pr[goDecider x] ≤ s via \
    goCheatingProver, and goDecider_completeness_ge bounds Pr[goDecider x] ≥ c - adv on x ∈ L \
    with advantage in ℝ≥0. Witnesses: non-vacuity via trivialTwoRoundProof and \
    auxInputZeroKnowledge_trivial on headTrueLang; negative/falsifiability witnesses \
    not_twoRoundSound_alwaysAccept (soundness broken with probability 1) and \
    not_auxInputZeroKnowledge_nonBPP (unconditional falsification via a language outside BPP). \
    Limitations: formalizes uniform strict-PPT simulators (IsPPTWithAux); expected-polynomial-time \
    simulators (as in Goldreich–Oren 1994), computationally sound arguments, and ≥ 3-round \
    protocols are outside scope."
