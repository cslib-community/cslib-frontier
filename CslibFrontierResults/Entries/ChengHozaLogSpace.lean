/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.HittingSet
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.ChengHoza

/-!
# Cheng–Hoza hitting-set derandomization of randomized logarithmic space
-/

register_result "cheng-hoza-robp-local-consistency-estimator" where
  title := "White-box hitting-set estimator for ROBP acceptance probabilities via local consistency"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := ChengHoza2020,
      theorem := "Theorem 2.1",
      locator := "LIPIcs CCC 2020 Vol. 169, Section 2, Theorem 2.1 & Lemmas 2.2–2.6 \
        (pp. 10:9–10:12)" },
    { paper := ChengHoza2022,
      theorem := "Theorem 2.1",
      locator := "Theory of Computing 18(21):1–32 (2022), Section 2, Theorem 2.1 & \
        Lemmas 2.2–2.6 (pp. 10–14)" }
  ]
  theorems := [
    Cslib.BranchingPrograms.ReadOnceProgram.chengHoza_estimate_of_hittingSet,
    Cslib.BranchingPrograms.ReadOnceProgram.chengHoza_maxNorm_sandwich,
    Cslib.BranchingPrograms.ReadOnceProgram.chengHoza_rowL1Norm_sandwich
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    ChengHoza2020 LIPIcs CCC 2020 Art. 10 (SHA-256 c34d702d) and ChengHoza2022 ToC 18(21) \
    (SHA-256 15e685e0); not human review."
  scope := "For any standard-order read-once branching program P : ReadOnceProgram L S Bool with \
    0 < L and finite state space S, setting N = (L + 1) * |S| and γ = δ / (2 * N) for δ > 0, \
    every ε-hitting set H for length-(N² * m * L), width-((m + 1) * |S| + 1) ROBPs with \
    N² / (4 * m * γ²) < 1 - ε contains a string whose empirical walk matrix A(x) passes the \
    local-consistency check ‖I - L_P A(x)‖_max ≤ 2 * γ, and every string passing that check \
    estimates P.acceptProb within ± δ. Also registers the entrywise max-norm and row-ℓ¹-norm \
    local-consistency sandwiches between ‖I - L_P A‖ and ‖W - A‖."

register_result "cheng-hoza-bpl-eq-l-of-hsg" where
  title := "Logarithmic-seed hitting-set generators for ROBPs imply BPL = L"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := ChengHoza2020,
      theorem := "Theorem 1.3",
      locator := "LIPIcs CCC 2020 Vol. 169, Section 1.1, Theorem 1.3 (p. 10:2)" },
    { paper := ChengHoza2022,
      theorem := "Theorem 1.3",
      locator := "Theory of Computing 18(21):1–32 (2022), Section 1.1, Theorem 1.3 (p. 3)" }
  ]
  theorems := [
    Cslib.Complexity.BPL_eq_L_of_hsg,
    Cslib.Complexity.RL_eq_L_of_hsg,
    Cslib.Complexity.coRL_eq_L_of_hsg
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    ChengHoza2020 LIPIcs CCC 2020 Art. 10 (SHA-256 c34d702d) and ChengHoza2022 ToC 18(21) \
    (SHA-256 15e685e0); not human review."
  scope := "If there exists a deterministic space-bounded hitting-set generator \
    G : HittingSetGenerator for standard-order read-once branching programs with logarithmic seed \
    length G.HasLogSeedLength (seedLen n ≤ c * (log₂ n + 1)), O(log n)-space computable seed \
    length, bit evaluation in space linear in the binary query plus seedLen param, and accuracy \
    threshold ε < 1, then BPL enc = L enc, RL enc = L enc and coRL enc = L enc for every \
    injective binary encoding enc : α ↪ List Bool on halting fair-coin multi-tape Turing \
    machines. Only the logarithmic-space case (BPL = L) is formalized; the general space-bound \
    parameterization S(n) ≥ log n is not covered here."
