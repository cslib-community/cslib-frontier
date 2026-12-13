/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.DensityMatrix.SubsetQRAC

/-!
# Collected results: arbitrary-prior and subset Nayak QRAC lower bounds
-/

register_result "nayak-subset-qrac-bounds" where
  title := "Arbitrary-prior Holevo–Fano and subset Nayak QRAC lower bounds"
  topic := "quantum information"
  sources := [
    { paper := Nayak1999,
      theorem := "Theorem 2.3 (generalized to arbitrary priors, per-string average recovery, \
        and subset counting; cf. Lemma 4.1, Theorem 4.2, Claim 4.6)",
      locator := "Section 2 Theorem 2.3 (p. 2) and Section 4.1/4.4 Lemma 4.1, Theorem 4.2, \
        Claim 4.6 (pp. 4--6) of arXiv:quant-ph/9904093v3 (SHA-256 fc9bf1cc; FOCS 1999 \
        proceedings paywalled)" }
  ]
  theorems := [
    Cslib.Quantum.entropy_sub_sum_binEntropy_le_holevoInformation,
    Cslib.Quantum.card_subset_le_logb_card_of_qrac_avg,
    Cslib.Quantum.card_subset_le_of_qrac_avg,
    Cslib.Quantum.card_subset_le_of_qrac_pinsker
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-c (not human \
    review; separate from ordinary code review). Verified against Nayak1999 open preprint \
    arXiv:quant-ph/9904093v3 (SHA-256 fc9bf1cc: Section 2 Theorem 2.3 p. 2 and Section \
    4.1/4.4 Lemma 4.1, Theorem 4.2, Claim 4.6 pp. 4--6). The FOCS 1999 proceedings version, \
    Holevo1973 (Problems of Information Transmission 9(3):177--183), and CoverThomas2006 \
    (Elements of Information Theory) are paywalled and unverified in this check. SubsetQRAC \
    strictly generalizes Nayak1999 from uniform/product priors and worst-case per-bit \
    recovery to arbitrary correlated priors, per-string average recovery, and subset counting."
  scope := "Generalizes Nayak's QRAC bound (Nayak1999; using Holevo's bound, cf. Holevo1973, \
    and Pinsker's inequality, cf. CoverThomas2006; FOCS 1999 proceedings paywalled) from \
    uniform/product priors to arbitrary correlated priors μ : PMF (ι → Bool) over any finite \
    index type ι (H(μ) - ∑ i, h₂(qracProb μ ρ M i) ≤ χ(μ, ρ)), and derives dimension-general \
    (log₂ |E| ≤ log₂ |P| + |ι| · h₂(p)), a-qubit (|P| ≤ 2 ^ a), and Pinsker \
    (|E| ≤ |P| · 2 ^ |ι| · exp (-2 (p - 1 / 2)² |ι|)) subset counting bounds for subsets \
    E ⊆ {0, 1}^ι with per-string average recovery probability at least p ≥ 1 / 2. Non-vacuity, \
    sharp p = 1, and empty-subset witnesses checked in CslibFrontierTests/SubsetQRAC.lean."
