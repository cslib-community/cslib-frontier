/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.HierarchyCollapse

/-! # Statistical Difference reductions, `PromiseAM`, and polynomial-hierarchy collapses -/

register_result "statistical-difference-promise-am-and-hierarchy-collapse" where
  title := "PromiseBPP ⊆ PromiseReducibleToSD ⊆ PromiseAM and PH collapse under coNP ⊆ \
    ReducibleToSD"
  topic := "interactive proofs"
  sources := [
    { paper := AielloHastad1991,
      theorem := "Theorem 5.1",
      locator := "KTH author preprint, Sec. 1, p. 2; Sec. 5, pp. 5–6 \
        (JCSS 42(3) pagination unverified)" },
    { paper := Vadhan1999Thesis,
      theorem := "Definition 3.1.2, Corollary 4.2.2, Proposition 4.2.3, and Proposition 4.2.4",
      locator := "MIT PhD thesis (1999), Ch. 3 §3.1, pp. 34–35; Ch. 4 §4.2, pp. 69–70" }
  ]
  theorems := [
    Cslib.Complexity.PromiseBPP_subset_PromiseReducibleToSD,
    Cslib.Complexity.BPP_subset_ReducibleToSD,
    Cslib.Complexity.PromiseReducibleToSD_subset_PromiseAM,
    Cslib.Complexity.statisticalDifference_mem_PromiseAM,
    Cslib.Complexity.reducibleToSD_subset_PiP_two,
    Cslib.Complexity.reducibleToSD_subset_PSPACE,
    Cslib.Complexity.PH_eq_SigmaP_two_of_coNP_subset_reducibleToSD,
    Cslib.Complexity.SigmaP_two_eq_AM_of_coNP_subset_reducibleToSD
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-c against \
    Aiello–Håstad KTH preprint (SHA-256 0f2e39f2) and Vadhan 1999 MIT PhD thesis \
    (SHA-256 1ac69891); SahaiVadhan2003 (JACM), Fortnow1989SZK, BoppanaHastadZachos1987, and \
    BabaiMoran1988 paywalled/unverified; not human review."
  scope := "Intermediate steps for the polynomial-time downward closure PromiseReducibleToSD / \
    ReducibleToSD of StatisticalDifference (2 / 3) (1 / 3) (not interactive PromiseSZK / SZK, \
    whose interactive definition and Sahai–Vadhan completeness equivalence remain open under \
    #3205). Uses PromiseAM (defined and shown closed under promise reductions in \
    Classes/ArthurMerlin.lean), proves PromiseBPP ⊆ PromiseReducibleToSD via uniform De Morgan \
    circuit-family compilation (CircuitValue.exists_uniformCircuitFamily), proves \
    PromiseReducibleToSD ⊆ PromiseAM (hence StatisticalDifference (2 / 3) (1 / 3) ∈ PromiseAM) \
    via off-promise verifier extension (ComputableInPolyTime.exists_bool_extension), and composes \
    reducibleToSD_subset_AM with Babai–Moran and Boppana–Håstad–Zachos to obtain ReducibleToSD \
    ⊆ Π₂ ∩ PSPACE and coNP ⊆ ReducibleToSD → PH = Σ₂ = AM (historically crediting Fortnow 1989, \
    Sahai–Vadhan 2003, Boppana–Håstad–Zachos 1987, and Babai–Moran 1988, which remain \
    paywalled/unverified)."
