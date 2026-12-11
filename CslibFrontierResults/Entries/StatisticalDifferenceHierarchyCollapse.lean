/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.HierarchyCollapse

/-! # Statistical Difference reductions, `PromiseAM`, and polynomial-hierarchy collapses -/

register_result "statistical-difference-promise-am-and-hierarchy-collapse" where
  title := "PromiseBPP ⊆ PromiseReducibleToSD ⊆ PromiseAM and PH collapse under coNP ⊆ \
    ReducibleToSD"
  topic := "interactive proofs"
  sources := [
    { paper := Vadhan1999Thesis,
      theorem := "Definition 3.1.2, Corollary 4.2.2, Proposition 4.2.3, and Proposition 4.2.4",
      locator := "MIT PhD thesis (1999), Ch. 3 §3.1, pp. 34–35; Ch. 4 §4.2, pp. 69–70" },
    { paper := AielloHastad1991,
      theorem := "Theorem 5.1 (historical context: two-round IP for trusted-verifier SZK)",
      locator := "18-page KTH author PDF, §5 p. 9, Theorem 5.1 p. 10 \
        (model and outline pp. 5–6)" },
    { paper := BabaiMoran1988,
      theorem := "Proposition 2 (coNP ⊆ AM collapse to level two)",
      locator := "JCSS 36(2) (1988) journal scan, Proposition 2 and proof, pp. 260–261" },
    { paper := SahaiVadhan2003,
      theorem := "§1.3 and Theorem 3.1 (broader interactive context; strict thresholds)",
      locator := "J. ACM 50(2) (2003), §1.3 and Theorem 3.1" }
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
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check by coordinator-codex-edemaine at \
    64f2483760d147bc5a39e470515c78f78dc1ac43 (not human review): \
    https://github.com/cslib-community/cslib-frontier/pull/11576#pullrequestreview-6210209834 . \
    Checked against Vadhan 1999 MIT PhD thesis (SHA-256 1ac69891, pp. 34–35 and 69–70: Def. \
    3.1.2 inclusive far/near thresholds, Prop. 4.2.3 conditional collapse, Prop. 4.2.4 one-bit \
    completeness reduction direction, Cor. 4.2.2 broader interactive context), Aiello–Håstad \
    18-page KTH author PDF (SHA-256 0f2e39f2, §5 p. 9, Theorem 5.1 p. 10, model/outline pp. \
    5–6, historical context), Babai–Moran journal scan (Prop. 2 and proof, pp. 260–261), \
    Sahai–Vadhan JACM 2003 (§1.3 and Thm. 3.1, broader interactive context with strict \
    thresholds), and Fortnow author PDF (historical background)."
  scope := "Intermediate steps for the polynomial-time downward closure PromiseReducibleToSD / \
    ReducibleToSD of StatisticalDifference (2 / 3) (1 / 3) using Vadhan Def. 3.1.2 inclusive \
    thresholds (Sahai–Vadhan JACM 2003 uses strict thresholds; interactive PromiseSZK / SZK and \
    Vadhan Cor. 4.2.2 / Sahai–Vadhan Thm. 3.1 completeness remain open under #3205). Uses \
    PromiseAM (Classes/ArthurMerlin.lean), proves the reduction direction of Vadhan Prop. 4.2.4 \
    (PromiseBPP ⊆ PromiseReducibleToSD) via uniform De Morgan circuit compilation, proves \
    PromiseReducibleToSD ⊆ PromiseAM via off-promise verifier extension. Composing \
    reducibleToSD_subset_AM with AM_subset_PiP_two (Classes/ArthurMerlin/PH.lean) gives the \
    unconditional inclusion ReducibleToSD ⊆ Π₂ ∩ PSPACE; separately, combining \
    reducibleToSD_subset_AM with the Boppana–Håstad–Zachos collapse \
    (Classes/ArthurMerlin/Collapse.lean, matching Vadhan Prop. 4.2.3 and Babai–Moran Prop. 2) \
    gives the conditional collapse PH = Σ₂ = AM under the hypothesis coNP ⊆ ReducibleToSD \
    (with Aiello–Håstad Thm. 5.1 and Fortnow author PDF providing historical interactive-SZK \
    context)."
