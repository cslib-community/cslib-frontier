/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.PrivacyFilter

/-!
# Collected results: adaptive privacy filters and privacy odometers
-/

register_result "dp-adaptive-privacy-filters-odometers" where
  title := "Adaptive privacy filters and privacy odometers for (ε, δ)-DP, Rényi DP, and zCDP"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.spent_le_of_mem_support_runPrivacyOdometer,
    Cslib.Privacy.spent_eq_transcriptBudget_of_mem_support_runPrivacyOdometer,
    Cslib.Privacy.runPrivacyOdometer_eq_map_runPrivacyFilter,
    Cslib.Privacy.runPrivacyFilter_eq_map_adaptiveComposition,
    Cslib.Privacy.differentiallyPrivate_runPrivacyOdometer,
    Cslib.Privacy.differentiallyPrivate_runPrivacyFilter,
    Cslib.Privacy.differentiallyPrivate_pure_runPrivacyOdometer,
    Cslib.Privacy.differentiallyPrivate_pure_runPrivacyFilter,
    Cslib.Privacy.renyiDifferentiallyPrivate_runPrivacyOdometer,
    Cslib.Privacy.renyiDifferentiallyPrivate_runPrivacyFilter,
    Cslib.Privacy.zeroConcentratedDP_runPrivacyOdometer,
    Cslib.Privacy.zeroConcentratedDP_runPrivacyFilter
  ]
  corollaries := [
    Cslib.Privacy.transcriptBudget_le_of_mem_support_runPrivacyFilter,
    Cslib.Privacy.differentiallyPrivate_runPrivacyFilter_of_zcdp,
    Cslib.Privacy.differentiallyPrivate_sharp_runPrivacyFilter_of_zcdp,
    Cslib.Privacy.zeroConcentratedDP_runPrivacyOdometer_of_pure,
    Cslib.Privacy.differentiallyPrivate_runPrivacyFilter_of_pure_quadratic
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point audit by \
    tholop-source-privacy-filter at commit 2ba84e0f5dd430a864e9ec6fb57deb17924d475b (meaning hash \
    2e4e5a04c0df4685, confirmed invariant at commit c95739816d0d627f1d0f1d1bf48bb47f4510e791; \
    not human review): 6/6 PASS for library-original entry (original := true, sources := []), \
    verifying opened PrivacyFilter/Basic/Composition/Renyi/ZeroConcentrated definitions, all 17 \
    registered theorem/corollary signatures and scope disclosures, standard-3 axioms \
    [propext, Classical.choice, Quot.sound], and all 5 inline non-vacuous witnesses."
  scope := "Library-original discrete-PMF formulation of fixed-horizon (k-round) pay-as-you-go \
    adaptive privacy filters and privacy odometers over arbitrary (D, Adj) and arbitrary output \
    type R. Each round chooses both a mechanism M tr : D → PMF R and its declared cost cost tr \
    adaptively from the prior transcript tr : List (Option R); rounds whose cumulative cost would \
    exceed the cap are skipped (recording none without consuming budget, so later smaller queries \
    may still run). Proves the deterministic support budget cap invariant, exact accounting via \
    transcriptBudget, exact post-processing equivalence between odometer and filter, recovery of \
    adaptiveComposition when round-indexed nonnegative budgets fit within the cap, and adaptive \
    filter/odometer composition for (ε, δ)-DP (0 ≤ εCap), pure (ε, 0)-DP, finite-order (α, γ)-RDP \
    (1 < α, 0 ≤ γCap), and ρ-zCDP (0 ≤ ρCap), plus sublinear (ε, δ)-DP corollaries via zCDP \
    conversion and quadratic pure-DP budget accounting (for symmetric Adj). Background in the \
    privacy-filter/odometer literature (Rogers–Roth–Ullman–Vadhan; \
    Whitehouse–Ramdas–Rogers–Wu) is credited in prose without claiming an external source \
    endpoint; no continuous Measure model, unbounded stopping times, or martingale-based \
    approximate-DP advanced-composition filter for nonzero per-round δ tr is formalized."
