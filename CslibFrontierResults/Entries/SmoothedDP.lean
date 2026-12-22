/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.SmoothedDP

/-!
# Collected results: Approximate differential privacy as smoothed differential privacy
-/

register_result "vadhan2016-smoothed-dp" where
  title := "Approximate differential privacy as smoothed differential privacy"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 1.6 remark and Lemma 1.5 (approximate DP as smoothed DP)",
      locator := "August 9, 2016 tutorial manuscript, §1.6, printed pp. 9–10 (PDF pp. 10–11)" }
  ]
  theorems := [
    Cslib.Privacy.hockeyStick_le_iff_exists_smoothed,
    Cslib.Privacy.DifferentiallyPrivate.iff_exists_smoothed
  ]
  corollaries := [
    Cslib.Privacy.hockeyStick_le_iff_exists_mixture,
    Cslib.Privacy.DifferentiallyPrivate.iff_exists_mixture,
    Cslib.Privacy.hockeyStick_le_iff_exists_closeTo,
    Cslib.Privacy.DifferentiallyPrivate.exists_closeTo,
    Cslib.Privacy.closeTo_iff_exists_mixture,
    Cslib.Privacy.DifferentiallyPrivate.zero_iff_closeTo
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent primary-source check at \
    a5869d6de2729137a861c5f2a1498f09d4c8fddf against Salil Vadhan, The Complexity of \
    Differential Privacy, August 9, 2016 manuscript PDF (SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §1.6 printed pp. 9–10 / \
    PDF pp. 10–11, Definition 1.4, ε = 0 statistical-distance remark, and Lemma 1.5); \
    verified discrete PMF randomized-coupling and δ < 1 conditioning-guard deviations; not \
    human review."
  scope := "Discrete distributions P, Q : PMF α and discrete mechanisms M : D → PMF R over \
    arbitrary (D, Adj) using Cslib.Probability.PMF.hockeyStick, \
    Cslib.Probability.PMF.conditionalSnd, and Cslib.Probability.CloseTo. Lemma 1.5 \
    (hockeyStick_le_iff_exists_smoothed and DifferentiallyPrivate.iff_exists_smoothed) assumes \
    0 ≤ ε, δ < 1 (and symmetric Adj for the mechanism-level equivalence) and models the \
    conditioning events E, E' as randomized Boolean couplings J₁, J₂ : PMF (Bool × α) with \
    second marginals P, Q and Pr[fst = true] ≥ 1 - δ, since deterministic subsets S ⊆ α cannot \
    split discrete atoms (for example (3/4, 1/4) vs (1/4, 3/4) at ε = 0, δ = 1/2), and δ < 1 \
    ensures Pr[fst = true] > 0 so conditionalSnd J true is genuine conditioning rather than the \
    null-event fallback (and excludes disjoint point masses at δ = 1). Companion \
    characterizations establish the exact (1 - δ)-mixture decomposition for 0 ≤ ε and δ ≤ 1 \
    (with ε = 0 specialization closeTo_iff_exists_mixture and \
    DifferentiallyPrivate.zero_iff_closeTo matching §1.6 p. 9) and the exact asymmetric single \
    δ-TV-close intermediate-distribution characterization hockeyStick_le_iff_exists_closeTo \
    (with sharp reverse slack exp ε * δ and mechanism-level symmetric forward corollary \
    DifferentiallyPrivate.exists_closeTo)."
