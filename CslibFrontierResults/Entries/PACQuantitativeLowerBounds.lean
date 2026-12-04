/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound

/-!
# Collected results: Quantitative Fundamental Theorem of Statistical Learning
-/

register_result "shalev-shwartz-ben-david-fundamental-theorem-quantitative" where
  title := "Quantitative Fundamental Theorem of Statistical Learning"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Theorem 6.8",
      locator := "§6.4, pp. 72–73" }
  ]
  theorems := [
    Cslib.MachineLearning.PACLearning.fundamental_theorem_quantitative,
    Cslib.MachineLearning.PACLearning.fundamental_theorem_quantitative_realizable,
    Cslib.MachineLearning.PACLearning.fundamental_theorem_quantitative_agnostic,
    Cslib.MachineLearning.PACLearning.realizable_lower_bound_of_isRPACLearnerFor,
    Cslib.MachineLearning.PACLearning.agnostic_lower_bound_of_isRPACLearnerFor
  ]
  review := .recorded
  scope := "Binary concept class C on domain α with [MeasurableSpace α] \
    [MeasurableSingletonClass α] and HasFiniteVCDim C. The combined two-sided sample-complexity \
    theorems assume [Countable α] (inherited from the upper bounds) and establish matching lower \
    and upper bounds on both rsampleComplexity and sampleComplexity IsPACLearnerFor: in the \
    realizable setting (2 ≤ vcDim C, ε ≤ 1 / 8, δ < 1 / 14), ((vcDim C : ℝ) + \
    16 log (1 / (2 δ))) / (128 ε) ≤ rsampleComplexity ≤ sampleComplexity ≤ \
    min ⌈vcSampleSize d ε δ⌉₊ ⌈d / (ε δ)⌉₊; in the agnostic setting (1 ≤ vcDim C, ε ≤ 1 / 8, \
    δ < 1 / 6), ((vcDim C : ℝ) + 8 log (1 / (4 δ))) / (1408 ε²) ≤ rsampleComplexity ≤ \
    sampleComplexity ≤ ⌈chainingSampleSize d (ε / 2) δ⌉₊. The lower bounds alone hold on \
    arbitrary (possibly uncountable) domains for any IsRPACLearnerFor."

register_result "shalev-shwartz-ben-david-agnostic-vc-lower-bound" where
  title := "Agnostic Ω(d / ε²) and Ω(log (1 / δ) / ε²) VC sample-complexity lower bounds"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Lemma 28.1 & Theorem 6.8 (agnostic lower-bound construction)",
      locator := "Ch. 28, p. 396; §6.4, pp. 72–73" }
  ]
  theorems := [
    Cslib.MachineLearning.PACLearning.agnostic_shattered_lower_bound_of_isRPACLearnerFor,
    Cslib.MachineLearning.PACLearning.agnostic_vcDim_lower_bound_of_isRPACLearnerFor,
    Cslib.MachineLearning.PACLearning.agnostic_log_lower_bound_of_isRPACLearnerFor,
    Cslib.MachineLearning.PACLearning.realizable_log_lower_bound_of_agree_disagree
  ]
  review := .recorded
  scope := "Arbitrary domain α with [MeasurableSpace α] [MeasurableSingletonClass α] (no \
    countability or measurability assumption on C or learners), arbitrary universe u for \
    IsRPACLearnerFor.{_, _, u}. For any finite shattered set W : Finset α, ε ≤ 1 / 8, and \
    δ < 1 / 6, agnostic learning over Set.univ requires W.card / (704 ε²) samples; for \
    1 ≤ evcDim C and ε ≤ 1 / 8, agnostic learning requires log (1 / (4 δ)) / (88 ε²) samples; \
    for two concepts agreeing at one point and disagreeing at another and ε ≤ 1 / 4, realizable \
    learning requires log (1 / (2 δ)) / (4 ε) samples."
