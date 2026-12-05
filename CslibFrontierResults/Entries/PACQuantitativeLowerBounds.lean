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
    Cslib.MachineLearning.PACLearning.fundamental_theorem_quantitative_uniformConvergence,
    Cslib.MachineLearning.PACLearning.fundamental_theorem_quantitative_agnostic,
    Cslib.MachineLearning.PACLearning.fundamental_theorem_quantitative_realizable
  ]
  corollaries := [
    Cslib.MachineLearning.PACLearning.uniformConvergence_lower_bound,
    Cslib.MachineLearning.PACLearning.agnostic_lower_bound_of_isRPACLearnerFor,
    Cslib.MachineLearning.PACLearning.agnostic_vcDim_lower_bound_of_isRPACLearnerFor,
    Cslib.MachineLearning.PACLearning.agnostic_shattered_lower_bound_of_isRPACLearnerFor,
    Cslib.MachineLearning.PACLearning.agnostic_log_lower_bound_of_isRPACLearnerFor,
    Cslib.MachineLearning.PACLearning.realizable_lower_bound_of_isRPACLearnerFor,
    Cslib.MachineLearning.PACLearning.realizable_log_lower_bound_of_isRPACLearnerFor,
    Cslib.MachineLearning.PACLearning.realizable_log_lower_bound_of_agree_disagree
  ]
  review := .recorded
  scope := "Binary concept class C on domain α with [MeasurableSpace α] \
    [MeasurableSingletonClass α] and HasFiniteVCDim C. The combined two-sided sample-complexity \
    theorems assume [Countable α] (inherited from the upper bounds) and establish matching lower \
    and upper bounds across all three items of Theorem 6.8: (1) uniform convergence \
    (1 ≤ vcDim C, ε ≤ 1 / 16, δ < 1 / 6), ((vcDim C : ℝ) + 8 log (1 / (4 δ))) / (5632 ε²) ≤ m ≤ \
    ⌈chainingSampleSize d ε δ⌉₊; (2) agnostic PAC (1 ≤ vcDim C, ε ≤ 1 / 8, δ < 1 / 6), \
    ((vcDim C : ℝ) + 8 log (1 / (4 δ))) / (1408 ε²) ≤ rsampleComplexity ≤ sampleComplexity ≤ \
    ⌈chainingSampleSize d (ε / 2) δ⌉₊; (3) realizable PAC (2 ≤ vcDim C, ε ≤ 1 / 8, δ < 1 / 14), \
    ((vcDim C : ℝ) + 16 log (1 / (2 δ))) / (128 ε) ≤ rsampleComplexity ≤ sampleComplexity ≤ \
    min ⌈vcSampleSize d ε δ⌉₊ ⌈d / (ε δ)⌉₊. All lower bounds hold on arbitrary domains without \
    countability or measurability hypotheses on C or learners; the agnostic Ω(d / ε²) lower \
    bound uses the 1/2 ± 2ε hypercube from §28.2 via Assouad's lemma and Pinsker's inequality \
    rather than Lemma 28.1."
