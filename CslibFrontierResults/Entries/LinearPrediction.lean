/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Levinson

/-!
# Linear prediction
-/

register_result "levinson-durbin" where
  title := "The Levinson-Durbin recursion finds the best linear predictors of a stationary process"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Table 4.1; equations (4.3.9), (4.3.13), (4.4.10), (4.4.27) and (4.4.29); the \
        bound on the reflection coefficients; the step-up and step-down procedures",
      locator := "Sections 4.3 to 4.5, pp. 93-108" }
  ]
  theorems := [
    Cslib.LinearPrediction.HasAutocorrelation.levinson_spec,
    Cslib.LinearPrediction.HasAutocorrelation.norm_filter_levinson_le,
    Cslib.LinearPrediction.HasAutocorrelation.levinson_reflect_spec,
    Cslib.LinearPrediction.HasAutocorrelation.norm_filter_levinson_reflect_le,
    Cslib.LinearPrediction.stepDown_stepUp
  ]
  corollaries := [
    Cslib.LinearPrediction.error_levinson_eq_sum,
    Cslib.LinearPrediction.HasAutocorrelation.abs_reflection_le_one,
    Cslib.LinearPrediction.HasAutocorrelation.abs_reflection_lt_one,
    Cslib.LinearPrediction.hasAutocorrelation_toLp
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-172 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 4a96495525 against the page \
    images of Sections 4.3 to 4.5. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23031#issuecomment-8105646447 It then \
    checked the two registered statements whose hypotheses were weakened, and the scope, at \
    commit 9f3f3094d2. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23031#issuecomment-8105947462"
  scope := "Wide-sense stationary sequences in a real inner product space: the inner products \
    only depend on the difference of the times. This includes random variables with finite \
    second moments, with no condition on the mean. For each memory m the recursion gives a \
    filter that solves the normal equations, and its squared error, which is the least one among \
    the filters of this memory with the coefficient one at lag zero. The reversed filter is the \
    best backward predictor. The coefficient `reflection r m` is the K_{m+1} of the source. It \
    has magnitude less than one if the next error is not zero; the source assumes a \
    nondeterministic process. One step down inverts one step up over any division ring if the \
    square of the reflection coefficient is not one; the source assumes a magnitude less than \
    one. Beyond the source: the recursion is also correct for a deterministic process, where the \
    reflection coefficients after an error zero are zero by convention, and the formula of its \
    error as a sum holds for any sequence r over a field. The running time and the lattice \
    filter are not included."
