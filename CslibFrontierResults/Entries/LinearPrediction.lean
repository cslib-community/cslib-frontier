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
      theorem := "Table 4.1; equations (4.3.9), (4.3.13), (4.4.10), (4.4.27) and (4.4.29)",
      locator := "Sections 4.3 to 4.5, pp. 94-107" }
  ]
  theorems := [
    Cslib.LinearPrediction.HasAutocorrelation.levinson_spec,
    Cslib.LinearPrediction.HasAutocorrelation.norm_filter_levinson_le,
    Cslib.LinearPrediction.HasAutocorrelation.levinson_reflect_spec,
    Cslib.LinearPrediction.stepDown_stepUp
  ]
  corollaries := [
    Cslib.LinearPrediction.HasAutocorrelation.abs_reflection_le_one,
    Cslib.LinearPrediction.HasAutocorrelation.abs_reflection_lt_one,
    Cslib.LinearPrediction.hasAutocorrelation_toLp
  ]
  scope := "Sequences in a real inner product space whose inner products only depend on the \
    difference of the times, which includes random variables with finite second moments. For each \
    memory m the recursion gives a filter that solves the normal equations, its squared error, and \
    the least error among all filters of this memory. The reversed filter solves the backward \
    prediction. The step-down procedure inverts a step-up step if the reflection coefficient is \
    not 1 or -1. Beyond the source: the recursion is also correct for a deterministic process, \
    where an error is zero and the reflection coefficient is a division by zero. The running time \
    and the lattice filter are not included."
