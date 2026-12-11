/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound
import CslibFrontier.MachineLearning.PACLearning.NatarajanLowerBound

/-!
# Collected results: quantitative binary and multiclass PAC lower bounds
-/

open Cslib.MachineLearning.PACLearning

register_result "pac-quantitative-sample-complexity-lower-bounds" where
  title := "Quantitative realizable and agnostic binary PAC sample-complexity lower bounds"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Theorem 6.8 (lower bounds)",
      locator := "Section 6.4, pp. 72–73" },
    { paper := EHKV1989,
      theorem := "Theorem 1",
      locator := unverified },
    { paper := Tsybakov2009,
      theorem := "Theorem 2.12",
      locator := unverified }
  ]
  theorems := [
    realizable_log_lower_bound_randomized,
    realizable_sample_complexity_lower_bound_randomized,
    rsampleComplexity_realizable_ge_of_vcDim,
    agnostic_log_lower_bound_randomized,
    agnostic_vc_lower_bound_randomized,
    agnostic_sample_complexity_lower_bound_randomized,
    rsampleComplexity_univ_ge_of_vcDim
  ]
  review := .recorded
  scope := "Quantitative realizable Ω((d + log(1 / δ)) / ε) and agnostic \
    Ω((d + log(1 / δ)) / ε²) sample-complexity lower bounds for arbitrary deterministic and \
    randomized measurable learners (IsRPACLearnerFor) over binary concept classes on any domain \
    with [MeasurableSingletonClass X], using exact i.i.d. sampling Measure.pi and the same PAC \
    definitions as FundamentalTheorem.lean. Explicit numerical constants and parameter regimes \
    (ε ≤ 1/8 or 1/4, δ < 1/14 or δ ≤ 1/8) are stated; primary PDF pagination for EHKV1989 and \
    Tsybakov2009 awaits primary-source verification."

register_result "multiclass-pac-fundamental-theorem" where
  title := "Multiclass PAC lower bounds and 6-way fundamental theorem on countable domains"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Theorem 29.3 (lower bounds; countable-domain equivalence)",
      locator := "Section 29.2, p. 403" },
    { paper := Natarajan1989,
      theorem := unverified,
      locator := unverified },
    { paper := BenDavidCesaBianchiHausslerLong1995,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    natarajan_realizable_sample_complexity_lower_bound_randomized,
    natarajan_agnostic_sample_complexity_lower_bound_randomized,
    rsampleComplexity_realizable_ge_of_natarajanDim,
    rsampleComplexity_univ_ge_of_natarajanDim,
    tfae_hasFiniteNatarajanDim,
    isPACLearnable_realizableDistributions_iff_hasFiniteNatarajanDim,
    isPACLearnable_univ_iff_hasFiniteNatarajanDim
  ]
  review := .recorded
  scope := "Multiclass realizable Ω((d + log(1 / δ)) / ε) and agnostic \
    Ω((d + log(1 / δ)) / ε²) lower bounds via reduction from Natarajan-shattered sets to binary \
    learning on arbitrary spaces with [MeasurableSingletonClass α] [MeasurableSingletonClass β], \
    together with the 6-way multiclass fundamental theorem (tfae_hasFiniteNatarajanDim, \
    isPACLearnable_realizableDistributions_iff_hasFiniteNatarajanDim, \
    isPACLearnable_univ_iff_hasFiniteNatarajanDim) restricted to countable domains [Countable α] \
    with finite nonempty label sets [Finite β] [Nonempty β]; uncountable-domain upper bounds \
    and equivalence remain open (#5084), and infinite-label DS dimension is not claimed. \
    Primary PDF locators for Natarajan1989 and BenDavidCesaBianchiHausslerLong1995 await \
    primary-source verification."
