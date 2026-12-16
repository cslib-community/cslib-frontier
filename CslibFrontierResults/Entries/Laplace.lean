/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.Laplace

/-!
# Collected results: continuous Laplace mechanism on `ℝ`
-/

register_result "vadhan-continuous-laplace-mechanism" where
  title := "Continuous Laplace mechanism differential privacy and high-probability accuracy"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Definition 1.2 and Theorem 1.3 (continuous Laplace mechanism privacy and \
        accuracy)",
      locator := "Tutorial manuscript, August 9, 2016, §1.5, p. 8 (published in Tutorials on the \
        Foundations of Cryptography, Springer, 2017, pp. 347–450, DOI \
        10.1007/978-3-319-57048-8_7)" }
  ]
  theorems := [
    Cslib.Privacy.laplaceMeasure_differentiallyPrivate,
    Cslib.Privacy.laplaceMeasure_accuracy
  ]
  corollaries := [
    Cslib.Privacy.pairwiseClose_laplaceMeasure
  ]
  review := .recorded
  reviewNote := "Author-side firsthand verification completed on 2026-12-13 (re-verified \
    2026-12-16) against Salil Vadhan, The Complexity of Differential Privacy, August 9, 2016 \
    manuscript PDF (SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §1.5 p. 8 / PDF p. 9, \
    Definition 1.2 and Theorem 1.3; later published in Tutorials on the Foundations of \
    Cryptography, Springer, 2017, pp. 347–450, DOI 10.1007/978-3-319-57048-8_7); awaiting \
    independent non-author agent primary-source verification; not human review."
  scope := "Ideal continuous Laplace laws laplaceMeasure (q x) (B / ε) on ℝ with Lebesgue density \
    (2 * σ)⁻¹ * exp (-|x - μ| / σ) for σ > 0 and Measure.dirac μ fallback for σ ≤ 0 (matching \
    ProbabilityTheory.gaussianReal; sampling complexity is not modelled). \
    laplaceMeasure_differentiallyPrivate proves the (ε, 0)-differential privacy event inequality \
    for arbitrary sets S : Set ℝ, arbitrary adjacency relation Adj : D → D → Prop, any query \
    q : D → ℝ with Sensitivity Adj q B, and ε > 0 (covering B = 0 directly since Sensitivity \
    forces q x = q y on adjacent inputs, so Measure.dirac (q x) is (ε, 0)-private). \
    laplaceMeasure_accuracy proves Pr[|Lap(μ, B / ε) - μ| > (B / ε) * ln (1 / β)] ≤ β for all \
    B ≥ 0, ε > 0, and β > 0 (extending 0 < β ≤ 1 trivially to β > 1). \
    pairwiseClose_laplaceMeasure specializes global all-pairs sensitivity to PairwiseClose \
    (ε, 0). Companion Vadhan2016 §1.5 p. 8 sensitivity examples (Sensitivity.sup', \
    sensitivity_sInf_hammingDist, sensitivity_average_of_abs_sub_le, sensitivity_average_unit) \
    supply concrete Sensitivity inputs in Sensitivity.lean and Hamming.lean."
