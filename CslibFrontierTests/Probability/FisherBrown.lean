/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Divergence.FisherBrown

/-!
# Brown's identity for a two-point dither

The dither takes the levels `0` and `1` with weight `1/2` each, on a Gaussian floor of variance
`1`. Brown's identity (`Cslib.Probability.fisherInformation_sum_gaussianPDFReal_eq`) writes the
Fisher information as `1 - ∫ R`, so it is strictly below `1`
(`Cslib.Probability.fisherInformation_sum_gaussianPDFReal_lt`), and any lower bound on `∫_S R`
gives a bound below `1` (`Cslib.Probability.fisherInformation_sum_gaussianPDFReal_le_sub`).
-/

set_option linter.privateModule false

namespace Cslib.Probability.FisherBrownTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The two dither levels. -/
private def levels : Fin 2 → ℝ := ![0, 1]

/-- The weights `1/2, 1/2` are nonnegative. -/
private theorem half_nonneg' (_ : Fin 2) : (0 : ℝ) ≤ 1 / 2 := by norm_num

/-- The weights `1/2, 1/2` sum to `1`. -/
private theorem sum_half : ∑ _ : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num

/-- Brown's identity for the two-point dither: `J = 1 - ∫ R`. -/
example : fisherInformation (fun x => ∑ t : Fin 2, 1 / 2 * gaussianPDFReal (levels t) 1 x) =
    1 - ∫ x, ditherResidual (fun _ => 1 / 2) levels 1 x := by
  simpa using fisherInformation_sum_gaussianPDFReal_eq (w := fun _ : Fin 2 => (1 / 2 : ℝ))
    (D := levels) half_nonneg' sum_half one_ne_zero

/-- The two-point dither has Fisher information strictly below the floor's `1`. -/
example :
    fisherInformation (fun x => ∑ t : Fin 2, 1 / 2 * gaussianPDFReal (levels t) 1 x) < 1 := by
  simpa using fisherInformation_sum_gaussianPDFReal_lt (w := fun _ : Fin 2 => (1 / 2 : ℝ))
    (D := levels) (s := 0) (t := 1) half_nonneg' sum_half one_ne_zero (by norm_num)
    (by norm_num) (by simp [levels])

/-- A lower bound `M ≤ ∫_S R` gives `J ≤ 1 - M`. -/
example {S : Set ℝ} {M : ℝ} (hM : M ≤ ∫ x in S, ditherResidual (fun _ => 1 / 2) levels 1 x) :
    fisherInformation (fun x => ∑ t : Fin 2, 1 / 2 * gaussianPDFReal (levels t) 1 x) ≤
      1 - M := by
  simpa using fisherInformation_sum_gaussianPDFReal_le_sub (w := fun _ : Fin 2 => (1 / 2 : ℝ))
    (D := levels) half_nonneg' sum_half one_ne_zero hM

end Cslib.Probability.FisherBrownTests
