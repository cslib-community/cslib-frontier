/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Divergence.FisherMixture

/-!
# A two-point dither on the Gaussian floor

The dither takes the levels `0` and `1` with probability `1/2` each, and the Gaussian floor has
variance `1`. The noise density `(φ(x) + φ(x - 1)) / 2` has Fisher information at most `1`
(`Cslib.Probability.fisherInformation_sum_gaussianPDFReal_le`), so with `N = 4` samples whose
means differ by at most `1/2`, every test has advantage at most `1/2`
(`Cslib.Probability.abs_measureReal_withDensity_prod_sum_gaussianPDFReal_sub_le`).
-/

set_option linter.privateModule false

namespace Cslib.Probability.FisherMixtureTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The two dither levels. -/
private def levels : Fin 2 → ℝ := ![0, 1]

/-- The uniform law on the two levels gives each probability `1/2`. -/
private theorem uniformOn_real_singleton (t : Fin 2) :
    (uniformOn (Set.univ : Set (Fin 2))).real {t} = 1 / 2 := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  simp

/-- The two-point dither on a unit-variance floor has Fisher information at most `1`. -/
example :
    fisherInformation (fun x => ∑ t : Fin 2, 1 / 2 * gaussianPDFReal (levels t) 1 x) ≤ 1 := by
  have h := fisherInformation_sum_gaussianPDFReal_le (uniformOn (Set.univ : Set (Fin 2))) levels
    one_ne_zero
  simpa [uniformOn_real_singleton] using h

/-- The numbers: four samples, means differing by at most `1/2`, advantage at most `1/2`. -/
example {m₀ m₁ : Fin 4 → ℝ} (hs : ∀ i, (m₀ i - m₁ i) ^ 2 ≤ (1 / 2) ^ 2)
    {A : Set (Fin 4 → ℝ)} (hA : MeasurableSet A) :
    |(volume.withDensity fun x => ENNReal.ofReal
          (∏ i, ∑ t : Fin 2, 1 / 2 * gaussianPDFReal (levels t) 1 (x i - m₀ i))).real A -
        (volume.withDensity fun x => ENNReal.ofReal
          (∏ i, ∑ t : Fin 2, 1 / 2 * gaussianPDFReal (levels t) 1 (x i - m₁ i))).real A| ≤
      1 / 2 := by
  have h := abs_measureReal_withDensity_prod_sum_gaussianPDFReal_sub_le
    (uniformOn (Set.univ : Set (Fin 2))) levels one_ne_zero hs hA
  simp only [uniformOn_real_singleton] at h
  refine h.trans_eq ?_
  rw [show ((4 : ℕ) : ℝ) * (1 / 2) ^ 2 / (4 * ((1 : ℝ≥0) : ℝ)) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

end Cslib.Probability.FisherMixtureTests
