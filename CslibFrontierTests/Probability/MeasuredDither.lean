/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Distinguishing.MeasuredDither

/-!
# A measured floor with a two-level dither

The dither takes the levels `0` and `1` with probability `1/2` each, and the floor test runs at
level `v = 1` with the dither off. The Fisher information of the dithered unit floor is at most
`1` (Brown's identity with the trivial lower bound `0` on the MMSE), so every event of the released
record has advantage at most `max (√(N a²) / 2) (√(q e^{1-q})^m)`. A certified `J < 1` from
`Cslib.Probability.DitherFisherCert` gives the smaller bound in the same way.
-/

set_option linter.privateModule false

namespace Cslib.Probability.MeasuredDitherTests

open MeasureTheory ProbabilityTheory Matrix WithLp Set
open scoped NNReal

/-- The two dither levels. -/
private def levels : Fin 2 → ℝ := ![0, 1]

/-- The dithered unit floor has Fisher information at most `1`. -/
private theorem fisherInformation_le_one :
    fisherInformation (fun x => ∑ t : Fin 2, (1 / 2 : ℝ) * gaussianPDFReal (levels t) 1 x) ≤ 1 := by
  have h := fisherInformation_sum_gaussianPDFReal_le_sub (w := fun _ : Fin 2 => (1 / 2 : ℝ))
    (D := levels) (v := 1) (fun _ => by norm_num) (by norm_num) one_ne_zero (S := ∅) (M := 0)
    (by simp)
  simpa using h

/-- The composed bound for the two-level dither. -/
example {m N d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    {K' : Fin N → Matrix (Fin d) (Fin d) ℝ} (hstat : ∀ j, (K' j - K).PosSemidef) {q a : ℝ}
    (hq : 1 ≤ q) {s₀ s₁ : Fin N → Fin d → ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2)
    {B : Set ((Fin m → Fin d → ℝ) × (Fin N → Fin d → ℝ))} (hB : MeasurableSet B) :
    |((Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) (K' j)).map ofLp ∗
            Measure.pi fun _ : Fin d => ditherLaw (fun _ => 1 / 2) levels)).real
            (B ∩ floorAccept q ((1 : ℝ≥0) : ℝ) ×ˢ univ) -
        ((Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) (K' j)).map ofLp ∗
            Measure.pi fun _ : Fin d => ditherLaw (fun _ => 1 / 2) levels)).real
            (B ∩ floorAccept q ((1 : ℝ≥0) : ℝ) ×ˢ univ)| ≤
      max (√(N * a ^ 2 * 1) / 2) (√(q * Real.exp (1 - q)) ^ m) :=
  abs_measureReal_floorAccept_prod_conv_ditherLaw_sub_le hK hstat (fun _ => by norm_num)
    (by norm_num) one_ne_zero fisherInformation_le_one hq hs hB

end Cslib.Probability.MeasuredDitherTests
