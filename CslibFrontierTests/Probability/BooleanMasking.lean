/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.BooleanMasking
import CslibFrontier.Probability.Distinguishing

/-!
# Two-share masking of a bit: trace counts with and without the mask

Each share's leakage changes by at most `1` (in Euclidean norm) when the share flips, and the
noise has variance `100`, so `s = a² / σ² = 1/100` per share. To reach advantage `1/2`:
* unmasked, `4 δ² σ² ≤ N a²`
  (`Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub`) asks for at
  least `100` traces;
* masked with a fresh uniform bit per trace, `2 δ² σ⁴ ≤ N a₁² a₂²`
  (`Cslib.Probability.two_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_xorMask_sub`)
  asks for at least `5000` traces.
The masked instance below lets the two shares leak in the same sample, a single-sample trace
`r + (x ⊕ r) + noise` in which the leakage of each share is its value.
-/

set_option linter.privateModule false

namespace Cslib.Probability.BooleanMaskingTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The uniform law of the mask. -/
noncomputable def maskLaw : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure maskLaw :=
  ⟨by simp [maskLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩

/-- Each mask value has probability `1/2`. -/
theorem maskLaw_real (r : Bool) : maskLaw.real {r} = 1 / 2 := by
  cases r <;> simp [maskLaw, measureReal_def]

/-- The leakage of a share in a one-sample trace: its value, `0` or `1`. -/
def shareLeak {N : ℕ} (_ : Fin N) (b : Bool) : Fin 1 → ℝ := fun _ => if b then 1 else 0

/-- Flipping a share changes its leakage by `1`. -/
theorem shareLeak_diff {N : ℕ} (j : Fin N) :
    ∑ k, (shareLeak j false k - shareLeak j true k) ^ 2 ≤ 1 ^ 2 := by
  simp [shareLeak]

/-- **Masked: at least `5000` traces for advantage `1/2`.** -/
theorem masked_le_traces {N : ℕ} {v : ℝ≥0} (hv : (100 : ℝ) ≤ v) {A : Set (Fin N → Fin 1 → ℝ)}
    (hA : MeasurableSet A)
    (hadv : 1 / 2 ≤ |(Measure.pi fun j => gaussianMixture maskLaw
        (fun r => shareLeak j r + shareLeak j r) v).real A -
      (Measure.pi fun j => gaussianMixture maskLaw
        (fun r => shareLeak j r + shareLeak j (!r)) v).real A|) :
    (5000 : ℝ) ≤ N := by
  have := two_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_xorMask_sub maskLaw
    maskLaw_real (by norm_num : (0 : ℝ) < 100) hv shareLeak_diff shareLeak_diff hA
    (by norm_num) hadv
  linarith

/-- **Unmasked: at least `100` traces for advantage `1/2`.** -/
theorem unmasked_le_traces {N : ℕ} {v : ℝ≥0} (hv : (100 : ℝ) ≤ v) {s₀ s₁ : Fin N → Fin 1 → ℝ}
    (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ 1 ^ 2) {A : Set (Fin N → Fin 1 → ℝ)}
    (hA : MeasurableSet A)
    (hadv : 1 / 2 ≤ |(Measure.pi fun j => Measure.pi fun k => gaussianReal (s₀ j k) v).real A -
      (Measure.pi fun j => Measure.pi fun k => gaussianReal (s₁ j k) v).real A|) :
    (100 : ℝ) ≤ N := by
  have := four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub
    (by norm_num : (0 : ℝ) < 100) hv hs hA (by norm_num) hadv
  linarith

end Cslib.Probability.BooleanMaskingTests
