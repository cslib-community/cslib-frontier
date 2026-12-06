/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for distinguishing signals in Gaussian noise)

import CslibFrontier.Probability.Distinguishing
import CslibFrontier.Probability.Divergence.Gaussian

/-!
# Distinguishing signals in Gaussian noise: rational instances

The trace-count lower bound instantiated with rational parameters, in the shape an attenuation
certificate supplies them: a signal amplitude `a = ε · I` from a gain bound `ε` and a source
bound `I`, and a noise variance of at least `σ²`. With `ε = 1/1000`, `I = 1/100` and
`σ² = 10⁻⁶`, a test with advantage `1/2` needs at least `10⁴` scalar traces.
-/

namespace Cslib.Probability.DistinguishingTests

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal

/-- The divergence between `𝓝(1, 1)` and `𝓝(0, 1)` is `1/2` nat. -/
example : klDiv (gaussianReal 1 1) (gaussianReal 0 1) = ENNReal.ofReal (1 / 2) := by
  rw [klDiv_gaussianReal _ _ one_ne_zero]
  norm_num

/-- Scalar traces (`d = 1`) with amplitude `a = ε · I = (1/1000) · (1/100)` and noise variance
at least `σ² = 10⁻⁶`: advantage `1/2` needs at least `10⁴` traces. -/
example {N : ℕ} {s₀ s₁ : Fin N → Fin 1 → ℝ} {v : ℝ≥0} (hv : (1 / 10 ^ 6 : ℝ) ≤ v)
    (hs : ∀ j, |s₀ j 0 - s₁ j 0| ≤ 1 / 1000 * (1 / 100))
    {A : Set (Fin N → Fin 1 → ℝ)} (hA : MeasurableSet A)
    (hadv : (1 / 2 : ℝ) ≤
      |(Measure.pi fun j => Measure.pi fun k => gaussianReal (s₀ j k) v).real A -
        (Measure.pi fun j => Measure.pi fun k => gaussianReal (s₁ j k) v).real A|) :
    10000 ≤ N := by
  have hs' : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ (1 / 1000 * (1 / 100) : ℝ) ^ 2 := fun j => by
    rw [Fin.sum_univ_one]
    exact sq_le_sq' (abs_le.mp (hs j)).1 (abs_le.mp (hs j)).2
  have h := four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub (by norm_num) hv hs' hA
    (by norm_num) hadv
  have hN : (10000 : ℝ) ≤ N := by linarith
  exact_mod_cast hN

end Cslib.Probability.DistinguishingTests
