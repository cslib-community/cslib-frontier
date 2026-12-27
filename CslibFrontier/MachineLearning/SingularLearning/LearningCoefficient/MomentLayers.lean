/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Integrability
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Negative moments from sublevel volumes

## Main results

`negPowerIntegral_eq_lintegral_sublevelVolume` expresses the negative moment on a ball
as a weighted integral of its sublevel volumes. Both integrals may be infinite.
-/

public section

open MeasureTheory Metric Set Real

namespace Cslib.MachineLearning

/-- The layer-cake formula for a negative moment of positive order `t`. With
`ε = exp (-u)` this is the integral of `t * V(ε) * ε ^ (-t - 1)` over positive levels,
where `V` is the sublevel volume on the ball. Nonpositive losses belong to every
positive sublevel set and contribute infinity to the pointwise negative power. -/
theorem negPowerIntegral_eq_lintegral_sublevelVolume
    {E : Type*} [PseudoMetricSpace E] [MeasureSpace E] {K : E → ℝ} {w : E} {r : ℝ}
    (hK : AEMeasurable K (volume.restrict (ball w r))) {t : ℝ} (ht : 0 < t) :
    negPowerIntegral K w r t =
      ∫⁻ u : ℝ, sublevelVolume K w r (exp (-u)) * ENNReal.ofReal (t * exp (t * u)) := by
  let g := fun u : ℝ => exp (t * u)
  have image : g '' univ = Ioi 0 := by
    ext y
    exact ⟨fun ⟨u, _, hu⟩ => hu ▸ exp_pos _, fun hy =>
      ⟨log y / t, mem_univ _, by simp [g, mul_div_cancel₀ _ ht.ne', exp_log (mem_Ioi.mp hy)]⟩⟩
  have hd (u : ℝ) : HasDerivAt g (t * exp (t * u)) u := by
    simpa [g, mul_comm] using ((hasDerivAt_id' u).const_mul t).exp
  have hmono : Monotone g := fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.le)
  rw [negPowerIntegral_eq, lintegral_eq_lintegral_measure_ofReal_le _
    (hK.ennreal_ofReal.pow_const (-t)), ← image,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
      (fun u _ => (hd u).hasDerivWithinAt) (hmono.monotoneOn _), Measure.restrict_univ]
  apply lintegral_congr
  intro u
  have he : ENNReal.ofReal (g u) = ENNReal.ofReal (exp (-u)) ^ (-t) := by
    rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), rpow_def_of_pos (exp_pos _), log_exp,
      neg_mul_neg, mul_comm u]
  have hs : {x | ENNReal.ofReal (g u) ≤ ENNReal.ofReal (K x) ^ (-t)} =
      {x | K x ≤ exp (-u)} := by
    simp only [he, ENNReal.rpow_neg, ENNReal.inv_le_inv, ENNReal.rpow_le_rpow_iff ht,
      ENNReal.ofReal_le_ofReal_iff (exp_pos _).le]
  rw [hs, Measure.restrict_apply₀ (nullMeasurableSet_le hK aemeasurable_const),
    inter_comm, mul_comm, sublevelVolume]

end Cslib.MachineLearning
