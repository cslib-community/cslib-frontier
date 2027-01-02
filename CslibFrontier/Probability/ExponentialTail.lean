/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential moments from tail estimates

Integrating a two-sided exponential tail bound against the derivative of the
half-rate exponential gives an explicit moment estimate. This applies both to
a logistic observation and to a rescaled square with Gaussian tail bounds.
-/

public section

namespace Cslib.Probability

open MeasureTheory Real Set
open scoped ENNReal

/-- `∫ t in 0..a, e^{t/2} / 2 = e^{a/2} - 1`. -/
private theorem integral_exp_half (a : ℝ) :
    ∫ t in (0 : ℝ)..a, exp (t / 2) / 2 = exp (a / 2) - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => exp (t / 2))
    (fun x _ => (((hasDerivAt_id x).div_const 2).exp).congr_deriv (by
      dsimp only [id_eq]
      ring))
    ((by fun_prop : Continuous fun t : ℝ => exp (t / 2) / 2).intervalIntegrable _ _)]
  simp

/-- A two-sided exponential tail at unit rate gives a half-rate exponential moment. -/
theorem integral_exp_abs_half_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (htail : ∀ t : ℝ, 0 < t → μ {y | t < |X y|} ≤ ENNReal.ofReal (2 * exp (-t))) :
    Integrable (fun y => exp (|X y| / 2)) μ ∧ ∫ y, exp (|X y| / 2) ∂μ ≤ 3 := by
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ (f := fun y => |X y|)
    (g := fun t => exp (t / 2) / 2) (Filter.Eventually.of_forall fun y => abs_nonneg (X y))
    (by fun_prop)
    (fun t _ => (by fun_prop : Continuous fun t : ℝ => exp (t / 2) / 2).intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun t => by positivity)
  simp only [integral_exp_half] at hlc
  have hint : IntegrableOn (fun t : ℝ => exp (-1 / 2 * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hbound : ∫⁻ t in Ioi 0, μ {y | t < |X y|} * ENNReal.ofReal (exp (t / 2) / 2) ≤
      ENNReal.ofReal 2 := by
    calc ∫⁻ t in Ioi 0, μ {y | t < |X y|} * ENNReal.ofReal (exp (t / 2) / 2)
        ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-1 / 2 * t)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          calc μ {y | t < |X y|} * ENNReal.ofReal (exp (t / 2) / 2)
              ≤ ENNReal.ofReal (2 * exp (-t)) * ENNReal.ofReal (exp (t / 2) / 2) := by
                gcongr
                exact htail t ht
            _ = ENNReal.ofReal (exp (-1 / 2 * t)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [show 2 * exp (-t) * (exp (t / 2) / 2) = exp (-t) * exp (t / 2) by ring,
                  ← exp_add]
                ring_nf
      _ = ENNReal.ofReal 2 := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ => by positivity),
            integral_exp_mul_Ioi (by norm_num) 0]
          norm_num
  have hlin : ∫⁻ y, ENNReal.ofReal (exp (|X y| / 2)) ∂μ ≤ ENNReal.ofReal 3 := by
    calc ∫⁻ y, ENNReal.ofReal (exp (|X y| / 2)) ∂μ
        = ∫⁻ y, (ENNReal.ofReal (exp (|X y| / 2) - 1) + 1) ∂μ := lintegral_congr fun y => by
          have hexp1 : 0 ≤ exp (|X y| / 2) - 1 := sub_nonneg.mpr (one_le_exp (by positivity))
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hexp1 zero_le_one, sub_add_cancel]
      _ = ∫⁻ y, ENNReal.ofReal (exp (|X y| / 2) - 1) ∂μ + 1 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul]
      _ ≤ ENNReal.ofReal 2 + 1 := by
          rw [hlc]
          gcongr
      _ = ENNReal.ofReal 3 := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) zero_le_one]
          norm_num
  have hmeas : AEStronglyMeasurable (fun y => exp (|X y| / 2)) μ := by fun_prop
  refine ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ => by positivity)).mpr
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity) hmeas]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hlin

end Cslib.Probability
