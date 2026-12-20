/-
Copyright (c) 2026 The Tau Ceti contributors, 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Matthew Doty
-/
module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Function/Jacobian.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Weighted change of variables for holomorphic injections

If a complex map is differentiable at every point of a measurable set `s` and is injective
on `s`, the lower integral of a nonnegative weight over the image equals the lower integral
of the pulled-back weight multiplied by `‖deriv f z‖ₑ ^ 2` over `s`.

## Main results

* `Cslib.ForMathlib.ContinuousLinearMap.det_restrictScalars_smulRight_one`: the real determinant
  of multiplication by `c : ℂ` is `‖c‖ ^ 2`.
* `Complex.lintegral_image_eq_lintegral_enorm_deriv_sq_mul`: weighted change of variables for a
  complex differentiable injection.

## References

The determinant identity is ported from Tau Ceti's
[`ContinuousLinearMap.det_restrictScalars_smulRight_one`](https://github.com/TauCetiProject/TauCeti/blob/32819c6c3c7255b1a891cb44bc195bdf59da7a46/TauCeti/Analysis/Complex/Determinant.lean#L35-L41).
The change of variables and its helpers follow
[`TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul`](https://github.com/TauCetiProject/TauCeti/blob/32819c6c3c7255b1a891cb44bc195bdf59da7a46/TauCeti/Analysis/Complex/Conformal/Area.lean#L257-L270).
Both sources are by the Tau Ceti contributors and released under Apache 2.0. The determinant
proof here uses Mathlib's `LinearMap.det_restrictScalars` and `Algebra.norm_complex_apply`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Cslib.ForMathlib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-- **The Jacobian of a complex dilation-rotation.** Multiplication by `c : ℂ`, read as an
`ℝ`-linear map of the plane, has determinant `‖c‖ ^ 2`. -/
theorem det_restrictScalars_smulRight_one (c : ℂ) :
    ((smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  rw [det, coe_restrictScalars, LinearMap.det_restrictScalars, ← det,
    det_smulRight, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  simp

end Cslib.ForMathlib.ContinuousLinearMap

namespace Complex

variable {f : ℂ → ℂ} {s : Set ℂ}

/-- At each point of `s` where `f` is complex differentiable, the real derivative of `f` within
`s` is multiplication by `deriv f z`. -/
private theorem hasFDerivWithinAt_smulRight_deriv (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) :
    ∀ z ∈ s, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) s z :=
  fun z hz => ((hf z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- The real Jacobian of a holomorphic map, as an extended nonnegative real, is `‖f'‖ₑ ^ 2`. -/
private theorem ofReal_abs_det_smulRight_one (c : ℂ) :
    ENNReal.ofReal
        |((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det| = ‖c‖ₑ ^ 2 := by
  rw [Cslib.ForMathlib.ContinuousLinearMap.det_restrictScalars_smulRight_one,
    abs_of_nonneg (by positivity), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **Change of variables for a holomorphic injection.** Integrating over the image `f '' s` is
integrating the pulled-back weight against the area distortion `‖deriv f z‖ ^ 2` over `s`. -/
theorem lintegral_image_eq_lintegral_enorm_deriv_sq_mul (hf : ∀ z ∈ s, DifferentiableAt ℂ f z)
    (hs : MeasurableSet s) (hinj : InjOn f s) (g : ℂ → ℝ≥0∞) :
    ∫⁻ w in f '' s, g w = ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 * g (f z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (hasFDerivWithinAt_smulRight_deriv hf) hinj g]
  exact lintegral_congr fun z => by rw [ofReal_abs_det_smulRight_one]

end Complex
