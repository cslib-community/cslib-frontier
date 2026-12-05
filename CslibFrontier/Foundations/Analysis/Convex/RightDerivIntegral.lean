/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating the right derivative of a convex function

The integral of the right derivative of a convex real function between two endpoints equals the
difference of its values. The result uses oriented intervals and permits kinks.

The finite-window identity below is the integration step in
[OpenAI2026HamiltonianPermanent, Equation (10.1)]. If the right derivative of the value of a root
supplier with bias `s` is `e - r_s`, integral bounds on either side of zero recover the difference
of the two endpoint values. The limit at infinite bias is a separate step.

## Main results

* `ConvexOn.integral_rightDeriv`: the value difference is the integral of the right derivative.
* `ConvexOn.integral_sub_rightDeriv`: the finite-window form for recovery from threshold ranks.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Equation (10.1)][OpenAI2026HamiltonianPermanent]
-/

public section

open Set MeasureTheory intervalIntegral

namespace ConvexOn

variable {f : ℝ → ℝ}

private theorem monotone_rightDeriv (hf : ConvexOn ℝ univ f) :
    Monotone fun x => derivWithin f (Ioi x) x := by
  intro x y hxy
  exact hf.monotoneOn_rightDeriv (by simp) (by simp) hxy

/-- The integral of the right derivative of a convex function is its endpoint value difference. -/
theorem integral_rightDeriv (hf : ConvexOn ℝ univ f) {a b : ℝ} :
    ∫ s in a..b, derivWithin f (Ioi s) s = f b - f a := by
  have hcont : Continuous f := by
    simpa only [interior_univ, continuousOn_univ] using hf.continuousOn_interior
  have ordered {x y : ℝ} (hxy : x ≤ y) : ∫ s in x..y, derivWithin f (Ioi s) s = f y - f x :=
    integral_eq_sub_of_hasDeriv_right_of_le hxy hcont.continuousOn
      (fun t _ => hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))
      hf.monotone_rightDeriv.intervalIntegrable
  rcases le_total a b with hab | hba
  · exact ordered hab
  · rw [intervalIntegral.integral_symm b a, ordered hba, neg_sub]

/-- If the right derivative is `e - r`, the integral of `r` from zero to `b` minus the integral
of the derivative from `a` to zero is `e * b - f b + f a`. -/
theorem integral_sub_rightDeriv (hf : ConvexOn ℝ univ f) (e : ℝ) {a b : ℝ} :
    (∫ s in (0 : ℝ)..b, (e - derivWithin f (Ioi s) s)) -
        ∫ s in a..0, derivWithin f (Ioi s) s = e * b - f b + f a := by
  have hint : IntervalIntegrable (fun s => derivWithin f (Ioi s) s) volume 0 b :=
    hf.monotone_rightDeriv.intervalIntegrable
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint, intervalIntegral.integral_const,
    hf.integral_rightDeriv, hf.integral_rightDeriv]
  simp only [sub_zero, smul_eq_mul]
  ring

end ConvexOn
