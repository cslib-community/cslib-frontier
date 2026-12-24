/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Monomial
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The zeta integral of an absolute monomial

## Main definitions

`absMonomialZeta` is the product of the one-variable factors for the zeta integral on
a ball about zero in the sup norm. The integrand uses the complex power `z`.

## Main results

`integral_absMonomial_cpow` evaluates the integral in its region of convergence.
`meromorphic_absMonomialZeta` gives the continuation on the plane, and
`meromorphicOrderAt_absMonomialZeta` counts its order at every point for real exponents.
For positive exponents, `absMonomialZeta_rightmost` relates the rightmost pole to the
learning coefficient and the logarithmic multiplicity.

## References

For background on zeta functions in singular learning theory, see
[S. Watanabe, *Algebraic Geometry and Statistical Learning Theory*][Watanabe2009].
-/

public section

namespace Cslib.MachineLearning

open MeasureTheory Metric Finset Set
noncomputable section

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {r : ℝ} {z : ℂ}

/-- The product formula for the continuation of the zeta integral of an absolute monomial on
the ball about zero of radius `r`. It uses the convention of integrating the power `z`.
Values at poles use totalized division. -/
def absMonomialZeta (a : ι → ℝ) (r : ℝ) (z : ℂ) : ℂ :=
  ∏ i, (2 * (r : ℂ) ^ (1 + (a i : ℂ) * z)) / (1 + (a i : ℂ) * z)

private theorem integral_abs_cpow (hr : 0 < r) (hz : -1 < z.re) :
    IntegrableOn (fun x : ℝ => (↑|x| : ℂ) ^ z) (ball (0 : ℝ) r) ∧
    (∫ x : ℝ in ball (0 : ℝ) r, (↑|x| : ℂ) ^ z) =
      2 * (r : ℂ) ^ (1 + z) / (1 + z) := by
  have hi : IntegrableOn (fun x : ℝ => (↑|x| : ℂ) ^ z) (ball (0 : ℝ) r) := by
    simpa [Real.norm_eq_abs] using
      (integrableOn_fun_norm_addHaar (volume : Measure ℝ)
        (f := fun x => (x : ℂ) ^ z) (r := r)).2
        (by simpa using (intervalIntegral.integrableOn_Ioo_cpow_iff hr).2 hz)
  refine ⟨hi, ?_⟩
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hi ⊢
  have hn := neg_le_self hr.le
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hn).2 hi
  have h0 := mem_uIcc_of_le (neg_nonpos.mpr hr.le) hr.le
  have hp := h.mono_set (uIcc_subset_uIcc_right h0)
  have hm := h.mono_set (uIcc_subset_uIcc_left h0)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hn,
    ← intervalIntegral.integral_add_adjacent_intervals hm hp]
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := r)
    (fun x : ℝ => (↑|x| : ℂ) ^ z)
  simp only [abs_neg, neg_zero] at he
  have he' : (∫ x : ℝ in 0..r, (↑|x| : ℂ) ^ z) = ∫ x : ℝ in 0..r, (x : ℂ) ^ z :=
    intervalIntegral.integral_congr_Ioo_of_le hr.le fun x hx => by rw [abs_of_pos hx.1]
  have hnz : z + 1 ≠ 0 := by
    intro hz'
    have := congrArg Complex.re hz'
    simp at this
    linarith
  rw [← he, he', integral_cpow (Or.inl hz), Complex.ofReal_zero,
    Complex.zero_cpow hnz, sub_zero, add_comm (1 : ℂ) z]
  ring

private theorem absMonomial_cpow (a : ι → ℝ) (x : ι → ℝ) (z : ℂ) :
    (absMonomial a x : ℂ) ^ z = ∏ i, (↑|x i| : ℂ) ^ ((a i : ℂ) * z) := by
  rw [absMonomial_eq]
  induction (univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [prod_cons, prod_cons, Complex.ofReal_mul, Complex.ofReal_mul_cpow
      (Real.rpow_nonneg (abs_nonneg _) _), ih, Complex.cpow_mul_ofReal_nonneg (abs_nonneg _)]

/-- If each complex exponent `a i * z` has real part greater than minus one, the complex
power is integrable and its integral equals the product formula. -/
theorem integral_absMonomial_cpow (hr : 0 < r)
    (hz : ∀ i, -1 < a i * z.re) :
    IntegrableOn (fun x => (absMonomial a x : ℂ) ^ z)
      (ball (0 : ι → ℝ) r) ∧
    (∫ x in ball (0 : ι → ℝ) r, (absMonomial a x : ℂ) ^ z) =
      absMonomialZeta a r z := by
  let μ := fun _ : ι => volume.restrict (ball (0 : ℝ) r)
  let f := fun (i : ι) (x : ℝ) => (↑|x| : ℂ) ^ ((a i : ℂ) * z)
  have h (i : ι) := integral_abs_cpow (z := (a i : ℂ) * z) hr (by simpa using hz i)
  simp only [IntegrableOn, absMonomial_cpow, ball_pi _ hr, volume_pi, Measure.restrict_pi_pi]
  refine ⟨Integrable.fintype_prod (f := f) (μ := μ) (fun i => (h i).1), ?_⟩
  exact (integral_fintype_prod_eq_prod (μ := μ) f).trans (prod_congr rfl fun i _ => (h i).2)

private theorem zeta_numerator_analytic (hr : 0 < r) (b : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => 2 * (r : ℂ) ^ (1 + (b : ℂ) * w)) z := by
  apply Differentiable.analyticAt
  apply Differentiable.mul (differentiable_const _)
  apply Differentiable.const_cpow _ (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))
  fun_prop

private theorem zeta_denominator_analytic (b : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => 1 + (b : ℂ) * w) z :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)

/-- The product for a ball of positive radius is meromorphic on the whole complex plane. -/
theorem meromorphic_absMonomialZeta (a : ι → ℝ) (hr : 0 < r) :
    Meromorphic (absMonomialZeta a r) := by
  intro z
  exact MeromorphicAt.fun_prod (F := fun i w =>
    2 * (r : ℂ) ^ (1 + (a i : ℂ) * w) / (1 + (a i : ℂ) * w))
    fun i _ => (zeta_numerator_analytic hr (a i) z).meromorphicAt.div
      (zeta_denominator_analytic (a i) z).meromorphicAt

private theorem zeta_factor_order (hr : 0 < r) (b : ℝ) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ =>
      2 * (r : ℂ) ^ (1 + (b : ℂ) * w) / (1 + (b : ℂ) * w)) z =
        if 1 + (b : ℂ) * z = 0 then (-1 : WithTop ℤ) else 0 := by
  have hn := zeta_numerator_analytic hr b z
  have hd := zeta_denominator_analytic b z
  have hnz : 2 * (r : ℂ) ^ (1 + (b : ℂ) * z) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne')))
  change meromorphicOrderAt ((fun w : ℂ => 2 * (r : ℂ) ^ (1 + (b : ℂ) * w)) /
    (fun w => 1 + (b : ℂ) * w)) z = _
  rw [meromorphicOrderAt_div hn.meromorphicAt hd.meromorphicAt,
    hn.meromorphicOrderAt_eq, hn.analyticOrderAt_eq_zero.mpr hnz]
  split
  next h =>
    have hb : (b : ℂ) ≠ 0 := by
      intro h0
      simp [h0] at h
    have he : (fun w : ℂ => 1 + (b : ℂ) * w) =
        (fun _ : ℂ => (b : ℂ)) * (fun w => w - z) := by
      funext w
      rw [Pi.mul_apply, mul_sub, ← neg_eq_iff_add_eq_zero.mpr h]
      ring
    rw [he, meromorphicOrderAt_mul_of_ne_zero analyticAt_const
      hb, meromorphicOrderAt_id_sub_const]
    simp
  next h =>
    rw [hd.meromorphicOrderAt_eq, hd.analyticOrderAt_eq_zero.mpr h]
    simp

/-- For arbitrary real exponents the order at `z` is minus the number of coordinates whose
denominator vanishes at `z`. Thus tied poles contribute with their full multiplicity. -/
theorem meromorphicOrderAt_absMonomialZeta (a : ι → ℝ) (hr : 0 < r)
    (z : ℂ) :
    meromorphicOrderAt (absMonomialZeta a r) z =
      ↑(-((#{i | 1 + (a i : ℂ) * z = 0} : ℕ) : ℤ)) := by
  let f := fun i (w : ℂ) => 2 * (r : ℂ) ^ (1 + (a i : ℂ) * w) / (1 + (a i : ℂ) * w)
  have hm (i : ι) (_ : i ∈ Finset.univ) : MeromorphicAt (f i) z :=
    (zeta_numerator_analytic hr (a i) z).meromorphicAt.div
      (zeta_denominator_analytic (a i) z).meromorphicAt
  rw [show absMonomialZeta a r = (fun w => ∏ i, f i w) from rfl,
    meromorphicOrderAt_fun_prod hm]
  simp only [f, zeta_factor_order hr, ← sum_filter, sum_const]
  simp

/-- For positive exponents the pole at minus the least reciprocal exponent has order equal
to the number of coordinates attaining the minimum. No pole has greater real part.
The minimum is the learning coefficient by `learningCoeff_absMonomial`, and the count
is the logarithmic multiplicity by `hasVolumeOrder_absMonomial`. A pole has negative
meromorphic order. -/
theorem absMonomialZeta_rightmost {l : ℝ} (ha : ∀ i, 0 < a i)
    (hl : IsLeast (Set.range fun i => (a i)⁻¹) l) (hr : 0 < r) :
    meromorphicOrderAt (absMonomialZeta a r) (-(l : ℂ)) =
      ↑(-((#{i | (a i)⁻¹ = l} : ℕ) : ℤ)) ∧
      ∀ z : ℂ, -l < z.re → 0 ≤ meromorphicOrderAt (absMonomialZeta a r) z := by
  have h (i : ι) (z : ℂ) : 1 + (a i : ℂ) * z = 0 ↔ z = -(((a i)⁻¹ : ℝ) : ℂ) := by
    rw [← neg_eq_iff_add_eq_zero, eq_comm, mul_comm,
      ← eq_div_iff (Complex.ofReal_ne_zero.mpr (ha i).ne'), neg_div, one_div, Complex.ofReal_inv]
  constructor
  · rw [meromorphicOrderAt_absMonomialZeta a hr]
    simp only [h, neg_inj, Complex.ofReal_inj, eq_comm (a := l)]
  · intro z hz
    have hn (i : ι) : 1 + (a i : ℂ) * z ≠ 0 := by
      intro he
      rw [(h i z).mp he, Complex.neg_re, Complex.ofReal_re] at hz
      exact (not_lt.mpr (hl.2 (Set.mem_range_self i))) (neg_lt_neg_iff.mp hz)
    rw [meromorphicOrderAt_absMonomialZeta a hr]
    simp [hn]

end

end Cslib.MachineLearning
