/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Data.Code.ConvolutionalGenerator
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Rational power series

The quotients of polynomials whose denominator is invertible as a power series form a subring of the
power series. Over a field this is the intersection of the power series with the rational functions.
It is closed under every division that is possible within the power series.

## Main definitions

* `Cslib.Code.rationalSeries`: the subring.

## Main results

* `Cslib.Code.mem_rationalSeries_of_mul_mem`: closure under exact division by a nonzero element.
* `Cslib.Code.mem_rationalSeries_of_mul_eq`: a matrix `T` with `A * T = B` has rational entries if
  `A` and `B` have them and the determinant of `A` is not zero.

## References

* [R. M. Roth, *Introduction to Coding Theory*, pp. 475–478][Roth2006]
-/

public section

open Polynomial Matrix

namespace Cslib.Code

/-- The series `f` with `q f = p` for polynomials `p` and `q`, where `q` is invertible as a power
series. Over a field this is `F(x) ∩ F[[x]]` of [Roth2006], p. 478. -/
def rationalSeries (F : Type*) [CommRing F] : Subring (PowerSeries F) where
  carrier := {f | ∃ p q : F[X], IsUnit (q : PowerSeries F) ∧ (q : PowerSeries F) * f = p}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨p, q, hq, hf⟩ ⟨p', q', hq', hg⟩
    exact ⟨q' * p + q * p', q * q', by rw [coe_mul]; exact hq.mul hq', by
      rw [coe_mul, coe_add, coe_mul, coe_mul, ← hf, ← hg]; ring⟩
  mul_mem' := by
    rintro f g ⟨p, q, hq, hf⟩ ⟨p', q', hq', hg⟩
    exact ⟨p * p', q * q', by rw [coe_mul]; exact hq.mul hq', by
      rw [coe_mul, coe_mul, ← hf, ← hg]; ring⟩
  neg_mem' := by
    rintro f ⟨p, q, hq, hf⟩
    exact ⟨-p, q, hq, by rw [mul_neg, hf, coe_neg]⟩

theorem mem_rationalSeries {F : Type*} [CommRing F] {f : PowerSeries F} :
    f ∈ rationalSeries F ↔
      ∃ p q : F[X], IsUnit (q : PowerSeries F) ∧ (q : PowerSeries F) * f = p :=
  Iff.rfl

/-- Polynomials are rational. -/
theorem coe_mem_rationalSeries {F : Type*} [CommRing F] (p : F[X]) :
    (p : PowerSeries F) ∈ rationalSeries F :=
  ⟨p, 1, by simp, by simp⟩

/-- The determinant of a matrix of rational series is rational. -/
theorem det_mem_rationalSeries {F κ : Type*} [CommRing F] [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ (PowerSeries F)} (hA : ∀ i j, A i j ∈ rationalSeries F) :
    A.det ∈ rationalSeries F := by
  rw [det_apply]
  exact sum_mem fun _ _ => zsmul_mem (prod_mem fun _ _ => hA _ _) _

variable {F : Type*} [Field F]

/-- A quotient of rational series is rational if it is a power series. -/
theorem mem_rationalSeries_of_mul_mem {f g : PowerSeries F} (hg : g ≠ 0)
    (hg' : g ∈ rationalSeries F) (h : g * f ∈ rationalSeries F) : f ∈ rationalSeries F := by
  obtain ⟨a, b, hb, hab⟩ := hg'
  obtain ⟨p, q, hq, hpq⟩ := h
  have ha : a ≠ 0 := by
    rintro rfl
    rw [coe_zero, hb.mul_right_eq_zero] at hab
    exact hg hab
  have hprod : ((q * a : F[X]) : PowerSeries F) * f = (b * p : F[X]) := by
    rw [coe_mul, coe_mul, ← hab, ← hpq]
    ring
  have hq₀ : q ≠ 0 := by
    rintro rfl
    simp at hq
  obtain ⟨c, hc, hX⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (q * a)
    (mul_ne_zero hq₀ ha) 0
  rw [C_0, sub_zero] at hc hX
  rw [hc, coe_mul, coe_pow, coe_X, mul_assoc] at hprod
  obtain ⟨d, hd⟩ := polynomial_of_X_pow_mul _ _ _ hprod.symm
  refine ⟨d, c, ?_, hd.symm⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe, isUnit_iff_ne_zero, ne_eq,
    ← X_dvd_iff]
  exact hX

/-- A solution of a nonsingular system of equations with rational coefficients is rational if it
consists of power series. -/
theorem mem_rationalSeries_of_mul_eq {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ (PowerSeries F)} {B T : Matrix κ ι (PowerSeries F)} (hA : A.det ≠ 0)
    (hA' : ∀ i j, A i j ∈ rationalSeries F) (hB : ∀ i j, B i j ∈ rationalSeries F)
    (h : A * T = B) (i : κ) (j : ι) : T i j ∈ rationalSeries F := by
  refine mem_rationalSeries_of_mul_mem hA (det_mem_rationalSeries hA') ?_
  have e : A.det * T i j = (A.adjugate * B) i j := by
    rw [← h, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      smul_eq_mul]
  rw [e, Matrix.mul_apply]
  refine sum_mem fun a _ => mul_mem ?_ (hB a j)
  rw [adjugate_apply]
  refine det_mem_rationalSeries fun r c => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · exact hA' r c

end Cslib.Code
