/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Group/AddChar.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite sums and `ZMod.stdAddChar` identities for additive characters

This module provides the `Finset.sum`-to-`Finset.prod` bridge for Mathlib's `AddChar`, together
with reusable orthogonality, conjugation, and real-part bounds for `ZMod.stdAddChar`.

## Main results

* `Cslib.ForMathlib.AddChar.map_sum_eq_prod`: for any `ψ : AddChar A M`,
  `ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i)`.
* `Cslib.ForMathlib.AddChar.stdAddChar_indicator`: character indicator identity on `ZMod p`.
* `Cslib.ForMathlib.AddChar.sum_stdAddChar_neg_dotProduct`: multidimensional character
  orthogonality on `ι → ZMod p`.
* `Cslib.ForMathlib.AddChar.stdAddChar_mul_conj_self`,
  `Cslib.ForMathlib.AddChar.stdAddChar_sub_eq_mul_conj`: unit-circle conjugation identities for
  `ZMod.stdAddChar`.
* `Cslib.ForMathlib.AddChar.cos_two_pi_div_lt_one`,
  `Cslib.ForMathlib.AddChar.re_stdAddChar_le_cos`: real-part upper bound for nontrivial values of
  `ZMod.stdAddChar`.
-/

public section

namespace Cslib.ForMathlib.AddChar

/-- An additive character maps a finite sum to the corresponding finite product. -/
theorem map_sum_eq_prod {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  simpa only [← ofAdd_sum, AddChar.toMonoidHom_apply, toAdd_ofAdd] using
    map_prod ψ.toMonoidHom (fun i => Multiplicative.ofAdd (f i)) s

/-- Indicator of `0 : ZMod p` expressed as the uniform average of `ZMod.stdAddChar (a * x)`. -/
theorem stdAddChar_indicator {p : ℕ} [NeZero p] (x : ZMod p) :
    (if x = 0 then (1 : ℂ) else 0) = ((p : ℂ))⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (a * x) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar p), ZMod.card, Nat.cast_ite,
    Nat.cast_zero]
  split_ifs
  · exact (inv_mul_cancel₀ hp).symm
  · simp only [mul_zero]

/-- Multidimensional character orthogonality on `ι → ZMod p`. -/
theorem sum_stdAddChar_neg_dotProduct {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → ZMod p) :
    (∑ f : ι → ZMod p, ZMod.stdAddChar (- ∑ u : ι, a u * f u)) =
      if a = 0 then (p : ℂ) ^ Fintype.card ι else 0 := by
  have hterm (f : ι → ZMod p) :
      ZMod.stdAddChar (- ∑ u : ι, a u * f u) = ∏ u : ι, ZMod.stdAddChar ((-a u) * f u) := by
    rw [← Finset.sum_neg_distrib, map_sum_eq_prod]
    exact Finset.prod_congr rfl fun u _ => by rw [neg_mul]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun u x => ZMod.stdAddChar ((-a u) * x))]
  have hcoord (u : ι) :
      (∑ x : ZMod p, ZMod.stdAddChar ((-a u) * x)) = if a u = 0 then (p : ℂ) else 0 := by
    simp_rw [mul_comm (-a u)]
    rw [AddChar.sum_mulShift (-a u) (ZMod.isPrimitive_stdAddChar p), ZMod.card, Nat.cast_ite,
      Nat.cast_zero]
    simp only [neg_eq_zero]
  simp_rw [hcoord]
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [ite_eq_right ha]
    obtain ⟨u, hu⟩ : ∃ u, a u ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)

/-- Every value of `ZMod.stdAddChar` has unit modulus, so `χ(x) * conj (χ(x)) = 1`. -/
theorem stdAddChar_mul_conj_self {p : ℕ} [NeZero p] (x : ZMod p) :
    ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe,
    one_pow, Complex.ofReal_one]

/-- `ZMod.stdAddChar (x - y) = ZMod.stdAddChar x * conj (ZMod.stdAddChar y)`. -/
theorem stdAddChar_sub_eq_mul_conj {p : ℕ} [NeZero p] (x y : ZMod p) :
    ZMod.stdAddChar (x - y) = ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar y) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right (stdAddChar_mul_conj_self y)

/-- For `2 ≤ p`, `cos (2π / p) < 1`. -/
theorem cos_two_pi_div_lt_one {p : ℕ} (hp : 2 ≤ p) :
    Real.cos (2 * Real.pi / (p : ℝ)) < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < 2 * Real.pi / (p : ℝ) := by positivity
  have hle : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  simpa only [Real.cos_zero] using
    Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨hpos.le, hle⟩ hpos

/-- For `2 ≤ p` and `x ≠ 0` in `ZMod p`, `Re (ZMod.stdAddChar x) ≤ cos (2π / p)`. -/
theorem re_stdAddChar_le_cos {p : ℕ} [NeZero p] (hp2 : 2 ≤ p) {x : ZMod p} (hx : x ≠ 0) :
    (ZMod.stdAddChar x).re ≤ Real.cos (2 * Real.pi / (p : ℝ)) := by
  have hre : (ZMod.stdAddChar x).re = Real.cos (2 * Real.pi * (x.val : ℝ) / (p : ℝ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, mul_div_assoc]
  rw [hre]
  have hp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbase : 2 * Real.pi / (p : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by rw [div_le_iff₀ hp]; cast_nlinarith [hp2, hpi]⟩
  have hx_pos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h0 =>
    hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
  by_cases hhalf : 2 * (x.val : ℝ) ≤ p
  · refine Real.strictAntiOn_cos.antitoneOn hbase
      ⟨by positivity, by rw [div_le_iff₀ hp]; nlinarith⟩
      (div_le_div_of_nonneg_right (by cast_nlinarith [hx_pos, hpi]) hp.le)
  · push Not at hhalf
    have hθ : Real.cos (2 * Real.pi * (x.val : ℝ) / (p : ℝ)) =
        Real.cos (2 * Real.pi * ((p : ℝ) - x.val) / (p : ℝ)) := by
      have heq : 2 * Real.pi * (x.val : ℝ) / (p : ℝ) =
          2 * Real.pi - 2 * Real.pi * ((p : ℝ) - x.val) / (p : ℝ) := by
        field_simp [hp.ne']
        ring
      rw [heq, Real.cos_two_pi_sub]
    rw [hθ]
    have hsub1 : (1 : ℝ) ≤ (p : ℝ) - x.val := by
      cast_linarith [x.val_lt]
    refine Real.strictAntiOn_cos.antitoneOn hbase
      ⟨by positivity, by rw [div_le_iff₀ hp]; nlinarith⟩
      (div_le_div_of_nonneg_right (by nlinarith) hp.le)

end Cslib.ForMathlib.AddChar
