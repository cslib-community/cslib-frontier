/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Sign.Basic

import CslibFrontier.Foundations.Analysis.NewmanRational.AbsApprox
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cleared-Integer Newman–BRS Rational Approximation of `sgn(x)`

This module constructs cleared-integer rational approximants `(newmanIntSignNum m d,
newmanIntSignDen m d)` to `sgn(x)` on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`, following the
Newman–Beigel–Reingold–Spielman construction [Newman1964], [BeigelReingoldSpielman1995].

## Main results

* `Cslib.Analysis.Newman.abs_sign_sub_intSignRat_le`: for all `1 ≤ m` and `d : ℕ`, produces
  `NewmanIntSignSpec m d`, bundling degree bounds `≤ d`, explicit integer coefficient bounds,
  global denominator positivity, odd/even symmetry, range envelopes on `[-1, 1]` when `2 * m ≤ d`,
  and uniform `(7 / 2) * exp (-d / (2 * m))` approximation error on
  `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`.

## Implementation notes

* The multi-part output of `abs_sign_sub_intSignRat_le` is packaged as the `Prop`-valued structure
  `NewmanIntSignSpec`, eliminating nested tuple projections and `let`-bound statements.
* When `d < 2 * m`, the construction returns `(0, 1)` since `(7 / 2) * exp (-d / (2 * m)) ≥ 1`.
* When `2 * m ≤ d`, clearing denominators in `newmanSignBasePoly m d` at `r = d / m` scales both
  numerator and denominator by `r ^ (d * (d - 1) / 2)`, reducing the error bound to
  `newman_Ico_ratio_le` from `NewmanRational.AbsApprox`.

## References

* [D. J. Newman, *Rational approximation to `|x|`*][Newman1964] (locator not verified against
  primary text)
* [R. Beigel, N. Reingold, D. Spielman, *`PP` is closed under
  intersection*][BeigelReingoldSpielman1995] (locator not verified against primary text)
-/

public section

namespace Cslib.Analysis.Newman

open Finset Polynomial

/-- Cleared-integer sign node polynomial
`∏ k ∈ range d, (C ((r : ℤ) ^ k) * X + C (((r - 1 : ℕ) : ℤ) ^ k))` at `r = d / m`. -/
@[expose] noncomputable def newmanIntSignNodePoly (m d : ℕ) : ℤ[X] :=
  let r := d / m
  ∏ k ∈ range d, (C ((r : ℤ) ^ k) * X + C (((r - 1 : ℕ) : ℤ) ^ k))

/-- Odd cleared-integer numerator for `sgn(x)` on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`. -/
@[expose] noncomputable def newmanIntSignNum (m d : ℕ) : ℤ[X] :=
  if d < 2 * m then 0 else newmanIntSignNodePoly m d - (newmanIntSignNodePoly m d).comp (-X)

/-- Even cleared-integer denominator for `sgn(x)`, strictly positive on `ℝ`. -/
@[expose] noncomputable def newmanIntSignDen (m d : ℕ) : ℤ[X] :=
  if d < 2 * m then 1 else newmanIntSignNodePoly m d + (newmanIntSignNodePoly m d).comp (-X)

/-- Degree, coefficient, positivity, symmetry, range-envelope, and approximation-error guarantees
for the cleared-integer Newman–BRS sign approximant `(newmanIntSignNum m d, newmanIntSignDen m d)`.
-/
structure NewmanIntSignSpec (m d : ℕ) : Prop where
  /-- The cleared-integer numerator has degree at most `d`. -/
  natDegree_num_le : (newmanIntSignNum m d).natDegree ≤ d
  /-- The cleared-integer denominator has degree at most `d`. -/
  natDegree_den_le : (newmanIntSignDen m d).natDegree ≤ d
  /-- Explicit bound on the absolute value of every numerator coefficient. -/
  coeff_num_natAbs_le :
    ∀ j : ℕ, ((newmanIntSignNum m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)
  /-- Explicit bound on the absolute value of every denominator coefficient. -/
  coeff_den_natAbs_le :
    ∀ j : ℕ, ((newmanIntSignDen m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)
  /-- The real-evaluated denominator is strictly positive everywhere on `ℝ`. -/
  den_pos : ∀ x : ℝ, 0 < ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x
  /-- The real-evaluated numerator is an odd polynomial. -/
  num_odd :
    ∀ x : ℝ, ((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval (-x) =
      -((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x
  /-- The real-evaluated denominator is an even polynomial. -/
  den_even :
    ∀ x : ℝ, ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval (-x) =
      ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x
  /-- Global positive denominator floor on `[-1, 1]` in the nontrivial regime `2 * m ≤ d`. -/
  den_floor :
    2 * m ≤ d → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      2 * (((d / m - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)) ≤
        ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x
  /-- Upper envelope on `|P(x)|` over `[-1, 1]` when `2 * m ≤ d`. -/
  abs_num_le :
    2 * m ≤ d → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x| ≤
        2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m)
  /-- Upper envelope on `Q(x)` over `[-1, 1]` when `2 * m ≤ d`. -/
  den_le :
    2 * m ≤ d → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x ≤
        2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m)
  /-- Uniform `(7 / 2) * exp (-d / (2 * m))` error bound on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`. -/
  approx_error_le :
    ∀ x : ℝ, 1 / (2 : ℝ) ^ m ≤ |x| → |x| ≤ 1 →
      |(SignType.sign x : ℝ) -
        ((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x /
          ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x| ≤
        (7 / 2 : ℝ) * Real.exp (-(d : ℝ) / (2 * (m : ℝ)))

section SignInternals

variable {m d : ℕ}

private noncomputable def newmanSignRatio (m d : ℕ) : ℝ :=
  ((d / m - 1 : ℕ) : ℝ) / ((d / m : ℕ) : ℝ)

private noncomputable def newmanSignBasePoly (m d : ℕ) : ℝ[X] :=
  ∏ k ∈ range d, (X + C (newmanSignRatio m d ^ k))

private theorem eval_newmanSignBasePoly (m d : ℕ) (x : ℝ) :
    (newmanSignBasePoly m d).eval x = ∏ k ∈ range d, (x + newmanSignRatio m d ^ k) := by
  simp [newmanSignBasePoly, Polynomial.eval_prod]

private theorem ne_zero_of_inv_two_pow_le_abs {x : ℝ} (hlo : 1 / (2 : ℝ) ^ m ≤ |x|) : x ≠ 0 := by
  intro h0
  subst h0
  simp only [abs_zero] at hlo
  have : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
  linarith

private theorem abs_sign_sub_intSignRat_le_small (hm : 1 ≤ m) (hdm : d < 2 * m) :
    NewmanIntSignSpec m d := by
  have hP : newmanIntSignNum m d = 0 := by simp [newmanIntSignNum, hdm]
  have hQ : newmanIntSignDen m d = 1 := by simp [newmanIntSignDen, hdm]
  have hPm : (newmanIntSignNum m d).map (algebraMap ℤ ℝ) = 0 := by simp [hP]
  have hQm : (newmanIntSignDen m d).map (algebraMap ℤ ℝ) = 1 := by simp [hQ]
  refine ⟨by simp [hP], by simp [hQ], fun _ => by simp [hP], fun j => ?_,
    fun _ => by simp [hQ], fun _ => by simp [hP], fun _ => by simp [hQ],
    fun h => by omega, fun h => by omega, fun h => by omega, fun x hlo _ => ?_⟩
  · have h1 : (1 : ℕ) ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : (1 : ℕ) ≤ (max (d / m) 1) ^ (d * (d - 1) / 2) := Nat.one_le_pow _ _ (by omega)
    have h3 : ((1 : ℤ[X]).coeff j).natAbs ≤ 1 := by
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
    rw [hQ]
    exact h3.trans (by nlinarith)
  · rw [hPm, hQm]
    simp only [Polynomial.eval_zero, Polynomial.eval_one, zero_div, sub_zero]
    have hne0 : x ≠ 0 := ne_zero_of_inv_two_pow_le_abs hlo
    have hsgn : |(SignType.sign x : ℝ)| = 1 := by
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · rw [sign_neg hneg, SignType.coe_neg_one, abs_neg, abs_one]
      · rw [sign_pos hpos, SignType.coe_one, abs_one]
    rw [hsgn]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hratio : -(1 : ℝ) ≤ -(d : ℝ) / (2 * (m : ℝ)) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mpr (by cast_linarith [hdm])
    calc
      (1 : ℝ) ≤ (7 / 2 : ℝ) * Real.exp (-1) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      _ ≤ (7 / 2 : ℝ) * Real.exp (-(d : ℝ) / (2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hratio) (by norm_num)

private theorem newmanIntSign_deg_coeff (hm : 1 ≤ m) (h2m : 2 * m ≤ d) :
    (newmanIntSignNum m d).natDegree ≤ d ∧ (newmanIntSignDen m d).natDegree ≤ d ∧
    (∀ j : ℕ, ((newmanIntSignNum m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)) ∧
    (∀ j : ℕ, ((newmanIntSignDen m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)) := by
  have hdm : ¬ d < 2 * m := by omega
  set r := d / m
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr_max : max r 1 = r := Nat.max_eq_left (by omega)
  set p := newmanIntSignNodePoly m d
  have hP_def : newmanIntSignNum m d = p - p.comp (-X) := by simp [newmanIntSignNum, hdm, p]
  have hQ_def : newmanIntSignDen m d = p + p.comp (-X) := by simp [newmanIntSignDen, hdm, p]
  have hp_deg : p.natDegree ≤ d := by
    dsimp only [p]
    rw [newmanIntSignNodePoly]
    nat_degree
  have hp_coeff_nonneg : ∀ j, 0 ≤ p.coeff j :=
    coeff_nonneg_linear_prod (range d) (fun k => (r : ℤ) ^ k) (fun k => ((r - 1 : ℕ) : ℤ) ^ k)
      (fun k _ => pow_nonneg (Nat.cast_nonneg r) k)
      (fun k _ => pow_nonneg (Nat.cast_nonneg (r - 1)) k)
  -- Bound `|p(1)| ≤ 2 ^ d * r ^ (d * (d - 1) / 2)` by bounding each linear factor by `2 * r ^ k`.
  have hp_eval1 : (p.eval 1).natAbs ≤ 2 ^ d * r ^ (d * (d - 1) / 2) := by
    have hev : p.eval 1 = ∏ k ∈ range d, (((r : ℕ) ^ k + (r - 1) ^ k : ℕ) : ℤ) := by
      simp [p, newmanIntSignNodePoly, r, Polynomial.eval_prod]
    rw [hev, ← Nat.cast_prod, Int.natAbs_natCast]
    calc
      ∏ k ∈ range d, (r ^ k + (r - 1) ^ k)
          ≤ ∏ k ∈ range d, (2 * r ^ k) := Finset.prod_le_prod fun k _ => by
            have hle : (r - 1) ^ k ≤ r ^ k := Nat.pow_le_pow_left (by omega) k
            omega
      _ = (∏ _k ∈ range d, 2) * ∏ k ∈ range d, r ^ k := Finset.prod_mul_distrib
      _ = 2 ^ d * r ^ (d * (d - 1) / 2) := by
          rw [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
  have h2pow : 2 * (2 ^ d * r ^ (d * (d - 1) / 2)) = 2 ^ (d + 1) * r ^ (d * (d - 1) / 2) := by
    rw [← mul_assoc, ← pow_succ']
  refine ⟨?_, ?_, fun j => ?_, fun j => ?_⟩
  · rw [hP_def]
    nat_degree
  · rw [hQ_def]
    nat_degree
  · rw [hP_def, hr_max, ← h2pow]
    exact (coeff_natAbs_sub_comp_neg_X_le hp_coeff_nonneg j).trans (Nat.mul_le_mul_left 2 hp_eval1)
  · rw [hQ_def, hr_max, ← h2pow]
    exact (coeff_natAbs_add_comp_neg_X_le hp_coeff_nonneg j).trans (Nat.mul_le_mul_left 2 hp_eval1)

private theorem newmanIntSign_map_eval (hm : 1 ≤ m) (h2m : 2 * m ≤ d) :
    (∀ x : ℝ, ((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x =
      ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) *
        ((newmanSignBasePoly m d).eval x - (newmanSignBasePoly m d).eval (-x))) ∧
    (∀ x : ℝ, ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x =
      ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) *
        ((newmanSignBasePoly m d).eval x + (newmanSignBasePoly m d).eval (-x))) := by
  have hdm : ¬ d < 2 * m := by omega
  set r := d / m
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  set p := newmanIntSignNodePoly m d
  have hP_def : newmanIntSignNum m d = p - p.comp (-X) := by simp [newmanIntSignNum, hdm, p]
  have hQ_def : newmanIntSignDen m d = p + p.comp (-X) := by simp [newmanIntSignDen, hdm, p]
  -- Relate the cleared-integer node polynomial to the scaled real base polynomial.
  have hmap_p : ∀ y : ℝ, (p.map (algebraMap ℤ ℝ)).eval y =
      (r : ℝ) ^ (d * (d - 1) / 2) * (newmanSignBasePoly m d).eval y := fun y => by
    have hmp : p.map (algebraMap ℤ ℝ) =
        ∏ k ∈ range d, (C ((r : ℝ) ^ k) * X + C (((r - 1 : ℕ) : ℝ) ^ k)) := by
      dsimp only [p, newmanIntSignNodePoly]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_X]
      simp only [eq_intCast, Int.cast_pow, Int.cast_natCast, r]
    rw [hmp, Polynomial.eval_prod, eval_newmanSignBasePoly, ← Finset.sum_range_id d,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      newmanSignRatio, div_pow]
    change (r : ℝ) ^ k * y + ((r - 1 : ℕ) : ℝ) ^ k =
      (r : ℝ) ^ k * (y + ((r - 1 : ℕ) : ℝ) ^ k / (r : ℝ) ^ k)
    field_simp [(pow_pos hr_pos k).ne']
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h1 : ((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x =
        (p.map (algebraMap ℤ ℝ)).eval x - (p.map (algebraMap ℤ ℝ)).eval (-x) := by
      simp [hP_def, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    rw [h1, hmap_p x, hmap_p (-x)]
    ring
  · have h1 : ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x =
        (p.map (algebraMap ℤ ℝ)).eval x + (p.map (algebraMap ℤ ℝ)).eval (-x) := by
      simp [hQ_def, Polynomial.map_add, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    rw [h1, hmap_p x, hmap_p (-x)]
    ring

private theorem newmanIntSign_env (hm : 1 ≤ m) (h2m : 2 * m ≤ d) :
    (∀ x : ℝ, 2 * (((d / m - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)) ≤
      ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x) ∧
    (∀ x : ℝ, 0 < ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x| ≤
        2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m) ∧
      ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x ≤
        2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m)) := by
  set r := d / m
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set q := newmanSignRatio m d
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr (by omega)) hr_pos
  have hq1 : q < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast (by omega : r - 1 < r))
  set p₀ := newmanSignBasePoly m d
  obtain ⟨hP_eval, hQ_eval⟩ := newmanIntSign_map_eval hm h2m
  have hscale_pos : (0 : ℝ) < (r : ℝ) ^ (d * (d - 1) / 2) := pow_pos hr_pos _
  -- Lower-bound the denominator globally via nonnegativity of `p₀`'s coefficients.
  have hp₀_coeff : ∀ j, 0 ≤ p₀.coeff j := by
    have heq : p₀ = ∏ k ∈ range d, (C (1 : ℝ) * X + C (q ^ k)) := by
      simp [p₀, newmanSignBasePoly, q]
    rw [heq]
    exact coeff_nonneg_linear_prod (range d) (fun _ => 1) (fun k => q ^ k)
      (fun _ _ => by norm_num) (fun k _ => (pow_pos hq0 k).le)
  have hp₀_c0 : p₀.coeff 0 = q ^ (d * (d - 1) / 2) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_newmanSignBasePoly]
    simp only [zero_add]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
  have hQ_floor : ∀ x : ℝ, 2 * (((r - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)) ≤
      ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x := fun x => by
    have h1 := eval_add_comp_neg_X_ge hp₀_coeff x
    rw [Polynomial.eval_add, eval_comp_neg_X, hp₀_c0] at h1
    rw [hQ_eval]
    have hmul : (r : ℝ) ^ (d * (d - 1) / 2) * (2 * q ^ (d * (d - 1) / 2)) =
        2 * (((r - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)) := by
      change (r : ℝ) ^ (d * (d - 1) / 2) *
          (2 * (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (d * (d - 1) / 2)) = _
      rw [div_pow]
      field_simp [hscale_pos.ne']
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left h1 hscale_pos.le
  have hQ_pos : ∀ x : ℝ, 0 < ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x := fun x =>
    lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (by omega)) _)) (hQ_floor x)
  -- Upper-bound `|p₀(x)| ≤ exp (d / m)` on `[-1, 1]` using `1 + q ^ k ≤ exp (q ^ k)`.
  have hp₀_ub : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p₀.eval x| ≤ Real.exp ((d : ℝ) / m) := fun x hx => by
    have habs : |x| ≤ 1 := abs_le.mpr hx
    have hsum : ∑ k ∈ range d, q ^ k ≤ (r : ℝ) := by
      rw [geom_sum_eq hq1.ne]
      have h1q : 1 - q = 1 / (r : ℝ) := one_sub_pred_div (by omega)
      have heq : (q ^ d - 1) / (q - 1) = (1 - q ^ d) * (r : ℝ) := by
        calc
          (q ^ d - 1) / (q - 1) = (1 - q ^ d) / (1 - q) := by
            field_simp [sub_ne_zero.mpr hq1.ne, sub_ne_zero.mpr hq1.ne']
            ring
          _ = (1 - q ^ d) * (r : ℝ) := by
            rw [h1q]
            field_simp [hr_pos.ne']
      rw [heq]
      nlinarith [pow_pos hq0 d]
    calc
      |p₀.eval x| = ∏ k ∈ range d, |x + q ^ k| := by
        rw [eval_newmanSignBasePoly, Finset.abs_prod]
      _ ≤ ∏ k ∈ range d, (1 + q ^ k) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => by
          have hk := abs_of_pos (pow_pos hq0 k)
          linarith [abs_add_le x (q ^ k)]
      _ ≤ ∏ k ∈ range d, Real.exp (q ^ k) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => by
          linarith [Real.add_one_le_exp (q ^ k)]
      _ = Real.exp (∑ k ∈ range d, q ^ k) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp ((d : ℝ) / m) :=
        Real.exp_le_exp.mpr
          (hsum.trans ((le_div_iff₀ hm_pos).mpr (by exact_mod_cast Nat.div_mul_le_self d m)))
  refine ⟨hQ_floor, hQ_pos, fun x hx => ?_⟩
  have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.right], by linarith [hx.left]⟩
  have hpx_ub := hp₀_ub x hx
  have hpnx_ub := hp₀_ub (-x) hnx
  refine ⟨?_, ?_⟩
  · rw [hP_eval, abs_mul, abs_of_pos hscale_pos]
    have htri : |p₀.eval x - p₀.eval (-x)| ≤ 2 * Real.exp ((d : ℝ) / m) :=
      (abs_sub _ _).trans (by linarith)
    nlinarith
  · rw [hQ_eval]
    have htri : p₀.eval x + p₀.eval (-x) ≤ 2 * Real.exp ((d : ℝ) / m) := by
      linarith [le_abs_self (p₀.eval x), le_abs_self (p₀.eval (-x))]
    nlinarith

private theorem newmanIntSign_q_bounds (hm : 1 ≤ m) (h2m : 2 * m ≤ d) :
    0 < newmanSignRatio m d ∧ newmanSignRatio m d < 1 ∧
    newmanSignRatio m d ^ (d - 1) ≤ 1 / (2 : ℝ) ^ m ∧
    (d : ℝ) / (2 * (m : ℝ)) ≤
      2 * newmanSignRatio m d * (1 - newmanSignRatio m d ^ (d - 1)) /
        (1 - newmanSignRatio m d) := by
  set r := d / m
  set q := newmanSignRatio m d
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr (by omega)) hr_pos
  have hq1 : q < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast (by omega : r - 1 < r))
  -- Establish `q ^ (d - 1) ≤ 2 ^ (-m)` via Bernoulli's inequality on `q⁻¹ = 1 + 1 / (r - 1)`.
  have hq_tail : q ^ (d - 1) ≤ 1 / (2 : ℝ) ^ m := by
    have hrm : (r - 1) * m ≤ d - 1 := by
      have h1 : r * m ≤ d := Nat.div_mul_le_self d m
      have h2 : (r - 1) * m + m = r * m := by
        calc
          (r - 1) * m + m = ((r - 1) + 1) * m := by ring
          _ = r * m := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hbern : (2 : ℝ) ≤ (q⁻¹) ^ (r - 1) := by
      have hqi : q⁻¹ = 1 + 1 / ((r - 1 : ℕ) : ℝ) := by
        dsimp only [q, newmanSignRatio]
        rw [inv_div, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by cast_linarith [hr2]
        field_simp [hr1_pos.ne']
        ring
      rw [hqi]
      have h1 := one_add_mul_le_pow
        (by linarith [show (0 : ℝ) ≤ 1 / ((r - 1 : ℕ) : ℝ) by positivity] :
          (-2 : ℝ) ≤ 1 / ((r - 1 : ℕ) : ℝ)) (r - 1)
      have hmul : ((r - 1 : ℕ) : ℝ) * (1 / ((r - 1 : ℕ) : ℝ)) = 1 := by
        have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hr1_ne]
      linarith
    have hqinv1 : (1 : ℝ) ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1.le
    have h2m_le : (2 : ℝ) ^ m ≤ (q⁻¹) ^ (d - 1) := calc
      (2 : ℝ) ^ m ≤ ((q⁻¹) ^ (r - 1)) ^ m := pow_le_pow_left₀ (by norm_num) hbern m
      _ = (q⁻¹) ^ ((r - 1) * m) := (pow_mul _ _ _).symm
      _ ≤ (q⁻¹) ^ (d - 1) := pow_le_pow_right₀ hqinv1 hrm
    rw [one_div]
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) h2m_le
    rwa [inv_pow, inv_inv] at hinv
  refine ⟨hq0, hq1, hq_tail, ?_⟩
  -- Compare `d / (2 * m)` against `2 * (r - 1) * (1 - q ^ (d - 1))` by splitting `r ≥ 3`
  -- versus `r = 2`.
  have hq_def : q = ((r - 1 : ℕ) : ℝ) / (r : ℝ) := rfl
  rw [two_mul_rat_geom_eq hr2 hq_def]
  have hd_lt : d < (r + 1) * m := by
    simpa [r, add_mul, one_mul] using Nat.lt_div_mul_add (a := d) (b := m) (by omega)
  have hd_lt_r : (d : ℝ) < ((r : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hd_lt
  have hdm_lt : (d : ℝ) / (2 * (m : ℝ)) < ((r : ℝ) + 1) / 2 :=
    (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  by_cases hr3 : 3 ≤ r
  · have hq_half : q ^ (d - 1) ≤ 1 / 2 := by
      refine hq_tail.trans ?_
      rw [one_div, one_div]
      exact inv_anti₀ (by norm_num) (by
        have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
        simpa using this)
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hr1_cast]
    cast_nlinarith [hr3, hq_half, hdm_lt]
  · have hr_eq2 : r = 2 := by omega
    have hr1_eq : ((r - 1 : ℕ) : ℝ) = 1 := by
      rw [hr_eq2]
      norm_num
    rw [hr1_eq, mul_one]
    by_cases hm2 : 2 ≤ m
    · have hq_qtr : q ^ (d - 1) ≤ 1 / 4 := by
        refine hq_tail.trans ?_
        rw [one_div, one_div]
        exact inv_anti₀ (by norm_num) (by
          have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm2
          norm_num at this
          exact this)
      have hr_r : (r : ℝ) = 2 := by exact_mod_cast hr_eq2
      rw [hr_r] at hdm_lt
      linarith
    · have hm1 : m = 1 := by omega
      have hlt3 : d < 3 := hd_lt.trans_eq (by rw [hr_eq2, hm1])
      have hd2 : d = 2 := by omega
      have hq_eq : q = 1 / 2 := by
        rw [hq_def, hr_eq2]
        norm_num
      rw [hm1, hd2, hq_eq]
      norm_num

private theorem newmanIntSign_ratio_le (hm : 1 ≤ m) (h2m : 2 * m ≤ d) {x : ℝ}
    (hx_pos : 0 < x) (hx_ge : 1 / (2 : ℝ) ^ m ≤ x) (hx_le : x ≤ 1) :
    |(newmanSignBasePoly m d).eval (-x)| / (newmanSignBasePoly m d).eval x ≤
      Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := by
  set p₀ := newmanSignBasePoly m d
  set q := newmanSignRatio m d
  obtain ⟨hq0, hq1, hq_tail, hgeom⟩ := newmanIntSign_q_bounds hm h2m
  have hrange : range d = insert 0 (Ico 1 d) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  have h0not : (0 : ℕ) ∉ Ico 1 d := by simp
  have hp0_neg : p₀.eval (-x) = (1 - x) * ∏ k ∈ Ico 1 d, (q ^ k - x) := by
    rw [eval_newmanSignBasePoly, hrange, Finset.prod_insert h0not, pow_zero]
    congr 1
    · ring
    · exact Finset.prod_congr rfl fun _ _ => by ring
  have hp0_pos : p₀.eval x = (x + 1) * ∏ k ∈ Ico 1 d, (x + q ^ k) := by
    rw [eval_newmanSignBasePoly, hrange, Finset.prod_insert h0not, pow_zero]
  by_cases hxeq : x = q ^ (d - 1)
  · have hzero : p₀.eval (-x) = 0 := by
      rw [hp0_neg]
      have hmem : d - 1 ∈ Ico 1 d := mem_Ico.mpr ⟨by omega, by omega⟩
      rw [Finset.prod_eq_zero hmem (by rw [hxeq, sub_self]), mul_zero]
    simp only [hzero, abs_zero, zero_div]
    exact (Real.exp_pos _).le
  · have hx_gt : q ^ (d - 1) < x := lt_of_le_of_ne (hq_tail.trans hx_ge) (Ne.symm hxeq)
    have hfac0 : |1 - x| / (x + 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hρ_split : |p₀.eval (-x)| / p₀.eval x = (|1 - x| / (x + 1)) *
        (|∏ k ∈ Ico 1 d, (x - q ^ k)| / (∏ k ∈ Ico 1 d, (x + q ^ k))) := by
      rw [hp0_neg, hp0_pos, abs_mul, mul_div_mul_comm, abs_prod_sub_comm]
    rw [hρ_split]
    have hico_le := newman_Ico_ratio_le hq0 hq1 (by omega) hx_gt hx_le
    have hico_nonneg : 0 ≤ |∏ k ∈ Ico 1 d, (x - q ^ k)| / (∏ k ∈ Ico 1 d, (x + q ^ k)) :=
      div_nonneg (abs_nonneg _) (Finset.prod_nonneg fun k _ => by positivity)
    calc
      (|1 - x| / (x + 1)) * (|∏ k ∈ Ico 1 d, (x - q ^ k)| / (∏ k ∈ Ico 1 d, (x + q ^ k)))
          ≤ 1 * (|∏ k ∈ Ico 1 d, (x - q ^ k)| / (∏ k ∈ Ico 1 d, (x + q ^ k))) :=
            mul_le_mul_of_nonneg_right hfac0 hico_nonneg
      _ = |∏ k ∈ Ico 1 d, (x - q ^ k)| / (∏ k ∈ Ico 1 d, (x + q ^ k)) := one_mul _
      _ ≤ Real.exp (-2 * q * (1 - q ^ (d - 1)) / (1 - q)) := hico_le
      _ ≤ Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hre : -2 * q * (1 - q ^ (d - 1)) / (1 - q) =
              -(2 * q * (1 - q ^ (d - 1)) / (1 - q)) := by ring
          rw [hre, neg_div]
          linarith

private theorem newmanIntSign_error_pos (hm : 1 ≤ m) (h2m : 2 * m ≤ d) {x : ℝ}
    (hx_pos : 0 < x) (hx_ge : 1 / (2 : ℝ) ^ m ≤ x) (hx_le : x ≤ 1) :
    |(SignType.sign x : ℝ) -
      ((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x /
        ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x| ≤
      (7 / 2 : ℝ) * Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := by
  have hr2 : 2 ≤ d / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr_pos : (0 : ℝ) < (d / m : ℕ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set p₀ := newmanSignBasePoly m d
  obtain ⟨hP_eval, hQ_eval⟩ := newmanIntSign_map_eval hm h2m
  obtain ⟨_, hQ_pos, _⟩ := newmanIntSign_env hm h2m
  obtain ⟨hq0, _, _, _⟩ := newmanIntSign_q_bounds hm h2m
  have hscale_pos : (0 : ℝ) < ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) := pow_pos hr_pos _
  rw [sign_pos hx_pos, SignType.coe_one, hP_eval x, hQ_eval x, mul_div_mul_left _ _ hscale_pos.ne']
  have hpx_pos : 0 < p₀.eval x :=
    eval_newmanSignBasePoly m d x ▸ Finset.prod_pos fun k _ => add_pos hx_pos (pow_pos hq0 k)
  have hden_pos : 0 < p₀.eval x + p₀.eval (-x) :=
    (mul_pos_iff_of_pos_left hscale_pos).mp (hQ_eval x ▸ hQ_pos x)
  -- Control `ρ = |p₀(-x)| / p₀(x) ≤ exp (-d / (2 * m)) ≤ e⁻¹ ≤ 3 / 7`.
  set ρ := |p₀.eval (-x)| / p₀.eval x
  have hρ_le : ρ ≤ Real.exp (-(d : ℝ) / (2 * (m : ℝ))) :=
    newmanIntSign_ratio_le hm h2m hx_pos hx_ge hx_le
  have hratio : -(d : ℝ) / (2 * (m : ℝ)) ≤ -1 :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mpr (by cast_linarith [h2m])
  have hρ_le_37 : ρ ≤ 3 / 7 := calc
    ρ ≤ Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := hρ_le
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr hratio
    _ = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
    _ ≤ 3 / 7 := by
        rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
  have h1 : |p₀.eval (-x)| = ρ * p₀.eval x := (div_eq_iff hpx_pos.ne').mp rfl
  have hden_ge : (1 - ρ) * p₀.eval x ≤ p₀.eval x + p₀.eval (-x) :=
    by linarith [neg_abs_le (p₀.eval (-x))]
  have herr : |1 - (p₀.eval x - p₀.eval (-x)) / (p₀.eval x + p₀.eval (-x))| =
      2 * |p₀.eval (-x)| / (p₀.eval x + p₀.eval (-x)) := by
    have heq : 1 - (p₀.eval x - p₀.eval (-x)) / (p₀.eval x + p₀.eval (-x)) =
        2 * p₀.eval (-x) / (p₀.eval x + p₀.eval (-x)) := by
      field_simp [hden_pos.ne']
      ring
    rw [heq, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hden_pos]
  rw [herr]
  calc
    2 * |p₀.eval (-x)| / (p₀.eval x + p₀.eval (-x))
        ≤ 2 * (ρ * p₀.eval x) / ((1 - ρ) * p₀.eval x) := by
          rw [h1]
          exact div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) hpx_pos) hden_ge
    _ = 2 * ρ / (1 - ρ) := by field_simp [hpx_pos.ne']
    _ ≤ 2 * ρ / (4 / 7) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = (7 / 2 : ℝ) * ρ := by ring
    _ ≤ (7 / 2 : ℝ) * Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := by linarith

end SignInternals

/-- Cleared-`ℤ[X]` Newman–BRS rational approximation of `sgn(x)` with `(7 / 2) * exp (-d / (2 * m))`
error, degree and coefficient bounds, strict positivity, parity, and range envelopes on `[-1, 1]`.
-/
theorem abs_sign_sub_intSignRat_le {m d : ℕ} (hm : 1 ≤ m) : NewmanIntSignSpec m d := by
  by_cases hdm : d < 2 * m
  · exact abs_sign_sub_intSignRat_le_small hm hdm
  have h2m : 2 * m ≤ d := by omega
  obtain ⟨hdeg_num, hdeg_den, hcoeff_num, hcoeff_den⟩ := newmanIntSign_deg_coeff hm h2m
  obtain ⟨hP_eval, hQ_eval⟩ := newmanIntSign_map_eval hm h2m
  obtain ⟨hQ_floor, hQ_pos, hPQ_ub⟩ := newmanIntSign_env hm h2m
  have hnum_odd : ∀ x : ℝ, ((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval (-x) =
      -((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x := fun x => by
    rw [hP_eval (-x), hP_eval x, neg_neg]
    ring
  have hden_even : ∀ x : ℝ, ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval (-x) =
      ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x := fun x => by
    rw [hQ_eval (-x), hQ_eval x, neg_neg]
    ring
  refine ⟨hdeg_num, hdeg_den, hcoeff_num, hcoeff_den, hQ_pos, hnum_odd, hden_even,
    fun _ x hx => hQ_floor x, fun _ x hx => (hPQ_ub x hx).left,
    fun _ x hx => (hPQ_ub x hx).right, fun x hlo hhi => ?_⟩
  -- Reduce the error bound to `x > 0` by odd/even symmetry of `sgn`, `P`, and `Q`.
  wlog hx_pos : 0 < x generalizing x
  · have hne0 : x ≠ 0 := ne_zero_of_inv_two_pow_le_abs hlo
    have hx_neg : x < 0 := lt_of_le_of_ne (le_of_not_gt hx_pos) hne0
    have hnx := this (x := -x) (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
    have hsgn_neg : (SignType.sign (-x) : ℝ) = -(SignType.sign x : ℝ) := by
      rw [Left.sign_neg, SignType.coe_neg]
    rw [hsgn_neg, hnum_odd x, hden_even x] at hnx
    have heq : |-(SignType.sign x : ℝ) -
          -((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x /
            ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x| =
        |(SignType.sign x : ℝ) -
          ((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x /
            ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x| := by
      rw [← abs_neg]
      congr 1
      ring
    rwa [heq] at hnx
  rw [abs_of_pos hx_pos] at hlo hhi
  exact newmanIntSign_error_pos hm h2m hx_pos hlo hhi

end Cslib.Analysis.Newman
