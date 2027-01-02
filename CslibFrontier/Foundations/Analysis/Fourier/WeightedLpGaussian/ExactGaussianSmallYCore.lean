/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.Basic

import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Weighted-`L^p` Centered Periodic Gaussian Bound for Small Variance (`0 < y ≤ 5 / 4`)

Proves `periodicGaussian1D_weighted_lp_le_small_y_zero`: for all `0 < y ≤ 5 / 4` and `0 < p < 1`,
the centered (`ξ = 0`) periodized Gaussian satisfies
`∫ θ in [-1/2, 1/2], (periodicGaussian1D y 0 θ) ^ p * |θ| ^ (p - 1) ≤ lpGaussianConst p`.

## Main results

* `Cslib.Analysis.Fourier.WeightedLpGaussian.periodicGaussian1D_weighted_lp_le_small_y_zero`:
  sharp centered weighted-`L^p` bound for `0 < y ≤ 5 / 4` and `0 < p < 1`.

## References

Original elementary measure-theoretic proof using concave tangent envelopes and Gaussian integrals.
-/

public section

noncomputable section

open Real MeasureTheory Set Filter
open scoped BigOperators

namespace Cslib.Analysis.Fourier.WeightedLpGaussian

/-! ## Section 1: elementary inequalities -/

/-- Concavity tangent inequality for `x ↦ x ^ p` with `0 < p < 1`. -/
private lemma rpow_add_le_tangent {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (a + b) ^ p ≤ a ^ p + p * a ^ (p - 1) * b := by
  have hba : 0 ≤ b / a := div_nonneg hb ha.le
  have h := mul_le_mul_of_nonneg_left
    (rpow_one_add_le_one_add_mul_self (s := b / a) (by linarith) hp0.le hp1.le)
    (Real.rpow_nonneg ha.le p)
  rw [← Real.mul_rpow ha.le (by linarith), show a * (1 + b / a) = a + b by field_simp [ha.ne'],
    mul_add, mul_one, show a ^ p * (p * (b / a)) = p * (a ^ p / a) * b by ring,
    ← Real.rpow_sub_one ha.ne'] at h
  exact h

/-- Auxiliary weighted bound: `p * t ^ p ≤ p * t + (1 - p) * exp (-1)`. -/
private lemma p_mul_rpow_le {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht0 : 0 ≤ t) :
    p * t ^ p ≤ p * t + (1 - p) * Real.exp (-1) := by
  have h1p : 0 < 1 - p := by linarith
  have hp_le : p ≤ Real.exp (-(1 - p)) := by
    have h := Real.add_one_le_exp (-(1 - p))
    have heq : -(1 - p) + 1 = p := by ring
    rwa [heq] at h
  have hraise : p ^ (1 / (1 - p)) ≤ Real.exp (-1) := by
    have hq : (0 : ℝ) ≤ 1 / (1 - p) := by positivity
    have h := Real.rpow_le_rpow hp0.le hp_le hq
    have hrhs : (Real.exp (-(1 - p))) ^ (1 / (1 - p)) = Real.exp (-1) := by
      rw [← Real.exp_mul]
      congr 1
      field_simp
    rwa [hrhs] at h
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := p) (w₂ := 1 - p)
    (p₁ := t) (p₂ := p ^ (1 / (1 - p))) hp0.le h1p.le ht0
    (Real.rpow_nonneg hp0.le _) (by ring)
  have hcombo : (p ^ (1 / (1 - p))) ^ (1 - p) = p := by
    rw [← Real.rpow_mul hp0.le]
    have h1 : (1 / (1 - p)) * (1 - p) = 1 := by field_simp
    rw [h1, Real.rpow_one]
  rw [hcombo] at hgm
  have h2 : (1 - p) * p ^ (1 / (1 - p)) ≤ (1 - p) * Real.exp (-1) :=
    mul_le_mul_of_nonneg_left hraise h1p.le
  calc p * t ^ p = t ^ p * p := by ring
    _ ≤ p * t + (1 - p) * p ^ (1 / (1 - p)) := hgm
    _ ≤ p * t + (1 - p) * Real.exp (-1) := by linarith

/-! ## Section 2: pointwise exponential comparison -/

/-- Shared log-to-exp tail used by both the minus and plus branch comparisons. -/
private lemma exp_branch_of_log_le {y p A B : ℝ} (hB : 0 < B)
    (hlog : (1 - p) * Real.log (2 * B) ≤ (Real.pi / y) * (A - p * B ^ 2)) :
    (1 / 2 : ℝ) ^ p * Real.exp (-Real.pi / y * A) ≤
      (1 / 2 : ℝ) * B ^ (p - 1) * Real.exp (-Real.pi * p / y * B ^ 2) := by
  have h2B : 0 < 2 * B := by linarith
  have hexp : (2 * B) ^ (1 - p) ≤ Real.exp (Real.pi / y * (A - p * B ^ 2)) := by
    have h := Real.exp_le_exp.mpr hlog
    rwa [show Real.exp ((1 - p) * Real.log (2 * B)) = (2 * B) ^ (1 - p) by
      rw [Real.rpow_def_of_pos h2B]; congr 1; ring] at h
  have hinv : Real.exp (-Real.pi / y * (A - p * B ^ 2)) ≤ (2 * B) ^ (p - 1) := by
    rw [show -Real.pi / y * (A - p * B ^ 2) = -(Real.pi / y * (A - p * B ^ 2)) by ring,
      Real.exp_neg, show p - 1 = -(1 - p) by ring, Real.rpow_neg h2B.le]
    simpa [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos h2B _) hexp
  have hpow_split : (1 / 2 : ℝ) ^ p * (2 * B) ^ (p - 1) = (1 / 2 : ℝ) * B ^ (p - 1) := by
    have hp : (1 / 2 : ℝ) ^ p = (1 / 2 : ℝ) ^ (p - 1) * (1 / 2 : ℝ) := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
    have hBsplit : B ^ (p - 1) = (2 * B) ^ (p - 1) * (1 / 2 : ℝ) ^ (p - 1) := by
      rw [← Real.mul_rpow h2B.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1; ring
    rw [hp, hBsplit]; ring
  have hstep : Real.exp (-Real.pi / y * A) =
      Real.exp (-Real.pi / y * (A - p * B ^ 2)) * Real.exp (-Real.pi * p / y * B ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 / 2 : ℝ) ^ p * Real.exp (-Real.pi / y * A)
      = (1 / 2 : ℝ) ^ p * (Real.exp (-Real.pi / y * (A - p * B ^ 2)) *
          Real.exp (-Real.pi * p / y * B ^ 2)) := by rw [hstep]
    _ ≤ (1 / 2 : ℝ) ^ p * ((2 * B) ^ (p - 1) * Real.exp (-Real.pi * p / y * B ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le) (by positivity)
    _ = (1 / 2 : ℝ) * B ^ (p - 1) * Real.exp (-Real.pi * p / y * B ^ 2) := by
        rw [← mul_assoc, hpow_split]

/-- Minus-branch pointwise comparison for `m ≥ 1`. -/
private lemma exp_minus_pointwise_le {y p u : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 5 / 4) (hp0 : 0 < p) (hp1 : p < 1)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ^ p *
        Real.exp (-Real.pi / y *
          (((m : ℝ) - (1 / 2 : ℝ) * u ^ (1 / p)) ^ 2 -
            (1 - p) * ((1 / 2 : ℝ) * u ^ (1 / p)) ^ 2)) ≤
      (1 / 2 : ℝ) * ((m : ℝ) - (1 / 2 : ℝ) * u) ^ (p - 1) *
        Real.exp (-Real.pi * p / y * ((m : ℝ) - (1 / 2 : ℝ) * u) ^ 2) := by
  let mr : ℝ := (m : ℝ)
  have hmr : (1 : ℝ) ≤ mr := by dsimp [mr]; exact_mod_cast hm
  let v : ℝ := u ^ (1 / p)
  have hv_le_u : v ≤ u := by
    have h1 : (1 : ℝ) ≤ 1 / p := (le_div_iff₀ hp0).mpr (by linarith)
    simpa [v] using Real.rpow_le_rpow_of_exponent_ge hu0 hu1 h1
  have hDelta_ge : (1 - p) * mr * (mr - u) ≤
      ((mr - (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
        p * (mr - (1 / 2 : ℝ) * u) ^ 2 := by
    have hcoef : 0 ≤ mr - (p / 4) * (u + v) := by
      nlinarith [mul_le_mul hp1.le (by linarith : u + v ≤ 2) (by positivity) zero_le_one]
    nlinarith [mul_nonneg hcoef (by linarith : 0 ≤ u - v)]
  have hlog2 : Real.log (2 * mr - u) ≤ 2 * mr * (mr - u) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans <| by
      nlinarith [sq_nonneg (mr - 1),
        mul_nonneg (by linarith : 0 ≤ mr - 1) (by linarith : 0 ≤ 1 - u)]
  have hpi2 : (2 : ℝ) ≤ Real.pi / y := (le_div_iff₀ hy0).mpr (by nlinarith [Real.pi_gt_d2, hy1])
  refine exp_branch_of_log_le (by linarith) ?_
  rw [show 2 * (mr - (1 / 2 : ℝ) * u) = 2 * mr - u by ring]
  have hbase_nn : 0 ≤ (1 - p) * mr * (mr - u) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  calc (1 - p) * Real.log (2 * mr - u)
      ≤ 2 * ((1 - p) * mr * (mr - u)) := by
        nlinarith [mul_le_mul_of_nonneg_left hlog2 (by linarith : 0 ≤ 1 - p)]
    _ ≤ (Real.pi / y) * ((1 - p) * mr * (mr - u)) := mul_le_mul_of_nonneg_right hpi2 hbase_nn
    _ ≤ (Real.pi / y) * (((mr - (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
          p * (mr - (1 / 2 : ℝ) * u) ^ 2) := mul_le_mul_of_nonneg_left hDelta_ge (by positivity)

private lemma exp_neg_one_lt : Real.exp (-1) < 37 / 100 := by
  rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
  nlinarith [Real.exp_one_gt_d9]

private lemma log_three_lt : Real.log 3 < 11 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 6
  have h3 : (3 : ℝ) < ∑ i ∈ Finset.range 6, (11 / 10 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private lemma plus_log_bound_eq_one {u t : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (ht : (251 / 100 : ℝ) ≤ t) :
    Real.log (2 + u) ≤ t * (1 - Real.exp (-1) - (1 / 4) * Real.exp (-1)) := by
  have h1 : Real.log (2 + u) < 11 / 10 :=
    (Real.log_le_log (by linarith) (by linarith)).trans_lt log_three_lt
  nlinarith [exp_neg_one_lt]

private lemma plus_log_bound_ge_two {mr u t : ℝ} (hmr : 2 ≤ mr) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (ht : (251 / 100 : ℝ) ≤ t) :
    Real.log (2 * mr + u) ≤ t * (mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1)) := by
  have hlog_le : Real.log (2 * mr + u) ≤ 2 * mr := by
    have h1 := Real.log_le_log (by linarith) (show 2 * mr + u ≤ 2 * mr + 1 by linarith)
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * mr + 1 by linarith)]
  have hpos_rhs : 0 ≤ mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1) := by
    nlinarith [exp_neg_one_lt, sq_nonneg (mr - 2)]
  nlinarith [exp_neg_one_lt, sq_nonneg (mr - 2), mul_le_mul_of_nonneg_right ht hpos_rhs]

/-- Plus-branch pointwise comparison for `m ≥ 1`. -/
private lemma exp_plus_pointwise_le {y p u : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 5 / 4) (hp0 : 0 < p) (hp1 : p < 1)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ^ p *
        Real.exp (-Real.pi / y *
          (((m : ℝ) + (1 / 2 : ℝ) * u ^ (1 / p)) ^ 2 -
            (1 - p) * ((1 / 2 : ℝ) * u ^ (1 / p)) ^ 2)) ≤
      (1 / 2 : ℝ) * ((m : ℝ) + (1 / 2 : ℝ) * u) ^ (p - 1) *
        Real.exp (-Real.pi * p / y * ((m : ℝ) + (1 / 2 : ℝ) * u) ^ 2) := by
  let mr : ℝ := (m : ℝ)
  have hmr : (1 : ℝ) ≤ mr := by dsimp [mr]; exact_mod_cast hm
  let v : ℝ := u ^ (1 / p)
  have hv0 : 0 < v := Real.rpow_pos_of_pos hu0 _
  have hvp : v ^ p = u := by
    rw [show v ^ p = u ^ (1 / p * p) from (Real.rpow_mul hu0.le _ _).symm,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hv2p : (v ^ 2) ^ p = u ^ 2 := by
    rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv0.le, mul_comm, Real.rpow_mul hv0.le, hvp,
      Real.rpow_natCast]
  have hvu : -(1 - p) * Real.exp (-1) ≤ v - p * u := by
    have h := p_mul_rpow_le (p := p) (t := v) hp0 hp1 hv0.le
    rw [hvp] at h
    nlinarith
  have hvu2 : -(1 - p) * Real.exp (-1) ≤ p * (v ^ 2 - u ^ 2) := by
    have h := p_mul_rpow_le (p := p) (t := v ^ 2) hp0 hp1 (sq_nonneg v)
    rw [hv2p] at h
    linarith
  have hDelta_ge : (1 - p) * (mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1)) ≤
      ((mr + (1 / 2 : ℝ) * v) ^ 2 - (1 - p) * ((1 / 2 : ℝ) * v) ^ 2) -
        p * (mr + (1 / 2 : ℝ) * u) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hvu (by linarith : 0 ≤ mr)]
  have hpi_y : (251 / 100 : ℝ) ≤ Real.pi / y :=
    (le_div_iff₀ hy0).mpr (by nlinarith [Real.pi_gt_d2, hy1])
  have hlog_numeric : Real.log (2 * mr + u) ≤
      (Real.pi / y) * (mr ^ 2 - Real.exp (-1) * mr - (1 / 4) * Real.exp (-1)) := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simpa [mr] using plus_log_bound_eq_one hu0 hu1 hpi_y
    · have hmr2 : (2 : ℝ) ≤ mr := by dsimp [mr]; exact_mod_cast (by omega : 2 ≤ m)
      exact plus_log_bound_ge_two hmr2 hu0 hu1 hpi_y
  refine exp_branch_of_log_le (by linarith) ?_
  rw [show 2 * (mr + (1 / 2 : ℝ) * u) = 2 * mr + u by ring]
  have h1 := mul_le_mul_of_nonneg_left hlog_numeric (by linarith : 0 ≤ 1 - p)
  have h3 := mul_le_mul_of_nonneg_left hDelta_ge (by positivity : (0 : ℝ) ≤ Real.pi / y)
  linarith

/-! ## Section 3: the Gaussian kernel and its periodization -/

/-- One-dimensional Gaussian kernel with scale parameter `y`. -/
private noncomputable def gk (y t : ℝ) : ℝ :=
  (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * t ^ 2 / y)

private lemma gk_pos {y t : ℝ} (hy : 0 < y) : 0 < gk y t := by
  unfold gk
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hy)) (Real.exp_pos _)

private lemma gk_nonneg {y t : ℝ} (hy : 0 < y) : 0 ≤ gk y t := (gk_pos hy).le

private lemma gk_continuous (y : ℝ) : Continuous (fun t : ℝ => gk y t) := by
  unfold gk
  have h : Continuous fun t : ℝ => -Real.pi * t ^ 2 / y := by fun_prop
  exact continuous_const.mul (Real.continuous_exp.comp h)

private lemma gk_pow_eq {y p t : ℝ} (hy : 0 < y) :
    gk y t ^ p = y ^ (-(p / 2)) * Real.exp (-(p * Real.pi / y) * t ^ 2) := by
  unfold gk
  have hsqrt : (Real.sqrt y)⁻¹ = y ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le]
  rw [hsqrt, Real.mul_rpow (Real.rpow_nonneg hy.le _) (Real.exp_pos _).le,
    ← Real.rpow_mul hy.le, ← Real.exp_mul]
  congr 2
  · ring
  · field_simp [hy.ne']

private lemma summable_gk_int {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    Summable (fun m : ℤ => gk y (θ + (m : ℝ))) :=
  ((summable_shifted_gaussian (div_pos Real.pi_pos hy) (-θ)).mul_left (Real.sqrt y)⁻¹).congr
    fun m => by unfold gk; congr 2; field_simp [hy.ne']; ring

private lemma summable_gk_shift_plus {y θ : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => gk y (θ + ((k + 1 : ℕ) : ℝ))) := by
  have h := (summable_int_iff_summable_nat_and_neg.mp (summable_gk_int hy θ)).1
  exact (h.comp_injective Nat.succ_injective).congr fun k => by
    dsimp only [Function.comp_def]; congr 1

private lemma summable_gk_shift_minus {y θ : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => gk y (θ - ((k + 1 : ℕ) : ℝ))) := by
  have h := (summable_int_iff_summable_nat_and_neg.mp (summable_gk_int hy θ)).2
  exact (h.comp_injective Nat.succ_injective).congr fun k => by
    dsimp only [Function.comp_def]; congr 1; push_cast; ring

private lemma pg_split {y θ : ℝ} (hy : 0 < y) :
    periodicGaussian1D y 0 θ = gk y θ +
      ∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ))) := by
  change (∑' m : ℤ, gk y (θ - 0 + (m : ℝ))) = _
  simp only [sub_zero]
  let f : ℤ → ℝ := fun m => gk y (θ + (m : ℝ))
  have hpos := (summable_int_iff_summable_nat_and_neg.mp (summable_gk_int hy θ)).1
  have hB : Summable (fun k : ℕ => gk y (θ - ((k + 1 : ℕ) : ℝ))) := summable_gk_shift_minus hy
  have hneg : Summable (fun n : ℕ => f (-(n + 1))) :=
    hB.congr fun n => by
      simp only [f]
      congr 1
      push_cast
      ring
  have hA : Summable (fun k : ℕ => f (k + 1)) :=
    (summable_gk_shift_plus (y := y) (θ := θ) hy).congr fun k => by
      simp only [f]
      congr 1
  have hsplit : ∑' n : ℤ, f n = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n + 1)) :=
    tsum_of_nat_of_neg_add_one hpos hneg
  have hnat : ∑' n : ℕ, f n = f 0 + ∑' k : ℕ, f (k + 1) := by
    simpa [Finset.sum_range_one] using
      (Summable.sum_add_tsum_nat_add (f := fun n : ℕ => f n) 1 hpos).symm
  have hcombine : (∑' k : ℕ, f (k + 1)) + ∑' k : ℕ, gk y (θ - ((k + 1 : ℕ) : ℝ)) =
      ∑' k : ℕ, (f (k + 1) + gk y (θ - ((k + 1 : ℕ) : ℝ))) :=
    (Summable.tsum_add hA hB).symm
  have hBeq : (∑' n : ℕ, f (-(n + 1))) = ∑' k : ℕ, gk y (θ - ((k + 1 : ℕ) : ℝ)) :=
    tsum_congr fun n => by
      simp only [f]
      congr 1
      push_cast
      ring
  have hfin : ∑' k : ℕ, (f (k + 1) + gk y (θ - ((k + 1 : ℕ) : ℝ))) =
      ∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ))) :=
    tsum_congr fun k => by
      simp only [f]
      congr 1
  have hzero : f 0 = gk y θ := by simp [f]
  rw [show (∑' m : ℤ, gk y (θ + (m : ℝ))) = ∑' n : ℤ, f n from rfl,
    hsplit, hnat, hzero, hBeq, add_assoc, hcombine, hfin]

/-! ## Section 4: change of variables and interval decomposition in `ℝ≥0∞` -/

private lemma image_half_rpow_Ioc {p : ℝ} (hp0 : 0 < p) :
    (fun u : ℝ => (1 / 2 : ℝ) * u ^ (1 / p)) '' Set.Ioc (0 : ℝ) 1 =
      Set.Ioc (0 : ℝ) (1 / 2) := by
  ext θ
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    have hle := Real.rpow_le_one hu0.le hu1 (by positivity : (0 : ℝ) ≤ 1 / p)
    exact ⟨by positivity, by linarith⟩
  · rintro ⟨hθ0, hθ1⟩
    refine ⟨(2 * θ) ^ p, ⟨Real.rpow_pos_of_pos (by linarith) p,
      Real.rpow_le_one (by linarith) (by linarith) hp0.le⟩, ?_⟩
    dsimp only
    rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hp0.ne', Real.rpow_one]
    ring

private lemma subst_integrand_eq (p u X : ℝ) (hp0 : 0 < p) (hu0 : 0 < u) :
    ((1 / 2 : ℝ) * (1 / p) * u ^ (1 / p - 1)) *
        (p * X * ((1 / 2 : ℝ) * u ^ (1 / p)) ^ (p - 1)) =
      (1 / 2 : ℝ) ^ p * X := by
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hu0.le _), ← Real.rpow_mul hu0.le,
    show 1 / p * (p - 1) = 1 - 1 / p by field_simp [hp0.ne']]
  calc ((1 / 2 : ℝ) * (1 / p) * u ^ (1 / p - 1)) *
        (p * X * ((1 / 2 : ℝ) ^ (p - 1) * u ^ (1 - 1 / p)))
      = ((1 / 2 : ℝ) ^ (p - 1) * (1 / 2 : ℝ)) * ((1 / p) * p) *
          (u ^ (1 / p - 1) * u ^ (1 - 1 / p)) * X := by ring
    _ = (1 / 2 : ℝ) ^ p * 1 * 1 * X := by
        rw [← Real.rpow_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_add_cancel,
          one_div_mul_cancel hp0.ne', ← Real.rpow_add hu0,
          show 1 / p - 1 + (1 - 1 / p) = 0 by ring, Real.rpow_zero]
    _ = (1 / 2 : ℝ) ^ p * X := by ring

private lemma lintegral_rpow_subst {p : ℝ} (hp0 : 0 < p) (F : ℝ → ℝ) :
    ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (p * F θ * θ ^ (p - 1)) =
      ∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 / 2 : ℝ) ^ p * F ((1 / 2 : ℝ) * u ^ (1 / p))) := by
  have hderiv : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => (1 / 2 : ℝ) * u ^ (1 / p))
        ((1 / 2 : ℝ) * (1 / p) * u ^ (1 / p - 1)) (Set.Ioc (0 : ℝ) 1) u := fun u hu => by
    simpa [mul_assoc] using ((Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).const_mul
      (1 / 2 : ℝ)).hasDerivWithinAt
  have hmono : MonotoneOn (fun u : ℝ => (1 / 2 : ℝ) * u ^ (1 / p)) (Set.Ioc (0 : ℝ) 1) :=
    fun _ ha _ _ hab => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha.1.le hab (by positivity)) (by norm_num)
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioc hderiv hmono (fun θ => ENNReal.ofReal (p * F θ * θ ^ (p - 1)))
  rw [image_half_rpow_Ioc hp0] at hcov
  rw [hcov]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hfu_nn : 0 ≤ (1 / 2 : ℝ) * (1 / p) * u ^ (1 / p - 1) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hu.1.le _)
  rw [← ENNReal.ofReal_mul hfu_nn, subst_integrand_eq p u _ hp0 hu.1]

private lemma lintegral_half_comp_mul (G : ℝ → ℝ) :
    ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 / 2 : ℝ) * G ((1 / 2 : ℝ) * u)) =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (G θ) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ (1 / 2 : ℝ) (by norm_num)
  have hmap : Measure.map e volume = ENNReal.ofReal 2 • volume := by
    simpa [e, smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) (r := (1 / 2 : ℝ)) (by norm_num)
  have h1 := MeasureTheory.lintegral_map_equiv (μ := volume)
    (Set.indicator (Set.Ioc (0 : ℝ) (1 / 2)) fun θ => ENNReal.ofReal (G θ)) e
  rw [hmap, lintegral_smul_measure, lintegral_indicator measurableSet_Ioc,
    show (fun u => Set.indicator (Set.Ioc (0 : ℝ) (1 / 2)) (fun θ => ENNReal.ofReal (G θ)) (e u)) =
      Set.indicator (Set.Ioc (0 : ℝ) 1) (fun u => ENNReal.ofReal (G ((1 / 2 : ℝ) * u))) by
      funext u; simp [Set.indicator_apply, e],
    lintegral_indicator measurableSet_Ioc] at h1
  rw [setLIntegral_congr_fun measurableSet_Ioc
      (fun u _ => ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h1, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma lintegral_Ioc_add_left (H : ℝ → ENNReal) (c : ℝ) :
    ∫⁻ t in Set.Ioc c (c + 1 / 2), H t =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), H (θ + c) := by
  have h := (MeasureTheory.measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight c) H (Set.Ioc c (c + 1 / 2))
  rw [show (· + c) ⁻¹' Set.Ioc c (c + 1 / 2) = Set.Ioc (0 : ℝ) (1 / 2) by
    ext θ; simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith] at h
  exact h.symm

private lemma lintegral_Ioc_sub_left (H : ℝ → ENNReal) (c : ℝ) :
    ∫⁻ t in Set.Ioc (c - 1 / 2) c, H t =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), H (c - θ) := by
  have h := (Measure.measurePreserving_sub_left volume c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_subLeft c) H (Set.Ico (c - 1 / 2) c)
  rw [show (c - ·) ⁻¹' Set.Ico (c - 1 / 2) c = Set.Ioc (0 : ℝ) (1 / 2) by
    ext θ; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith,
    MeasureTheory.restrict_Ico_eq_restrict_Ioc] at h
  exact h.symm

private lemma lintegral_Ioi_half_partition (H : ℝ → ENNReal) :
    (∫⁻ t in Set.Ioi (1 / 2 : ℝ), H t) =
      ∑' k : ℕ, ((∫⁻ t in Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1), H t) +
                 (∫⁻ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 3 / 2), H t)) := by
  let f : ℕ → ℝ := fun k => (k : ℝ) + 1 / 2
  have hf_mono : Monotone f := fun _ _ hab => by dsimp [f]; gcongr
  have hf_unbdd : ¬BddAbove (Set.range f) := fun ⟨B, hB⟩ => by
    obtain ⟨k, hk⟩ := exists_nat_gt B
    have hfk : f k ≤ B := hB ⟨k, rfl⟩
    dsimp [f] at hfk
    linarith
  have hunion : (⋃ k : ℕ, Set.Ioc (f k) (f (k + 1))) = Set.Ioi (1 / 2 : ℝ) := by
    simpa [f] using iUnion_Ioc_map_succ_eq_Ioi (f := f) (fun k => hf_mono (Nat.zero_le k)) hf_unbdd
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => Set.Ioc (f k) (f (k + 1))) :=
    hf_mono.pairwise_disjoint_on_Ioc_succ
  rw [← hunion, MeasureTheory.lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj]
  refine tsum_congr fun k => ?_
  have hsucc : f (k + 1) = (k : ℝ) + 3 / 2 := by dsimp [f]; push_cast; ring
  rw [hsucc, show Set.Ioc (f k) ((k : ℝ) + 3 / 2) =
      Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1) ∪ Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 3 / 2) from
    (Set.Ioc_union_Ioc_eq_Ioc (by dsimp [f]; linarith) (by linarith)).symm]
  exact MeasureTheory.lintegral_union measurableSet_Ioc
    (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1)

/-! ## Section 5: the Gaussian `L^p` integral and branch comparisons -/

private lemma lintegral_gk_pow_Ioi {y p : ℝ} (hy : 0 < y) (hp0 : 0 < p) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (gk y t ^ p * t ^ (p - 1)) =
      ENNReal.ofReal (lpGaussianConst p / 2) := by
  set b : ℝ := p * Real.pi / y with hbdef
  have hb : 0 < b := by rw [hbdef]; positivity
  have hcast : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (gk y t ^ p * t ^ (p - 1)) =
      ENNReal.ofReal (y ^ (-(p / 2))) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-b * t ^ 2) * t ^ (p - 1)) := by
    rw [← MeasureTheory.lintegral_const_mul _ (by measurability)]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _), gk_pow_eq hy, hbdef]
    congr 1
    ring
  rw [hcast, lintegral_exp_neg_mul_sq_rpow_Ioi hb hp0,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)]
  congr 1
  have hcomb : y ^ (-(p / 2)) * b ^ (-(p / 2)) = ((p * Real.pi) ^ (p / 2))⁻¹ := by
    rw [← Real.mul_rpow hy.le hb.le,
      show y * b = p * Real.pi by rw [hbdef]; field_simp [hy.ne'],
      Real.rpow_neg (mul_pos hp0 Real.pi_pos).le]
  dsimp [lpGaussianConst]
  have hπpos : 0 < (p * Real.pi) ^ (p / 2) :=
    Real.rpow_pos_of_pos (mul_pos hp0 Real.pi_pos) _
  calc y ^ (-(p / 2)) * (b ^ (-(p / 2)) * (1 / 2) * Real.Gamma (p / 2))
      = (y ^ (-(p / 2)) * b ^ (-(p / 2))) * (1 / 2) * Real.Gamma (p / 2) := by ring
    _ = ((p * Real.pi) ^ (p / 2))⁻¹ * (1 / 2) * Real.Gamma (p / 2) := by rw [hcomb]
    _ = Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2) / 2 := by field_simp [hπpos.ne']

private lemma hk_signed_eq {y p θ s : ℝ} (hy : 0 < y) (hs : s ^ 2 = 1) (m : ℕ) :
    p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + s * (m : ℝ)) =
      p * y ^ (-(p / 2)) *
        Real.exp (-Real.pi / y * (((m : ℝ) + s * θ) ^ 2 - (1 - p) * θ ^ 2)) * θ ^ (p - 1) := by
  rw [gk_pow_eq (p := p - 1) hy, gk, Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le]
  have hsq : (θ + s * (m : ℝ)) ^ 2 = ((m : ℝ) + s * θ) ^ 2 := by
    linear_combination ((m : ℝ) ^ 2 - θ ^ 2) * hs
  have hpow : y ^ (-((p - 1) / 2)) * y ^ (-(1 / 2 : ℝ)) = y ^ (-(p / 2)) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  have hexp : Real.exp (-((p - 1) * Real.pi / y) * θ ^ 2) *
        Real.exp (-Real.pi * (θ + s * (m : ℝ)) ^ 2 / y) =
      Real.exp (-Real.pi / y * (((m : ℝ) + s * θ) ^ 2 - (1 - p) * θ ^ 2)) := by
    rw [← Real.exp_add, hsq]
    congr 1
    field_simp [hy.ne']
    ring
  linear_combination p * θ ^ (p - 1) *
    (Real.exp (-((p - 1) * Real.pi / y) * θ ^ 2) *
      Real.exp (-Real.pi * (θ + s * (m : ℝ)) ^ 2 / y) * hpow + y ^ (-(p / 2)) * hexp)

private lemma lintegral_hk_signed_le {y p s : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 5 / 4)
    (hp0 : 0 < p) (hp1 : p < 1) (hs : s = 1 ∨ s = -1) (m : ℕ) (hm : 1 ≤ m) :
    (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + s * (m : ℝ)))) ≤
      (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (gk y ((m : ℝ) + s * θ) ^ p * ((m : ℝ) + s * θ) ^ (p - 1))) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let F : ℝ → ℝ := fun θ =>
    y ^ (-(p / 2)) * Real.exp (-Real.pi / y * (((m : ℝ) + s * θ) ^ 2 - (1 - p) * θ ^ 2))
  have h1 : (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + s * (m : ℝ)))) =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (p * F θ * θ ^ (p - 1)) :=
    MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun θ _ => by
      rw [hk_signed_eq hy0 hs2 m]
      congr 1
      dsimp only [F]
      ring
  have h2 : (∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 / 2 : ℝ) ^ p * F ((1 / 2 : ℝ) * u ^ (1 / p)))) ≤
      ∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 / 2 : ℝ) * (gk y ((m : ℝ) + s * ((1 / 2 : ℝ) * u)) ^ p *
          ((m : ℝ) + s * ((1 / 2 : ℝ) * u)) ^ (p - 1))) := by
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply ENNReal.ofReal_le_ofReal
    have hpt : (1 / 2 : ℝ) ^ p *
          Real.exp (-Real.pi / y *
            (((m : ℝ) + s * ((1 / 2 : ℝ) * u ^ (1 / p))) ^ 2 -
              (1 - p) * ((1 / 2 : ℝ) * u ^ (1 / p)) ^ 2)) ≤
        (1 / 2 : ℝ) * ((m : ℝ) + s * ((1 / 2 : ℝ) * u)) ^ (p - 1) *
          Real.exp (-Real.pi * p / y * ((m : ℝ) + s * ((1 / 2 : ℝ) * u)) ^ 2) := by
      rcases hs with rfl | rfl
      · simpa using exp_plus_pointwise_le hy0 hy1 hp0 hp1 hu.1 hu.2 m hm
      · simpa [sub_eq_add_neg] using exp_minus_pointwise_le hy0 hy1 hp0 hp1 hu.1 hu.2 m hm
    have hmul := mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg hy0.le (-(p / 2)))
    rw [gk_pow_eq hy0, show -(p * Real.pi / y) * ((m : ℝ) + s * ((1 / 2 : ℝ) * u)) ^ 2 =
        -Real.pi * p / y * ((m : ℝ) + s * ((1 / 2 : ℝ) * u)) ^ 2 by ring]
    dsimp only [F]
    linarith
  rw [h1, lintegral_rpow_subst hp0 F]
  exact h2.trans_eq (by
    simpa only [mul_assoc] using lintegral_half_comp_mul (fun t : ℝ =>
      gk y ((m : ℝ) + s * t) ^ p * ((m : ℝ) + s * t) ^ (p - 1)))

private lemma pg_pointwise_bound {y p θ : ℝ} (hy : 0 < y) (hp0 : 0 < p) (hp1 : p < 1)
    (hθ : 0 < θ) :
    periodicGaussian1D y 0 θ ^ p * θ ^ (p - 1) ≤ gk y θ ^ p * θ ^ (p - 1) +
      ∑' k : ℕ, (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)) +
                 p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ))) := by
  have hT_nn : 0 ≤ ∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ))) :=
    tsum_nonneg fun k => add_nonneg (gk_nonneg hy) (gk_nonneg hy)
  have htan := rpow_add_le_tangent (a := gk y θ)
    (b := ∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ))))
    (gk_pos hy) hT_nn hp0 hp1
  have hθnn : 0 ≤ θ ^ (p - 1) := Real.rpow_nonneg hθ.le _
  have hmul := mul_le_mul_of_nonneg_right htan hθnn
  have hdist : p * gk y θ ^ (p - 1) *
        (∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ)))) * θ ^ (p - 1) =
      ∑' k : ℕ, (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)) +
                 p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ))) := by
    have hrearr : p * gk y θ ^ (p - 1) *
          (∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ)))) * θ ^ (p - 1) =
        (p * gk y θ ^ (p - 1) * θ ^ (p - 1)) *
          (∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) + gk y (θ - ((k + 1 : ℕ) : ℝ)))) := by ring
    rw [hrearr, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    ring
  calc periodicGaussian1D y 0 θ ^ p * θ ^ (p - 1)
      = (gk y θ + ∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) +
          gk y (θ - ((k + 1 : ℕ) : ℝ)))) ^ p * θ ^ (p - 1) := by rw [pg_split hy]
    _ ≤ (gk y θ ^ p + p * gk y θ ^ (p - 1) *
          (∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) +
            gk y (θ - ((k + 1 : ℕ) : ℝ))))) * θ ^ (p - 1) := hmul
    _ = gk y θ ^ p * θ ^ (p - 1) + p * gk y θ ^ (p - 1) *
          (∑' k : ℕ, (gk y (θ + ((k + 1 : ℕ) : ℝ)) +
            gk y (θ - ((k + 1 : ℕ) : ℝ)))) * θ ^ (p - 1) := by ring
    _ = gk y θ ^ p * θ ^ (p - 1) +
          ∑' k : ℕ, (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)) +
                     p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ))) := by
        rw [hdist]

private lemma lintegral_pg_le {y p : ℝ} (hy0 : 0 < y) (hp0 : 0 < p) (hp1 : p < 1) :
    (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (periodicGaussian1D y 0 θ ^ p * θ ^ (p - 1))) ≤
      (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (gk y θ ^ p * θ ^ (p - 1))) +
        ∑' k : ℕ,
          ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
              ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)))) +
           (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
              ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) *
                gk y (θ - ((k + 1 : ℕ) : ℝ))))) := by
  let A : ℝ → ENNReal := fun θ => ENNReal.ofReal (gk y θ ^ p * θ ^ (p - 1))
  let Bp : ℕ → ℝ → ENNReal := fun k θ =>
    ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)))
  let Bm : ℕ → ℝ → ENNReal := fun k θ =>
    ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ)))
  have hgkm : Measurable (fun θ : ℝ => gk y θ) := (gk_continuous y).measurable
  have hmeasB : ∀ s : ℝ, ∀ k : ℕ, Measurable fun θ : ℝ =>
      ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + s * ((k + 1 : ℕ) : ℝ))) :=
    fun _ _ => ENNReal.measurable_ofReal.comp <|
      (((measurable_const.mul (hgkm.pow_const _)).mul (by measurability)).mul
        (hgkm.comp (measurable_id.add measurable_const)))
  have hmeasBp : ∀ k : ℕ, Measurable (Bp k) := fun k => by simpa [Bp] using hmeasB 1 k
  have hmeasBm : ∀ k : ℕ, Measurable (Bm k) := fun k => by
    simpa [Bm, sub_eq_add_neg] using hmeasB (-1) k
  have hpt : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))),
      ENNReal.ofReal (periodicGaussian1D y 0 θ ^ p * θ ^ (p - 1)) ≤
        A θ + ∑' k : ℕ, (Bp k θ + Bm k θ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hnnC : 0 ≤ p * gk y θ ^ (p - 1) * θ ^ (p - 1) :=
      mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg (gk_nonneg hy0) _))
        (Real.rpow_nonneg hθ.1.le _)
    have hsumm : Summable (fun k : ℕ =>
        p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + ((k + 1 : ℕ) : ℝ)) +
        p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ - ((k + 1 : ℕ) : ℝ))) :=
      (((summable_gk_shift_plus (y := y) (θ := θ) hy0).add
        (summable_gk_shift_minus (y := y) (θ := θ) hy0)).mul_left
        (p * gk y θ ^ (p - 1) * θ ^ (p - 1))).congr fun _ => by ring
    refine (ENNReal.ofReal_le_ofReal (pg_pointwise_bound hy0 hp0 hp1 hθ.1)).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (gk_nonneg hy0) p)
        (Real.rpow_nonneg hθ.1.le _)) (tsum_nonneg fun _ => add_nonneg
        (mul_nonneg hnnC (gk_nonneg hy0)) (mul_nonneg hnnC (gk_nonneg hy0))),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => add_nonneg
        (mul_nonneg hnnC (gk_nonneg hy0)) (mul_nonneg hnnC (gk_nonneg hy0))) hsumm]
    congr 1
    exact tsum_congr fun _ => ENNReal.ofReal_add (mul_nonneg hnnC (gk_nonneg hy0))
      (mul_nonneg hnnC (gk_nonneg hy0))
  have hmeas_tsum : Measurable (fun θ : ℝ => ∑' k : ℕ, (Bp k θ + Bm k θ)) :=
    Measurable.tsum fun k => (hmeasBp k).add (hmeasBm k)
  calc (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
          ENNReal.ofReal (periodicGaussian1D y 0 θ ^ p * θ ^ (p - 1)))
      ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), (A θ + ∑' k : ℕ, (Bp k θ + Bm k θ)) :=
        MeasureTheory.lintegral_mono_ae hpt
    _ = (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), A θ) +
          ∑' k : ℕ, ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), Bp k θ) +
                     (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), Bm k θ)) := by
        rw [MeasureTheory.lintegral_add_right' A hmeas_tsum.aemeasurable,
          MeasureTheory.lintegral_tsum (f := fun k θ => Bp k θ + Bm k θ)
            (fun k => ((hmeasBp k).add (hmeasBm k)).aemeasurable)]
        congr 1
        exact tsum_congr fun k => MeasureTheory.lintegral_add_right' (Bp k) (hmeasBm k).aemeasurable

/-- Sharp `lpGaussianConst p` weighted-`L^p` bound for the centered (`ξ = 0`)
1D periodized Gaussian across small and medium variances `0 < y ≤ 5 / 4` and `0 < p < 1`. -/
theorem periodicGaussian1D_weighted_lp_le_small_y_zero {y p : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 5 / 4) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      (periodicGaussian1D y 0 θ) ^ p * |θ| ^ (p - 1) ≤
      lpGaussianConst p := by
  let H : ℝ → ENNReal := fun t => ENNReal.ofReal (gk y t ^ p * t ^ (p - 1))
  let P : ℝ → ENNReal := fun t => ENNReal.ofReal (periodicGaussian1D y 0 t ^ p * t ^ (p - 1))
  let Qs : ℝ → ℕ → ℝ → ENNReal := fun s k θ =>
    ENNReal.ofReal (p * gk y θ ^ (p - 1) * θ ^ (p - 1) * gk y (θ + s * ((k + 1 : ℕ) : ℝ)))
  have hmain : (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), P θ) ≤
      ENNReal.ofReal (lpGaussianConst p / 2) := by
    have htail : (∑' k : ℕ, ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), Qs 1 k θ) +
          (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), Qs (-1) k θ))) ≤
        ∫⁻ t in Set.Ioi (1 / 2 : ℝ), H t := by
      have hshift : ∀ k : ℕ,
          (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), H (((k + 1 : ℕ) : ℝ) + θ)) +
            (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), H (((k + 1 : ℕ) : ℝ) - θ)) =
          (∫⁻ t in Set.Ioc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1), H t) +
            (∫⁻ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 3 / 2), H t) := fun k => by
        have hc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [add_comm, hc, ← lintegral_Ioc_sub_left H ((k : ℝ) + 1),
          show (k : ℝ) + 1 - 1 / 2 = (k : ℝ) + 1 / 2 by ring,
          MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc
            (f := fun θ => H ((k : ℝ) + 1 + θ)) (g := fun θ => H (θ + ((k : ℝ) + 1)))
            (fun θ _ => by dsimp only; rw [add_comm]),
          ← lintegral_Ioc_add_left H ((k : ℝ) + 1),
          show (k : ℝ) + 1 + 1 / 2 = (k : ℝ) + 3 / 2 by ring]
      have h1 : (∑' k : ℕ, ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), Qs 1 k θ) +
            (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), Qs (-1) k θ))) ≤
          ∑' k : ℕ, ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), H (((k + 1 : ℕ) : ℝ) + θ)) +
            (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), H (((k + 1 : ℕ) : ℝ) - θ))) :=
        Summable.tsum_le_tsum (fun k => add_le_add
          (by simpa only [Qs, H, one_mul] using
            lintegral_hk_signed_le hy0 hy1 hp0 hp1 (Or.inl rfl) (k + 1) (by omega))
          (by simpa only [Qs, H, neg_one_mul, ← sub_eq_add_neg] using
            lintegral_hk_signed_le hy0 hy1 hp0 hp1 (Or.inr rfl) (k + 1) (by omega)))
          CompleteLattice.summable CompleteLattice.summable
      rw [lintegral_Ioi_half_partition H]
      exact h1.trans_eq (tsum_congr hshift)
    have hpg : (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), P θ) ≤
        (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), H θ) +
          ∑' k : ℕ, ((∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), Qs 1 k θ) +
            (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), Qs (-1) k θ)) := by
      simpa only [P, H, Qs, one_mul, neg_one_mul, ← sub_eq_add_neg] using
        lintegral_pg_le hy0 hp0 hp1
    have hdisj0 : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioi (1 / 2)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
    calc (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), P θ)
        ≤ (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), H θ) + ∫⁻ t in Set.Ioi (1 / 2 : ℝ), H t :=
          hpg.trans (add_le_add le_rfl htail)
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), H t := by
          rw [← MeasureTheory.lintegral_union measurableSet_Ioi hdisj0,
            Set.Ioc_union_Ioi_eq_Ioi (by norm_num)]
      _ = ENNReal.ofReal (lpGaussianConst p / 2) := lintegral_gk_pow_Ioi hy0 hp0
  have hhalf : ∫ θ in Set.Icc (0 : ℝ) (1 / 2), (periodicGaussian1D y 0 θ) ^ p * |θ| ^ (p - 1) ≤
      lpGaussianConst p / 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun θ =>
          mul_nonneg (Real.rpow_nonneg (periodicGaussian1D_nonneg y 0 θ) p)
            (Real.rpow_nonneg (abs_nonneg θ) _))
        (((measurable_periodicGaussian1D y 0).pow_const p).mul
          (continuous_abs.measurable.pow_const (p - 1))).aestronglyMeasurable]
    have hcongr : (∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (periodicGaussian1D y 0 θ ^ p * |θ| ^ (p - 1))) =
        ∫⁻ θ in Set.Ioc (0 : ℝ) (1 / 2), P θ :=
      MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => by
        dsimp only [P]
        rw [abs_of_pos hθ.1]
    rw [hcongr]
    have hnn : 0 ≤ lpGaussianConst p / 2 := div_nonneg (lpGaussianConst_pos hp0).le (by norm_num)
    ennreal_to_real using hmain
  rw [integral_Icc_symm_of_even (by norm_num) (integrableOn_periodicGaussian1D_weighted hy0 hp0 0)
    fun θ => by rw [periodicGaussian1D_zero_even, abs_neg]]
  linarith

end Cslib.Analysis.Fourier.WeightedLpGaussian
