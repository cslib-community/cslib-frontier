/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.BarrierLogBounds
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Doubly-Exponential Scale Sequence for Depth-3 Matroid-Girth Barriers

Defines the doubly-exponential scale recursion `d3Scale n t` and its stopping time
`d3ScaleLen hn` used to balance the three wire layers in the depth-3 barrier construction.

## Main definitions

* `Cslib.Circuits.Linear.MatroidGirthLB.d3ScaleExpr`: one-step real scale expression
  `n^(2/5) * s^(3/5) / (log (e * n / s))^(3/5)`.
* `Cslib.Circuits.Linear.MatroidGirthLB.d3Scale`: capped integer scale sequence
  `s_0 = 1`, `s_{t+1} = min (n / 10000) ⌊d3ScaleExpr n s_t⌋`.
* `Cslib.Circuits.Linear.MatroidGirthLB.d3ScaleLen`: first index `t` where `d3Scale n t`
  reaches `n / 10000`.

## Main results

* `Cslib.Circuits.Linear.MatroidGirthLB.d3_scale_bounds`, `d3_scale_mono`, `d3_scale_one_ge`:
  basic range, monotonicity, and first-step lower bounds (`s₁ ≥ 39` and `s₁ ≥ n^(1/5) - 1`).
* `Cslib.Circuits.Linear.MatroidGirthLB.d3_scale_ratio_rpow`, `d3_scaleLen_le`: doubly-exponential
  contraction `n / s_t ≤ n^((4/5)^t)` and stopping-time upper bounds
  `L ≤ 5 log log n` and `L ≤ 25 s₁`.
* `Cslib.Circuits.Linear.MatroidGirthLB.d3_scale_wire_ratio_le`: adjacent-step wire-budget ratio
  bound `s_{t+1}^(5/3) * log (e * n / s_{t+1}) / (n^(2/3) * s_t) ≤ 1`.

## References

* [A. Gál, K. A. Hansen, M. Koucký, P. Pudlák, E. Viola, *Tight Bounds on Computing
  Error-Correcting Codes by Bounded-Depth Circuits with Arbitrary Gates*]
  [GalHansenKouckyPudlakViola2013]
* [P. Pudlák, *Communication in bounded depth circuits*][Pudlak1994]
* [S. Jukna, *Boolean Function Complexity*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Linear.MatroidGirthLB

/-- Real-valued one-step recursion expression for the doubly-exponential depth-3 scale schedule. -/
@[expose] noncomputable def d3ScaleExpr (n s : ℕ) : ℝ :=
  (n : ℝ) ^ (2 / 5 : ℝ) * (s : ℝ) ^ (3 / 5 : ℝ) /
    (Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) ^ (3 / 5 : ℝ)

/-- Doubly-exponential depth-3 scale sequence `s_0 = 1`, `s_{t+1} = min (n / 10000) ⌊expr(s_t)⌋`. -/
@[expose] noncomputable def d3Scale (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => min (n / 10000) (Nat.floor (d3ScaleExpr n (d3Scale n t)))

private lemma ratio_ge_10000 {n s : ℕ} (hs : 1 ≤ s) (hsc : s ≤ n / 10000) :
    (10000 : ℝ) ≤ (n : ℝ) / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hs_pos]
  exact_mod_cast (by omega : 10000 * s ≤ n)

private lemma log_exp_one_mul_pos {R : ℝ} (hR : 1 ≤ R) : 0 < Real.log (Real.exp 1 * R) := by
  apply Real.log_pos
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  nlinarith

/-- Rewrites `d3ScaleExpr n s` in terms of the ratio `n / s`. -/
theorem d3_scaleExpr_eq_ratio {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    d3ScaleExpr n s =
      (s : ℝ) * (((n : ℝ) / (s : ℝ)) ^ (2 / 5 : ℝ) /
        (Real.log (Real.exp 1 * ((n : ℝ) / (s : ℝ)))) ^ (3 / 5 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  unfold d3ScaleExpr
  have hnum : (n : ℝ) ^ (2 / 5 : ℝ) * (s : ℝ) ^ (3 / 5 : ℝ) =
      (s : ℝ) * ((n : ℝ) / (s : ℝ)) ^ (2 / 5 : ℝ) := by real_log
  rw [hnum, mul_div_assoc, mul_div_assoc]

/-- Lower bound `s * (n / s)^(1/5) ≤ d3ScaleExpr n s` when `10^8 ≤ n` and `1 ≤ s ≤ n / 10000`. -/
theorem d3_scaleExpr_ge_rpow {n s : ℕ} (hn : 10 ^ 8 ≤ n) (hs1 : 1 ≤ s) (hsc : s ≤ n / 10000) :
    (s : ℝ) * ((n : ℝ) / (s : ℝ)) ^ (1 / 5 : ℝ) ≤ d3ScaleExpr n s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  set R : ℝ := (n : ℝ) / (s : ℝ) with hR_def
  have hR_ge : (10000 : ℝ) ≤ R := ratio_ge_10000 hs1 hsc
  have hR_pos : 0 < R := by linarith
  have hlog_pos : 0 < Real.log (Real.exp 1 * R) := log_exp_one_mul_pos (by linarith)
  have hlog_le : Real.log (Real.exp 1 * R) ≤ R ^ (1 / 3 : ℝ) := by
    have h := d3_log_eR_le hR_ge
    have hpos : 0 ≤ R ^ (1 / 3 : ℝ) := by positivity
    linarith
  rw [d3_scaleExpr_eq_ratio (by omega) hs1, ← hR_def]
  generalize Real.log (Real.exp 1 * R) = L at hlog_pos hlog_le ⊢
  real_log [hlog_le]

/-- Six-fold growth bound `6 * s ≤ d3ScaleExpr n s` for `10^8 ≤ n` and `1 ≤ s ≤ n / 10000`. -/
theorem d3_scaleExpr_ge_six_mul {n s : ℕ} (hn : 10 ^ 8 ≤ n) (hs1 : 1 ≤ s) (hsc : s ≤ n / 10000) :
    6 * (s : ℝ) ≤ d3ScaleExpr n s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hR_ge : (10000 : ℝ) ≤ (n : ℝ) / (s : ℝ) := ratio_ge_10000 hs1 hsc
  have h6 : (6 : ℝ) ≤ ((n : ℝ) / (s : ℝ)) ^ (1 / 5 : ℝ) := by
    have hpow : (6 : ℝ) ^ 5 ≤ (n : ℝ) / (s : ℝ) := by
      norm_num
      linarith
    simpa only [Nat.cast_ofNat] using
      le_rpow_inv_nat (k := 5) (a := 6) (by norm_num) (by norm_num) hpow
  calc
    6 * (s : ℝ) = (s : ℝ) * 6 := by ring
    _ ≤ (s : ℝ) * ((n : ℝ) / (s : ℝ)) ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_left h6 hs_pos.le
    _ ≤ d3ScaleExpr n s := d3_scaleExpr_ge_rpow hn hs1 hsc

/-- Range bounds `1 ≤ d3Scale n t ≤ n / 10000` for all `t` when `10^8 ≤ n`. -/
theorem d3_scale_bounds {n : ℕ} (hn : 10 ^ 8 ≤ n) (t : ℕ) :
    1 ≤ d3Scale n t ∧ d3Scale n t ≤ n / 10000 := by
  induction t with
  | zero =>
    simp only [d3Scale]
    omega
  | succ t ih =>
    simp only [d3Scale]
    refine ⟨le_min (by omega) ?_, min_le_left _ _⟩
    have h6 := d3_scaleExpr_ge_six_mul hn ih.1 ih.2
    have hs1 : (1 : ℝ) ≤ (d3Scale n t : ℝ) := by exact_mod_cast ih.1
    exact Nat.le_floor (by
      push_cast
      linarith)

/-- Stepwise six-fold growth `min (n / 10000) (6 * s_t) ≤ s_{t+1}`. -/
theorem d3_scale_succ_ge_min {n : ℕ} (hn : 10 ^ 8 ≤ n) (t : ℕ) :
    min (n / 10000) (6 * d3Scale n t) ≤ d3Scale n (t + 1) := by
  obtain ⟨h1, hc⟩ := d3_scale_bounds hn t
  simp only [d3Scale]
  apply min_le_min_left
  apply Nat.le_floor
  push_cast
  exact d3_scaleExpr_ge_six_mul hn h1 hc

/-- One-step monotonicity `d3Scale n t ≤ d3Scale n (t + 1)`. -/
theorem d3_scale_step_mono {n : ℕ} (hn : 10 ^ 8 ≤ n) (t : ℕ) :
    d3Scale n t ≤ d3Scale n (t + 1) := by
  obtain ⟨_, hc⟩ := d3_scale_bounds hn t
  have h := d3_scale_succ_ge_min hn t
  omega

/-- Monotonicity of `d3Scale n` in the step index. -/
theorem d3_scale_mono {n : ℕ} (hn : 10 ^ 8 ≤ n) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    d3Scale n t₁ ≤ d3Scale n t₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (d3_scale_step_mono hn _)

/-- Strict one-step increase before reaching the cap `n / 10000`. -/
theorem d3_scale_strict_of_lt {n : ℕ} (hn : 10 ^ 8 ≤ n) {t : ℕ}
    (hlt : d3Scale n t < n / 10000) :
    d3Scale n t + 1 ≤ d3Scale n (t + 1) := by
  obtain ⟨h1, _⟩ := d3_scale_bounds hn t
  have h := d3_scale_succ_ge_min hn t
  omega

/-- The scale sequence `d3Scale n` reaches `n / 10000` in finitely many steps. -/
theorem d3_scale_reaches {n : ℕ} (hn : 10 ^ 8 ≤ n) :
    ∃ t : ℕ, d3Scale n t = n / 10000 := by
  by_contra hno
  push Not at hno
  have hlt : ∀ t : ℕ, d3Scale n t < n / 10000 := fun t =>
    lt_of_le_of_ne (d3_scale_bounds hn t).2 (hno t)
  have hgrow : ∀ t : ℕ, 1 + t ≤ d3Scale n t := by
    intro t
    induction t with
    | zero => simp only [d3Scale, add_zero, le_refl]
    | succ t ih =>
      have hst := d3_scale_strict_of_lt hn (hlt t)
      omega
  have h1 := hgrow (n / 10000)
  have h2 := hlt (n / 10000)
  omega

/-- Stopping time `L₁ = min { t | d3Scale n t = n / 10000 }`. -/
@[expose] noncomputable def d3ScaleLen {n : ℕ} (hn : 10 ^ 8 ≤ n) : ℕ :=
  Nat.find (d3_scale_reaches hn)

/-- At the stopping time `d3ScaleLen hn`, the scale equals `n / 10000`. -/
theorem d3_scale_last {n : ℕ} (hn : 10 ^ 8 ≤ n) :
    d3Scale n (d3ScaleLen hn) = n / 10000 :=
  Nat.find_spec (d3_scale_reaches hn)

/-- Strictly before `d3ScaleLen hn`, the scale stays strictly below `n / 10000`. -/
theorem d3_scale_lt_cap {n : ℕ} (hn : 10 ^ 8 ≤ n) {t : ℕ} (ht : t < d3ScaleLen hn) :
    d3Scale n t < n / 10000 :=
  lt_of_le_of_ne (d3_scale_bounds hn t).2 (Nat.find_min (d3_scale_reaches hn) ht)

/-- The stopping time `d3ScaleLen hn` is at least `1`. -/
theorem d3_scaleLen_pos {n : ℕ} (hn : 10 ^ 8 ≤ n) : 1 ≤ d3ScaleLen hn := by
  by_contra h0
  have hEq : d3ScaleLen hn = 0 := by omega
  have hlast := d3_scale_last hn
  rw [hEq] at hlast
  simp only [d3Scale] at hlast
  omega

/-- First-step lower bounds `39 ≤ s₁` and `n^(1/5) - 1 ≤ s₁`. -/
theorem d3_scale_one_ge {n : ℕ} (hn : 10 ^ 8 ≤ n) :
    39 ≤ d3Scale n 1 ∧ (n : ℝ) ^ (1 / 5 : ℝ) - 1 ≤ (d3Scale n 1 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnR : (10 : ℝ) ^ 8 ≤ (n : ℝ) := by exact_mod_cast hn
  have hexpr : (n : ℝ) ^ (1 / 5 : ℝ) ≤ d3ScaleExpr n 1 := by
    have h := d3_scaleExpr_ge_rpow hn (s := 1) (by omega) (by omega)
    simpa only [Nat.cast_one, one_mul, div_one] using h
  have hdiv : (n : ℝ) / 20000 ≤ ((n / 10000 : ℕ) : ℝ) := by
    have hR : (n : ℝ) < 10000 * (((n / 10000 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by omega : n < 10000 * (n / 10000 + 1))
    linarith
  have hcap_ge : (n : ℝ) ^ (1 / 5 : ℝ) ≤ ((n / 10000 : ℕ) : ℝ) := by
    have h20 : (20000 : ℝ) ^ 5 ≤ (10 ^ 8 : ℝ) ^ 4 := by norm_num
    real_log [hnR, hdiv, h20]
  have hfloor_le_s1 : Nat.floor ((n : ℝ) ^ (1 / 5 : ℝ)) ≤ d3Scale n 1 := by
    simp only [d3Scale]
    exact le_min (Nat.floor_le_of_le hcap_ge) (Nat.floor_mono hexpr)
  have h39_rpow : (39 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hpow : (39 : ℝ) ^ 5 ≤ (n : ℝ) := by
      norm_num at hnR ⊢
      linarith
    simpa only [Nat.cast_ofNat] using
      le_rpow_inv_nat (k := 5) (a := 39) (by norm_num) (by norm_num) hpow
  refine ⟨le_trans (Nat.le_floor h39_rpow) hfloor_le_s1, ?_⟩
  have hsub := Nat.sub_one_lt_floor ((n : ℝ) ^ (1 / 5 : ℝ))
  have hcast : (Nat.floor ((n : ℝ) ^ (1 / 5 : ℝ)) : ℝ) ≤ (d3Scale n 1 : ℝ) :=
    Nat.cast_le.mpr hfloor_le_s1
  linarith

/-- Doubly-exponential contraction `n / s_t ≤ n^((4/5)^t)` for `t < d3ScaleLen hn`. -/
theorem d3_scale_ratio_rpow {n : ℕ} (hn : 10 ^ 8 ≤ n) {t : ℕ} (ht : t < d3ScaleLen hn) :
    (n : ℝ) / (d3Scale n t : ℝ) ≤ (n : ℝ) ^ ((4 / 5 : ℝ) ^ t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  induction t with
  | zero =>
    simp only [d3Scale, Nat.cast_one, div_one, pow_zero, Real.rpow_one, le_refl]
  | succ t ih =>
    have ht_lt : t < d3ScaleLen hn := by omega
    have hih := ih ht_lt
    obtain ⟨hs1, hsc⟩ := d3_scale_bounds hn t
    have hs_pos : (0 : ℝ) < d3Scale n t := Nat.cast_pos.mpr (by omega)
    set R : ℝ := (n : ℝ) / (d3Scale n t : ℝ) with hR_def
    have hR_ge : (10000 : ℝ) ≤ R := ratio_ge_10000 hs1 hsc
    have hR_pos : 0 < R := by linarith
    have hnext_lt : d3Scale n (t + 1) < n / 10000 := d3_scale_lt_cap hn ht
    have hnext_eq : d3Scale n (t + 1) = Nat.floor (d3ScaleExpr n (d3Scale n t)) := by
      simp only [d3Scale] at hnext_lt ⊢
      exact min_eq_right (by
        by_contra hnot
        push Not at hnot
        rw [min_eq_left hnot.le] at hnext_lt
        omega)
    set y : ℝ := d3ScaleExpr n (d3Scale n t) with hy_def
    have hy6 : (6 : ℝ) ≤ y := by
      have h1 := d3_scaleExpr_ge_six_mul hn hs1 hsc
      have h2 : (1 : ℝ) ≤ (d3Scale n t : ℝ) := by exact_mod_cast hs1
      linarith
    have hy_pos : 0 < y := by linarith
    have hsnext_ge : (5 / 6 : ℝ) * y ≤ (d3Scale n (t + 1) : ℝ) := by
      rw [hnext_eq]
      have hsub : y - 1 < (Nat.floor y : ℝ) := Nat.sub_one_lt_floor y
      linarith
    have hlog_pos : 0 < Real.log (Real.exp 1 * R) := log_exp_one_mul_pos (by linarith)
    have hnext_pos : (0 : ℝ) < d3Scale n (t + 1) := by linarith
    have hy_eq :
        y = (d3Scale n t : ℝ) * (R ^ (2 / 5 : ℝ) / (Real.log (Real.exp 1 * R)) ^ (3 / 5 : ℝ)) := by
      rw [hy_def, d3_scaleExpr_eq_ratio (by omega) hs1, ← hR_def]
    have hlog_le := d3_log_eR_le hR_ge
    generalize Real.log (Real.exp 1 * R) = L at hlog_pos hlog_le hy_eq
    have hc : (6 / 5 : ℝ) ^ 5 * (2 / 3 : ℝ) ^ 3 ≤ 1 := by norm_num
    real_log [hR_def, hy_eq, hsnext_ge, hlog_le, hih, hc]

/-- Upper bounds on the stopping time: `L₁ ≤ 5 log log n` and `L₁ ≤ 25 s₁`. -/
theorem d3_scaleLen_le {n : ℕ} (hn : 10 ^ 8 ≤ n) :
    (d3ScaleLen hn : ℝ) ≤ 5 * Real.log (Real.log (n : ℝ)) ∧
    (d3ScaleLen hn : ℝ) ≤ 25 * (d3Scale n 1 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn : (18 : ℝ) ≤ Real.log (n : ℝ) := log_ge_18_of_ge_10pow8 hn
  have hL1 : 1 ≤ d3ScaleLen hn := d3_scaleLen_pos hn
  set m : ℕ := d3ScaleLen hn - 1 with hm_def
  have hm_lt : m < d3ScaleLen hn := by omega
  have hsm_lt : d3Scale n m < n / 10000 := d3_scale_lt_cap hn hm_lt
  have hsm_pos : (0 : ℝ) < d3Scale n m :=
    Nat.cast_pos.mpr (by
      have := (d3_scale_bounds hn m).1
      omega)
  have h10000_lt : (10000 : ℝ) < (n : ℝ) ^ ((4 / 5 : ℝ) ^ m) := by
    have h1 : (10000 : ℝ) < (n : ℝ) / (d3Scale n m : ℝ) := by
      rw [lt_div_iff₀ hsm_pos]
      have hnat : 10000 * d3Scale n m < n := by omega
      exact_mod_cast hnat
    exact lt_of_lt_of_le h1 (d3_scale_ratio_rpow hn hm_lt)
  have hlog_step1 : (9 : ℝ) < (4 / 5 : ℝ) ^ m * Real.log (n : ℝ) := by
    have := d3_log_10000_gt_nine
    real_log [h10000_lt]
  have hlog_step2 :
      (m : ℝ) * Real.log (5 / 4 : ℝ) < Real.log (Real.log (n : ℝ)) - Real.log 9 := by
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    real_log [hlog_step1]
  have hL_le5 : (d3ScaleLen hn : ℝ) ≤ 5 * Real.log (Real.log (n : ℝ)) := by
    have hm_cast : (m : ℝ) = (d3ScaleLen hn : ℝ) - 1 := by
      rw [hm_def, Nat.cast_sub hL1, Nat.cast_one]
    have h15 : (1 / 5 : ℝ) * (m : ℝ) ≤ (m : ℝ) * Real.log (5 / 4 : ℝ) := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [d3_log_five_fourths_ge]
    have hlog9 := d3_log_nine_gt_two
    linarith
  have hL_le25 : (d3ScaleLen hn : ℝ) ≤ 25 * (d3Scale n 1 : ℝ) := by
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log (n : ℝ))]
    have hlog_eq : Real.log (n : ℝ) = 5 * Real.log ((n : ℝ) ^ (1 / 5 : ℝ)) := by
      rw [Real.log_rpow hn_pos]
      ring
    have hlog5_le : Real.log ((n : ℝ) ^ (1 / 5 : ℝ)) ≤ (n : ℝ) ^ (1 / 5 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)
    have hs1_ge := (d3_scale_one_ge hn).2
    linarith
  exact ⟨hL_le5, hL_le25⟩

/-- Adjacent-step wire-budget ratio bound for `d3Scale`. -/
theorem d3_scale_wire_ratio_le {n : ℕ} (hn : 10 ^ 8 ≤ n) (t : ℕ) :
    let s_lo := d3Scale n t
    let s_hi := d3Scale n (t + 1)
    ((s_hi : ℝ) ^ (5 / 3 : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s_hi : ℝ))) /
      ((n : ℝ) ^ (2 / 3 : ℝ) * (s_lo : ℝ)) ≤ 1 := by
  intro s_lo s_hi
  obtain ⟨hlo1, hloc⟩ := d3_scale_bounds hn t
  obtain ⟨hhi1, hhic⟩ := d3_scale_bounds hn (t + 1)
  have hmono : s_lo ≤ s_hi := d3_scale_step_mono hn t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlo_pos : (0 : ℝ) < s_lo := Nat.cast_pos.mpr (by omega)
  have hhi_pos : (0 : ℝ) < s_hi := Nat.cast_pos.mpr (by omega)
  have hlog_lo_pos : 0 < Real.log (Real.exp 1 * (n : ℝ) / (s_lo : ℝ)) := by
    rw [mul_div_assoc]
    exact log_exp_one_mul_pos (by linarith [ratio_ge_10000 hlo1 hloc])
  have hlog_hi_le : Real.log (Real.exp 1 * (n : ℝ) / (s_hi : ℝ)) ≤
      Real.log (Real.exp 1 * (n : ℝ) / (s_lo : ℝ)) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hlo_pos (Nat.cast_le.mpr hmono)
  have hshi_le_expr : (s_hi : ℝ) ≤ d3ScaleExpr n s_lo := by
    have h1 : s_hi ≤ Nat.floor (d3ScaleExpr n s_lo) := min_le_right _ _
    have h2 : (Nat.floor (d3ScaleExpr n s_lo) : ℝ) ≤ d3ScaleExpr n s_lo :=
      Nat.floor_le (by
        unfold d3ScaleExpr
        positivity)
    exact le_trans (Nat.cast_le.mpr h1) h2
  have hlog_hi_pos : 0 < Real.log (Real.exp 1 * (n : ℝ) / (s_hi : ℝ)) := by
    rw [mul_div_assoc]
    exact log_exp_one_mul_pos (by linarith [ratio_ge_10000 hhi1 hhic])
  unfold d3ScaleExpr at hshi_le_expr
  generalize Real.log (Real.exp 1 * (n : ℝ) / (s_lo : ℝ)) = L_lo at *
  generalize Real.log (Real.exp 1 * (n : ℝ) / (s_hi : ℝ)) = L_hi at *
  real_log [hshi_le_expr, hlog_hi_le]

end Cslib.Circuits.Linear.MatroidGirthLB

end
