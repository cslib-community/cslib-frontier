/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# Elementary Log/Exp Bounds and Geometric Scale Schedule for Matroid-Girth Barriers

Provides shared numeric logarithm and exponential inequalities, the geometric scale schedule
`geomScale` / `geomLen` used in the depth-2 barrier constructions, the low-weight binomial sum
bound `sum_choose_le_256e_pow`, and the elementary analytic and combinatorial helpers supporting
the doubly-exponential depth-3 scale sequence.

## Main definitions

* `Cslib.Circuits.Linear.MatroidGirthLB.geomScale`: geometric scale sequence
  `s_t = min d_top ⌈r^t⌉`.
* `Cslib.Circuits.Linear.MatroidGirthLB.geomLen`: number of geometric scale buckets
  `min { t | d_top ≤ ⌈r^t⌉ }`.

## Main results

* Numeric log/exp bounds (`exp_three_lt`, `log_ge_23_of_ge_10pow10`, `log_ge_18_of_ge_10pow8`,
  `log_le_third_of_ge_nine`, `log_le_cbrt`, `log_gt_eight_of_ge_5888`, `r_gt_25_of_X_ge_5888`,
  `log_log_le_third_log_of_ge_5888`, `r_bounds_of_X_ge_5888`, `log_le_two_fifths_of_ge_25`).
* Scale bucket properties (`exists_scale_bucket`, `geomScale_ratio_le`, `geomScale_sum_le`,
  `geomLen_pow_gt_pred`) and binomial tail bound (`sum_choose_le_256e_pow`).
* Depth-3 analytic/combinatorial helpers (`d3_nat_le_two_pow`, `d3_exp_ten_thirds_lt`,
  `d3_exp_ten_thirds_gt_ten`, `d3_log_eR_le`, `d3_log_10000_gt_nine`, `d3_log_nine_gt_two`,
  `d3_log_five_fourths_ge`, `d3_choose_mono_half`).

## References

* [A. Gál, K. A. Hansen, M. Koucký, P. Pudlák, E. Viola, *Tight Bounds on Computing
  Error-Correcting Codes by Bounded-Depth Circuits with Arbitrary Gates*]
  [GalHansenKouckyPudlakViola2013]
* [P. Pudlák, *Communication in bounded depth circuits*][Pudlak1994]
* [S. Jukna, *Boolean Function Complexity*][Jukna2012]
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

/-! ## Generic Numeric Exp/Log and Root Helpers -/

private lemma exp_nat_le_pow_upper (k : ℕ) : Real.exp (k : ℝ) ≤ (2.718282 : ℝ) ^ k := by
  have he : Real.exp 1 ≤ 2.718282 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  real_log [he]

private lemma pow_lower_le_exp_nat (k : ℕ) : (2.718281 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have he : (2.718281 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  real_log [he]

private lemma nat_lt_log_of_pow_upper_lt {k : ℕ} {x : ℝ} (h : (2.718282 : ℝ) ^ k < x) :
    (k : ℝ) < Real.log x := by
  real_log [exp_nat_le_pow_upper k, h]

private lemma log_lt_nat_of_lt_pow_lower {k : ℕ} {x : ℝ} (hx : 0 < x)
    (h : x < (2.718281 : ℝ) ^ k) :
    Real.log x < (k : ℝ) := by
  real_log [pow_lower_le_exp_nat k, h]

private lemma log_le_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Real.log x ≤ Real.log a + x / a - 1 := by
  have hsub : Real.log (x / a) ≤ x / a - 1 := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at hsub
  linarith

/-- If `0 ≤ a` and `a ^ k ≤ x` with `k ≠ 0`, then `a ≤ x ^ (1 / (k : ℝ))`. -/
theorem le_rpow_inv_nat {a x : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : k ≠ 0) (h : a ^ k ≤ x) :
    a ≤ x ^ (1 / (k : ℝ)) := by
  rcases ha.eq_or_lt with rfl | ha0
  · exact Real.rpow_nonneg (le_trans (pow_nonneg le_rfl k) h) _
  · have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
    real_log [h]

/-! ## Elementary Log/Exp Bounds -/

/-- Upper bound `e^3 < 20.1`. -/
theorem exp_three_lt : Real.exp 3 < 20.1 :=
  lt_of_le_of_lt (by simpa only [Nat.cast_ofNat] using exp_nat_le_pow_upper 3) (by norm_num)

/-- Lower bound `23 ≤ log n` for `10^10 ≤ n`. -/
theorem log_ge_23_of_ge_10pow10 {n : ℕ} (hn : 10 ^ 10 ≤ n) : (23 : ℝ) ≤ Real.log (n : ℝ) := by
  have hnR : (10 : ℝ) ^ 10 ≤ (n : ℝ) := by exact_mod_cast hn
  exact (nat_lt_log_of_pow_upper_lt (k := 23) (lt_of_lt_of_le (by norm_num) hnR)).le

/-- Lower bound `18 ≤ log n` for `10^8 ≤ n`. -/
theorem log_ge_18_of_ge_10pow8 {n : ℕ} (hn : 10 ^ 8 ≤ n) : (18 : ℝ) ≤ Real.log (n : ℝ) := by
  have hnR : (10 : ℝ) ^ 8 ≤ (n : ℝ) := by exact_mod_cast hn
  exact (nat_lt_log_of_pow_upper_lt (k := 18) (lt_of_lt_of_le (by norm_num) hnR)).le

/-- Upper bound `log w ≤ w / 3` for `9 ≤ w`. -/
theorem log_le_third_of_ge_nine {w : ℝ} (hw : 9 ≤ w) : Real.log w ≤ w / 3 := by
  have hlog9 : Real.log 9 < 3 := log_lt_nat_of_lt_pow_lower (k := 3) (by norm_num) (by norm_num)
  have htan := log_le_tangent (a := 9) (by norm_num) (by linarith : 0 < w)
  linarith

/-- Cube-root upper bound `log X ≤ X^(1/3)` for `729 ≤ X`. -/
theorem log_le_cbrt {X : ℝ} (hX : 729 ≤ X) : Real.log X ≤ X ^ (1 / 3 : ℝ) := by
  have hXpos : 0 < X := by linarith
  have hw9 : (9 : ℝ) ≤ X ^ (1 / 3 : ℝ) := by real_log [show (9 : ℝ) ^ 3 ≤ X by linarith]
  have h := log_le_third_of_ge_nine hw9
  rw [Real.log_rpow hXpos] at h
  linarith

/-- Lower bound `8 < log X` for `5888 ≤ X`. -/
theorem log_gt_eight_of_ge_5888 {X : ℝ} (hX : 5888 ≤ X) : 8 < Real.log X :=
  nat_lt_log_of_pow_upper_lt (k := 8) (lt_of_lt_of_le (by norm_num) hX)

/-- Ratio bound `25 < √(X / log X)` for `5888 ≤ X`. -/
theorem r_gt_25_of_X_ge_5888 {X : ℝ} (hX : 5888 ≤ X) :
    (25 : ℝ) < Real.sqrt (X / Real.log X) := by
  have hlog_pos : 0 < Real.log X := by linarith [log_gt_eight_of_ge_5888 hX]
  have hlog5888 : Real.log 5888 < 9 :=
    log_lt_nat_of_lt_pow_lower (k := 9) (by norm_num) (by norm_num)
  have htan := log_le_tangent (a := 5888) (by norm_num) (by linarith : 0 < X)
  have hdiv : (625 : ℝ) < X / Real.log X := by
    rw [lt_div_iff₀ hlog_pos]
    linarith
  real_log [hdiv]

/-- Iterated log bound `log (log X) ≤ (1 / 3) * log X` for `5888 ≤ X`. -/
theorem log_log_le_third_log_of_ge_5888 {X : ℝ} (hX : 5888 ≤ X) :
    Real.log (Real.log X) ≤ (1 / 3 : ℝ) * Real.log X := by
  have hY8 : 8 < Real.log X := log_gt_eight_of_ge_5888 hX
  have hlog8 : Real.log 8 < 2.1 := by
    have := Real.log_two_lt_d9
    real_log
  have htan := log_le_tangent (a := 8) (by norm_num) (by linarith : 0 < Real.log X)
  linarith

/-- Combined bounds on `r = √(X / log X)` for `5888 ≤ X`: `25 < r`, `(1/3) log X ≤ log r`,
`X ≤ r^3`, and `3 < log r`. -/
theorem r_bounds_of_X_ge_5888 {X : ℝ} (hX : 5888 ≤ X) :
    let r := Real.sqrt (X / Real.log X)
    25 < r ∧ (1 / 3 : ℝ) * Real.log X ≤ Real.log r ∧ X ≤ r ^ 3 ∧ 3 < Real.log r := by
  intro r
  have hr25 : 25 < r := r_gt_25_of_X_ge_5888 hX
  have hXpos : 0 < X := by linarith
  have hlogX_gt8 : 8 < Real.log X := log_gt_eight_of_ge_5888 hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hr_sq : r ^ 2 = X / Real.log X := Real.sq_sqrt (div_nonneg hXpos.le hlogX_pos.le)
  have hlogr_ge : (1 / 3 : ℝ) * Real.log X ≤ Real.log r := by
    have := log_log_le_third_log_of_ge_5888 hX
    real_log [hr_sq]
  have hcube : X ≤ r ^ 3 := by
    have hlog_le : Real.log X ≤ X ^ (1 / 3 : ℝ) := log_le_cbrt (by linarith)
    real_log [hr_sq, hlog_le]
  have hlogr_gt3 : 3 < Real.log r :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [exp_three_lt])
  exact ⟨hr25, hlogr_ge, hcube, hlogr_gt3⟩

/-- Linear upper bound `log r ≤ (2 / 5) * r` for `25 ≤ r`. -/
theorem log_le_two_fifths_of_ge_25 {r : ℝ} (hr : 25 ≤ r) :
    Real.log r ≤ (2 / 5 : ℝ) * r := by
  have hrpos : 0 < r := by linarith
  have h1 : Real.log r = 2 * Real.log (Real.sqrt r) := by
    rw [Real.log_sqrt hrpos.le]
    ring
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hrpos)
  have hsq5 : (5 : ℝ) ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by norm_num) hrpos.le]
    linarith
  have hsq_le : Real.sqrt r ≤ r / 5 := by
    have hmul : 5 * Real.sqrt r ≤ Real.sqrt r * Real.sqrt r := by nlinarith
    rw [Real.mul_self_sqrt hrpos.le] at hmul
    linarith
  linarith

/-! ## Geometric Scale Schedule -/

/-- Any `w ∈ [s 0, s L]` lies in some adjacent bucket `[s t, s (t + 1)]` with `t : Fin L`. -/
theorem exists_scale_bucket {L w : ℕ} {s : ℕ → ℕ}
    (hL : 1 ≤ L) (hs0 : s 0 ≤ w) (hsL : w ≤ s L) :
    ∃ t : Fin L, s t.val ≤ w ∧ w ≤ s (t.val + 1) := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases hL0 : L = 0
    · subst hL0
      exact ⟨Fin.last 0, hs0, hsL⟩
    · by_cases h : w ≤ s L
      · obtain ⟨t, ht1, ht2⟩ := ih (by omega) h
        exact ⟨t.castSucc, ht1, ht2⟩
      · push Not at h
        exact ⟨Fin.last L, h.le, hsL⟩

/-- Geometric scale sequence `s_t = min d_top ⌈r^t⌉`. -/
@[expose] noncomputable def geomScale (r : ℝ) (d_top : ℕ) (t : ℕ) : ℕ :=
  min d_top (Nat.ceil (r ^ t))

/-- Every geometric sequence with ratio `r > 1` eventually reaches `d_top`. -/
theorem geomScale_exists_reach {r : ℝ} (hr : 1 < r) (d_top : ℕ) :
    ∃ t : ℕ, d_top ≤ Nat.ceil (r ^ t) := by
  have hpos : 0 < r - 1 := by linarith
  have hbern : ∀ t : ℕ, 1 + (t : ℝ) * (r - 1) ≤ r ^ t := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : (1 + (t : ℝ) * (r - 1)) * r ≤ r ^ t * r :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 0 ≤ (t : ℝ) * (r - 1) * (r - 1) := by positivity
      nlinarith
  obtain ⟨t, ht⟩ := exists_nat_gt ((d_top : ℝ) / (r - 1))
  refine ⟨t, ?_⟩
  have hdt : (d_top : ℝ) ≤ r ^ t := by
    have h1 : (d_top : ℝ) < (t : ℝ) * (r - 1) := (div_lt_iff₀ hpos).mp ht
    linarith [hbern t]
  exact Nat.cast_le.mp (le_trans hdt (Nat.le_ceil _))

/-- Number of geometric scale buckets `L = min { t | d_top ≤ ⌈r^t⌉ }`. -/
@[expose] noncomputable def geomLen {r : ℝ} (hr : 1 < r) (d_top : ℕ) : ℕ :=
  Nat.find (geomScale_exists_reach hr d_top)

/-- `geomLen hr d_top ≥ 1` whenever `2 ≤ d_top`. -/
theorem geomLen_pos {r : ℝ} (hr : 1 < r) {d_top : ℕ} (hd : 2 ≤ d_top) :
    1 ≤ geomLen hr d_top := by
  by_contra h0
  have hzero : geomLen hr d_top = 0 := by omega
  have hspec := Nat.find_spec (geomScale_exists_reach hr d_top)
  change d_top ≤ Nat.ceil (r ^ geomLen hr d_top) at hspec
  rw [hzero, pow_zero] at hspec
  have hceil1 : Nat.ceil (1 : ℝ) = 1 := by norm_num
  omega

/-- Initial scale value `geomScale r d_top 0 = 1` when `1 ≤ d_top`. -/
theorem geomScale_zero {r : ℝ} {d_top : ℕ} (hd : 1 ≤ d_top) :
    geomScale r d_top 0 = 1 := by
  unfold geomScale
  simp only [pow_zero]
  have hceil1 : Nat.ceil (1 : ℝ) = 1 := by norm_num
  omega

/-- Final scale value `geomScale r d_top (geomLen hr d_top) = d_top`. -/
theorem geomScale_last {r : ℝ} (hr : 1 < r) (d_top : ℕ) :
    geomScale r d_top (geomLen hr d_top) = d_top := by
  unfold geomScale
  exact min_eq_left (Nat.find_spec (geomScale_exists_reach hr d_top))

/-- Strict sub-cap properties of `geomScale` for indices `t < geomLen hr d_top`. -/
theorem geomScale_lt_last {r : ℝ} (hr : 1 < r) {d_top t : ℕ} (ht : t < geomLen hr d_top) :
    Nat.ceil (r ^ t) < d_top ∧ geomScale r d_top t = Nat.ceil (r ^ t) ∧ r ^ t < (d_top : ℝ) := by
  have hnot : ¬ (d_top ≤ Nat.ceil (r ^ t)) := Nat.find_min (geomScale_exists_reach hr d_top) ht
  have hlt : Nat.ceil (r ^ t) < d_top := by omega
  have heq : geomScale r d_top t = Nat.ceil (r ^ t) := min_eq_right hlt.le
  have hpow_lt : r ^ t < (d_top : ℝ) := by
    by_contra hge
    push Not at hge
    have hreach : d_top ≤ Nat.ceil (r ^ t) := Nat.cast_le.mp (le_trans hge (Nat.le_ceil _))
    omega
  exact ⟨hlt, heq, hpow_lt⟩

/-- Positivity `1 ≤ geomScale r d_top t` when `1 < r` and `1 ≤ d_top`. -/
theorem geomScale_pos {r : ℝ} (hr : 1 < r) {d_top : ℕ} (hd : 1 ≤ d_top) (t : ℕ) :
    1 ≤ geomScale r d_top t := by
  unfold geomScale
  have h1 : (1 : ℝ) ≤ r ^ t := one_le_pow₀ hr.le
  have hceil : 1 ≤ Nat.ceil (r ^ t) :=
    Nat.cast_le (α := ℝ).mp (by simpa only [Nat.cast_one] using le_trans h1 (Nat.le_ceil _))
  omega

/-- Monotonicity of `geomScale r d_top` when `1 < r`. -/
theorem geomScale_mono {r : ℝ} (hr : 1 < r) (d_top : ℕ) {a b : ℕ} (hab : a ≤ b) :
    geomScale r d_top a ≤ geomScale r d_top b := by
  unfold geomScale
  apply min_le_min_left
  exact Nat.ceil_mono (pow_le_pow_right₀ hr.le hab)

/-- Every scale value is bounded above by `d_top`. -/
theorem geomScale_le_top (r : ℝ) (d_top t : ℕ) : geomScale r d_top t ≤ d_top :=
  min_le_left _ _

/-- Upper bound `geomScale r d_top t < r ^ t + 1` for `0 ≤ r`. -/
theorem geomScale_lt_pow_add_one {r : ℝ} (hr : 0 ≤ r) (d_top t : ℕ) :
    (geomScale r d_top t : ℝ) < r ^ t + 1 := by
  have hle : (geomScale r d_top t : ℝ) ≤ (Nat.ceil (r ^ t) : ℝ) := by
    exact_mod_cast min_le_right d_top (Nat.ceil (r ^ t))
  exact lt_of_le_of_lt hle (Nat.ceil_lt_add_one (pow_nonneg hr t))

/-- Lower bound `d_top - 1 < r ^ (geomLen hr d_top)` for `2 ≤ d_top`. -/
theorem geomLen_pow_gt_pred {r : ℝ} (hr : 1 < r) {d_top : ℕ} (hd : 2 ≤ d_top) :
    ((d_top - 1 : ℕ) : ℝ) < r ^ (geomLen hr d_top) := by
  by_contra hle
  push Not at hle
  have hceil : Nat.ceil (r ^ (geomLen hr d_top)) ≤ d_top - 1 := Nat.ceil_le.mpr hle
  have hspec := Nat.find_spec (geomScale_exists_reach hr d_top)
  change d_top ≤ Nat.ceil (r ^ (geomLen hr d_top)) at hspec
  omega

/-- Adjacent-scale ratio bound `s_{t+1} ≤ 2 r s_t` for `t < geomLen hr d_top`. -/
theorem geomScale_ratio_le {r : ℝ} (hr : 1 < r) {d_top t : ℕ} (ht : t < geomLen hr d_top) :
    (geomScale r d_top (t + 1) : ℝ) ≤ 2 * r * (geomScale r d_top t : ℝ) := by
  have hlt := geomScale_lt_last hr ht
  have hst_ge : r ^ t ≤ (geomScale r d_top t : ℝ) := by
    rw [hlt.2.1]
    exact Nat.le_ceil _
  have hst1_lt : (geomScale r d_top (t + 1) : ℝ) < r ^ (t + 1) + 1 :=
    geomScale_lt_pow_add_one (by linarith) d_top (t + 1)
  have hrt_ge1 : (1 : ℝ) ≤ r ^ t := one_le_pow₀ hr.le
  have hr_ge1 : (1 : ℝ) ≤ r := hr.le
  have hpow : r ^ (t + 1) = r * r ^ t := pow_succ' r t
  nlinarith

/-- Sum of upper bucket endpoints obeys `∑_{t < L} s_{t+1} ≤ 3 * d_top` when `25 ≤ r`. -/
theorem geomScale_sum_le {r : ℝ} (hr25 : 25 ≤ r) {d_top : ℕ} (hd : 2 ≤ d_top) :
    let hr : 1 < r := by linarith
    ∑ t : Fin (geomLen hr d_top), (geomScale r d_top (t.val + 1) : ℝ) ≤ 3 * (d_top : ℝ) := by
  intro hr
  set L := geomLen hr d_top with hL_def
  have hL1 : 1 ≤ L := geomLen_pos hr hd
  have hL_eq : L = (L - 1) + 1 := by omega
  let m := L - 1
  have hsum_split :
      ∑ t : Fin L, (geomScale r d_top (t.val + 1) : ℝ) =
        (∑ j ∈ Finset.range m, (geomScale r d_top (j + 1) : ℝ)) + (d_top : ℝ) := by
    have h1 : ∑ t : Fin L, (geomScale r d_top (t.val + 1) : ℝ) =
        ∑ j ∈ Finset.range L, (geomScale r d_top (j + 1) : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (geomScale r d_top (j + 1) : ℝ)) L]
    rw [h1, hL_eq, Finset.sum_range_succ, ← hL_eq, geomScale_last hr d_top]
  rw [hsum_split]
  have hprefix : ∑ j ∈ Finset.range m, (geomScale r d_top (j + 1) : ℝ) ≤ 2 * (d_top : ℝ) := by
    by_cases hm0 : m = 0
    · rw [hm0, Finset.sum_range_zero]
      positivity
    · have hm_lt : m < L := by omega
      have hrm_lt : r ^ m < (d_top : ℝ) := (geomScale_lt_last hr hm_lt).2.2
      have hterm : ∀ j ∈ Finset.range m,
          (geomScale r d_top (j + 1) : ℝ) ≤ (26 / 25 : ℝ) * r ^ (j + 1) := by
        intro j _
        have hlt2 := geomScale_lt_pow_add_one (by linarith : 0 ≤ r) d_top (j + 1)
        have hrpow : 25 ≤ r ^ (j + 1) := by
          calc
            (25 : ℝ) ≤ r := hr25
            _ = r ^ 1 := (pow_one r).symm
            _ ≤ r ^ (j + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        linarith
      have hgeom : ∑ j ∈ Finset.range m, r ^ (j + 1) ≤ (25 / 24 : ℝ) * r ^ m := by
        have hmul : (∑ j ∈ Finset.range m, r ^ (j + 1)) * (r - 1) = r * (r ^ m - 1) := by
          have hshift : ∀ j, r ^ (j + 1) = r * r ^ j := fun j => pow_succ' r j
          simp_rw [hshift, ← Finset.mul_sum]
          have hg := geom_sum_mul r m
          nlinarith
        have hle : (∑ j ∈ Finset.range m, r ^ (j + 1)) * (r - 1) ≤ r * r ^ m := by
          rw [hmul]
          nlinarith
        have hr1 : 0 < r - 1 := by linarith
        have hrfrac : r / (r - 1) ≤ 25 / 24 := by
          rw [div_le_iff₀ hr1]
          linarith
        have hdiv : ∑ j ∈ Finset.range m, r ^ (j + 1) ≤ (r / (r - 1)) * r ^ m := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hr1]
          exact hle
        exact le_trans hdiv (mul_le_mul_of_nonneg_right hrfrac (pow_nonneg (by linarith) _))
      calc
        ∑ j ∈ Finset.range m, (geomScale r d_top (j + 1) : ℝ)
            ≤ ∑ j ∈ Finset.range m, (26 / 25 : ℝ) * r ^ (j + 1) := Finset.sum_le_sum hterm
        _ = (26 / 25 : ℝ) * ∑ j ∈ Finset.range m, r ^ (j + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ (26 / 25 : ℝ) * ((25 / 24 : ℝ) * r ^ m) :=
              mul_le_mul_of_nonneg_left hgeom (by norm_num)
        _ ≤ (26 / 25 : ℝ) * ((25 / 24 : ℝ) * (d_top : ℝ)) := by nlinarith
        _ ≤ 2 * (d_top : ℝ) := by
              have hd0 : (0 : ℝ) ≤ d_top := Nat.cast_nonneg d_top
              linarith
  linarith

/-- Exponential upper bound on the low-weight binomial tail:
`∑_{s ≤ n/256} C(n, s) ≤ e^{0.026 n}`. -/
theorem sum_choose_le_256e_pow {n : ℕ} :
    ∑ s ∈ Finset.range (n / 256 + 1), (Nat.choose n s : ℝ) ≤
      Real.exp (0.026 * (n : ℝ)) := by
  have h1 : ∀ s ∈ Finset.range (n / 256 + 1),
      ((1 / 256 : ℝ) ^ (n / 256)) * (Nat.choose n s : ℝ) ≤
        (Nat.choose n s : ℝ) * (1 / 256 : ℝ) ^ s := by
    intro s hs
    have hsl : s ≤ n / 256 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hpow : (1 / 256 : ℝ) ^ (n / 256) ≤ (1 / 256 : ℝ) ^ s :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hsl
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hsum : ((1 / 256 : ℝ) ^ (n / 256)) *
      (∑ s ∈ Finset.range (n / 256 + 1), (Nat.choose n s : ℝ)) ≤
      Real.exp ((n : ℝ) / 256) := by
    rw [Finset.mul_sum]
    calc
      ∑ s ∈ Finset.range (n / 256 + 1), ((1 / 256 : ℝ) ^ (n / 256)) * (Nat.choose n s : ℝ)
          ≤ ∑ s ∈ Finset.range (n / 256 + 1), (Nat.choose n s : ℝ) * (1 / 256 : ℝ) ^ s :=
            Finset.sum_le_sum h1
      _ ≤ ∑ s ∈ Finset.range (n + 1), (Nat.choose n s : ℝ) * (1 / 256 : ℝ) ^ s := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_mono (by omega)
            · intro _ _ _
              positivity
      _ = (1 + (1 / 256 : ℝ)) ^ n := by
            rw [show (1 + (1 / 256 : ℝ)) = (1 / 256 : ℝ) + 1 by ring, add_pow]
            apply Finset.sum_congr rfl
            intro _ _
            simp only [one_pow]
            ring
      _ ≤ Real.exp ((n : ℝ) / 256) := by
            have h1e : (1 : ℝ) + 1 / 256 ≤ Real.exp (1 / 256) := by
              linarith [Real.add_one_le_exp (1 / 256 : ℝ)]
            real_log [h1e]
  have hSpos : 0 < ∑ s ∈ Finset.range (n / 256 + 1), (Nat.choose n s : ℝ) :=
    lt_of_lt_of_le (by norm_num) (Finset.single_le_sum (f := fun s => (Nat.choose n s : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hdiv : ((n / 256 : ℕ) : ℝ) ≤ (n : ℝ) / 256 := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := n) (n := 256))
  have hlog2 := Real.log_two_lt_d9
  real_log [hsum]

/-! ## Elementary Analytical and Combinatorial Helpers for Depth 3 -/

/-- Elementary bound `(m : ℝ) ≤ 2 ^ m` for every `m : ℕ`. -/
theorem d3_nat_le_two_pow (m : ℕ) : (m : ℝ) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith

/-- Upper bound `e^(10 / 3) < 28.1`. -/
theorem d3_exp_ten_thirds_lt : Real.exp (10 / 3 : ℝ) < 28.1 := by
  real_log [exp_nat_le_pow_upper 10, show (2.718282 : ℝ) ^ 10 < (28.1 : ℝ) ^ 3 by norm_num]

/-- Lower bound `10 < e^(10 / 3)`. -/
theorem d3_exp_ten_thirds_gt_ten : (10 : ℝ) < Real.exp (10 / 3 : ℝ) := by
  real_log [pow_lower_le_exp_nat 10, show (10 : ℝ) ^ 3 < (2.718281 : ℝ) ^ 10 by norm_num]

/-- Upper bound `log (e * R) ≤ (2 / 3) * R^(1 / 3)` for `10000 ≤ R`. -/
theorem d3_log_eR_le {R : ℝ} (hR : 10000 ≤ R) :
    Real.log (Real.exp 1 * R) ≤ (2 / 3 : ℝ) * R ^ (1 / 3 : ℝ) := by
  have hRpos : 0 < R := by linarith
  set w : ℝ := R ^ (1 / 3 : ℝ) with hw_def
  have hw21 : (21 : ℝ) ≤ w := by real_log [hw_def, show (21 : ℝ) ^ 3 ≤ R by linarith]
  have hlog21 : Real.log 21 < 4 := log_lt_nat_of_lt_pow_lower (k := 4) (by norm_num) (by norm_num)
  have htan := log_le_tangent (a := 21) (by norm_num) (by linarith : 0 < w)
  real_log [hw_def]

/-- Lower bound `9 < log 10000`. -/
theorem d3_log_10000_gt_nine : (9 : ℝ) < Real.log 10000 :=
  nat_lt_log_of_pow_upper_lt (k := 9) (by norm_num)

/-- Lower bound `2 < log 9`. -/
theorem d3_log_nine_gt_two : (2 : ℝ) < Real.log 9 :=
  nat_lt_log_of_pow_upper_lt (k := 2) (by norm_num)

/-- Lower bound `1 / 5 ≤ log (5 / 4)`. -/
theorem d3_log_five_fourths_ge : (1 / 5 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
  have h1 : Real.log (4 / 5 : ℝ) ≤ 4 / 5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (4 / 5 : ℝ) = -Real.log (5 / 4 : ℝ) := by real_log
  linarith

/-- Monotonicity of binomial coefficients `C(n, a) ≤ C(n, b)` for `a ≤ b ≤ n / 2`. -/
theorem d3_choose_mono_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    Nat.choose n a ≤ Nat.choose n b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact le_rfl
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq
      exact le_rfl
    · have hab' : a ≤ b := by omega
      have h1 : Nat.choose n a ≤ Nat.choose n b := ih hab' (by omega)
      have hstep : Nat.choose n b ≤ Nat.choose n (b + 1) := by
        have hmul := Nat.choose_succ_right_eq n b
        have hbn : b + 1 ≤ n - b := by omega
        have hle : Nat.choose n b * (b + 1) ≤ Nat.choose n b * (n - b) :=
          Nat.mul_le_mul_left _ hbn
        have hle2 : Nat.choose n b * (b + 1) ≤ Nat.choose n (b + 1) * (b + 1) := by
          linarith
        exact Nat.le_of_mul_le_mul_right hle2 (Nat.succ_pos b)
      exact le_trans h1 hstep

end Cslib.Circuits.Linear.MatroidGirthLB

end
