/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.MasterTheorem
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The master theorem in asymptotic form

This module converts the explicit bounds of `CslibFrontier.Foundations.Data.Nat.MasterTheorem` into
real powers and Mathlib's `Asymptotics.IsBigO` and `Asymptotics.IsTheta`.

For upper bounds `Nat.DivideConquerBound T a b n₀ T₀ f` with `b ≥ 2`:

* `a > b ^ d` with `f n = c n ^ d`:
  `T n ≤ (T₀ + c n₀ ^ d b ^ d / (a - b ^ d)) a n ^ log_b a` for `n₀ ≥ 1` and `n ≠ 0`, and
  `T = O(n ^ log_b a)` for any `n₀`.
* `a = b ^ d` with `f n = c n ^ d`: `T = O(n ^ d log n)`.
* `a < b ^ d` with `f n = c n ^ d`: `T = O(n ^ d)`.
* General case 3 (regularity condition): if `f` is monotone, not identically zero, and satisfies
  `a f(⌊n/b⌋) ≤ c f(n)` for some `c < 1` and all sufficiently large `n`, then `T = O(f)`
  (`Nat.DivideConquerBound.isBigO_of_regular`). Under monotonicity and `∃ N, 0 < f N`, regularity
  already implies `f(n) = Ω(n ^ (log_b a + log_b (1 / c)))`, so no separate polynomial-growth
  hypothesis is needed.

For lower bounds `Nat.DivideConquerLower` and matching recurrences `Nat.DivideConquerEq`, this
module proves the dual `Ω` bounds (`rpow_isBigO`, `pow_mul_log_isBigO`, `isBigO_self`) and matching
`Θ` bounds across all three cases:

* Case 1 (`a > b ^ d`, `1 ≤ Tmin`, `b ≤ n₀ + 1`): `T = Θ(n ^ log_b a)` (`isTheta_rpow`).
* Case 2 (`a = b ^ d`, `1 ≤ c`): `T = Θ(n ^ d log n)` (`isTheta_pow_mul_log`).
* Case 3 (general regularity): `T = Θ(f)` (`isTheta_of_regular`), with polynomial specialization
  `T = Θ(n ^ d)` (`isTheta_pow`).

This complements Mathlib's `Mathlib.Computability.AkraBazzi`: Akra–Bazzi proves a more general `Θ`
bound for real-valued recurrences with smooth, polynomially growing driving functions, whereas the
statements here work directly on integer recurrences `T : ℕ → ℕ` with floor/ceiling division
`n / b` and cover non-polynomial regular driving functions (such as `n log n`, `n ^ 2 log n`, or
`2 ^ n`) as well as one-sided upper and lower inequalities.

The conversions to real powers and logarithms are `Nat.pow_clog_le_mul_rpow_logb` and
`Nat.clog_le_two_mul_logb` (`CslibFrontier.Foundations.Data.Nat.LogTwoRpow`).

## Main results

* `Nat.DivideConquerBound.le_mul_rpow`: case 1 with a real power and an explicit constant.
* `Nat.DivideConquerBound.isBigO_rpow`, `Nat.DivideConquerBound.isBigO_pow_mul_log`,
  `Nat.DivideConquerBound.isBigO_pow`, `Nat.DivideConquerBound.isBigO_of_regular`: the three
  cases (including general regularity) as `IsBigO` statements.
* `Nat.DivideConquerLower.rpow_le_mul`, `Nat.DivideConquerLower.rpow_isBigO`,
  `Nat.DivideConquerLower.pow_mul_log_isBigO`, `Nat.DivideConquerLower.isBigO_self`: matching
  lower bounds across all three cases.
* `Nat.DivideConquerEq.isTheta_rpow`, `Nat.DivideConquerEq.isTheta_pow_mul_log`,
  `Nat.DivideConquerEq.isTheta_of_regular`, `Nat.DivideConquerEq.isTheta_pow`: matching `IsTheta`
  bounds across all three cases.

## References

* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009], Theorem 4.1
  (Section 4.5) and Section 4.6.2.
-/

public section

namespace Nat

open Asymptotics Filter

namespace DivideConquerBound

variable {T : ℕ → ℕ} {a b n₀ T₀ c d : ℕ}

/-- **Master theorem, case 1**, with a real power: if `b ^ d < a` and `n ≠ 0`, then
`T n ≤ (T₀ + c n₀ ^ d b ^ d / (a - b ^ d)) a n ^ log_b a`. -/
theorem le_mul_rpow (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d)
    (hb : 1 < b) (hn₀ : 1 ≤ n₀) (hlt : b ^ d < a) {n : ℕ} (hn : n ≠ 0) :
    (T n : ℝ) ≤ (T₀ + c * n₀ ^ d * b ^ d / (a - b ^ d)) * a * (n : ℝ) ^ Real.logb b a := by
  have ha : 1 ≤ a := (Nat.one_le_pow d b (by omega)).trans hlt.le
  have hpos : (0 : ℝ) < (a : ℝ) - b ^ d := sub_pos.2 (by exact_mod_cast hlt)
  have hmain : ((a : ℝ) - b ^ d) * T n ≤
      (((a : ℝ) - b ^ d) * T₀ + c * n₀ ^ d * b ^ d) * ((a ^ clog b n : ℕ) : ℝ) := by
    simpa [Nat.cast_sub hlt.le] using
      (Nat.cast_le (α := ℝ)).mpr (h.sub_mul_le_pow_clog ha hb hn₀ n)
  have hT : (T n : ℝ) ≤ (T₀ + c * n₀ ^ d * b ^ d / (a - b ^ d)) * ((a ^ clog b n : ℕ) : ℝ) := by
    rw [show (T₀ + c * n₀ ^ d * b ^ d / (a - b ^ d)) * ((a ^ clog b n : ℕ) : ℝ) =
      (((a : ℝ) - b ^ d) * T₀ + c * n₀ ^ d * b ^ d) * ((a ^ clog b n : ℕ) : ℝ) / (a - b ^ d) by
      field_simp, le_div_iff₀ hpos]
    linarith
  calc (T n : ℝ) ≤ _ := hT
    _ ≤ (T₀ + c * n₀ ^ d * b ^ d / (a - b ^ d)) * (a * (n : ℝ) ^ Real.logb b a) := by
        gcongr; exact pow_clog_le_mul_rpow_logb hb ha hn
    _ = _ := by ring

/-- **Master theorem, case 1**: if `b ^ d < a`, then `T = O(n ^ log_b a)`. -/
theorem isBigO_rpow (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d)
    (hb : 1 < b) (hlt : b ^ d < a) :
    (fun n => (T n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ Real.logb b a := by
  obtain ⟨T₁, h₁⟩ := h.exists_mono_threshold (n₁ := max n₀ 1) (le_max_left _ _)
  refine IsBigO.of_bound ((T₁ + c * (max n₀ 1) ^ d * b ^ d / (a - b ^ d)) * a) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact h₁.le_mul_rpow hb (le_max_right _ _) hlt (by omega)

/-- **Master theorem, case 2**: if `a = b ^ d`, then `T = O(n ^ d log n)`. -/
theorem isBigO_pow_mul_log (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d)
    (hb : 1 < b) (had : a = b ^ d) :
    (fun n => (T n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ d * Real.log n := by
  obtain ⟨T₁, h₁⟩ := h.exists_mono_threshold (n₁ := max n₀ 1) (le_max_left _ _)
  set n₁ := max n₀ 1
  have hn₁ : 1 ≤ n₁ := le_max_right _ _
  have ha : 1 ≤ a := had ▸ Nat.one_le_pow d b (by omega)
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hlogb : 0 < Real.log b := Real.log_pos hb'
  refine IsBigO.of_bound ((b : ℝ) ^ d * (T₁ / Real.log b + c * n₁ ^ d * 2 / Real.log b)) ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  have hL : 1 ≤ Real.logb b n := by real_log [Real.logb, show (b : ℝ) ≤ n by exact_mod_cast hn]
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  have hmain : (T n : ℝ) ≤ ((b : ℝ) * n) ^ d * (T₁ + c * n₁ ^ d * (clog b n : ℝ)) := by
    exact_mod_cast h₁.le_mul_pow_mul_clog ha hb hn₁ had (by omega : n ≠ 0)
  have hinner : (T₁ : ℝ) + c * n₁ ^ d * (clog b n : ℝ) ≤
      (T₁ / Real.log b + c * n₁ ^ d * 2 / Real.log b) * Real.log n := by
    rw [show (T₁ / Real.log b + c * n₁ ^ d * 2 / Real.log b) * Real.log n =
      T₁ * Real.logb b n + c * n₁ ^ d * (2 * Real.logb b n) by rw [Real.logb]; field_simp]
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg T₁) hL,
      mul_le_mul_of_nonneg_left (clog_le_two_mul_logb hb hn) (by positivity : (0 : ℝ) ≤ c * n₁ ^ d)]
  calc (T n : ℝ) ≤ ((b : ℝ) * n) ^ d *
        ((T₁ / Real.log b + c * n₁ ^ d * 2 / Real.log b) * Real.log n) :=
      hmain.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
    _ = _ := by rw [mul_pow]; ring

/-- **Master theorem, case 3**: if `a < b ^ d`, then `T = O(n ^ d)`. -/
theorem isBigO_pow (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d)
    (hb : 1 < b) (hlt : a < b ^ d) :
    (fun n => (T n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ d := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine IsBigO.of_bound (c : ℝ) ?_
    filter_upwards [eventually_gt_atTop n₀] with n hn
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
    obtain ⟨S, hS⟩ := h.exists_mono_threshold (n₁ := max n₀ ((n + b - 1) / b)) (le_max_left _ _)
    exact_mod_cast (h.step n hn S fun r hr => hS.base r (hr.trans (le_max_right _ _))).trans_eq
      (by simp)
  · obtain ⟨T₁, h₁⟩ := h.exists_mono_threshold (n₁ := max n₀ 1) (le_max_left _ _)
    set n₁ := max n₀ 1
    set K : ℕ := (b ^ d - a) * T₁ + c * n₁ ^ d * b ^ d
    have hpos : (0 : ℝ) < ((b ^ d - a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    refine IsBigO.of_bound ((K : ℝ) * (b : ℝ) ^ d / ((b ^ d - a : ℕ) : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ hpos, mul_assoc]
    cast_linarith [show (b ^ d - a) * T n ≤ K * (b ^ d * n ^ d) from
      mul_pow b n d ▸ h₁.pow_sub_mul_le_mul_pow ha hb (le_max_right _ _) (by omega : n ≠ 0)]

/-- **Master theorem, case 3 (general regularity condition)**: if `f` is monotone, not identically
zero, and satisfies `a * f (n / b) ≤ c * f n` for some `c < 1` and all sufficiently large `n`,
then `T = O(f)`. -/
theorem isBigO_of_regular {f : ℕ → ℕ} (h : DivideConquerBound T a b n₀ T₀ f)
    (hb : 1 < b) (hf : Monotone f) (hpos : ∃ N, 0 < f N) {c : ℝ} (hc : c < 1)
    (hreg : ∀ᶠ n in atTop, (a : ℝ) * (f (n / b) : ℝ) ≤ c * (f n : ℝ)) :
    (fun n => (T n : ℝ)) =O[atTop] fun n => (f n : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine Filter.Eventually.isBigO ?_
    filter_upwards [eventually_gt_atTop n₀] with n hn
    rw [Real.norm_natCast]
    obtain ⟨S, hS⟩ := h.exists_mono_threshold (n₁ := max n₀ ((n + b - 1) / b)) (le_max_left _ _)
    exact_mod_cast (h.step n hn S fun r hr => hS.base r (hr.trans (le_max_right _ _))).trans_eq
      (by simp)
  · obtain ⟨N, hN⟩ := hpos
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hreg
    set M := max (max n₀ 1) (max N N₁)
    obtain ⟨T₁, h₁⟩ := h.exists_mono_threshold (n₁ := M) (by omega)
    obtain ⟨r, hcr, hr1⟩ := exists_rat_btwn (max_lt hc zero_lt_one)
    have hr0 : (0 : ℚ) < r := by
      exact_mod_cast lt_of_le_of_lt (le_max_right c 0) hcr
    set p : ℕ := r.num.natAbs
    set q : ℕ := r.den
    have hr_eq : (r : ℝ) = (p : ℝ) / q := by
      rw [Rat.cast_def, show (p : ℝ) = (r.num : ℝ) by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr0.le)]]
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr r.pos
    have hpq : p < q := by exact_mod_cast (div_lt_one hq0).mp (hr_eq ▸ hr1)
    have hreg_nat : RegularityCondition f a b M p q := ⟨hpq, hf, fun n hn => by
      have hreal : (a : ℝ) * (f (n / b) : ℝ) ≤ ((p : ℝ) / q) * (f n : ℝ) :=
        (hN₁ n (by omega)).trans <| hr_eq ▸ mul_le_mul_of_nonneg_right
          ((le_max_left c 0).trans hcr.le) (Nat.cast_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hreal hq0.le
      rw [← mul_assoc (q : ℝ) ((p : ℝ) / q), mul_div_cancel₀ _ hq0.ne'] at hmul
      exact Nat.cast_le (α := ℝ).mp (by cast_linarith)⟩
    set D : ℕ := (q - p) * f (M + 1)
    set K : ℕ := (q - p) * a ^ 2 * T₁ + (q - p + a * q) * f (M + 1)
    have hD : (0 : ℝ) < (D : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.sub_pos_of_lt hpq) (hN.trans_le (hf (by omega)))
    refine IsBigO.of_bound ((K : ℝ) / (D : ℝ)) ?_
    filter_upwards [eventually_gt_atTop M] with n hn
    rw [Real.norm_natCast, Real.norm_natCast, div_mul_eq_mul_div, le_div_iff₀ hD]
    cast_linarith [show D * T n ≤ K * f n from
      h₁.sub_mul_le_of_regular hreg_nat ha hb (by omega) hn]

end DivideConquerBound

namespace DivideConquerLower

variable {T f : ℕ → ℕ} {a b n₀ T₀ c d : ℕ}

/-- **Master theorem lower bound, case 1**, with a real power: for `n₀ ≤ n`,
`T₀ * n ^ log_b a ≤ n₀ ^ log_b a * a * T n`. -/
theorem rpow_le_mul (h : DivideConquerLower T a b n₀ T₀ f)
    (ha : 1 ≤ a) (hb : 1 < b) (hnb : b ≤ n₀ + 1) {n : ℕ} (hn : n₀ ≤ n) :
    (T₀ : ℝ) * (n : ℝ) ^ Real.logb b a ≤ (n₀ : ℝ) ^ Real.logb b a * a * (T n : ℝ) := by
  have hn₀ : 1 ≤ n₀ := by omega
  set k := Nat.log b (n / n₀)
  have hlt : n < n₀ * b ^ (k + 1) := by
    have hq : n / n₀ < b ^ (k + 1) := Nat.lt_pow_succ_log_self hb (n / n₀)
    have hmod := Nat.mod_lt n (by omega : 0 < n₀)
    nlinarith [Nat.div_add_mod n n₀]
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hn0 : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast (hn₀.trans hn)
  have hrpow : (n : ℝ) ^ Real.logb b a ≤ (n₀ : ℝ) ^ Real.logb b a * (a * (a : ℝ) ^ k) := by
    real_log [Real.logb, show (n : ℝ) ≤ (n₀ : ℝ) * (b : ℝ) ^ (k + 1) by exact_mod_cast hlt.le]
  have hT : (a : ℝ) ^ k * T₀ ≤ (T n : ℝ) := by exact_mod_cast h.pow_log_mul_le ha hb hnb hn
  calc (T₀ : ℝ) * (n : ℝ) ^ Real.logb b a
      ≤ (T₀ : ℝ) * ((n₀ : ℝ) ^ Real.logb b a * (a * (a : ℝ) ^ k)) := by gcongr
    _ = (n₀ : ℝ) ^ Real.logb b a * a * ((a : ℝ) ^ k * T₀) := by ring
    _ ≤ (n₀ : ℝ) ^ Real.logb b a * a * (T n : ℝ) := by gcongr

/-- **Master theorem lower bound, case 1**: `T = Ω(n ^ log_b a)`. -/
theorem rpow_isBigO (h : DivideConquerLower T a b n₀ T₀ f)
    (ha : 1 ≤ a) (hb : 1 < b) (hnb : b ≤ n₀ + 1) (hT₀ : 1 ≤ T₀) :
    (fun n : ℕ => (n : ℝ) ^ Real.logb b a) =O[atTop] fun n => (T n : ℝ) := by
  have hTpos : (0 : ℝ) < T₀ := by exact_mod_cast (by omega : 0 < T₀)
  refine IsBigO.of_bound ((n₀ : ℝ) ^ Real.logb b a * a / T₀) ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_natCast, div_mul_eq_mul_div,
    le_div_iff₀ hTpos]
  linarith [h.rpow_le_mul ha hb hnb hn]

/-- **Master theorem lower bound, case 2**: if `a = b ^ d` and `1 ≤ c`, then
`T = Ω(n ^ d log n)`. -/
theorem pow_mul_log_isBigO (h : DivideConquerLower T a b n₀ T₀ fun n => c * n ^ d)
    (hb : 1 < b) (hn₀ : 1 ≤ n₀) (hc : 1 ≤ c) (had : a = b ^ d) :
    (fun n : ℕ => (n : ℝ) ^ d * Real.log n) =O[atTop] fun n => (T n : ℝ) := by
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  refine IsBigO.of_bound (3 * (b : ℝ) ^ d * Real.log b / c) ?_
  filter_upwards [eventually_ge_atTop (n₀ ^ 2 * b)] with n hn
  have hnpos : 0 < n := (Nat.mul_pos (Nat.pow_pos hn₀) (by omega)).trans_le hn
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg n)),
    Real.norm_natCast, div_mul_eq_mul_div, le_div_iff₀ hcpos]
  set k := Nat.log b (n / n₀)
  have hdiv_ge : n₀ * b ≤ n / n₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hq_lt : n / n₀ < b ^ (k + 1) := Nat.lt_pow_succ_log_self hb (n / n₀)
  have hn₀_lt_bk : n₀ < b ^ k :=
    Nat.lt_of_mul_lt_mul_right (hdiv_ge.trans_lt (pow_succ b k ▸ hq_lt))
  have hk_pos : 1 ≤ k := Nat.log_pos hb ((Nat.le_mul_of_pos_left b hn₀).trans hdiv_ge)
  have hn_lt_step : n < n₀ * b ^ (k + 1) := by
    nlinarith [Nat.mod_lt n (by omega : 0 < n₀), Nat.div_add_mod n n₀]
  have hn_le_b3k : n ≤ b ^ (3 * k) :=
    calc n ≤ b ^ k * b ^ (k + 1) := hn_lt_step.le.trans (Nat.mul_le_mul_right _ hn₀_lt_bk.le)
      _ = b ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ b ^ (3 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlog_le : Real.log n ≤ 3 * Real.log b * k := by
    calc Real.log n ≤ Real.log ((b : ℝ) ^ (3 * k)) :=
          Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast hn_le_b3k)
      _ = 3 * Real.log b * k := by rw [Real.log_pow]; push_cast; ring
  have hnbk_le : n₀ * b ^ k ≤ n :=
    (Nat.mul_le_mul_left n₀ (Nat.pow_log_le_self b
      ((Nat.mul_pos hn₀ (by omega)).trans_le hdiv_ge).ne')).trans (Nat.mul_div_le n n₀)
  have hT : (c : ℝ) * k * ((n₀ * b ^ k : ℕ) : ℝ) ^ d ≤ (T n : ℝ) := by
    exact_mod_cast h.mul_pow_mul_le hb hn₀ had k n hnbk_le
  have hnd : (n : ℝ) ^ d ≤ (b : ℝ) ^ d * ((n₀ * b ^ k : ℕ) : ℝ) ^ d := by
    have h1 : n ≤ b * (n₀ * b ^ k) := hn_lt_step.le.trans_eq (by rw [pow_succ]; ring)
    exact_mod_cast (Nat.pow_le_pow_left h1 d).trans_eq (mul_pow b _ d)
  calc (n : ℝ) ^ d * Real.log n * c
      ≤ ((b : ℝ) ^ d * ((n₀ * b ^ k : ℕ) : ℝ) ^ d) * (3 * Real.log b * k) * c := by gcongr
    _ = 3 * (b : ℝ) ^ d * Real.log b * ((c : ℝ) * k * ((n₀ * b ^ k : ℕ) : ℝ) ^ d) := by ring
    _ ≤ 3 * (b : ℝ) ^ d * Real.log b * (T n : ℝ) := by gcongr

/-- **Master theorem lower bound, case 3**: `T = Ω(f)`. -/
theorem isBigO_self (h : DivideConquerLower T a b n₀ T₀ f) :
    (fun n => (f n : ℝ)) =O[atTop] fun n => (T n : ℝ) :=
  Filter.Eventually.isBigO <| (eventually_gt_atTop n₀).mono fun n hn => by
    rw [Real.norm_natCast]; exact_mod_cast h.le_of_lt hn

end DivideConquerLower

namespace DivideConquerEq

variable {T f : ℕ → ℕ} {a b n₀ Tmin Tmax c d : ℕ}

/-- **Master theorem, case 1 (`Θ` form)**: if `b ^ d < a`, `b ≤ n₀ + 1`, and `1 ≤ Tmin`, then
`T = Θ(n ^ log_b a)`. -/
theorem isTheta_rpow (h : DivideConquerEq T a b n₀ Tmin Tmax fun n => c * n ^ d)
    (hb : 1 < b) (hnb : b ≤ n₀ + 1) (hTmin : 1 ≤ Tmin) (hlt : b ^ d < a) :
    (fun n => (T n : ℝ)) =Θ[atTop] fun n => (n : ℝ) ^ Real.logb b a :=
  ⟨h.upper.isBigO_rpow hb hlt,
    h.lower.rpow_isBigO ((Nat.one_le_pow d b (by omega)).trans hlt.le) hb hnb hTmin⟩

/-- **Master theorem, case 2 (`Θ` form)**: if `a = b ^ d` and `1 ≤ c`, then
`T = Θ(n ^ d log n)`. -/
theorem isTheta_pow_mul_log (h : DivideConquerEq T a b n₀ Tmin Tmax fun n => c * n ^ d)
    (hb : 1 < b) (hn₀ : 1 ≤ n₀) (hc : 1 ≤ c) (had : a = b ^ d) :
    (fun n => (T n : ℝ)) =Θ[atTop] fun n => (n : ℝ) ^ d * Real.log n :=
  ⟨h.upper.isBigO_pow_mul_log hb had, h.lower.pow_mul_log_isBigO hb hn₀ hc had⟩

/-- **Master theorem, case 3 (`Θ` form, general regularity condition)**: if `f` is monotone, not
identically zero, and satisfies `a * f (n / b) ≤ c * f n` for some `c < 1` and all sufficiently
large `n`, then `T = Θ(f)`. -/
theorem isTheta_of_regular (h : DivideConquerEq T a b n₀ Tmin Tmax f)
    (hb : 1 < b) (hf : Monotone f) (hpos : ∃ N, 0 < f N) {c : ℝ} (hc : c < 1)
    (hreg : ∀ᶠ n in atTop, (a : ℝ) * (f (n / b) : ℝ) ≤ c * (f n : ℝ)) :
    (fun n => (T n : ℝ)) =Θ[atTop] fun n => (f n : ℝ) :=
  ⟨h.upper.isBigO_of_regular hb hf hpos hc hreg, h.lower.isBigO_self⟩

/-- **Master theorem, case 3 (`Θ` form, polynomial driving term)**: if `a < b ^ d` and `1 ≤ c`,
then `T = Θ(n ^ d)`. -/
theorem isTheta_pow (h : DivideConquerEq T a b n₀ Tmin Tmax fun n => c * n ^ d)
    (hb : 1 < b) (hc : 1 ≤ c) (hlt : a < b ^ d) :
    (fun n => (T n : ℝ)) =Θ[atTop] fun n => (n : ℝ) ^ d := by
  have hbd_pos : (0 : ℝ) < (b : ℝ) ^ d := by positivity
  have hreg_nat := RegularityCondition.of_pow hlt c n₀
  have hreg : ∀ᶠ n in atTop,
      (a : ℝ) * ((c * (n / b) ^ d : ℕ) : ℝ) ≤ ((a : ℝ) / (b : ℝ) ^ d) * ((c * n ^ d : ℕ) : ℝ) := by
    filter_upwards [eventually_gt_atTop n₀] with n hn
    rw [div_mul_eq_mul_div, le_div_iff₀ hbd_pos]
    cast_linarith [hreg_nat.step n hn]
  have htheta := h.isTheta_of_regular hb hreg_nat.mono ⟨1, by simp; omega⟩
    ((div_lt_one hbd_pos).mpr (by exact_mod_cast hlt)) hreg
  have hscale : (fun n : ℕ => ((c * n ^ d : ℕ) : ℝ)) =Θ[atTop] fun n => (n : ℝ) ^ d := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      (isTheta_const_mul_left (by positivity : (c : ℝ) ≠ 0)).mpr
        (isTheta_refl (fun n : ℕ => (n : ℝ) ^ d) atTop)
  exact htheta.trans hscale

end DivideConquerEq

end Nat
