/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Measurability.Init

/-! # Everyday inequalities

First- and second-order bounds on the exponential and the logarithm, what they give for `(1 ± x) ^
n` and for products,
and a few bounds on square roots.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



open _root_.Finset Filter Topology

namespace Real
open _root_.Real Cslib.CryptoNotes.Real

variable {x y : ℝ} {ι : Type*} {s : Finset ι} {f g : ι → ℝ}

/-! ## The exponential -/

theorem tendsto_sum_range_exp (x : ℝ) :
    Tendsto (fun n => ∑ i ∈ range n, x ^ i / i.factorial) atTop (𝓝 (exp x)) := by
  rw [exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

theorem exp_le_quadratic_of_nonpos (hx : x ≤ 0) : exp x ≤ 1 + x + x ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg (neg_nonneg.2 hx)
  have h0 : 0 ≤ 1 + x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x + 1)]
  refine le_of_mul_le_mul_right ?_ (exp_pos (-x))
  rw [← exp_add, add_neg_cancel, exp_zero]
  linarith [mul_le_mul_of_nonneg_left h h0, sq_nonneg (x ^ 2)]

theorem exp_le_one_add_add_sq (hx : x ≤ 1) : exp x ≤ 1 + x + x ^ 2 := by
  rcases le_total x 0 with h | h
  · linarith [exp_le_quadratic_of_nonpos h, sq_nonneg x]
  · linarith [(abs_le.1 (abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_nonneg h]))).2]

theorem exp_le_one_add_two_mul (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp x ≤ 1 + 2 * x := by
  linarith [exp_le_one_add_add_sq h1, mul_le_mul_of_nonneg_left h1 h0]

theorem exp_neg_le_one_sub_half (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp (-x) ≤ 1 - x / 2 := by
  linarith [exp_le_quadratic_of_nonpos (neg_nonpos.2 h0), mul_le_mul_of_nonneg_left h1 h0]

theorem exp_neg_le_inv_one_add (hx : -1 < x) : exp (-x) ≤ (1 + x)⁻¹ := by
  rw [exp_neg]; exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp x])

/-- The bound behind Bernstein's inequality: after the quadratic term, the series is dominated by a
geometric one. -/
theorem exp_le_one_add_add_sq_div (h0 : 0 ≤ x) (h3 : x < 3) : exp x ≤ 1 + x + x ^ 2 / (2
    * (1 - x / 3)) := by
  have hc : 0 < 1 - x / 3 := by linarith
  have key (n : ℕ) : (∑ i ∈ range (n + 2), x ^ i / i.factorial - (1 + x)) * (1 - x / 3) +
      x ^ (n + 2) / (n + 2).factorial ≤ x ^ 2 / 2 := by
    induction n with
    | zero => norm_num [sum_range_succ]
    | succ n ih =>
      have : x ^ (n + 2 + 1) / (n + 2 + 1).factorial ≤ x ^ (n + 2) / (n + 2).factorial * (x / 3) :=
          by
        rw [Nat.factorial_succ (n + 2), Nat.cast_mul, pow_succ x (n + 2),
            mul_comm ((n + 2 + 1 : ℕ) : ℝ),
          ← div_mul_div_comm]
        gcongr
        exact_mod_cast Nat.le_add_left 3 n
      rw [show n + 1 + 2 = n + 2 + 1 from rfl, sum_range_succ _ (n + 2)]
      linarith
  refine le_of_tendsto (tendsto_sum_range_exp x) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : 0 ≤ x ^ (n + 2) / (n + 2).factorial := by positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith [key n]

theorem exp_sub_exp_le (x y : ℝ) : exp y - exp x ≤ (y - x) * exp y := by
  have := mul_le_mul_of_nonneg_right (add_one_le_exp (x - y)) (exp_pos y).le
  rw [← exp_add, sub_add_cancel] at this
  linarith

theorem one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have h := pow_le_pow_left₀ (by positivity) ((self_le_sinh_iff (x := |x| / 2)).2 (by positivity)) 2
  rw [← cosh_abs, show |x| = 2 * (|x| / 2) by ring, cosh_two_mul, cosh_sq, ← sq_abs x]
  linarith

/-! ## The logarithm -/

theorem log_one_add_le (hx : -1 < x) : log (1 + x) ≤ x := by
  linarith [log_le_sub_one_of_pos (x := 1 + x) (by linarith)]

theorem log_one_sub_le (hx : x < 1) : log (1 - x) ≤ -x := by
  linarith [log_le_sub_one_of_pos (x := 1 - x) (by linarith)]

/-- The logarithm lies below its tangent at `x`. -/
theorem log_sub_log_le (hx : 0 < x) (hy : 0 < y) : log y - log x ≤ (y - x) / x := by
  rw [← log_div hy.ne' hx.ne', sub_div,
      div_self hx.ne']; exact log_le_sub_one_of_pos (div_pos hy hx)

theorem le_log_sub_log (hx : 0 < x) (hy : 0 < y) : (y - x) / y ≤ log y - log x := by
  have := log_sub_log_le hy hx
  rw [← neg_sub y x, neg_div] at this
  linarith

theorem div_one_add_le_log_one_add (hx : -1 < x) : x / (1 + x) ≤ log (1 + x) := by
  simpa using le_log_sub_log (y := 1 + x) one_pos (by linarith)

theorem sub_sq_div_two_le_log_one_add (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ log (1 + x) :=
  ((le_div_iff₀ (by
      linarith)).2 (by linarith [pow_nonneg hx 3])).trans (le_log_one_add_of_nonneg hx)

theorem log_le_sub_inv_div_two (hx : 1 ≤ x) : log x ≤ (x - x⁻¹) / 2 :=
  (self_le_sinh_iff.2 (log_nonneg hx)).trans (sinh_log (by linarith)).le

theorem sub_inv_div_two_le_log (h0 : 0 < x) (h1 : x ≤ 1) : (x - x⁻¹) / 2 ≤ log x := by
  have := log_le_sub_inv_div_two ((one_le_inv₀ h0).2 h1)
  rw [log_inv, inv_inv] at this
  linarith

theorem log_one_sub_le_neg_sub_sq_div_two (h0 : 0 ≤ x) (h1 : x < 1) : log (1 - x)
    ≤ -x - x ^ 2 / 2 := by
  have hx : 0 < 1 - x := by linarith
  have h2 : x + x ^ 2 / 2 < 2 := by nlinarith
  have : x + x ^ 2 / 2 ≤ log (1 / (1 - x)) := by
    rw [le_log_iff_exp_le (by positivity)]
    refine (exp_le_two_add_div_two_sub (by positivity) h2).trans ?_
    rw [div_le_div_iff₀ (by linarith) hx]
    linarith [pow_nonneg h0 3]
  rw [one_div, log_inv] at this
  linarith

theorem sub_sq_le_log_one_add (hx : -(1 / 2) ≤ x) : x - x ^ 2 ≤ log (1 + x) := by
  rcases le_total 0 x with h | h
  · linarith [sub_sq_div_two_le_log_one_add h, sq_nonneg x]
  · have h0 : 0 < 1 + x := by linarith
    have : (1 + x)⁻¹ ≤ 1 - x + 2 * x ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ h0]; linarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx)]
    linarith [sub_inv_div_two_le_log h0 (by linarith)]

theorem log_one_add_le_sub_sq_div_four (h0 : -1 < x) (h1 : x ≤ 1) : log (1 + x) ≤ x - x ^ 2 / 4 :=
    by
  rcases le_total 0 x with h | h
  · have : 1 - x + x ^ 2 / 2 ≤ (1 + x)⁻¹ := by
      rw [inv_eq_one_div,
          le_div_iff₀ (by linarith)]; linarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 h1)]
    linarith [log_le_sub_inv_div_two (x := 1 + x) (by linarith)]
  · have := log_one_sub_le_neg_sub_sq_div_two (x := -x) (by linarith) (by linarith)
    rw [sub_neg_eq_add] at this
    linarith [sq_nonneg x]

theorem abs_log_one_add_sub_self_le (hx : -(1 / 2) ≤ x) : |log (1 + x) - x| ≤ x ^ 2 :=
  abs_le.2 ⟨by
      linarith [sub_sq_le_log_one_add hx], by
      linarith [log_one_add_le (x := x) (by linarith), sq_nonneg x]⟩

theorem abs_log_one_add_le (hx : |x| ≤ 1 / 2) : |log (1 + x)| ≤ 2 * |x| := by
  have h := (abs_sub_abs_le_abs_sub _ _).trans (abs_log_one_add_sub_self_le (abs_le.1 hx).1)
  rw [← sq_abs x] at h
  linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg x), abs_nonneg x]

theorem exp_neg_sub_sq_le_one_sub (hx : x ≤ 1 / 2) : exp (-x - x ^ 2) ≤ 1 - x := by
  rw [← le_log_iff_exp_le (by linarith), sub_eq_add_neg 1]
  linarith [sub_sq_le_log_one_add (x := -x) (by linarith)]

theorem exp_neg_two_mul_le_one_sub (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : exp (-(2 * x)) ≤ 1 - x :=
  (exp_le_exp.2 (by nlinarith)).trans (exp_neg_sub_sq_le_one_sub h1)

theorem exp_neg_div_le_one_sub (hx : x < 1) : exp (-(x / (1 - x))) ≤ 1 - x := by
  rw [← le_log_iff_exp_le (by linarith), ← neg_div, sub_eq_add_neg]
  exact div_one_add_le_log_one_add (by linarith)

theorem exp_half_le_one_add (h0 : 0 ≤ x) (h2 : x ≤ 2) : exp (x / 2) ≤ 1 + x := by
  rw [← le_log_iff_exp_le (by linarith)]
  exact ((le_div_iff₀ (by linarith)).2 (by nlinarith)).trans (le_log_one_add_of_nonneg h0)

theorem log_le_div_exp_one (hx : 0 ≤ x) : log x ≤ x / exp 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · exact (le_div_iff₀' (exp_pos 1)).2 (exp_one_mul_le_exp.trans (exp_log hx).le)

theorem log_le_sqrt (hx : 0 ≤ x) : log x ≤ √x := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · have := two_mul_le_exp (x := log √x)
    rw [exp_log (sqrt_pos.2 h), log_sqrt hx] at this
    linarith

theorem log_pow_le_factorial_mul (hx : 1 ≤ x) (k : ℕ) : log x ^ k ≤ k.factorial * x :=
  (div_le_iff₀' (by
      positivity)).1 ((pow_div_factorial_le_exp _ (log_nonneg hx) k).trans (exp_log
      (by linarith)).le)

/-- Solving `x ≤ a log x + b` for `x`. -/
theorem le_of_le_mul_log_add {a b : ℝ} (ha : 0 < a) (hx : 0 < x) (h : x ≤ a * log x + b) :
    x ≤ 2 * a * log (2 * a) + 2 * b := by
  have := log_sub_log_le (x := 2 * a) (by positivity) hx
  rw [le_div_iff₀ (by positivity)] at this
  linarith

/-! ## Products -/

theorem prod_one_add_le_exp_sum_of_neg_one_le (s : Finset ι) (hf : ∀ i ∈ s, -1 ≤ f i) :
    ∏ i ∈ s, (1 + f i) ≤ exp (∑ i ∈ s, f i) := by
  rw [exp_sum]
  gcongr with i hi
  · exact fun i hi => by linarith [hf i hi]
  · linarith [add_one_le_exp (f i)]

theorem prod_one_sub_le_exp_neg_sum (s : Finset ι) (hf : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, (1 - f i) ≤ exp (-∑ i ∈ s, f i) := by
  simpa only [sum_neg_distrib, ← sub_eq_add_neg] using
    prod_one_add_le_exp_sum_of_neg_one_le (f := fun i => -f i) s fun i hi => neg_le_neg (hf i hi)

theorem exp_neg_two_mul_sum_le_prod_one_sub (s : Finset ι) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s,
    f i ≤ 1 / 2) :
    exp (-(2 * ∑ i ∈ s, f i)) ≤ ∏ i ∈ s, (1 - f i) := by
  rw [mul_sum, ← sum_neg_distrib, exp_sum]
  gcongr with i hi
  exact exp_neg_two_mul_le_one_sub (h0 i hi) (h1 i hi)

/-- Weierstrass's product inequality. -/
theorem one_sub_sum_le_prod_one_sub (s : Finset ι) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [forall_mem_cons] at h0 h1
    rw [sum_cons, prod_cons]
    linarith [mul_le_mul_of_nonneg_left (ih h0.2 h1.2) (sub_nonneg.2 h1.1),
        mul_nonneg h0.1 (sum_nonneg h0.2)]

theorem one_add_sum_le_prod_one_add (s : Finset ι) (h0 : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s,
    f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [forall_mem_cons] at h0
    rw [sum_cons, prod_cons]
    linarith [mul_le_mul_of_nonneg_left (ih h0.2) (add_nonneg zero_le_one h0.1),
        mul_nonneg h0.1 (sum_nonneg h0.2)]

theorem abs_prod_sub_prod_le_sum (s : Finset ι) (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ i ∈ s,
    |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [forall_mem_cons] at hf hg
    have hG : |∏ i ∈ s, g i| ≤ 1 := by
      rw [abs_prod, ← prod_const_one (s := s)]; gcongr with i hi; exact hg.2 i hi
    rw [sum_cons, prod_cons, prod_cons, show ∀ u v : ℝ,
        f a * u - g a * v = (f a - g a) * v + f a * (u - v) from
      fun _ _ => by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) hG
    · exact (mul_le_of_le_one_left (abs_nonneg _) hf.1).trans (ih hf.2 hg.2)

/-! ## Powers of numbers near one -/

theorem one_add_rpow_le_exp_mul (hx : -1 ≤ x) (hy : 0 ≤ y) : (1 + x) ^ y ≤ exp (y * x) := by
  rw [mul_comm, exp_mul]; exact rpow_le_rpow (by linarith) (by linarith [add_one_le_exp x]) hy

theorem one_sub_rpow_le_exp_neg_mul (hx : x ≤ 1) (hy : 0 ≤ y) : (1 - x) ^ y ≤ exp (-(y * x)) := by
  rw [sub_eq_add_neg, ← mul_neg]; exact one_add_rpow_le_exp_mul (neg_le_neg hx) hy

theorem one_add_pow_le_exp_mul (hx : -1 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ exp (n * x) :=
  rpow_natCast (1 + x) n ▸ one_add_rpow_le_exp_mul hx n.cast_nonneg

theorem one_sub_pow_le_exp_neg_mul (hx : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ exp (-(n * x)) :=
  rpow_natCast (1 - x) n ▸ one_sub_rpow_le_exp_neg_mul hx n.cast_nonneg

theorem exp_neg_two_mul_le_one_sub_pow (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (n : ℕ) : exp (-(2 * n * x))
    ≤ (1 - x) ^ n := by
  rw [show -(2 * n * x) = n * -(2 * x) by ring, exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_neg_two_mul_le_one_sub h0 h1) n

theorem exp_mul_div_two_le_one_add_pow (h0 : 0 ≤ x) (h2 : x ≤ 2) (n : ℕ) : exp (n * x / 2) ≤ (1
    + x) ^ n := by
  rw [mul_div_assoc, exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_half_le_one_add h0 h2) n

/-- Bernoulli's inequality. -/
theorem one_sub_mul_le_one_sub_pow (hx : x ≤ 2) (n : ℕ) : 1 - n * x ≤ (1 - x) ^ n := by
  simpa only [mul_neg, ← sub_eq_add_neg] using one_add_mul_le_pow (neg_le_neg hx) n

theorem one_sub_pow_le_inv (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ (1 + n * x)⁻¹ :=
  (one_sub_pow_le_exp_neg_mul h1 n).trans (exp_neg_le_inv_one_add (neg_one_lt_zero.trans_le
      (by positivity)))

theorem one_sub_pow_le_one_sub_half {n : ℕ} (h0 : 0 ≤ x) (h1 : n * x ≤ 1) : (1 - x) ^ n ≤ 1 - n
    * x / 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact (one_sub_pow_le_exp_neg_mul ((le_mul_of_one_le_left h0 (by
      exact_mod_cast hn)).trans h1) n).trans
      (exp_neg_le_one_sub_half (by positivity) h1)

theorem one_add_pow_le_one_add_two_mul {n : ℕ} (h0 : 0 ≤ x) (h1 : n * x ≤ 1) : (1 + x) ^ n ≤ 1 + 2
    * (n * x) :=
  (one_add_pow_le_exp_mul (by linarith) n).trans (exp_le_one_add_two_mul (by positivity) h1)

theorem one_add_div_pow_le_exp (hx : 0 ≤ x) (n : ℕ) : (1 + x / n) ^ n ≤ exp x := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hx
  · have := one_add_pow_le_exp_mul (x := x / n) (neg_one_lt_zero.le.trans (by positivity)) n
    rwa [mul_div_cancel₀ _ (by positivity)] at this

/-- `(1 - 1/m) ^ (m - 1) ≥ 1/e`, with `m = n + 1`. -/
theorem exp_neg_one_le_one_sub_inv_pow (n : ℕ) : exp (-1) ≤ (1 - ((n : ℝ) + 1)⁻¹) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have h : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [show 1 - ((n : ℝ) + 1)⁻¹ = (1 + (n : ℝ)⁻¹)⁻¹ by field_simp; ring, inv_pow, exp_neg]
    exact inv_anti₀ (by positivity) one_add_inv_pow_le_exp

theorem pow_sub_pow_le_mul (h0 : 0 ≤ x) (h : x ≤ y) (n : ℕ) : y ^ n - x ^ n ≤ n * y ^ (n - 1)
    * (y - x) := by
  rw [← geom_sum₂_mul, ← geom_sum₂_self]
  have hy := h0.trans h
  exact mul_le_mul_of_nonneg_right (by gcongr) (sub_nonneg.2 h)

theorem mul_le_pow_sub_pow (h0 : 0 ≤ x) (h : x ≤ y) (n : ℕ) : n * x ^ (n - 1) * (y - x)
    ≤ y ^ n - x ^ n := by
  rw [← geom_sum₂_mul, ← geom_sum₂_self]
  exact mul_le_mul_of_nonneg_right (by gcongr) (sub_nonneg.2 h)

theorem abs_pow_sub_pow_le_mul (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) : |x ^ n - y ^ n| ≤ n
    * |x - y| := by
  simpa using abs_prod_sub_prod_le_sum (f := fun _ =>
      x) (g := fun _ => y) (range n) (fun _ _ => hx) fun _ _ => hy

/-! ## Square roots -/

theorem sqrt_pow (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = √x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, sqrt_mul' _ hx, ih, pow_succ]

theorem sqrt_add_le (x y : ℝ) : √(x + y) ≤ √x + √y := by
  have h (z : ℝ) : z ≤ √z ^ 2 := sq_sqrt' ▸ le_max_left z 0
  exact sqrt_le_iff.2 ⟨by
      positivity, by linarith [h x, h y, mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]⟩

theorem sqrt_sum_le (s : Finset ι) (f : ι → ℝ) : √(∑ i ∈ s, f i) ≤ ∑ i ∈ s, √(f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, sum_cons]; linarith [sqrt_add_le (f a) (∑ i ∈ s, f i)]

theorem abs_sqrt_sub_sqrt_le (x y : ℝ) : |√x - √y| ≤ √|x - y| := by
  have h (x y : ℝ) : √x - √y ≤ √|x - y| :=
    sub_le_iff_le_add.2 ((sqrt_le_sqrt (by linarith [le_abs_self (x - y)])).trans (sqrt_add_le _ _))
  exact abs_sub_le_iff.2 ⟨h x y, abs_sub_comm x y ▸ h y x⟩

theorem sqrt_mul_le_add_div_two (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x * y) ≤ (x + y) / 2 :=
  sqrt_le_iff.2 ⟨by positivity, by linarith [sq_nonneg (x - y)]⟩

theorem sqrt_add_sqrt_le (hx : 0 ≤ x) (hy : 0 ≤ y) : √x + √y ≤ √(2 * (x + y)) :=
  le_sqrt_of_sq_le (by linarith [sq_sqrt hx, sq_sqrt hy, sq_nonneg (√x - √y)])

/-- The square root lies below its tangent at `x`. -/
theorem sqrt_sub_sqrt_le (hx : 0 < x) (hy : 0 ≤ y) : √y - √x ≤ (y - x) / (2 * √x) :=
  (le_div_iff₀ (by positivity)).2 (by linarith [sq_sqrt hx.le, sq_sqrt hy, sq_nonneg (√x - √y)])

theorem le_sqrt_sub_sqrt (hx : 0 ≤ x) (hy : 0 < y) : (y - x) / (2 * √y) ≤ √y - √x :=
  (div_le_iff₀ (by positivity)).2 (by linarith [sq_sqrt hx, sq_sqrt hy.le, sq_nonneg (√x - √y)])

theorem sqrt_one_sub_le (hx : x ≤ 2) : √(1 - x) ≤ 1 - x / 2 :=
  sqrt_le_iff.2 ⟨by linarith, by linarith [sq_nonneg x]⟩

end Real

end Cslib.CryptoNotes
