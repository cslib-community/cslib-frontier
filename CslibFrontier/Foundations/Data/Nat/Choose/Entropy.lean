/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Field

/-!
# Entropy bounds for partial binomial sums

For `q ≥ 2`, `0 ≤ α ≤ 1 - 1 / q` and `r ≤ α n`,
`∑_{j ≤ r} C(n, j) (q - 1) ^ j ≤ exp (n H_q(α))`, where `H_q = Real.qaryEntropy q` is the `q`-ary
entropy in nats. The left side is the number of words over `q` letters within Hamming distance `r`
of a fixed word of length `n`, so this is the entropy bound on the volume of a Hamming ball
[Guruswami, Rudra and Sudan, Proposition 3.3.3][GuruswamiRudraSudan2019]. The proof compares each
term with the binomial expansion of `(α + (1 - α)) ^ n = 1`: since `α ≤ (q - 1) (1 - α)`, every
term of weight `j ≤ α n` satisfies `(q - 1) ^ j exp (-n H_q(α)) ≤ α ^ j (1 - α) ^ (n - j)`. In base
`q` this reads `Vol_q(n, α n) ≤ q ^ (H_q(α) n)` with `H_q` measured in base `q`, the form in the
source. The binary case `q = 2` is `Cslib.sum_choose_le_exp_mul_binEntropy`.

Conversely, a single binomial coefficient is within a factor `n + 1` of the entropy bound:
`exp (n h(w / n)) ≤ (n + 1) C(n, w)` (`Cslib.exp_mul_binEntropy_le_succ_mul_choose`), because the
term `C(n, w) p ^ w (1 - p) ^ (n - w)` with `p = w / n` is the largest of the `n + 1` terms of the
binomial expansion of `(p + (1 - p)) ^ n = 1` (`Cslib.choose_mul_pow_le_mode`).

## Main results

* `Cslib.sum_choose_mul_pow_le_exp_mul_qaryEntropy`: the `q`-ary entropy bound.
* `Cslib.sum_choose_le_exp_mul_binEntropy`, `Cslib.sum_choose_lt_exp_mul_binEntropy`: the binary
  entropy bound `∑_{j ≤ r} C(n, j) ≤ exp (n h(α))` for `α ≤ 1 / 2` (and strict for `0 < n, 0 < α`).
* `Cslib.one_sub_pow_mul_pow_le_exp_neg_binEntropy`: Gibbs' inequality in multiplicative form,
  `(1 - x) ^ (n - w) x ^ w ≤ exp (-n h(w / n))` for `w ≤ n` and `0 ≤ x ≤ 1`.
* `Cslib.exp_mul_binEntropy_le_succ_mul_choose`: the lower bound
  `exp (n h(w / n)) ≤ (n + 1) C(n, w)`.
* `Cslib.exp_mul_qaryEntropy_le_succ_mul_choose_mul_pow`: the `q`-ary lower bound
  `exp (n H_q(e / n)) ≤ (n + 1) C(n, e) (q - 1) ^ e`.
* `Cslib.qaryEntropy_le_log`: `H_q(p) ≤ log q` for `q ≥ 2` and `0 ≤ p ≤ 1`.
* `Cslib.binEntropy_le_mul_log_exp_one_div`: `h(y) ≤ y log (e / y)`.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019], draft of
  26 August 2025
-/

public section

namespace Cslib

open Finset Real

/-- On `[0, 1]`, `qaryEntropy q p = p * log (q - 1) + binEntropy p`, recovered from Mathlib's
public value at `0`, continuity, and derivative identities. -/
private theorem qaryEntropy_eq (q : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    qaryEntropy q p = p * log ((q : ℝ) - 1) + binEntropy p := by
  rcases hp₀.eq_or_lt with rfl | hp₀'
  · simp
  let g : ℝ → ℝ := fun x => qaryEntropy q x - (x * log ((q : ℝ) - 1) + binEntropy x)
  have hcont : ContinuousOn g (Set.Icc 0 p) :=
    (qaryEntropy_continuous.sub
      ((continuous_id.mul continuous_const).add binEntropy_continuous)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo 0 p, HasDerivAt g 0 x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : x ≠ 1 := (hx.2.trans_le hp₁).ne
    have h1 : HasDerivAt g
        ((log ((q : ℝ) - 1) + log (1 - x) - log x) -
          (1 * log ((q : ℝ) - 1) + (log (1 - x) - log x))) x :=
      (hasDerivAt_qaryEntropy (q := q) hx0 hx1).sub
        (((hasDerivAt_id x).mul_const (log ((q : ℝ) - 1))).add (hasDerivAt_binEntropy hx0 hx1))
    rw [show (0 : ℝ) = (log ((q : ℝ) - 1) + log (1 - x) - log x) -
      (1 * log ((q : ℝ) - 1) + (log (1 - x) - log x)) by ring]
    exact h1
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hp₀' hcont hderiv
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hc
  have hgp : g p = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hp₀'.ne'
  linarith [show g p = qaryEntropy q p - (p * log ((q : ℝ) - 1) + binEntropy p) from rfl]

/-- A word of weight `j ≤ α n` weighted by `(q - 1) ^ j` has mass at most
`α ^ j (1 - α) ^ (n - j)` relative to `exp (n H_q(α))`. -/
private theorem pow_mul_exp_neg_mul_qaryEntropy_le {q n j : ℕ} {α : ℝ} (hq : 2 ≤ q)
    (hα₀ : 0 < α) (hα : α ≤ 1 - 1 / q) (hjn : j ≤ n) (hj : (j : ℝ) ≤ α * n) :
    ((q : ℝ) - 1) ^ j * exp (-(n * qaryEntropy q α)) ≤ α ^ j * (1 - α) ^ (n - j) := by
  have hq1 : (0 : ℝ) < q - 1 := by cast_linarith
  have hα1 : α < 1 := by
    have : (0 : ℝ) < 1 / q := by positivity
    linarith
  have h1α : 0 < 1 - α := by linarith
  have hnj : ((n - j : ℕ) : ℝ) = n - j := by push_cast [hjn]; ring
  -- `α ≤ (q - 1) (1 - α)` is the hypothesis `α ≤ 1 - 1 / q`
  have hs : α ≤ (q - 1) * (1 - α) := by
    have hq0 : (0 : ℝ) < q := by cast_linarith
    have : α * q ≤ q - 1 := by
      have := mul_le_mul_of_nonneg_right hα hq0.le
      rwa [sub_mul, one_div, inv_mul_cancel₀ hq0.ne', one_mul] at this
    nlinarith
  have hle : log α ≤ log (q - 1) + log (1 - α) := by real_log [hs]
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, hnj,
    qaryEntropy_eq q hα₀.le hα1.le, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    negMulLog, negMulLog]
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hle)]

/-- **The entropy bound on the volume of a Hamming ball** [Guruswami, Rudra and Sudan,
Proposition 3.3.3][GuruswamiRudraSudan2019]: for `q ≥ 2`, `0 ≤ α ≤ 1 - 1 / q` and `r ≤ α n`,
`∑_{j ≤ r} C(n, j) (q - 1) ^ j ≤ exp (n H_q(α))`, where `H_q = Real.qaryEntropy q` is the `q`-ary
entropy in nats. -/
theorem sum_choose_mul_pow_le_exp_mul_qaryEntropy {q n r : ℕ} {α : ℝ} (hq : 2 ≤ q)
    (hα₀ : 0 ≤ α) (hα : α ≤ 1 - 1 / q) (hr : (r : ℝ) ≤ α * n) :
    ((∑ j ∈ range (r + 1), n.choose j * (q - 1) ^ j : ℕ) : ℝ) ≤ exp (n * qaryEntropy q α) := by
  have hcast : ((q - 1 : ℕ) : ℝ) = q - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul, Nat.cast_pow, hcast]
  rcases hα₀.eq_or_lt with rfl | hα₀
  · have hr0 : r = 0 := by cast_linarith
    subst hr0
    simp
  have hα1 : α < 1 := by
    have : (0 : ℝ) < 1 / q := div_pos zero_lt_one (by cast_linarith)
    linarith
  have hrn : r ≤ n := by cast_nlinarith
  have hE : 0 < exp (n * qaryEntropy q α) := exp_pos _
  rw [← div_le_one hE, Finset.sum_div]
  refine le_of_le_of_eq ?_ (sum_choose_mul_pow_eq_one n α)
  calc (∑ j ∈ range (r + 1), (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j / exp (n * qaryEntropy q α))
      ≤ ∑ j ∈ range (r + 1), (n.choose j : ℝ) * α ^ j * (1 - α) ^ (n - j) := by
        refine sum_le_sum fun j hj => ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have key := pow_mul_exp_neg_mul_qaryEntropy_le hq hα₀ hα (hjr.trans hrn)
          (le_trans (by exact_mod_cast hjr) hr)
        rw [div_eq_mul_inv, ← exp_neg, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left key (by positivity)
    _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * α ^ j * (1 - α) ^ (n - j) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun j _ _ => by
          have : 0 ≤ 1 - α := by linarith
          positivity

/-- **The entropy bound on the volume of a binary Hamming ball**: for `0 ≤ α ≤ 1 / 2` and
`r ≤ α n`, `∑_{j ≤ r} C(n, j) ≤ exp (n h(α))`, where `h = Real.binEntropy` is the binary entropy in
nats. This is the case `q = 2` of `sum_choose_mul_pow_le_exp_mul_qaryEntropy`. -/
theorem sum_choose_le_exp_mul_binEntropy {n r : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hr : (r : ℝ) ≤ α * n) :
    (∑ j ∈ range (r + 1), (n.choose j : ℝ)) ≤ exp (n * binEntropy α) := by
  have h := sum_choose_mul_pow_le_exp_mul_qaryEntropy (q := 2) le_rfl hα₀ (by norm_num [hα]) hr
  simpa only [qaryEntropy_two, Nat.cast_sum, Nat.cast_mul, Nat.reduceSub, one_pow, Nat.cast_one,
    mul_one] using h

/-- **Strict binary entropy bound on the volume of a Hamming ball**: for `0 < n`, `0 < α ≤ 1 / 2`,
and `r ≤ α n`, `∑_{j ≤ r} C(n, j) < exp (n h(α))`, because the omitted `j = n` term `α ^ n` of
`(α + (1 - α)) ^ n = 1` is strictly positive. -/
theorem sum_choose_lt_exp_mul_binEntropy {n r : ℕ} {α : ℝ} (hn0 : 0 < n) (hα₀ : 0 < α)
    (hα : α ≤ 1 / 2) (hr : (r : ℝ) ≤ α * n) :
    (∑ j ∈ range (r + 1), (n.choose j : ℝ)) < exp (n * binEntropy α) := by
  have h1α : 0 < 1 - α := by linarith
  have hrn : r < n := by cast_nlinarith
  have hE : 0 < exp (n * binEntropy α) := exp_pos _
  rw [← div_lt_one hE, Finset.sum_div]
  refine lt_of_lt_of_eq ?_ (sum_choose_mul_pow_eq_one n α)
  calc (∑ j ∈ range (r + 1), (n.choose j : ℝ) / exp (n * binEntropy α))
      ≤ ∑ j ∈ range (r + 1), (n.choose j : ℝ) * α ^ j * (1 - α) ^ (n - j) := by
        refine sum_le_sum fun j hj => ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have key := pow_mul_exp_neg_mul_qaryEntropy_le (q := 2) le_rfl hα₀ (by norm_num [hα])
          (hjr.trans hrn.le) (le_trans (by exact_mod_cast hjr) hr)
        simp only [qaryEntropy_two, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_pow,
          one_mul] at key
        rw [div_eq_mul_inv, ← exp_neg, mul_assoc]
        exact mul_le_mul_of_nonneg_left key (by positivity)
    _ < ∑ j ∈ range (n + 1), (n.choose j : ℝ) * α ^ j * (1 - α) ^ (n - j) := by
        refine sum_lt_sum_of_subset (range_subset_range.2 (by omega))
          (mem_range.2 (Nat.lt_succ_self n)) (by rw [mem_range]; omega) ?_
          (fun _ _ _ => by positivity)
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
        positivity

/-- **Gibbs' inequality in multiplicative form**: for `w ≤ n` and `0 ≤ x ≤ 1`,
`(1 - x) ^ (n - w) * x ^ w ≤ exp (-n * binEntropy (w / n))`. -/
theorem one_sub_pow_mul_pow_le_exp_neg_binEntropy {n w : ℕ} (hwn : w ≤ n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ (n - w) * x ^ w ≤ exp (-(n * binEntropy (w / n))) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · simp only [Nat.sub_zero, pow_zero, mul_one, Nat.cast_zero, zero_div, binEntropy_zero, mul_zero,
      neg_zero, exp_zero]
    exact pow_le_one₀ (by linarith) (by linarith)
  rcases hwn.eq_or_lt with rfl | hlt
  · have hwne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hw0.ne'
    simp only [Nat.sub_self, pow_zero, one_mul, div_self hwne, binEntropy_one, mul_zero, neg_zero,
      exp_zero]
    exact pow_le_one₀ hx0 hx1
  rcases hx0.eq_or_lt with rfl | hx0
  · simp [zero_pow hw0.ne', (exp_pos _).le]
  rcases hx1.eq_or_lt with rfl | hx1
  · simp [zero_pow (Nat.sub_pos_of_lt hlt).ne', (exp_pos _).le]
  have h1x : 0 < 1 - x := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (hw0.trans hlt)
  set ρ : ℝ := w / n
  have hρ0 : 0 < ρ := div_pos (Nat.cast_pos.2 hw0) hn0
  have hρ1 : ρ < 1 := (div_lt_one hn0).2 (by exact_mod_cast hlt)
  have h1ρ : 0 < 1 - ρ := by linarith
  have hgibbs : (1 - ρ) * log (1 - x) + ρ * log x ≤ -binEntropy ρ := by
    have l1 := log_le_sub_one_of_pos (div_pos h1x h1ρ)
    have l2 := log_le_sub_one_of_pos (div_pos hx0 hρ0)
    rw [log_div h1x.ne' h1ρ.ne'] at l1
    rw [log_div hx0.ne' hρ0.ne'] at l2
    have hsum : (1 - ρ) * ((1 - x) / (1 - ρ) - 1) + ρ * (x / ρ - 1) = 0 := by
      field_simp [h1ρ.ne', hρ0.ne']; ring
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
    nlinarith [mul_le_mul_of_nonneg_left l1 h1ρ.le, mul_le_mul_of_nonneg_left l2 hρ0.le]
  have hnw : ((n - w : ℕ) : ℝ) = n * (1 - ρ) := by
    rw [Nat.cast_sub hwn]; dsimp only [ρ]; field_simp [hn0.ne']
  have hw : (w : ℝ) = n * ρ := by dsimp only [ρ]; field_simp [hn0.ne']
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_exp, hnw, hw]
  nlinarith [mul_le_mul_of_nonneg_left hgibbs hn0.le]

/-- **The entropy lower bound on a binomial coefficient**: for `w ≤ n`,
`exp (n h(w / n)) ≤ (n + 1) C(n, w)`, where `h = Real.binEntropy` is the binary entropy in nats.
The weight `C(n, w) p ^ w (1 - p) ^ (n - w)` with `p = w / n` is the largest of the `n + 1` terms of
the binomial expansion of `(p + (1 - p)) ^ n = 1`, and `p ^ w (1 - p) ^ (n - w) = exp (-n h(p))`. -/
theorem exp_mul_binEntropy_le_succ_mul_choose {n w : ℕ} (hw : w ≤ n) :
    exp (n * binEntropy (w / n)) ≤ (n + 1) * n.choose w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · simp only [CharP.cast_eq_zero, zero_div, binEntropy_zero, mul_zero, exp_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  rcases hw.eq_or_lt with rfl | hwn
  · have : (w : ℝ) ≠ 0 := by positivity
    simp only [div_self this, binEntropy_one, mul_zero, exp_zero, Nat.choose_self, Nat.cast_one,
      mul_one]
    linarith [(w.cast_nonneg : (0 : ℝ) ≤ w)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hw0.trans hwn
  set p : ℝ := w / n with hp
  have hnp : (n : ℝ) * p = w := by rw [hp]; field_simp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one hn']; exact_mod_cast hwn
  have hmode : 1 ≤ (n + 1) * ((n.choose w : ℝ) * p ^ w * (1 - p) ^ (n - w)) := by
    calc (1 : ℝ) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) :=
          (sum_choose_mul_pow_eq_one n p).symm
      _ ≤ ∑ _k ∈ range (n + 1), (n.choose w : ℝ) * p ^ w * (1 - p) ^ (n - w) :=
          sum_le_sum fun k hk => choose_mul_pow_le_mode hw hnp hp0.le hp1.le
            (Nat.lt_succ_iff.mp (mem_range.mp hk))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hent : p ^ w * (1 - p) ^ (n - w) = exp (-(n * binEntropy p)) := by
    have h1p : 0 < 1 - p := by linarith
    have hnw : (n : ℝ) * (1 - p) = ((n - w : ℕ) : ℝ) := by
      rw [Nat.cast_sub hw]
      linarith
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
    have hsum : -((n : ℝ) * (-p * log p + -(1 - p) * log (1 - p))) =
        (w : ℝ) * log p + ((n - w : ℕ) : ℝ) * log (1 - p) := by
      linear_combination log p * hnp + log (1 - p) * hnw
    rw [hsum]
    real_log
  have hch : 0 < n.choose w := Nat.choose_pos hw
  real_log [hmode, hent]

/-- **A simple upper bound on the binary entropy**: `h(y) ≤ y log (e / y)` for `0 < y < 1`, because
`-(1 - y) log (1 - y) ≤ y`. -/
theorem binEntropy_le_mul_log_exp_one_div {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    binEntropy y ≤ y * log (exp 1 / y) := by
  have h1y : 0 < 1 - y := by linarith
  have hl := one_sub_inv_le_log_of_pos h1y
  have e : (1 - y) * (1 - (1 - y)⁻¹) = -y := by rw [mul_sub, mul_inv_cancel₀ h1y.ne']; ring
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog,
    log_div (exp_pos 1).ne' h0.ne', log_exp]
  nlinarith [mul_le_mul_of_nonneg_left hl h1y.le]

/-- **The `q`-ary entropy lower bound on a single weighted binomial coefficient**: for `q ≥ 2` and
`e ≤ n`, `exp (n * H_q(e / n)) ≤ (n + 1) * (C(n, e) * (q - 1) ^ e)`, where
`H_q = Real.qaryEntropy q` is the `q`-ary entropy in nats. Combines
`Cslib.exp_mul_binEntropy_le_succ_mul_choose` with `H_q(p) = h(p) + p * log (q - 1)`. -/
theorem exp_mul_qaryEntropy_le_succ_mul_choose_mul_pow {q n e : ℕ}
    (hq : 2 ≤ q) (hen : e ≤ n) :
    exp (n * qaryEntropy q ((e : ℝ) / n)) ≤
      (n + 1 : ℝ) * ((n.choose e : ℝ) * ((q : ℝ) - 1) ^ e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · obtain rfl : e = 0 := by omega
    simp
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by cast_linarith
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hch : 0 < n.choose e := Nat.choose_pos hen
  have hbin := exp_mul_binEntropy_le_succ_mul_choose hen
  rw [qaryEntropy_eq q (by positivity) ((div_le_one hnR).2 (by exact_mod_cast hen))]
  real_log [hbin]

/-- **Upper bound on the `q`-ary entropy**: for `q ≥ 2` and `0 ≤ p ≤ 1`,
`H_q(p) ≤ log q` (in nats), via Gibbs' inequality `log x ≤ x - 1`. -/
theorem qaryEntropy_le_log {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    qaryEntropy q p ≤ log q := by
  have hq0 : (0 : ℝ) < q := by cast_linarith
  have hq1 : (0 : ℝ) < q - 1 := by cast_linarith
  rcases hp0.eq_or_lt with rfl | hp0'
  · simp [log_nonneg (by cast_linarith : (1 : ℝ) ≤ q)]
  rcases hp1.eq_or_lt with rfl | hp1'
  · rw [qaryEntropy_one, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    exact log_le_log hq1 (by linarith)
  have h1p : 0 < 1 - p := sub_pos.2 hp1'
  have hl1 : log (((q : ℝ) - 1) / (q * p)) ≤ ((q : ℝ) - 1) / (q * p) - 1 :=
    log_le_sub_one_of_pos (by positivity)
  have hl2 : log (1 / (q * (1 - p))) ≤ 1 / (q * (1 - p)) - 1 :=
    log_le_sub_one_of_pos (by positivity)
  have hcomb : p * log (((q : ℝ) - 1) / (q * p)) +
      (1 - p) * log (1 / (q * (1 - p))) ≤ 0 := by
    have hmul1 := mul_le_mul_of_nonneg_left hl1 hp0'.le
    have hmul2 := mul_le_mul_of_nonneg_left hl2 h1p.le
    have hsum : p * (((q : ℝ) - 1) / (q * p) - 1) + (1 - p) * (1 / (q * (1 - p)) - 1) = 0 := by
      field_simp [hp0'.ne', h1p.ne', hq0.ne']
      ring
    linarith
  rw [qaryEntropy_eq q hp0 hp1, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  real_log [hcomb]

end Cslib
