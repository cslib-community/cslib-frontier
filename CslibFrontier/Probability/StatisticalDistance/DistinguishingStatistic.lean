/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Init
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.PMF
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinguishing-statistic total-variation lower bounds

This module proves the distinguishing-statistic lower bound on total-variation distance from
[LevinPeres2017], Chapter 7, Section 7.3 (printed pp. 93–94 / PDF pp. 109–110):

* For distributions `μ, ν` on a finite type and any real observable `f`, Cauchy–Schwarz yields
  `(1 - dist μ ν) (E_μ[f] - E_ν[f])² ≤ 2 (Var_μ(f) + Var_ν(f)) · dist μ ν`
  (`Cslib.Probability.PMF.one_sub_dist_mul_sq_sub_expect_le`).
* Under `(Var_μ(f) + Var_ν(f)) / 2 ≤ σ²` (`σ > 0`) and `r σ ≤ |E_μ[f] - E_ν[f]|` (`r ≥ 0`), this
  gives `1 - 4 / (4 + r²) ≤ dist μ ν` (`Cslib.Probability.PMF.one_sub_four_div_four_add_sq_le_dist`,
  [LevinPeres2017], Proposition 7.12*). Because `(Var_μ(f) + Var_ν(f)) / 2 ≤ max (Var_μ(f))
  (Var_ν(f))` and `1 - 8 / r² ≤ 1 - 4 / (4 + r²)` for `r > 0`, this average-variance bound
  strictly subsumes Proposition 7.9 (Section 7.3, printed p. 93 / PDF p. 109).
* For Remark 7.11 on Markov chains, combine `one_sub_four_div_four_add_sq_le_dist` with
  `Cslib.Probability.PMF.dist_map_le` ([LevinPeres2017], Section 7.3, Lemma 7.10, printed p. 93 /
  PDF p. 109) and `Cslib.Probability.MarkovChain.dist_le_distToStationary`.

## Main results

* `Cslib.Probability.PMF.sum_mul_sub_sq`: parallel-axis identity
  `E[(f - c)²] = Var(f) + (E[f] - c)²`.
* `Cslib.Probability.PMF.one_sub_dist_mul_sq_sub_expect_le`: division-free variance–total-variation
  inequality.
* `Cslib.Probability.PMF.one_sub_four_div_four_add_sq_le_dist`: sharpened distinguishing-statistic
  total-variation lower bound ([LevinPeres2017], Proposition 7.12*).

## References

* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*][LevinPeres2017], 2nd ed.,
  Section 7.3 (Proposition 7.9, Lemma 7.10, Remark 7.11, and Proposition 7.12*,
  printed pp. 93–94 / PDF pp. 109–110).
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace Cslib.Probability.PMF

open Finset

/-- Parallel-axis identity for finite distributions: the second moment of `f` about `c` equals the
variance of `f` plus `(E_p[f] - c)²`. -/
theorem sum_mul_sub_sq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (c : ℝ) :
    ∑ a, (p a).toReal * (f a - c) ^ 2 =
      ∑ a, (p a).toReal * (f a - ∑ b, (p b).toReal * f b) ^ 2 +
        ((∑ b, (p b).toReal * f b) - c) ^ 2 := by
  set m := ∑ b, (p b).toReal * f b
  have hmid : ∑ a, (p a).toReal * (2 * (m - c) * (f a - m)) = 0 := by
    simp_rw [mul_left_comm _ (2 * (m - c)), ← Finset.mul_sum, mul_sub, sum_sub_distrib, ← sum_mul,
      sum_toReal, one_mul, m, sub_self, mul_zero]
  have hexp : ∀ a, (p a).toReal * (f a - c) ^ 2 =
      (p a).toReal * (f a - m) ^ 2 + (p a).toReal * (2 * (m - c) * (f a - m)) +
        (p a).toReal * (m - c) ^ 2 := fun a => by ring
  simp_rw [hexp, sum_add_distrib, hmid, add_zero, ← sum_mul, sum_toReal, one_mul]

/-- **Variance–total-variation inequality**: for any distributions `μ, ν` on a finite type and any
observable `f`, `(1 - dist μ ν) (E_μ[f] - E_ν[f])² ≤ 2 (Var_μ(f) + Var_ν(f)) · dist μ ν`. -/
theorem one_sub_dist_mul_sq_sub_expect_le {α : Type*} [Fintype α] (μ ν : PMF α) (f : α → ℝ) :
    (1 - dist μ ν) * ((∑ a, (μ a).toReal * f a) - ∑ a, (ν a).toReal * f a) ^ 2 ≤
      2 * ((∑ a, (μ a).toReal * (f a - ∑ b, (μ b).toReal * f b) ^ 2) +
        (∑ a, (ν a).toReal * (f a - ∑ b, (ν b).toReal * f b) ^ 2)) * dist μ ν := by
  set m₁ := ∑ a, (μ a).toReal * f a
  set m₂ := ∑ a, (ν a).toReal * f a
  set c := (m₁ + m₂) / 2
  have hdiff : m₁ - m₂ = ∑ a, ((μ a).toReal - (ν a).toReal) * (f a - c) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, sub_self, sub_zero,
      m₁, m₂]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (r := fun a => ((μ a).toReal - (ν a).toReal) * (f a - c))
    (f := fun a => |(μ a).toReal - (ν a).toReal|)
    (g := fun a => ((μ a).toReal + (ν a).toReal) * (f a - c) ^ 2)
    (fun a _ => abs_nonneg _)
    (fun a _ => mul_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sq_nonneg _))
    (fun a _ => by
      have ha : 0 ≤ (μ a).toReal := ENNReal.toReal_nonneg
      have hb : 0 ≤ (ν a).toReal := ENNReal.toReal_nonneg
      have habs : |(μ a).toReal - (ν a).toReal| ≤ (μ a).toReal + (ν a).toReal :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      rw [mul_pow, ← sq_abs ((μ a).toReal - (ν a).toReal), sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right habs (sq_nonneg _)) (abs_nonneg _))
  have hdist : ∑ a, |(μ a).toReal - (ν a).toReal| = 2 * dist μ ν := by
    rw [dist_eq]; ring
  have hvar : ∑ a, ((μ a).toReal + (ν a).toReal) * (f a - c) ^ 2 =
      (∑ a, (μ a).toReal * (f a - m₁) ^ 2) + (∑ a, (ν a).toReal * (f a - m₂) ^ 2) +
        (m₁ - m₂) ^ 2 / 2 := by
    simp_rw [add_mul, sum_add_distrib]
    rw [sum_mul_sub_sq μ f c, sum_mul_sub_sq ν f c]
    dsimp only [m₁, m₂, c]
    ring
  rw [← hdiff, hdist, hvar] at hcs
  linarith

/-- **Sharpened distinguishing-statistic bound** ([LevinPeres2017], Section 7.3, Proposition 7.12*,
printed p. 94 / PDF p. 110): if `r σ ≤ |E_μ[f] - E_ν[f]|` with `0 < σ`, `0 ≤ r`, and
`(Var_μ(f) + Var_ν(f)) / 2 ≤ σ²`, then `1 - 4 / (4 + r²) ≤ dist μ ν`.

Because `(Var_μ(f) + Var_ν(f)) / 2 ≤ max (Var_μ(f)) (Var_ν(f))` and
`1 - 8 / r² ≤ 1 - 4 / (4 + r²)` for `r > 0`, this strictly subsumes Proposition 7.9
([LevinPeres2017], Section 7.3, printed p. 93 / PDF p. 109). -/
theorem one_sub_four_div_four_add_sq_le_dist {α : Type*} [Fintype α] (μ ν : PMF α) (f : α → ℝ)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hvar : (∑ a, (μ a).toReal * (f a - ∑ b, (μ b).toReal * f b) ^ 2 +
        ∑ a, (ν a).toReal * (f a - ∑ b, (ν b).toReal * f b) ^ 2) / 2 ≤ σ ^ 2)
    (hsep : r * σ ≤ |(∑ a, (μ a).toReal * f a) - ∑ a, (ν a).toReal * f a|) :
    1 - 4 / (4 + r ^ 2) ≤ dist μ ν := by
  have h1d : 0 ≤ 1 - dist μ ν := sub_nonneg.mpr (dist_le_one μ ν)
  have hsq : r ^ 2 * σ ^ 2 ≤ ((∑ a, (μ a).toReal * f a) - ∑ a, (ν a).toReal * f a) ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg hr hσ.le) hsep 2
    simpa only [mul_pow, sq_abs] using this
  have hmain := one_sub_dist_mul_sq_sub_expect_le μ ν f
  have hscaled : σ ^ 2 * ((1 - dist μ ν) * r ^ 2) ≤ σ ^ 2 * (4 * dist μ ν) := by
    nlinarith [dist_nonneg (x := μ) (y := ν)]
  have hcancel : (1 - dist μ ν) * r ^ 2 ≤ 4 * dist μ ν :=
    le_of_mul_le_mul_left hscaled (sq_pos_of_pos hσ)
  have h4r : 0 < 4 + r ^ 2 := by positivity
  rw [show (1 : ℝ) - 4 / (4 + r ^ 2) = r ^ 2 / (4 + r ^ 2) from by field_simp; ring]
  rw [div_le_iff₀ h4r]
  linarith

end Cslib.Probability.PMF
