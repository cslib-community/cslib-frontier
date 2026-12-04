/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Conductance
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bottleneck-ratio and distinguishing-statistic mixing lower bounds

This module proves lower bounds on total-variation distance and Markov-chain mixing time from
[LevinPeres2017], Chapter 7:

1. **Bottleneck-ratio (conductance) lower bound** (Section 7.2, Theorem 7.4, printed p. 90 /
   PDF p. 106): for any finite Markov chain `P` with stationary distribution `π` (with no
   reversibility or strict-positivity requirement), the `t`-step ergodic cut flow satisfies
   `Q_{P^t}(A, Aᶜ) ≤ t · Q_P(A, Aᶜ)` (`IsStationary.edgeFlow_pow_compl_le`). Averaging over
   `A` with `0 < π(A) ≤ 1 / 2` yields `1 / 2 - t · Φ_* ≤ d(t)` whenever `π.support.Nontrivial`
   (`IsStationary.half_sub_mul_conductance_le_distToStationary`), so `(1 / 2 - ε) / Φ_* ≤ t`
   for `0 < Φ_*` and `t_mix(ε) ≤ t` (`IsStationary.div_conductance_le_mixingTime`), giving
   `1 / (4 Φ_*) ≤ t_mix(1 / 4)` (`IsStationary.one_div_four_mul_conductance_le_mixingTime`),
   and `t_mix(ε) = ⊤` for `ε < 1 / 2` when `Φ_* = 0`
   (`IsStationary.mixingTime_eq_top_of_conductance_eq_zero`).

2. **Distinguishing-statistic lower bounds** (Section 7.3.1, Propositions 7.9 and 7.12, printed
   pp. 93–94 / PDF pp. 109–110): for distributions `μ, ν` on a finite type and a real statistic
   `f`, Cauchy–Schwarz yields
   `(1 - dist μ ν) (E_μ[f] - E_ν[f])² ≤ 2 (Var_μ(f) + Var_ν(f)) · dist μ ν`
   (`Cslib.Probability.PMF.one_sub_dist_mul_sq_sub_expect_le`), implying both
   `1 - 4 / (4 + r²) ≤ dist μ ν` (`Cslib.Probability.PMF.one_sub_four_div_four_add_sq_le_dist`,
   Proposition 7.12) and `1 - 8 / r² ≤ dist μ ν`
   (`Cslib.Probability.PMF.one_sub_eight_div_sq_le_dist`, Proposition 7.9). Combining Proposition
   7.12 with `Cslib.Probability.PMF.dist_map_le` ([LevinPeres2017], Lemma 7.10, printed p. 93 /
   PDF p. 109) gives a projected distinguishing-statistic lower bound on `distToStationary`
   (Remark 7.11, `one_sub_four_div_four_add_sq_le_distToStationary_of_map`).

## Main results

* `Cslib.Probability.MarkovChain.IsStationary.edgeFlow_pow_compl_le`
* `Cslib.Probability.MarkovChain.IsStationary.half_sub_mul_conductance_le_distToStationary`
* `Cslib.Probability.MarkovChain.IsStationary.div_conductance_le_mixingTime`
* `Cslib.Probability.MarkovChain.IsStationary.one_div_four_mul_conductance_le_mixingTime`
* `Cslib.Probability.MarkovChain.IsStationary.mixingTime_eq_top_of_conductance_eq_zero`
* `Cslib.Probability.PMF.one_sub_dist_mul_sq_sub_expect_le`
* `Cslib.Probability.PMF.one_sub_four_div_four_add_sq_le_dist`
* `Cslib.Probability.PMF.one_sub_eight_div_sq_le_dist`
* `Cslib.Probability.MarkovChain.one_sub_four_div_four_add_sq_le_distToStationary_of_map`

## References

* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*][LevinPeres2017], 2nd ed.,
  Sections 7.2 (Theorem 7.4, printed p. 90 / PDF p. 106) and 7.3.1 (Proposition 7.9, Lemma 7.10,
  Remark 7.11, and Proposition 7.12, printed pp. 93–94 / PDF pp. 109–110).
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace Cslib.Probability.PMF

open Finset

private theorem sum_mul_sub_sq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (c : ℝ) :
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
  let u : α → ℝ := fun a =>
    |(μ a).toReal - (ν a).toReal| / Real.sqrt ((μ a).toReal + (ν a).toReal)
  let v : α → ℝ := fun a => Real.sqrt ((μ a).toReal + (ν a).toReal) * |f a - c|
  have hdiff : m₁ - m₂ = ∑ a, ((μ a).toReal - (ν a).toReal) * (f a - c) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, sub_self, sub_zero,
      m₁, m₂]
  have huv (a : α) : |((μ a).toReal - (ν a).toReal) * (f a - c)| = u a * v a := by
    have ha0 : 0 ≤ (μ a).toReal := ENNReal.toReal_nonneg
    have hb0 : 0 ≤ (ν a).toReal := ENNReal.toReal_nonneg
    rw [abs_mul]
    by_cases h0 : (μ a).toReal + (ν a).toReal = 0
    · simp [u, v, show (μ a).toReal = 0 by linarith, show (ν a).toReal = 0 by linarith]
    · have hsq : Real.sqrt ((μ a).toReal + (ν a).toReal) ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (by linarith) (Ne.symm h0))).ne'
      simp only [u, v]
      field_simp [hsq]
  have hu2 (a : α) : u a ^ 2 ≤ |(μ a).toReal - (ν a).toReal| := by
    have ha0 : 0 ≤ (μ a).toReal := ENNReal.toReal_nonneg
    have hb0 : 0 ≤ (ν a).toReal := ENNReal.toReal_nonneg
    by_cases h0 : (μ a).toReal + (ν a).toReal = 0
    · simp [u, h0]
    · have hpos : 0 < (μ a).toReal + (ν a).toReal := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      have habs : |(μ a).toReal - (ν a).toReal| ≤ (μ a).toReal + (ν a).toReal :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      dsimp only [u]
      rw [div_pow, sq_abs, Real.sq_sqrt hpos.le, div_le_iff₀ hpos, ← sq_abs]
      nlinarith [abs_nonneg ((μ a).toReal - (ν a).toReal)]
  have hv2 (a : α) : v a ^ 2 = ((μ a).toReal + (ν a).toReal) * (f a - c) ^ 2 := by
    dsimp only [v]
    rw [mul_pow, Real.sq_sqrt (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), sq_abs]
  have hsq_le : (m₁ - m₂) ^ 2 ≤ (∑ a, u a * v a) ^ 2 := by
    have h1 : |m₁ - m₂| ≤ ∑ a, u a * v a := by
      rw [hdiff]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ => huv a)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hu_sum : ∑ a, u a ^ 2 ≤ 2 * dist μ ν := by
    calc ∑ a, u a ^ 2 ≤ ∑ a, |(μ a).toReal - (ν a).toReal| := Finset.sum_le_sum fun a _ => hu2 a
      _ = 2 * dist μ ν := by rw [dist_eq]; ring
  have hv_sum : ∑ a, v a ^ 2 =
      (∑ a, (μ a).toReal * (f a - m₁) ^ 2) + (∑ a, (ν a).toReal * (f a - m₂) ^ 2) +
        (m₁ - m₂) ^ 2 / 2 := by
    simp_rw [hv2, add_mul, sum_add_distrib]
    rw [sum_mul_sub_sq μ f c, sum_mul_sub_sq ν f c]
    dsimp only [m₁, m₂, c]
    ring
  have hbound := hsq_le.trans ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v).trans
    (mul_le_mul_of_nonneg_right hu_sum (sum_nonneg fun a _ => sq_nonneg (v a))))
  rw [hv_sum] at hbound
  linarith

/-- **Sharpened distinguishing-statistic bound** ([LevinPeres2017], Section 7.3.1,
Proposition 7.12, printed p. 94 / PDF p. 110): if the mean separation under `μ` and `ν` is at least
`r σ` with `0 < σ`, `0 ≤ r`, and `(Var_μ(f) + Var_ν(f)) / 2 ≤ σ²`, then
`‖μ - ν‖_TV ≥ 1 - 4 / (4 + r²)`. -/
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

/-- **Distinguishing-statistic total-variation lower bound** ([LevinPeres2017], Section 7.3.1,
Proposition 7.9, printed p. 93 / PDF p. 109): if `Var_μ(f), Var_ν(f) ≤ σ²` (`0 < σ`) and
`|E_μ[f] - E_ν[f]| ≥ r σ` (`0 < r`), then `‖μ - ν‖_TV ≥ 1 - 8 / r²`. -/
theorem one_sub_eight_div_sq_le_dist {α : Type*} [Fintype α] (μ ν : PMF α) (f : α → ℝ)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hvarμ : ∑ a, (μ a).toReal * (f a - ∑ b, (μ b).toReal * f b) ^ 2 ≤ σ ^ 2)
    (hvarν : ∑ a, (ν a).toReal * (f a - ∑ b, (ν b).toReal * f b) ^ 2 ≤ σ ^ 2)
    (hsep : r * σ ≤ |(∑ a, (μ a).toReal * f a) - ∑ a, (ν a).toReal * f a|) :
    1 - 8 / r ^ 2 ≤ dist μ ν := by
  have h712 := one_sub_four_div_four_add_sq_le_dist μ ν f hσ hr.le (by linarith) hsep
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have h4r : 0 < 4 + r ^ 2 := by positivity
  have hcomp : 4 / (4 + r ^ 2) ≤ 8 / r ^ 2 := by
    rw [div_le_div_iff₀ h4r hr2]
    nlinarith
  linarith

end Cslib.Probability.PMF

namespace Cslib.Probability.MarkovChain

open Finset Cslib.Probability.PMF

variable {S : Type*} [Fintype S]

/-- For a stationary Markov chain `(P, π)`, the `t`-step ergodic flow across any cut `A` is at
most `t` times the one-step cut flow `Q_P(A, Aᶜ)`. No reversibility is needed. -/
theorem IsStationary.edgeFlow_pow_compl_le [DecidableEq S] {P : MarkovChain S} {π : PMF S}
    (hπ : P.IsStationary π) (A : Finset S) (t : ℕ) :
    (P ^ t).edgeFlow π A Aᶜ ≤ (t : ℝ) * P.edgeFlow π A Aᶜ := by
  induction t with
  | zero =>
    have hzero : (P ^ 0).edgeFlow π A Aᶜ = 0 := by
      rw [edgeFlow_eq_sum]
      refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
      have hne : x ≠ y := fun h => (mem_compl.mp hy) (h ▸ hx)
      rw [pow_zero, one_apply, PMF.pure_apply_of_ne x y hne.symm, ENNReal.toReal_zero, mul_zero]
    rw [hzero, Nat.cast_zero, zero_mul]
  | succ t ih =>
    have hstep : (P ^ (t + 1)).edgeFlow π A Aᶜ =
        (∑ x ∈ A, ∑ y ∈ Aᶜ, (π x).toReal *
          ∑ z ∈ A, ((P ^ t) x z).toReal * (P z y).toReal) +
        (∑ x ∈ A, ∑ y ∈ Aᶜ, (π x).toReal *
          ∑ z ∈ Aᶜ, ((P ^ t) x z).toReal * (P z y).toReal) := by
      rw [edgeFlow_eq_sum]
      simp_rw [pow_succ_apply, bind_apply_toReal, ← sum_add_sum_compl A, mul_add, sum_add_distrib]
    have hA : ∑ x ∈ A, ∑ y ∈ Aᶜ, (π x).toReal * ∑ z ∈ A, ((P ^ t) x z).toReal * (P z y).toReal ≤
        P.edgeFlow π A Aᶜ := by
      calc ∑ x ∈ A, ∑ y ∈ Aᶜ, (π x).toReal * ∑ z ∈ A, ((P ^ t) x z).toReal * (P z y).toReal
          = ∑ z ∈ A, ∑ y ∈ Aᶜ, (∑ x ∈ A, (π x).toReal * ((P ^ t) x z).toReal) * (P z y).toReal := by
            simp_rw [mul_sum, sum_comm (s := A) (t := Aᶜ), sum_mul]
            refine sum_congr rfl fun y _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
        _ ≤ ∑ z ∈ A, ∑ y ∈ Aᶜ, (π z).toReal * (P z y).toReal := by
            refine sum_le_sum fun z _ => sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
            calc ∑ x ∈ A, (π x).toReal * ((P ^ t) x z).toReal
                ≤ ∑ x : S, (π x).toReal * ((P ^ t) x z).toReal :=
                  sum_le_univ_sum_of_nonneg fun x =>
                    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
              _ = (π z).toReal := by
                  rw [← bind_apply_toReal π (P ^ t) z, hπ.bind_pow t]
        _ = P.edgeFlow π A Aᶜ := (edgeFlow_eq_sum P π A Aᶜ).symm
    have hAc : ∑ x ∈ A, ∑ y ∈ Aᶜ, (π x).toReal * ∑ z ∈ Aᶜ, ((P ^ t) x z).toReal * (P z y).toReal ≤
        (P ^ t).edgeFlow π A Aᶜ := by
      calc ∑ x ∈ A, ∑ y ∈ Aᶜ, (π x).toReal * ∑ z ∈ Aᶜ, ((P ^ t) x z).toReal * (P z y).toReal
          = ∑ x ∈ A, ∑ z ∈ Aᶜ, (π x).toReal * ((P ^ t) x z).toReal *
              ∑ y ∈ Aᶜ, (P z y).toReal := by
            refine sum_congr rfl fun x _ => ?_
            simp_rw [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun z _ => by simp only [← mul_sum, mul_assoc]
        _ ≤ ∑ x ∈ A, ∑ z ∈ Aᶜ, (π x).toReal * ((P ^ t) x z).toReal := by
            refine sum_le_sum fun x _ => sum_le_sum fun z _ =>
              mul_le_of_le_one_right
                (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
            exact (sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans_eq
              (sum_toReal (P z))
        _ = (P ^ t).edgeFlow π A Aᶜ := (edgeFlow_eq_sum (P ^ t) π A Aᶜ).symm
    calc (P ^ (t + 1)).edgeFlow π A Aᶜ
        ≤ P.edgeFlow π A Aᶜ + (P ^ t).edgeFlow π A Aᶜ := hstep ▸ add_le_add hA hAc
      _ ≤ P.edgeFlow π A Aᶜ + (t : ℝ) * P.edgeFlow π A Aᶜ := add_le_add le_rfl ih
      _ = ((t + 1 : ℕ) : ℝ) * P.edgeFlow π A Aᶜ := by push_cast; ring

private theorem half_sub_mul_div_le_distToStationary [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hπ : P.IsStationary π) {A : Finset S}
    (hpos : 0 < ∑ x ∈ A, (π x).toReal) (hle : ∑ x ∈ A, (π x).toReal ≤ 1 / 2) (t : ℕ) :
    1 / 2 - (t : ℝ) * (P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal) ≤ P.distToStationary π t := by
  let q : S → ℝ := fun x => (((P ^ t) x).toOuterMeasure ((Aᶜ : Finset S) : Set S)).toReal
  have hAne : A.Nonempty := by
    by_contra hemp
    simp only [not_nonempty_iff_eq_empty.mp hemp, sum_empty, lt_self_iff_false] at hpos
  obtain ⟨x₀, _, hx₀min⟩ := A.exists_min_image q hAne
  have hq_eq (x : S) : q x = ∑ y ∈ Aᶜ, ((P ^ t) x y).toReal := by
    simp only [q, toOuterMeasure_apply_toReal, mem_coe, sum_ite_mem, univ_inter]
  have hflow : (∑ x ∈ A, (π x).toReal) * q x₀ ≤ (t : ℝ) * P.edgeFlow π A Aᶜ := by
    calc (∑ x ∈ A, (π x).toReal) * q x₀
        = ∑ x ∈ A, (π x).toReal * q x₀ := Finset.sum_mul A _ (q x₀)
      _ ≤ ∑ x ∈ A, (π x).toReal * q x :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hx₀min x hx) ENNReal.toReal_nonneg
      _ = (P ^ t).edgeFlow π A Aᶜ := by
          simp_rw [hq_eq, mul_sum]
          rw [edgeFlow_eq_sum]
      _ ≤ (t : ℝ) * P.edgeFlow π A Aᶜ := hπ.edgeFlow_pow_compl_le A t
  have hq_le : q x₀ ≤ (t : ℝ) * (P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal) := by
    rw [← mul_div_assoc, le_div_iff₀ hpos, mul_comm]
    exact hflow
  have hπc : (π.toOuterMeasure ((Aᶜ : Finset S) : Set S)).toReal = 1 - ∑ x ∈ A, (π x).toReal := by
    have h1 := sum_add_sum_compl A fun x => (π x).toReal
    rw [sum_toReal] at h1
    simp only [toOuterMeasure_apply_toReal, mem_coe, sum_ite_mem, univ_inter]
    linarith
  have hev := abs_toOuterMeasure_toReal_sub_le_dist π ((P ^ t) x₀) ((Aᶜ : Finset S) : Set S)
  rw [dist_comm] at hev
  have hsub : (π.toOuterMeasure ((Aᶜ : Finset S) : Set S)).toReal - q x₀ ≤
      P.distToStationary π t :=
    (le_abs_self _).trans (hev.trans (P.dist_le_distToStationary π t x₀))
  rw [hπc] at hsub
  linarith

/-- **Bottleneck distance lower bound** ([LevinPeres2017], Section 7.2, Theorem 7.4, printed p. 90 /
PDF p. 106): for any finite stationary chain with `π.support.Nontrivial`,
`1 / 2 - t · Φ_* ≤ d(t)`. -/
theorem IsStationary.half_sub_mul_conductance_le_distToStationary [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hπ : P.IsStationary π)
    (hsupp : π.support.Nontrivial) (t : ℕ) :
    1 / 2 - (t : ℝ) * P.conductance π ≤ P.distToStationary π t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · obtain ⟨a, -, b, -, hab⟩ := hsupp
    have hdisj : Disjoint (PMF.pure a).support (PMF.pure b).support := by
      simp [hab]
    have h1 : (1 : ℝ) ≤ 2 * P.distToStationary π 0 := by
      calc (1 : ℝ) = dist ((P ^ 0) a) ((P ^ 0) b) := by
            rw [pow_zero, one_apply, one_apply, dist_eq_one_of_disjoint_support hdisj]
        _ ≤ dist ((P ^ 0) a) π + dist ((P ^ 0) b) π := dist_triangle_right _ _ π
        _ ≤ 2 * P.distToStationary π 0 := by
            linarith [P.dist_le_distToStationary π 0 a, P.dist_le_distToStationary π 0 b]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    linarith
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hcond : (1 / 2 - P.distToStationary π t) / (t : ℝ) ≤ P.conductance π := by
      rw [P.le_conductance_iff hsupp]
      intro A hpos hle
      have hcut := half_sub_mul_div_le_distToStationary hπ hpos hle t
      have hdiv : (1 / 2 - P.distToStationary π t) / (t : ℝ) ≤
          P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal := by
        rw [div_le_iff₀ ht_pos, mul_comm]
        linarith
      rwa [le_div_iff₀ hpos] at hdiv
    rw [div_le_iff₀ ht_pos] at hcond
    linarith

/-- **General-`ε` bottleneck-ratio lower bound on mixing time** ([LevinPeres2017], Section 7.2,
Theorem 7.4, printed p. 90 / PDF p. 106): if `0 < Φ_*` and `t_mix(ε) ≤ t`, then
`(1 / 2 - ε) / Φ_* ≤ t`. -/
theorem IsStationary.div_conductance_le_mixingTime [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hπ : P.IsStationary π)
    (hΦ : 0 < P.conductance π) (ε : ℝ) {t : ℕ} (ht : P.mixingTime π ε ≤ t) :
    (1 / 2 - ε) / P.conductance π ≤ t := by
  have hsupp : π.support.Nontrivial := by
    rcases π.support.subsingleton_or_nontrivial with hsub | hnt
    · exact absurd (P.conductance_eq_zero_of_support_subsingleton hsub) hΦ.ne'
    · exact hnt
  have hd : P.distToStationary π t ≤ ε := (hπ.mixingTime_le_iff ε t).mp ht
  have hlb := hπ.half_sub_mul_conductance_le_distToStationary hsupp t
  rw [div_le_iff₀ hΦ]
  linarith

/-- **Bottleneck-ratio mixing time lower bound** ([LevinPeres2017], Section 7.2, Theorem 7.4,
printed p. 90 / PDF p. 106): for any finite stationary Markov chain with positive conductance
`Φ_* > 0`, every `t` with `t_mix(1 / 4) ≤ t` satisfies `1 / (4 Φ_*) ≤ t`. -/
theorem IsStationary.one_div_four_mul_conductance_le_mixingTime [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hπ : P.IsStationary π)
    (hΦ : 0 < P.conductance π) {t : ℕ} (ht : P.mixingTime π (1 / 4) ≤ t) :
    1 / (4 * P.conductance π) ≤ t := by
  have h := hπ.div_conductance_le_mixingTime hΦ (1 / 4) ht
  rwa [show (1 / 2 - (1 / 4 : ℝ)) / P.conductance π = 1 / (4 * P.conductance π) from by
    field_simp [hΦ.ne']; norm_num] at h

/-- When `Φ_* = 0` on a stationary chain whose stationary support is nontrivial, the chain never
mixes below `1 / 2`: `t_mix(ε) = ⊤` for every `ε < 1 / 2`. -/
theorem IsStationary.mixingTime_eq_top_of_conductance_eq_zero [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hπ : P.IsStationary π)
    (hsupp : π.support.Nontrivial) (hΦ : P.conductance π = 0)
    {ε : ℝ} (hε : ε < 1 / 2) :
    P.mixingTime π ε = ⊤ := by
  rw [P.mixingTime_eq_top_iff ε]
  intro t
  have h := hπ.half_sub_mul_conductance_le_distToStationary hsupp t
  rw [hΦ, mul_zero, sub_zero] at h
  linarith

/-- **Projected distinguishing-statistic mixing lower bound** ([LevinPeres2017], Section 7.3.1,
Lemma 7.10, Remark 7.11, and Proposition 7.12, printed pp. 93–94 / PDF pp. 109–110): combining
the data-processing inequality `Cslib.Probability.PMF.dist_map_le` with Proposition 7.12
lower-bounds `d(t)` from the mean and variance of a statistic `f` on a projection `g`. -/
theorem one_sub_four_div_four_add_sq_le_distToStationary_of_map
    {β : Type*} [Fintype β] (P : MarkovChain S) (π : PMF S) (t : ℕ) (x : S)
    (g : S → β) (f : β → ℝ) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hvar : (∑ b, (((P ^ t) x).map g b).toReal *
          (f b - ∑ c, (((P ^ t) x).map g c).toReal * f c) ^ 2 +
        ∑ b, (π.map g b).toReal *
          (f b - ∑ c, (π.map g c).toReal * f c) ^ 2) / 2 ≤ σ ^ 2)
    (hsep : r * σ ≤ |(∑ b, (((P ^ t) x).map g b).toReal * f b) -
        ∑ b, (π.map g b).toReal * f b|) :
    1 - 4 / (4 + r ^ 2) ≤ P.distToStationary π t :=
  (PMF.one_sub_four_div_four_add_sq_le_dist (((P ^ t) x).map g) (π.map g) f hσ hr hvar hsep).trans
    ((PMF.dist_map_le ((P ^ t) x) π g).trans (P.dist_le_distToStationary π t x))

end Cslib.Probability.MarkovChain
