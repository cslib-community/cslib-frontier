/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CslibFrontier.Foundations.Probability.BernsteinPi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration on a fixed subset of independent draws

The same reference size `x` and upper bound `a` on the mean can be used at two
different prefix lengths, even when the quantity being estimated has mean zero.

## Main results

* `ProbabilityTheory.measure_abs_sum_sub_le_of_bounded` bounds both tails at scale
  `η * x * a` on any fixed set of at most `2 * x` coordinates.
-/

public section

open MeasureTheory Real Finset

namespace ProbabilityTheory

private lemma bernstein_exponent {m a x η : ℝ} (hm : 0 ≤ m) (hs : m ≤ 2 * x)
    (ha : 0 < a) (hx : 0 < x) (he : 0 < η) (he1 : η ≤ 1) :
    -(η * x * a) ^ 2 / (2 * (m * a + 1 * (η * x * a) / 3)) ≤ -(η ^ 2 * x * a / 5) := by
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  calc
    _ ≤ η ^ 2 * x * a / 5 * (5 * x * a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hs ha.le,
        mul_le_mul_of_nonneg_right he1 (mul_pos hx ha).le]
    _ = _ := by ring

/-- Two-sided Bernstein bound for a sum over a fixed set of independent coordinates.
The bound uses only an upper bound `a` for the mean of a single observation. -/
theorem measure_abs_sum_sub_le_of_bounded {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
    (s : Finset (Fin N)) (f : Ω → ℝ) {p a x η : ℝ}
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) (hp : ∫ z, f z ∂μ = p) (hpa : p ≤ a)
    (ha : 0 < a) (hx : 0 < x) (hs : (s.card : ℝ) ≤ 2 * x) (he : 0 < η) (he1 : η ≤ 1) :
    (Measure.pi (fun _ : Fin N => μ)).real
      {ω | η * x * a ≤ |(∑ i ∈ s, f (ω i)) - s.card * p|} ≤ 2 * exp (-(η ^ 2 * x * a / 5)) := by
  have hp0 : 0 ≤ p := hp ▸ integral_nonneg fun z => (hf z).1
  have hp1 : p ≤ 1 := by
    simpa [hp] using integral_mono (μ := μ) (f := f) (g := fun _ => (1 : ℝ))
      Integrable.of_finite Integrable.of_finite (fun z => (hf z).2)
  have hvar : ∫ z, (f z - p) ^ 2 ∂μ ≤ a := by
    have hm := (measurable_of_countable f).aemeasurable (μ := μ)
    have h := variance_le_sub_mul_sub (Filter.Eventually.of_forall hf) hm
    rw [variance_eq_integral hm, hp] at h
    exact h.trans (by nlinarith [sq_nonneg p])
  let tail (d : ℝ) := {ω : Fin N → Ω | η * x * a ≤ d * ((∑ i ∈ s, f (ω i)) - s.card * p)}
  have bound (d : ℝ) (hd : |d| = 1) :
      (Measure.pi (fun _ : Fin N => μ)).real (tail d) ≤ exp (-(η ^ 2 * x * a / 5)) := by
    let Y (i : Fin N) (z : Ω) := if i ∈ s then d * (f z - p) else 0
    have hmean (i : Fin N) : ∫ z, Y i z ∂μ ≤ 0 := by
      by_cases hi : i ∈ s
      · simp [Y, hi, integral_const_mul,
          integral_sub (Integrable.of_finite (f := f)) (integrable_const p), hp]
      · simp [Y, hi]
    have hupper (i : Fin N) (z : Ω) : Y i z ≤ 1 := by
      dsimp only [Y]
      split
      · apply (le_abs_self _).trans
        rw [abs_mul, hd, one_mul, abs_le]
        constructor <;> linarith [(hf z).1, (hf z).2]
      · exact zero_le_one
    have hsq (i : Fin N) : ∫ z, Y i z ^ 2 ∂μ ≤ if i ∈ s then a else 0 := by
      have hd2 : d ^ 2 = 1 := by rw [← sq_abs, hd, one_pow]
      by_cases hi : i ∈ s
      · simpa [Y, hi, mul_pow, hd2] using hvar
      · simp [Y, hi]
    have h := measure_sum_ge_le_bernstein_pi (μ := fun _ : Fin N => μ)
      (Y := fun i ω => Y i (ω i)) (s2 := fun i => if i ∈ s then a else 0)
      zero_le_one (fun i => by split <;> positivity) (show 0 ≤ η * x * a by positivity)
      (fun i => (measurable_of_countable (Y i)).comp (measurable_pi_apply i))
      (fun _ _ hij _ _ => by simp [Function.update_of_ne hij.ne])
      (fun _ _ => Integrable.of_finite) (fun _ _ => Integrable.of_finite)
      (fun i _ => by simpa using hmean i) (fun i ω => hupper i (ω i))
      (fun i _ => by simpa using hsq i)
    simp only [Y, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum,
      sum_sub_distrib, sum_const, nsmul_eq_mul] at h
    exact h.trans (exp_le_exp.mpr (bernstein_exponent (by positivity) hs ha hx he he1))
  rw [two_mul]
  have hsub : {ω : Fin N → Ω | η * x * a ≤ |(∑ i ∈ s, f (ω i)) - s.card * p|} ⊆
      tail 1 ∪ tail (-1) := by
    intro ω
    simp [tail, abs_eq_max_neg, le_max_iff]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (bound 1 abs_one) (bound (-1) (by simp))))

end ProbabilityTheory
