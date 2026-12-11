/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for Gaussian traces under a random shift)

import CslibFrontier.Probability.ShiftMixture
import Mathlib.Probability.UniformOn

/-!
# Gaussian traces under a random shift: rational instances

Eight equally likely cyclic delays of a trace of eight samples, with the two signals differing by
`Δ` in sample `j` only:
* the divergence between the shifted laws is at most `Δ² / (2 v)`, the divergence of aligned
  traces; the trace-count lower bound valid against every test has the numbers of aligned traces,
  and as a common bound it does not compare the traces actually needed in the two settings;
* for a fixed single-sample statistic, the ratio of the squared mean difference to the variance
  is at most `Δ² / (64 v)`, `1/64` of the aligned ratio `Δ² / v` (a ceiling);
* for a fixed weighting that may integrate over the eight positions, the ratio is at most
  `Δ² / (8 v)` when `v > 0` and the statistic has positive variance (the inequality is stated
  multiplied out, so it also covers the zero weighting), and the all-ones weighting attains this
  ceiling.

The second and third statements concern fixed linear statistics only. Read as trace counts, they
rest on the heuristic that such attacks need traces in inverse proportion to the ratio; they do
not bound the trace count of every test.
-/

set_option linter.privateModule false

namespace Cslib.Probability.ShiftMixtureTests

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal

/-- The uniform law on eight shifts gives each shift probability `1/8`. -/
theorem uniformOn_real_singleton (τ : Fin 8) :
    (uniformOn (Set.univ : Set (Fin 8))).real {τ} = 1 / 8 := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  simp

/-- Cyclic delays of a one-sample difference move the leak to sample `j + τ`. -/
theorem cyclic_sub {s₀ s₁ : Fin 8 → ℝ} {j : Fin 8} {Δ : ℝ}
    (hs : ∀ k, s₀ k - s₁ k = if k = j then Δ else 0) (τ k : Fin 8) :
    s₀ (k - τ) - s₁ (k - τ) = if k = j + τ then Δ else 0 := by
  simp only [hs, sub_eq_iff_eq_add]

/-- **The divergence is at most that of aligned traces**: under eight uniform cyclic delays the
divergence between the shifted laws is at most `Δ² / (2 v)`, the divergence of aligned traces. -/
example {s₀ s₁ : Fin 8 → ℝ} {j : Fin 8} {Δ : ℝ} (hs : ∀ k, s₀ k - s₁ k = if k = j then Δ else 0)
    {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianMixture (uniformOn Set.univ) (fun τ k => s₀ (k - τ)) v)
        (gaussianMixture (uniformOn Set.univ) (fun τ k => s₁ (k - τ)) v) ≤
      ENNReal.ofReal (Δ ^ 2 / (2 * v)) := by
  refine (klDiv_gaussianMixture_cyclic_le _ s₀ s₁ hv).trans_eq ?_
  simp [hs, ite_pow, ite_div]

/-- **The every-test trace-count bound has the numbers of aligned traces**: with amplitude
`1/1000 · 1/100` and noise variance at least `10⁻⁶`, advantage `1/2` on shifted traces needs at
least `10⁴` traces, the bound for aligned traces too. -/
example {N : ℕ} {s₀ s₁ : Fin N → Fin 8 → ℝ} {j : Fin 8} {Δ : Fin N → ℝ}
    (hs : ∀ i k, s₀ i k - s₁ i k = if k = j then Δ i else 0)
    (hΔ : ∀ i, |Δ i| ≤ 1 / 1000 * (1 / 100))
    {v : ℝ≥0} (hv : (1 / 10 ^ 6 : ℝ) ≤ v) {A : Set (Fin N → Fin 8 → ℝ)} (hA : MeasurableSet A)
    (hadv : (1 / 2 : ℝ) ≤
      |(Measure.pi fun i =>
          gaussianMixture (uniformOn Set.univ) (fun τ k => s₀ i (k - τ)) v).real A -
        (Measure.pi fun i =>
          gaussianMixture (uniformOn Set.univ) (fun τ k => s₁ i (k - τ)) v).real A|) :
    10000 ≤ N := by
  have hs' : ∀ i τ, ∑ k : Fin 8, (s₀ i (k - τ) - s₁ i (k - τ)) ^ 2 ≤
      (1 / 1000 * (1 / 100) : ℝ) ^ 2 := fun i τ => by
    have h : ∑ k : Fin 8, (s₀ i (k - τ) - s₁ i (k - τ)) ^ 2 = Δ i ^ 2 := by
      simp [cyclic_sub (hs i), ite_pow]
    rw [h]
    exact sq_le_sq' (abs_le.mp (hΔ i)).1 (abs_le.mp (hΔ i)).2
  have h := four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_sub _ (by norm_num) hv
    hs' hA (by norm_num) hadv
  have hN : (10000 : ℝ) ≤ N := by linarith
  exact_mod_cast hN

/-- **A `1/64` signal-to-noise ceiling for a fixed single-sample statistic**: under eight uniform
cyclic delays, the squared mean difference of sample `k` is at most `Δ² / (64 v)` times its
variance. -/
example {s₀ s₁ : Fin 8 → ℝ} {j : Fin 8} {Δ : ℝ} (hs : ∀ k, s₀ k - s₁ k = if k = j then Δ else 0)
    (v : ℝ≥0) (k : Fin 8) :
    v * (∫ x, x k ∂gaussianMixture (uniformOn Set.univ) (fun τ k => s₀ (k - τ)) v -
        ∫ x, x k ∂gaussianMixture (uniformOn Set.univ) (fun τ k => s₁ (k - τ)) v) ^ 2 ≤
      1 / 64 * Δ ^ 2 *
        Var[fun x => x k; gaussianMixture (uniformOn Set.univ) (fun τ k => s₁ (k - τ)) v] := by
  have h := mul_sq_integral_gaussianMixture_eval_sub_le (cyclic_sub hs) (add_right_injective j)
    (fun τ => (uniformOn_real_singleton τ).le) v k
  norm_num at h ⊢
  exact h

/-- **A `1/8` signal-to-noise ceiling for a fixed weighting**, which may integrate over the eight
positions: `v` times the squared mean difference of `⟨w, X⟩` is at most `Δ² / 8` times its
variance, a ratio of at most `Δ² / (8 v)` when `v > 0` and `w ≠ 0`. -/
example {s₀ s₁ : Fin 8 → ℝ} {j : Fin 8} {Δ : ℝ} (hs : ∀ k, s₀ k - s₁ k = if k = j then Δ else 0)
    (v : ℝ≥0) (w : Fin 8 → ℝ) :
    v * (∫ x, ∑ k, w k * x k ∂gaussianMixture (uniformOn Set.univ) (fun τ k => s₀ (k - τ)) v -
        ∫ x, ∑ k, w k * x k ∂gaussianMixture (uniformOn Set.univ) (fun τ k => s₁ (k - τ)) v) ^ 2 ≤
      1 / 8 * Δ ^ 2 * Var[fun x => ∑ k, w k * x k;
        gaussianMixture (uniformOn Set.univ) (fun τ k => s₁ (k - τ)) v] :=
  mul_sq_integral_gaussianMixture_linear_sub_le (cyclic_sub hs) (add_right_injective j)
    (fun τ => (uniformOn_real_singleton τ).le) v w

/-- **The all-ones weighting attains the `1/8` ceiling**: with `w = 1` on all eight samples the
mean difference is `Δ`, the full difference of aligned traces, while the variance under the
shifted-trace law is `8 v`, since the mean of the statistic is the same under every shift; so
`v Δ² = 1/8 · Δ² · 8 v`. -/
example {s₀ s₁ : Fin 8 → ℝ} {j : Fin 8} {Δ : ℝ} (hs : ∀ k, s₀ k - s₁ k = if k = j then Δ else 0)
    (v : ℝ≥0) :
    ∫ x, ∑ k, 1 * x k ∂gaussianMixture (uniformOn Set.univ) (fun τ k => s₀ (k - τ)) v -
        ∫ x, ∑ k, 1 * x k ∂gaussianMixture (uniformOn Set.univ) (fun τ k => s₁ (k - τ)) v = Δ ∧
      Var[fun x => ∑ k, 1 * x k;
        gaussianMixture (uniformOn Set.univ) (fun τ k => s₁ (k - τ)) v] = 8 * v := by
  have h (τ : Fin 8) : ∑ k, 1 * s₀ (k - τ) - ∑ k, 1 * s₁ (k - τ) = Δ := by
    rw [← Finset.sum_sub_distrib]
    simp [cyclic_sub hs]
  have hy (τ : Fin 8) : ∑ k, 1 * s₁ (k - τ) = ∑ k, s₁ k := by
    simpa using (Equiv.subRight τ).sum_comp s₁
  refine ⟨?_, ?_⟩
  · rw [integral_gaussianMixture_linear, integral_gaussianMixture_linear,
      ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, h, uniformOn_real_singleton]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [variance_gaussianMixture_linear]
    simp_rw [hy, uniformOn_real_singleton]
    simp
    ring

end Cslib.Probability.ShiftMixtureTests
