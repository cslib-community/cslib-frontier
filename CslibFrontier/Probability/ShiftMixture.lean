/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Moments.Variance
import CslibFrontier.Probability.Distinguishing
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.Divergence.Mixture
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian traces under a random shift

A trace is a vector of `d` samples. Under hypothesis `b`, a random shift `τ` is drawn from a
declared law `π` on a finite set `T`, independently of `b`; the trace is then the mean vector
`m_b τ` plus Gaussian noise of variance `v`, independent across samples. For a random delay,
`m_b τ` is the signal `s_b` delayed by `τ` samples, for instance the cyclic delay
`m_b τ k = s_b (k - τ)` on `Fin d`, which agrees with a plain delay when the signal is quiet near
the end of the window. The law of one trace is the mixture
`Cslib.Probability.gaussianMixture π m_b v = ∑ τ, π {τ} • 𝓝(m_b τ, v • 1)`. Traces are
independent, with a fresh shift each, so the law of `N` traces is a product of mixtures.

This file proves two statements about this model, which answer different questions.

**Every test: hiding cannot hurt, and it does not help.** The Kullback–Leibler divergence is
jointly convex (`Cslib.Probability.klDiv_comp_le_lintegral`), so the divergence between the two
mixtures is at most the `π`-average of the divergences between the shifted Gaussians
(`Cslib.Probability.klDiv_gaussianMixture_le`). For a cyclic delay this average is exactly the
divergence `∑ k, (s₀ k - s₁ k)² / (2 v)` of aligned traces
(`Cslib.Probability.klDiv_gaussianMixture_cyclic_le`). Consequently the advantage bound and the
trace-count lower bound of `Probability/Distinguishing` hold unchanged for shifted traces
(`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le` and
`Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_sub`). These hold
for every measurable test on the whole record, including tests that realign the traces or
integrate over time windows, and they show no gain from the shift: as far as this bound can tell,
an attacker loses nothing.

**Fixed linear statistics: the gain from hiding.** Suppose the attacker reduces each trace to a
fixed linear statistic `⟨w, X⟩ = ∑ k, w k * X k`, for example a single sample `X k`. Suppose the
mean vectors differ in one sample, by `Δ` at position `pos τ` under shift `τ`, with `pos`
injective, and every shift has probability at most `p` (`p = 1 / m` for `m` equally likely
shifts). The noise contributes `v ∑ k, w k²` to the variance of the statistic under every shift,
as for aligned traces, and the variance under the mixture is at least that
(`Cslib.Probability.mul_sum_sq_le_variance_gaussianMixture`). The mean of the statistic, however,
is averaged over the shifts:
* its difference between the hypotheses is at most `|Δ| · W · p · c`, where `|w k| ≤ W` and `c`
  counts the shifts that move the leaking sample into the support of `w`
  (`Cslib.Probability.abs_integral_gaussianMixture_linear_sub_le`);
* hence for a single sample (`c ≤ 1`, `W = 1`) the signal-to-noise ratio
  `(mean difference)² / variance` is at most `p² Δ² / v`, that is `p²` times the ratio
  `Δ² / v` of the aligned test at the leaking sample
  (`Cslib.Probability.mul_sq_integral_gaussianMixture_eval_sub_le`);
* for an arbitrary fixed weighting `w`, which may integrate over the window of possible
  positions, the ratio is at most `p Δ² / v` (by Cauchy–Schwarz,
  `Cslib.Probability.mul_sq_integral_gaussianMixture_linear_sub_le`), and window integration
  attains this order, so the factor is `p`, not `p²`, for that class.

Difference-of-means and correlation attacks on such a statistic need a number of traces
proportional to the inverse of this ratio. With `m` equally likely shifts, the estimate grows by
`m²` for single-sample statistics and by `m` for windowed ones. This is the classical effect of
misalignment on differential power analysis [MangardOswaldPopp2007] (§8.1.1, Eqs. (8.1)–(8.2),
pp. 202–203), where the correlation scales with the largest point probability (here `p`) of the
operation's position, so `16` shuffled positions cost `16² = 256` times more traces.

**The gap.** The second statement covers fixed linear statistics only and bounds a
signal-to-noise ratio, which governs the estimated trace count of those attacks; it is not a
lower bound against every test. The only bound here valid for every test, adaptive or realigning,
is the first, and it gives no gain from the shift.

## Main results

* `Cslib.Probability.gaussianMixture`: the law of one shifted trace.
* `Cslib.Probability.klDiv_gaussianMixture_le`: joint convexity for shifted Gaussian traces.
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le`,
  `Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_sub`: the
  advantage bound and trace-count lower bound for every test, unchanged by the shift.
* `Cslib.Probability.integral_gaussianMixture_linear`,
  `Cslib.Probability.mul_sum_sq_le_variance_gaussianMixture`: mean and variance of a linear
  statistic.
* `Cslib.Probability.mul_sq_integral_gaussianMixture_eval_sub_le`,
  `Cslib.Probability.mul_sq_integral_gaussianMixture_linear_sub_le`: the signal-to-noise ratio of
  fixed single-sample and fixed linear statistics.

## References

* [S. Mangard, E. Oswald, T. Popp, *Power Analysis Attacks: Revealing the Secrets of Smart
  Cards*][MangardOswaldPopp2007], §8.1.1, Eqs. (8.1)–(8.2), pp. 202–203: the effect of
  misalignment on correlation DPA. These are the book's estimates for that attack, not lower
  bounds against every test.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

variable {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] {d : ℕ}

/-- The kernel sending a shift `τ` to the law of a trace with mean `m τ` and independent Gaussian
noise of variance `v` in every sample. -/
@[expose] noncomputable def gaussianShiftKernel (m : T → Fin d → ℝ) (v : ℝ≥0) :
    Kernel T (Fin d → ℝ) :=
  Kernel.ofFunOfCountable fun τ => Measure.pi fun k => gaussianReal (m τ k) v

theorem gaussianShiftKernel_apply (m : T → Fin d → ℝ) (v : ℝ≥0) (τ : T) :
    gaussianShiftKernel m v τ = Measure.pi fun k => gaussianReal (m τ k) v :=
  rfl

instance (m : T → Fin d → ℝ) (v : ℝ≥0) : IsMarkovKernel (gaussianShiftKernel m v) :=
  ⟨fun τ => by rw [gaussianShiftKernel_apply]; infer_instance⟩

/-- **Law of a randomly shifted Gaussian trace.** The shift `τ` has law `π`, and given `τ` the
trace is `m τ` plus independent Gaussian noise of variance `v` in each of its `d` samples. -/
noncomputable def gaussianMixture (π : Measure T) (m : T → Fin d → ℝ) (v : ℝ≥0) :
    Measure (Fin d → ℝ) :=
  gaussianShiftKernel m v ∘ₘ π

instance (π : Measure T) [IsProbabilityMeasure π] (m : T → Fin d → ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianMixture π m v) := by
  unfold gaussianMixture
  infer_instance

/-- The shifted-trace law is the finite mixture `∑ τ, π {τ} • 𝓝(m τ, v • 1)`. -/
theorem gaussianMixture_eq_sum (π : Measure T) (m : T → Fin d → ℝ) (v : ℝ≥0) :
    gaussianMixture π m v = ∑ τ, π {τ} • Measure.pi fun k => gaussianReal (m τ k) v := by
  rw [gaussianMixture, Measure.comp_eq_sum_of_countable, Measure.sum_fintype]
  rfl

/-! ### Every test: joint convexity -/

/-- **Joint convexity for shifted Gaussian traces.** The divergence between the two shifted-trace
laws is at most the `π`-average of the divergences `∑ k, (m₀ τ k - m₁ τ k)² / (2 v)` between the
Gaussians for each shift. -/
theorem klDiv_gaussianMixture_le (π : Measure T) [IsProbabilityMeasure π]
    (m₀ m₁ : T → Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianMixture π m₀ v) (gaussianMixture π m₁ v) ≤
      ∑ τ, π {τ} * ENNReal.ofReal (∑ k, (m₀ τ k - m₁ τ k) ^ 2 / (2 * v)) := by
  refine (klDiv_comp_le_lintegral π _ _).trans_eq ?_
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [gaussianShiftKernel_apply, gaussianShiftKernel_apply, klDiv_pi_gaussianReal _ _ hv, mul_comm]

/-- If the mean vectors differ by at most `√a` in Euclidean norm under every shift, the
divergence between the shifted-trace laws is at most `a / (2 v)`. -/
theorem klDiv_gaussianMixture_le_of_forall (π : Measure T) [IsProbabilityMeasure π]
    {m₀ m₁ : T → Fin d → ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ}
    (hs : ∀ τ, ∑ k, (m₀ τ k - m₁ τ k) ^ 2 ≤ a) :
    klDiv (gaussianMixture π m₀ v) (gaussianMixture π m₁ v) ≤ ENNReal.ofReal (a / (2 * v)) := by
  refine (klDiv_gaussianMixture_le π m₀ m₁ hv).trans ?_
  calc ∑ τ, π {τ} * ENNReal.ofReal (∑ k, (m₀ τ k - m₁ τ k) ^ 2 / (2 * v))
      ≤ ∑ τ, π {τ} * ENNReal.ofReal (a / (2 * v)) := by
        gcongr with τ
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (hs τ) (by positivity)
    _ = ENNReal.ofReal (a / (2 * v)) := by
        rw [← Finset.sum_mul, sum_measure_singleton, Finset.coe_univ, measure_univ, one_mul]

/-- **A random cyclic delay never increases the divergence.** If the trace under shift `τ` is the
signal delayed cyclically by `τ` samples, the divergence between the shifted-trace laws is at
most `∑ k, (s₀ k - s₁ k)² / (2 v)`, the divergence between aligned traces
(`Cslib.Probability.klDiv_pi_gaussianReal`). -/
theorem klDiv_gaussianMixture_cyclic_le [NeZero d] (π : Measure (Fin d)) [IsProbabilityMeasure π]
    (s₀ s₁ : Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianMixture π (fun τ k => s₀ (k - τ)) v)
        (gaussianMixture π (fun τ k => s₁ (k - τ)) v) ≤
      ENNReal.ofReal (∑ k, (s₀ k - s₁ k) ^ 2 / (2 * v)) := by
  rw [← Finset.sum_div]
  exact klDiv_gaussianMixture_le_of_forall π hv fun τ =>
    ((Equiv.subRight τ).sum_comp fun k => (s₀ k - s₁ k) ^ 2).le

variable {N : ℕ}

/-- **Advantage bound for shifted traces.** Let `N` independent traces each be drawn from a
shifted-trace law, with a fresh shift of law `π` per trace and Gaussian noise of variance
`v ≥ σsq > 0`. If under every shift the mean vectors of trace `j` differ by at most `a` in
Euclidean norm, every measurable test on the record has advantage at most `√(N a² / (4 σsq))`.
This is the bound for aligned traces (`Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le`):
it holds against every test, including realigning ones, and shows no gain from the shift. -/
theorem abs_measureReal_pi_gaussianMixture_sub_le (π : Measure T) [IsProbabilityMeasure π]
    {m₀ m₁ : Fin N → T → Fin d → ℝ} {a σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hs : ∀ j τ, ∑ k, (m₀ j τ k - m₁ j τ k) ^ 2 ≤ a ^ 2) {A : Set (Fin N → Fin d → ℝ)}
    (hA : MeasurableSet A) :
    |(Measure.pi fun j => gaussianMixture π (m₀ j) v).real A -
        (Measure.pi fun j => gaussianMixture π (m₁ j) v).real A| ≤
      √(N * a ^ 2 / (4 * σsq)) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp only [NNReal.coe_zero] at hv
    linarith
  have hK (j : Fin N) : klDiv (gaussianMixture π (m₀ j) v) (gaussianMixture π (m₁ j) v) ≤
      ENNReal.ofReal (a ^ 2 / (2 * σsq)) :=
    (klDiv_gaussianMixture_le_of_forall π hv0 (hs j)).trans <| ENNReal.ofReal_le_ofReal <|
      div_le_div_of_nonneg_left (sq_nonneg a) (by linarith) (by linarith)
  convert abs_measureReal_pi_sub_le_of_klDiv_le hK hA using 2
  ring

/-- **Trace-count lower bound for shifted traces.** In the setting of
`abs_measureReal_pi_gaussianMixture_sub_le`, a test with advantage at least `δ ≥ 0` needs
`4 δ² σsq ≤ N a²`: the same count as for aligned traces, valid against every test. -/
theorem four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_sub (π : Measure T)
    [IsProbabilityMeasure π] {m₀ m₁ : Fin N → T → Fin d → ℝ} {a σsq : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v) (hs : ∀ j τ, ∑ k, (m₀ j τ k - m₁ j τ k) ^ 2 ≤ a ^ 2)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hadv : δ ≤ |(Measure.pi fun j => gaussianMixture π (m₀ j) v).real A -
      (Measure.pi fun j => gaussianMixture π (m₁ j) v).real A|) :
    4 * δ ^ 2 * σsq ≤ N * a ^ 2 := by
  have h := (Real.le_sqrt hδ (div_nonneg (by positivity) (by linarith))).mp
    (hadv.trans (abs_measureReal_pi_gaussianMixture_sub_le π hσ hv hs hA))
  rw [le_div_iff₀ (by linarith)] at h
  linarith

/-! ### Fixed linear statistics -/

private theorem memLp_linear_pi_gaussianReal (m : Fin d → ℝ) (v : ℝ≥0) (w : Fin d → ℝ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x : Fin d → ℝ => ∑ k, w k * x k) p
      (Measure.pi fun k => gaussianReal (m k) v) :=
  memLp_finsetSum Finset.univ fun k _ =>
    (((memLp_id_gaussianReal' p hp).const_mul (w k)).comp_measurePreserving
      (measurePreserving_eval (fun k => gaussianReal (m k) v) k) :)

/-- The **variance of a linear statistic** of a Gaussian vector with independent coordinates of
variance `v` is `v ∑ k, w k²`, whatever the mean. -/
theorem variance_linear_pi_gaussianReal (m : Fin d → ℝ) (v : ℝ≥0) (w : Fin d → ℝ) :
    Var[fun x => ∑ k, w k * x k; Measure.pi fun k => gaussianReal (m k) v] =
      v * ∑ k, w k ^ 2 := by
  have h := variance_sum_pi (X := fun k y => w k * y) (μ := fun k => gaussianReal (m k) v)
    fun k => (memLp_id_gaussianReal' 2 (by simp)).const_mul (w k)
  have hf : (∑ k, fun x : Fin d → ℝ => w k * x k) = fun x => ∑ k, w k * x k := by
    funext x
    simp only [Finset.sum_apply]
  rw [hf] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [variance_const_mul, variance_fun_id_gaussianReal, mul_comm]

/-- Mean of a linear statistic of a Gaussian vector. -/
private theorem integral_linear_pi_gaussianReal (m : Fin d → ℝ) (v : ℝ≥0) (w : Fin d → ℝ) :
    ∫ x, ∑ k, w k * x k ∂(Measure.pi fun k => gaussianReal (m k) v) = ∑ k, w k * m k := by
  have hint (k : Fin d) : Integrable (fun x : Fin d → ℝ => w k * x k)
      (Measure.pi fun k => gaussianReal (m k) v) :=
    (integrable_comp_eval (μ := fun k => gaussianReal (m k) v) (i := k) (f := fun y => y)
      (memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top))).const_mul _
  rw [integral_finsetSum _ fun k _ => hint k]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := integral_comp_eval (μ := fun k => gaussianReal (m k) v) (i := k) (f := fun y : ℝ => y)
    aestronglyMeasurable_id
  rw [integral_const_mul, h, integral_id_gaussianReal]

/-- Integrals against the shifted-trace law are `π`-averages of integrals for each shift. -/
private theorem integral_gaussianMixture {π : Measure T} [IsProbabilityMeasure π]
    {m : T → Fin d → ℝ} {v : ℝ≥0} {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ τ, Integrable f (Measure.pi fun k => gaussianReal (m τ k) v)) :
    ∫ x, f x ∂gaussianMixture π m v =
      ∑ τ, π.real {τ} * ∫ x, f x ∂(Measure.pi fun k => gaussianReal (m τ k) v) := by
  rw [gaussianMixture_eq_sum, integral_finsetSum_measure fun τ _ =>
    (hf τ).smul_measure (measure_ne_top π _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_smul_measure, smul_eq_mul, measureReal_def]

private theorem integrable_gaussianMixture {π : Measure T} {m : T → Fin d → ℝ} {v : ℝ≥0}
    [IsFiniteMeasure π] {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ τ, Integrable f (Measure.pi fun k => gaussianReal (m τ k) v)) :
    Integrable f (gaussianMixture π m v) := by
  rw [gaussianMixture_eq_sum, integrable_finsetSum_measure]
  exact fun τ _ => (hf τ).smul_measure (measure_ne_top π _)

/-- **Mean of a linear statistic of a shifted trace**: the `π`-average of its means for each
shift, `∑ τ, π {τ} ⟨w, m τ⟩`. -/
theorem integral_gaussianMixture_linear (π : Measure T) [IsProbabilityMeasure π]
    (m : T → Fin d → ℝ) (v : ℝ≥0) (w : Fin d → ℝ) :
    ∫ x, ∑ k, w k * x k ∂gaussianMixture π m v = ∑ τ, π.real {τ} * ∑ k, w k * m τ k := by
  rw [integral_gaussianMixture fun τ => memLp_one_iff_integrable.mp
    (memLp_linear_pi_gaussianReal (m τ) v w ENNReal.one_ne_top)]
  simp only [integral_linear_pi_gaussianReal]

/-- Jensen's inequality for the square over a probability vector. -/
private theorem sq_sum_mul_le_sum_mul_sq (π : Measure T) [IsProbabilityMeasure π] (y : T → ℝ) :
    (∑ τ, π.real {τ} * y τ) ^ 2 ≤ ∑ τ, π.real {τ} * y τ ^ 2 := by
  have h1 : ∑ τ, π.real {τ} = 1 := by simp
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun τ => √(π.real {τ}))
    fun τ => √(π.real {τ}) * y τ
  simp only [← mul_assoc, Real.mul_self_sqrt measureReal_nonneg, mul_pow,
    Real.sq_sqrt measureReal_nonneg, h1, one_mul] at h
  exact h

/-- **The shift only adds variance.** Under the shifted-trace law, the variance of a linear
statistic is at least `v ∑ k, w k²`, its variance under every fixed shift. -/
theorem mul_sum_sq_le_variance_gaussianMixture (π : Measure T) [IsProbabilityMeasure π]
    (m : T → Fin d → ℝ) (v : ℝ≥0) (w : Fin d → ℝ) :
    v * ∑ k, w k ^ 2 ≤ Var[fun x => ∑ k, w k * x k; gaussianMixture π m v] := by
  set f : (Fin d → ℝ) → ℝ := fun x => ∑ k, w k * x k
  have hL2 (τ : T) := memLp_linear_pi_gaussianReal (m τ) v w (p := 2) (by simp)
  have hsq (τ : T) : Integrable (f ^ 2) (Measure.pi fun k => gaussianReal (m τ k) v) :=
    (hL2 τ).integrable_sq
  have h2 (τ : T) : ∫ x, (f ^ 2) x ∂(Measure.pi fun k => gaussianReal (m τ k) v) =
      v * ∑ k, w k ^ 2 + (∑ k, w k * m τ k) ^ 2 := by
    have := variance_eq_sub (hL2 τ)
    rw [variance_linear_pi_gaussianReal, integral_linear_pi_gaussianReal] at this
    linarith
  have hmix : MemLp f 2 (gaussianMixture π m v) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_gaussianMixture hsq)
  have h1 : ∑ τ, π.real {τ} = 1 := by simp
  rw [variance_eq_sub hmix, integral_gaussianMixture hsq, integral_gaussianMixture_linear]
  simp only [h2, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
  linarith [sq_sum_mul_le_sum_mul_sq π fun τ => ∑ k, w k * m τ k]

omit [Fintype T] [MeasurableSingletonClass T] in
private theorem nonneg_of_forall_measureReal_le (π : Measure T) [IsProbabilityMeasure π] {p : ℝ}
    (hπ : ∀ τ, π.real {τ} ≤ p) : 0 ≤ p :=
  have := nonempty_of_isProbabilityMeasure π
  measureReal_nonneg.trans (hπ (Classical.arbitrary T))

variable {π : Measure T} [IsProbabilityMeasure π] {m₀ m₁ : T → Fin d → ℝ} {pos : T → Fin d}
  {Δ : ℝ}

/-- Mean difference of a linear statistic when the mean vectors differ by `Δ` in the single
sample `pos τ` under shift `τ`. -/
private theorem integral_gaussianMixture_linear_sub
    (hm : ∀ τ k, m₀ τ k - m₁ τ k = if k = pos τ then Δ else 0) (v : ℝ≥0) (w : Fin d → ℝ) :
    ∫ x, ∑ k, w k * x k ∂gaussianMixture π m₀ v - ∫ x, ∑ k, w k * x k ∂gaussianMixture π m₁ v =
      Δ * ∑ τ, π.real {τ} * w (pos τ) := by
  rw [integral_gaussianMixture_linear, integral_gaussianMixture_linear, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, hm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **Mean difference of a fixed linear statistic under a random shift.** If the mean vectors
differ by `Δ` in the single sample `pos τ` under shift `τ`, every shift has probability at most
`p`, and `|w k| ≤ W`, then the means of `⟨w, X⟩` under the two hypotheses differ by at most
`|Δ| · W · p · c`, where `c` is the number of shifts that move the leaking sample into the
support of `w`. -/
theorem abs_integral_gaussianMixture_linear_sub_le
    (hm : ∀ τ k, m₀ τ k - m₁ τ k = if k = pos τ then Δ else 0) {p : ℝ}
    (hπ : ∀ τ, π.real {τ} ≤ p) (v : ℝ≥0) {w : Fin d → ℝ} {W : ℝ} (hw : ∀ k, |w k| ≤ W) :
    |∫ x, ∑ k, w k * x k ∂gaussianMixture π m₀ v -
        ∫ x, ∑ k, w k * x k ∂gaussianMixture π m₁ v| ≤
      |Δ| * W * p * (Finset.univ.filter fun τ => w (pos τ) ≠ 0).card := by
  rw [integral_gaussianMixture_linear_sub hm, abs_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg Δ)
  rw [← Finset.sum_filter_ne_zero]
  calc |∑ τ ∈ Finset.univ.filter fun τ => π.real {τ} * w (pos τ) ≠ 0, π.real {τ} * w (pos τ)|
      ≤ ∑ τ ∈ Finset.univ.filter fun τ => w (pos τ) ≠ 0, |π.real {τ} * w (pos τ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun τ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact
            fun h h' => h (by rw [h', mul_zero])) fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ τ ∈ Finset.univ.filter fun τ => w (pos τ) ≠ 0, W * p := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm]
        exact mul_le_mul (hw _) (hπ τ) measureReal_nonneg ((abs_nonneg _).trans (hw (pos τ)))
    _ = W * (p * _) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]

/-- **Signal-to-noise ratio of a single-sample statistic under a random shift.** If the mean
vectors differ by `Δ` in the single sample `pos τ` under shift `τ`, with `pos` injective, and
every shift has probability at most `p`, then for every sample `k`,
`v · (mean difference of X k)² ≤ p² Δ² · Var[X k]` under either hypothesis's law (stated for the
second; swap the hypotheses for the first). The ratio `(mean difference)² / variance` is thus at
most `p²` times the ratio `Δ² / v` of the aligned test at the leaking sample: with `m` equally
likely shifts, difference-of-means and correlation attacks on one sample need of the order of
`m²` times more traces. This concerns fixed single-sample statistics only; against every test the
shift gives no gain (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_sub_le`). -/
theorem mul_sq_integral_gaussianMixture_eval_sub_le
    (hm : ∀ τ k, m₀ τ k - m₁ τ k = if k = pos τ then Δ else 0) (hpos : pos.Injective) {p : ℝ}
    (hπ : ∀ τ, π.real {τ} ≤ p) (v : ℝ≥0) (k : Fin d) :
    v * (∫ x, x k ∂gaussianMixture π m₀ v - ∫ x, x k ∂gaussianMixture π m₁ v) ^ 2 ≤
      p ^ 2 * Δ ^ 2 * Var[fun x => x k; gaussianMixture π m₁ v] := by
  have hstat : (fun x : Fin d → ℝ => x k) = fun x => ∑ j, Pi.single k 1 j * x j := by
    funext x
    simp [Pi.single_apply]
  have hvar := mul_sum_sq_le_variance_gaussianMixture π m₁ v (Pi.single k 1)
  have hw1 : ∑ j, (Pi.single k 1 : Fin d → ℝ) j ^ 2 = 1 := by
    rw [Fintype.sum_eq_single k fun j hj => by rw [Pi.single_eq_of_ne hj]; ring]
    simp
  rw [← hstat, hw1, mul_one] at hvar
  rw [hstat, integral_gaussianMixture_linear_sub hm, ← hstat]
  have hc : (Finset.univ.filter fun τ => pos τ = k).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => hpos <| by
      simp only [Finset.mem_filter] at ha hb
      rw [ha.2, hb.2]
  have hS : ∑ τ, π.real {τ} * Pi.single (M := fun _ => ℝ) k 1 (pos τ) =
      ∑ τ ∈ Finset.univ.filter fun τ => pos τ = k, π.real {τ} := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun τ _ => by
      by_cases h : pos τ = k <;> simp [h]
  have hS0 : 0 ≤ ∑ τ ∈ Finset.univ.filter fun τ => pos τ = k, π.real {τ} :=
    Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hp0 : 0 ≤ p := nonneg_of_forall_measureReal_le π hπ
  have hSp : ∑ τ ∈ Finset.univ.filter fun τ => pos τ = k, π.real {τ} ≤ p :=
    (Finset.sum_le_card_nsmul _ _ p fun τ _ => hπ τ).trans <| by
      rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left hp0 (by exact_mod_cast hc)
  rw [hS, mul_pow]
  have hv0 : (0 : ℝ) ≤ v := v.property
  calc (v : ℝ) * (Δ ^ 2 * (∑ τ ∈ Finset.univ.filter fun τ => pos τ = k, π.real {τ}) ^ 2)
      ≤ v * (Δ ^ 2 * p ^ 2) := by gcongr
    _ ≤ p ^ 2 * Δ ^ 2 * Var[fun x => x k; gaussianMixture π m₁ v] := by
        rw [mul_comm (v : ℝ), mul_comm (Δ ^ 2)]
        gcongr

/-- **Signal-to-noise ratio of any fixed linear statistic under a random shift.** In the setting
of `mul_sq_integral_gaussianMixture_eval_sub_le`, for every fixed weighting `w`,
`v · (mean difference of ⟨w, X⟩)² ≤ p Δ² · Var[⟨w, X⟩]`. A weighting may integrate over all the
positions the leak can occupy, which is why the factor is `p` rather than the `p²` of a single
sample: with `m` equally likely shifts, the estimated trace count of difference-of-means attacks
on a fixed linear statistic grows by at least `m`. -/
theorem mul_sq_integral_gaussianMixture_linear_sub_le
    (hm : ∀ τ k, m₀ τ k - m₁ τ k = if k = pos τ then Δ else 0) (hpos : pos.Injective) {p : ℝ}
    (hπ : ∀ τ, π.real {τ} ≤ p) (v : ℝ≥0) (w : Fin d → ℝ) :
    v * (∫ x, ∑ k, w k * x k ∂gaussianMixture π m₀ v -
        ∫ x, ∑ k, w k * x k ∂gaussianMixture π m₁ v) ^ 2 ≤
      p * Δ ^ 2 * Var[fun x => ∑ k, w k * x k; gaussianMixture π m₁ v] := by
  rw [integral_gaussianMixture_linear_sub hm]
  have hvar := mul_sum_sq_le_variance_gaussianMixture π m₁ v w
  have hJ := sq_sum_mul_le_sum_mul_sq π fun τ => w (pos τ)
  have hinj : ∑ τ, w (pos τ) ^ 2 ≤ ∑ k, w k ^ 2 := by
    rw [← Finset.sum_image (f := fun k => w k ^ 2) (s := Finset.univ) fun a _ b _ h => hpos h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _
  have hp : ∑ τ, π.real {τ} * w (pos τ) ^ 2 ≤ p * ∑ k, w k ^ 2 :=
    calc ∑ τ, π.real {τ} * w (pos τ) ^ 2 ≤ ∑ τ, p * w (pos τ) ^ 2 :=
          Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_right (hπ τ) (sq_nonneg _)
      _ ≤ p * ∑ k, w k ^ 2 := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hinj (nonneg_of_forall_measureReal_le π hπ)
  have hv0 : (0 : ℝ) ≤ v := v.property
  calc (v : ℝ) * (Δ * ∑ τ, π.real {τ} * w (pos τ)) ^ 2
      = Δ ^ 2 * (v * (∑ τ, π.real {τ} * w (pos τ)) ^ 2) := by ring
    _ ≤ Δ ^ 2 * (v * (p * ∑ k, w k ^ 2)) := by gcongr; exact hJ.trans hp
    _ = p * Δ ^ 2 * (v * ∑ k, w k ^ 2) := by ring
    _ ≤ p * Δ ^ 2 * Var[fun x => ∑ k, w k * x k; gaussianMixture π m₁ v] := by
        have := nonneg_of_forall_measureReal_le π hπ
        gcongr

end Cslib.Probability
