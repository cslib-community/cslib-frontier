/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Polynomial.MahlerMeasure

/-!
# Szegő's infimum

For a nonnegative integrable weight `w` on a circle, consider the weighted mean square
`∫ ‖A z‖ ^ 2 * w z` over all complex polynomials `A` with constant coefficient one. Szegő's theorem
says that the infimum is the geometric mean `exp (∫ log w)` of the weight if `log w` is integrable
and `w` is positive almost everywhere, and zero otherwise.

## Main definitions

* `Cslib.ForMathlib.Szego.infimum`: the infimum of the weighted mean squares.

## Main results

* `Cslib.ForMathlib.Szego.infimum_eq`: the infimum is the geometric mean of the weight.
* `Cslib.ForMathlib.Szego.infimum_pos_iff`: the infimum is positive exactly if the weight is
  positive almost everywhere and has an integrable logarithm.

## Proof outline

The lower bound is Jensen's inequality for the exponential function, since the mean of `log ‖A‖` is
the logarithm of the Mahler measure of `A`, which is not negative. For the upper bound, the
truncated exponential series of a polynomial `-q` with `q 0 = 0` are admissible, so the infimum is
at most `∫ exp (-2 * re q) * w`. Real parts of polynomials are uniformly dense in the continuous
functions, which gives the bound `exp (∫ h) * ∫ exp (-h) * w` for continuous `h`, then for bounded
measurable `h`, and then for `h = log w`. The case of the infimum zero follows from the theorem for
the weights `w + ε` and Fatou's lemma.

## References

* [N. H. Bingham, *Szegő's theorem and its probabilistic descendants*][Bingham2012], §3, Theorem 3
-/

public section

open AddCircle (haarAddCircle toCircle)
open Filter MeasureTheory Polynomial Real Set
open scoped ComplexConjugate ENNReal Topology

namespace Cslib.ForMathlib

namespace Szego

variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
private theorem continuous_eval (A : ℂ[X]) :
    Continuous fun x : AddCircle T => A.eval (x.toCircle : ℂ) := by
  fun_prop

/-- The mean over the circle, in terms of Mathlib's circle average. -/
private theorem integral_toCircle (g : ℂ → ℝ) :
    ∫ x : AddCircle T, g (x.toCircle) ∂haarAddCircle = circleAverage g 0 1 := by
  have hT0 := hT.out
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T 0, zero_add,
    circleAverage_def]
  have h : ∀ x : ℝ, g (toCircle (x : AddCircle T)) = g (circleMap 0 1 (2 * π / T * x)) := by
    intro x
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap, zero_add, Complex.ofReal_one,
      one_mul]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_left (fun θ => g (circleMap 0 1 θ))
    (by positivity : 2 * π / T ≠ 0), mul_zero, div_mul_cancel₀ _ hT0.ne', smul_smul]
  congr 1; field_simp

private theorem integrable_log_norm_eval (A : ℂ[X]) :
    Integrable (fun x : AddCircle T => log ‖A.eval (x.toCircle : ℂ)‖) haarAddCircle := by
  have hT0 := hT.out
  have hm : AEStronglyMeasurable (fun x : AddCircle T => log ‖A.eval (x.toCircle : ℂ)‖) volume :=
    (measurable_log.comp (by fun_prop : Continuous fun x : AddCircle T =>
      ‖A.eval (x.toCircle : ℂ)‖).measurable).aestronglyMeasurable
  have h : Integrable (fun x : AddCircle T => log ‖A.eval (x.toCircle : ℂ)‖) volume := by
    rw [← (AddCircle.measurePreserving_mk T 0).integrable_comp hm, zero_add]
    have := (intervalIntegrable_mahlerMeasure (p := A)).comp_mul_left (c := 2 * π / T)
    rw [zero_div, div_div_cancel₀ (by positivity : 2 * π ≠ 0),
      intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le] at this
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply]
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap, zero_add, Complex.ofReal_one,
      one_mul]
  rw [AddCircle.volume_eq_smul_haarAddCircle] at h
  exact (integrable_smul_measure (by simpa using hT0) ENNReal.ofReal_ne_top).1 h

private theorem ae_eval_ne_zero {A : ℂ[X]} (hA : A ≠ 0) :
    ∀ᵐ x : AddCircle T ∂haarAddCircle, A.eval (x.toCircle : ℂ) ≠ 0 := by
  have hf : {x : AddCircle T | A.eval (x.toCircle : ℂ) = 0}.Finite := by
    refine (A.roots.toFinset.finite_toSet.preimage (f := fun x : AddCircle T => (x.toCircle : ℂ))
      ?_).subset fun x hx => ?_
    · intro x _ y _ h
      exact AddCircle.injective_toCircle hT.out.ne' (Subtype.ext h)
    · simpa [hA] using hx
  simpa [ae_iff] using hf.measure_zero haarAddCircle

/-- **Lower bound**: the geometric mean of the weight. -/
private theorem exp_integral_log_le {w : AddCircle T → ℝ} (h0 : ∀ᵐ x ∂haarAddCircle, 0 < w x)
    (hw : Integrable w haarAddCircle) (hl : Integrable (fun x => log (w x)) haarAddCircle)
    {A : ℂ[X]} (hA : A.coeff 0 = 1) :
    exp (∫ x, log (w x) ∂haarAddCircle) ≤
      ∫ x, ‖A.eval (x.toCircle : ℂ)‖ ^ 2 * w x ∂haarAddCircle := by
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA
  have hm : 0 ≤ ∫ x : AddCircle T, log ‖A.eval (x.toCircle : ℂ)‖ ∂haarAddCircle := by
    rw [integral_toCircle fun z => log ‖A.eval z‖, ← logMahlerMeasure_def,
      logMahlerMeasure_eq_log_MahlerMeasure]
    exact log_nonneg (by simpa [hA] using norm_coeff_le_choose_mul_mahlerMeasure 0 A)
  have hi : Integrable (fun x => 2 * log ‖A.eval (x.toCircle : ℂ)‖ + log (w x)) haarAddCircle :=
    ((integrable_log_norm_eval A).const_mul 2).add hl
  have he : (fun x => exp (2 * log ‖A.eval (x.toCircle : ℂ)‖ + log (w x))) =ᵐ[haarAddCircle]
      fun x => ‖A.eval (x.toCircle : ℂ)‖ ^ 2 * w x := by
    filter_upwards [h0, ae_eval_ne_zero hA0] with x hx hx'
    rw [exp_add, exp_log hx, two_mul, exp_add, exp_log (norm_pos_iff.2 hx'), sq]
  have hb : Integrable (fun x => ‖A.eval (x.toCircle : ℂ)‖ ^ 2 * w x) haarAddCircle := by
    let g : C(AddCircle T, ℝ) := ⟨fun x => ‖A.eval (x.toCircle : ℂ)‖ ^ 2, by fun_prop⟩
    exact hw.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  rw [← integral_congr_ae he]
  refine le_trans (exp_le_exp.2 ?_) (convexOn_exp.map_integral_le continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun _ => mem_univ _) hi (hb.congr he.symm))
  rw [integral_add ((integrable_log_norm_eval A).const_mul 2) hl, integral_const_mul]
  linarith

/-! ### The upper bound -/

/-- The infimum of the weighted mean squares of the polynomials with constant coefficient one. It is
meaningful for integrable weights that are nonnegative almost everywhere. -/
noncomputable def infimum (w : AddCircle T → ℝ) : ℝ :=
  ⨅ A : {A : ℂ[X] // A.coeff 0 = 1}, ∫ x, ‖A.val.eval (x.toCircle : ℂ)‖ ^ 2 * w x ∂haarAddCircle

variable {w : AddCircle T → ℝ}

/-- The infimum is at most each weighted mean square. -/
theorem infimum_le (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x) {A : ℂ[X]} (hA : A.coeff 0 = 1) :
    infimum w ≤ ∫ x, ‖A.eval (x.toCircle : ℂ)‖ ^ 2 * w x ∂haarAddCircle :=
  ciInf_le (f := fun A : {A : ℂ[X] // A.coeff 0 = 1} =>
    ∫ x, ‖A.val.eval (x.toCircle : ℂ)‖ ^ 2 * w x ∂haarAddCircle)
    ⟨0, by
      rintro _ ⟨A, rfl⟩
      exact integral_nonneg_of_ae (h0.mono fun x hx => mul_nonneg (sq_nonneg _) hx)⟩ ⟨A, hA⟩

/-- A lower bound of all weighted mean squares is at most the infimum. -/
theorem le_infimum {c : ℝ} (h : ∀ A : ℂ[X], A.coeff 0 = 1 →
    c ≤ ∫ x, ‖A.eval (x.toCircle : ℂ)‖ ^ 2 * w x ∂haarAddCircle) : c ≤ infimum w :=
  have : Nonempty {A : ℂ[X] // A.coeff 0 = 1} := ⟨⟨1, by simp⟩⟩
  le_ciInf fun A => h A.val A.property

private theorem norm_eval_le (q : ℂ[X]) :
    ∃ K, ∀ x : AddCircle T, ‖q.eval (x.toCircle : ℂ)‖ ≤ K := by
  let g : C(AddCircle T, ℂ) := ⟨_, continuous_eval q⟩
  exact ⟨‖g‖, g.norm_coe_le_norm⟩

/-- Truncated exponential series of `-q` have mean squares that tend to that of `exp (-q)`. -/
private theorem infimum_le_exp (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x) (hw : Integrable w haarAddCircle)
    {q : ℂ[X]} (hq : q.coeff 0 = 0) :
    infimum w ≤ ∫ x, exp (-2 * (q.eval (x.toCircle : ℂ)).re) * w x ∂haarAddCircle := by
  let A (n : ℕ) : ℂ[X] := ∑ k ∈ Finset.range (n + 1), C ((k.factorial : ℂ)⁻¹) * (-q) ^ k
  have hA (n : ℕ) : (A n).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero] at hq ⊢
    simp only [A, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_neg, hq, neg_zero]
    rw [Finset.sum_range_succ']
    simp
  have he (n : ℕ) (z : ℂ) : (A n).eval z =
      ∑ k ∈ Finset.range (n + 1), (-q.eval z) ^ k / k.factorial := by
    simp only [A, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_neg]
    exact Finset.sum_congr rfl fun k _ => by rw [div_eq_inv_mul]
  obtain ⟨K, hK⟩ := norm_eval_le (T := T) q
  refine ge_of_tendsto' (f := fun n => ∫ x : AddCircle T,
    ‖(A n).eval (x.toCircle : ℂ)‖ ^ 2 * w x ∂haarAddCircle) (x := atTop) ?_
    fun n => infimum_le h0 (hA n)
  refine tendsto_integral_of_dominated_convergence (fun x => exp K ^ 2 * w x)
    (fun n => ((continuous_eval (A n)).norm.pow 2).aestronglyMeasurable.mul
      hw.aestronglyMeasurable) (hw.const_mul _) (fun n => ?_) (ae_of_all _ fun x => ?_)
  · filter_upwards [h0] with x hx
    rw [norm_mul, norm_pow, norm_norm, Real.norm_of_nonneg hx]
    gcongr
    rw [he]
    refine (norm_sum_le _ _).trans (le_trans ?_ (exp_le_exp.2 (hK x)))
    refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg (norm_nonneg _) (n + 1))
    exact Finset.sum_congr rfl fun k _ => by simp
  · have h := (NormedSpace.expSeries_div_hasSum_exp
      (-q.eval (x.toCircle : ℂ))).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [← Complex.exp_eq_exp_ℂ] at h
    have h2 := (h.norm.pow 2).mul_const (w x)
    rw [Complex.norm_exp, ← exp_natCast_mul] at h2
    convert h2 using 2
    · rw [he]; rfl
    · congr 2; simp

/-- Real parts of polynomials are uniformly dense in the continuous functions. -/
private theorem exists_re_eval_close (h : C(AddCircle T, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ x : AddCircle T, |(p.eval (x.toCircle : ℂ)).re - h x| < ε := by
  have key : ∀ f ∈ Submodule.span ℂ (range (@AddCircle.fourier T)), ∃ p q : ℂ[X],
      ∀ x : AddCircle T, f x = p.eval (x.toCircle : ℂ) + conj (q.eval (x.toCircle : ℂ)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨n, rfl⟩ := hf
      obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact ⟨X ^ n, 0, fun x => by simp [AddCircle.fourier_apply, AddCircle.toCircle_nsmul]⟩
      · exact ⟨0, X ^ n, fun x => by
          rw [AddCircle.fourier_neg]
          simp [AddCircle.fourier_apply, AddCircle.toCircle_nsmul]⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨p, q, h⟩ := hf
      obtain ⟨p', q', h'⟩ := hg
      exact ⟨p + p', q + q', fun x => by simp [h, h']; ring⟩
    | smul c f _ hf =>
      obtain ⟨p, q, h⟩ := hf
      exact ⟨C c * p, C (conj c) * q, fun x => by simp [h]; ring⟩
  let H : C(AddCircle T, ℂ) := ⟨fun x => (h x : ℂ), by fun_prop⟩
  have hH : H ∈ closure
      (Submodule.span ℂ (range (@AddCircle.fourier T)) : Set C(AddCircle T, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨f, hf, hd⟩ := Metric.mem_closure_iff.1 hH ε hε
  obtain ⟨p, q, hpq⟩ := key f hf
  refine ⟨p + q, fun x => ?_⟩
  have hr : ((p + q).eval (x.toCircle : ℂ)).re - h x = (f x - H x).re := by
    rw [hpq]; simp [H]
  rw [hr]
  refine (Complex.abs_re_le_norm _).trans_lt ?_
  rw [← dist_eq_norm, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist x).trans_lt hd

/-- The mean of the real part of a polynomial. -/
private theorem integral_re_eval (p : ℂ[X]) :
    ∫ x : AddCircle T, (p.eval (x.toCircle : ℂ)).re ∂haarAddCircle = (p.coeff 0).re := by
  rw [integral_toCircle fun z => (p.eval z).re, coeff_zero_eq_eval_zero]
  exact InnerProductSpace.HarmonicOnNhd.circleAverage_eq (f := fun z => (p.eval z).re)
    fun z _ => (Polynomial.differentiable p |>.analyticAt z).harmonicAt_re

private theorem infimum_le_continuous (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x)
    (hw : Integrable w haarAddCircle) (h : C(AddCircle T, ℝ)) :
    infimum w ≤ exp (∫ x, h x ∂haarAddCircle) * ∫ x, exp (-h x) * w x ∂haarAddCircle := by
  have hi : Integrable (fun x => exp (-h x) * w x) haarAddCircle := by
    let g : C(AddCircle T, ℝ) := ⟨fun x => exp (-h x), by fun_prop⟩
    exact hw.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  have hhi : Integrable h haarAddCircle := h.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have key : ∀ ε > 0, infimum w ≤
      exp (4 * ε) * (exp (∫ x, h x ∂haarAddCircle) * ∫ x, exp (-h x) * w x ∂haarAddCircle) := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_re_eval_close ((2⁻¹ : ℝ) • h) hε
    have hp' (x : AddCircle T) : |2 * (p.eval (x.toCircle : ℂ)).re - h x| ≤ 2 * ε := by
      have := (hp x).le
      simp only [smul_apply, smul_eq_mul] at this
      rw [abs_le] at this ⊢
      constructor <;> linarith
    have hpi : Integrable (fun x : AddCircle T => (p.eval (x.toCircle : ℂ)).re) haarAddCircle :=
      (Complex.continuous_re.comp (continuous_eval p)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hm : 2 * (p.coeff 0).re ≤ ∫ x, h x ∂haarAddCircle + 2 * ε := by
      rw [← integral_re_eval (T := T), ← integral_const_mul]
      have : ∫ x, h x ∂haarAddCircle + 2 * ε = ∫ x, (h x + 2 * ε) ∂haarAddCircle := by
        rw [integral_add hhi (integrable_const _)]; simp
      rw [this]
      exact integral_mono (hpi.const_mul 2) (hhi.add (integrable_const _)) fun x => by
        have := (abs_le.1 (hp' x)).2
        dsimp only
        linarith
    refine (infimum_le_exp h0 hw (q := p - C (p.coeff 0)) (by simp)).trans ?_
    rw [← mul_assoc, ← exp_add, ← integral_const_mul]
    refine integral_mono_of_nonneg (h0.mono fun x hx => mul_nonneg (exp_pos _).le hx)
      (hi.const_mul _) (h0.mono fun x hx => ?_)
    dsimp only
    rw [← mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hx
    have := (abs_le.1 (hp' x)).1
    simp only [eval_sub, eval_C, Complex.sub_re]
    linarith
  have ht : Tendsto (fun ε : ℝ => exp (4 * ε) * (exp (∫ x, h x ∂haarAddCircle) *
      ∫ x, exp (-h x) * w x ∂haarAddCircle)) (𝓝[>] 0) (𝓝 (exp (4 * 0) *
        (exp (∫ x, h x ∂haarAddCircle) * ∫ x, exp (-h x) * w x ∂haarAddCircle))) :=
    ((by fun_prop : Continuous fun ε : ℝ => exp (4 * ε) * (exp (∫ x, h x ∂haarAddCircle) *
      ∫ x, exp (-h x) * w x ∂haarAddCircle)).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, exp_zero, one_mul] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono key)

private theorem infimum_le_bounded (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x)
    (hw : Integrable w haarAddCircle) {g : AddCircle T → ℝ}
    (hg : AEStronglyMeasurable g haarAddCircle) {K : ℝ} (hK : ∀ x, |g x| ≤ K) :
    infimum w ≤ exp (∫ x, g x ∂haarAddCircle) * ∫ x, exp (-g x) * w x ∂haarAddCircle := by
  have hgm : MemLp g 1 haarAddCircle := MemLp.of_bound hg K (ae_of_all _ hK)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  choose f hf _ using fun n : ℕ => hgm.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
    (ε := (n + 1 : ℝ≥0∞)⁻¹) (by simp)
  have ht : Tendsto (fun n => eLpNorm (⇑(f n) - g) 1 haarAddCircle) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)) (fun _ => zero_le)
      fun n => ?_
    rw [eLpNorm_sub_comm]
    simpa using hf n
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero
    ENNReal.one_ne_top ht).exists_seq_tendsto_ae
  let h (n : ℕ) : C(AddCircle T, ℝ) :=
    ⟨fun x => max (-K) (min K (f (ns n) x)), by fun_prop⟩
  have hb (n : ℕ) (x : AddCircle T) : |h n x| ≤ K :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hl : ∀ᵐ x ∂haarAddCircle, Tendsto (fun n => h n x) atTop (𝓝 (g x)) := by
    filter_upwards [hns] with x hx
    have : max (-K) (min K (g x)) = g x := by
      rw [min_eq_right (abs_le.1 (hK x)).2, max_eq_right (abs_le.1 (hK x)).1]
    rw [← this]
    exact tendsto_const_nhds.max (tendsto_const_nhds.min hx)
  refine ge_of_tendsto' (x := atTop) (Tendsto.mul ((continuous_exp.tendsto _).comp ?_) ?_)
    fun n => infimum_le_continuous h0 hw (h n)
  · exact tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => (h n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hb n)) hl
  · refine tendsto_integral_of_dominated_convergence (fun x => exp K * w x)
      (fun n => (by fun_prop : Continuous fun x => exp (-h n x)).aestronglyMeasurable.mul
        hw.aestronglyMeasurable) (hw.const_mul _) (fun n => ?_) ?_
    · filter_upwards [h0] with x hx
      rw [norm_mul, Real.norm_of_nonneg hx, Real.norm_of_nonneg (exp_pos _).le]
      gcongr
      linarith [(abs_le.1 (hb n x)).1]
    · filter_upwards [hl] with x hx
      exact ((continuous_exp.tendsto _).comp hx.neg).mul_const _

/-- **Szegő's theorem**: the infimum is the geometric mean of the weight. -/
theorem infimum_eq (h0 : ∀ᵐ x ∂haarAddCircle, 0 < w x) (hw : Integrable w haarAddCircle)
    (hl : Integrable (fun x => log (w x)) haarAddCircle) :
    infimum w = exp (∫ x, log (w x) ∂haarAddCircle) := by
  have h0' := h0.mono fun _ h => h.le
  refine le_antisymm ?_ ?_
  · let g (n : ℕ) (x : AddCircle T) : ℝ := max (-n) (min n (log (w x)))
    have hb (n : ℕ) (x : AddCircle T) : |g n x| ≤ n :=
      abs_le.2 ⟨le_max_left _ _, max_le (by simp) (min_le_left _ _)⟩
    have hm (n : ℕ) : AEStronglyMeasurable (g n) haarAddCircle :=
      (aestronglyMeasurable_const).sup (aestronglyMeasurable_const.inf hl.aestronglyMeasurable)
    have ht (x : AddCircle T) : ∀ᶠ n : ℕ in atTop, g n x = log (w x) := by
      filter_upwards [eventually_ge_atTop ⌈|log (w x)|⌉₊] with n hn
      have := abs_le.1 (Nat.ceil_le.1 hn)
      simp only [g]
      rw [min_eq_right this.2, max_eq_right this.1]
    have hone : ∫ x, exp (-log (w x)) * w x ∂haarAddCircle = 1 := by
      rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (h0.mono fun x hx => ?_)]
      · simp
      · dsimp only
        rw [exp_neg, exp_log hx, inv_mul_cancel₀ hx.ne']
    rw [← mul_one (exp _), ← hone]
    refine ge_of_tendsto' (x := atTop) (Tendsto.mul ((continuous_exp.tendsto _).comp ?_) ?_)
      fun n => infimum_le_bounded h0' hw (hm n) (hb n)
    · refine tendsto_integral_of_dominated_convergence (fun x => |log (w x)|) hm hl.abs
        (fun n => ae_of_all _ fun x => ?_)
        (ae_of_all _ fun x => tendsto_const_nhds.congr' ((ht x).mono fun _ h => h.symm))
      simp only [g, Real.norm_eq_abs]
      rcases le_total 0 (log (w x)) with h | h
      · rw [max_eq_right (by have := le_min n.cast_nonneg h; linarith [n.cast_nonneg (α := ℝ)]),
          abs_of_nonneg (le_min n.cast_nonneg h), abs_of_nonneg h]
        exact min_le_right _ _
      · rw [min_eq_right (h.trans n.cast_nonneg), abs_of_nonpos (max_le (by simp) h),
          abs_of_nonpos h]
        exact neg_le_neg (le_max_right _ _)
    · refine tendsto_integral_of_dominated_convergence (fun x => 1 + w x)
        (fun n => (continuous_exp.comp_aestronglyMeasurable (hm n).neg).mul
          hw.aestronglyMeasurable) ((integrable_const _).add hw) (fun n => ?_)
        (ae_of_all _ fun x => tendsto_const_nhds.congr' ((ht x).mono fun n h => by
          change _ = exp (-g n x) * w x
          rw [h]))
      filter_upwards [h0] with x hx
      rw [norm_mul, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg (exp_pos _).le]
      rcases le_total (log (w x)) n with h | h
      · have : exp (-g n x) * w x ≤ exp (-log (w x)) * w x := by
          gcongr
          simp only [g]
          rw [min_eq_right h]
          exact le_max_right _ _
        rw [exp_neg (log _), exp_log hx, inv_mul_cancel₀ hx.ne'] at this
        linarith
      · have : exp (-g n x) ≤ 1 := by
          rw [exp_le_one_iff]
          simp only [g]
          rw [min_eq_left h]
          simp
        nlinarith
  · exact le_infimum fun A => exp_integral_log_le h0 hw hl

private theorem ae_pos_and_integrable_log_of_infimum_pos (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x)
    (hw : Integrable w haarAddCircle) (hc : 0 < infimum w) :
    (∀ᵐ x ∂haarAddCircle, 0 < w x) ∧ Integrable (fun x => log (w x)) haarAddCircle := by
  let e (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have he (n : ℕ) : 0 < e n := by positivity
  have he1 (n : ℕ) : e n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have het : Tendsto e atTop (𝓝 0) := by
    simpa [e, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hwe (n : ℕ) : Integrable (fun x => w x + e n) haarAddCircle := hw.add (integrable_const _)
  have hle (n : ℕ) (x : AddCircle T) (hx : 0 ≤ w x) : log (w x + e n) ≤ w x + 1 := by
    have := log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos hx (he n))
    linarith [he1 n]
  have hli (n : ℕ) : Integrable (fun x => log (w x + e n)) haarAddCircle := by
    refine ((hw.add (integrable_const (1 + |log (e n)|)))).mono'
      (measurable_log.comp_aemeasurable (hwe n).aemeasurable).aestronglyMeasurable ?_
    filter_upwards [h0] with x hx
    have h1 : log (e n) ≤ log (w x + e n) := log_le_log (he n) (by linarith)
    rw [Real.norm_eq_abs, abs_le]
    have h2 := neg_abs_le (log (e n))
    have h3 := abs_nonneg (log (e n))
    exact ⟨by simp only [Pi.add_apply]; linarith, by
      simp only [Pi.add_apply]; linarith [hle n x hx]⟩
  have hlow (n : ℕ) : log (infimum w) ≤ ∫ x, log (w x + e n) ∂haarAddCircle := by
    rw [log_le_iff_le_exp hc, ← infimum_eq (h0.mono fun x hx =>
      add_pos_of_nonneg_of_pos hx (he n)) (hwe n) (hli n)]
    refine le_infimum fun A hA => (infimum_le h0 hA).trans ?_
    obtain ⟨K, hK⟩ := norm_eval_le (T := T) A
    refine integral_mono_of_nonneg (h0.mono fun x hx => mul_nonneg (sq_nonneg _) hx)
      ((hwe n).bdd_mul (c := K ^ 2) ((continuous_eval A).norm.pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)) (ae_of_all _ fun x => ?_)
    · rw [norm_pow, norm_norm]
      gcongr
      exact hK x
    · exact mul_le_mul_of_nonneg_left (by linarith [he n]) (sq_nonneg _)
  have hw1 : Integrable (fun x => w x + 1) haarAddCircle := hw.add (integrable_const 1)
  let f (n : ℕ) (x : AddCircle T) : ℝ := w x + 1 - log (w x + e n)
  have hf0 (n : ℕ) : 0 ≤ᵐ[haarAddCircle] f n := h0.mono fun x hx => by
    simpa [f] using hle n x hx
  have hfi (n : ℕ) : Integrable (f n) haarAddCircle := hw1.sub (hli n)
  set B : ℝ := ∫ x, w x ∂haarAddCircle + 1 - log (infimum w) with hB
  have hfB (n : ℕ) : ∫⁻ x, ENNReal.ofReal (f n x) ∂haarAddCircle ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (hf0 n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ∫ x, f n x ∂haarAddCircle =
        ∫ x, w x ∂haarAddCircle + 1 - ∫ x, log (w x + e n) ∂haarAddCircle := by
      simp only [f]
      rw [integral_sub hw1 (hli n), integral_add hw (integrable_const 1)]
      simp
    rw [this]
    linarith [hlow n]
  have hfm (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (f n x)) haarAddCircle :=
    (hfi n).aemeasurable.ennreal_ofReal
  have hlim : ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂haarAddCircle ≤
      ENNReal.ofReal B :=
    (lintegral_liminf_le' hfm).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hfB n))
  have hpos : ∀ᵐ x ∂haarAddCircle, 0 < w x := by
    filter_upwards [h0, ae_lt_top' (AEMeasurable.liminf hfm)
      (hlim.trans_lt ENNReal.ofReal_lt_top).ne] with x hx hfin
    refine hx.lt_of_ne' fun hz => hfin.ne ?_
    refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal_atTop.comp ?_)
    have : Tendsto (fun n => -log (e n)) atTop atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨het, .of_forall he⟩))
    simpa [f, hz, sub_eq_add_neg] using tendsto_atTop_add_const_left atTop (1 : ℝ) this
  refine ⟨hpos, ?_⟩
  have hg : Integrable (fun x => w x + 1 - log (w x)) haarAddCircle := by
    refine ⟨(hw1.aemeasurable.sub
      (measurable_log.comp_aemeasurable hw.aemeasurable)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hpos.mono fun x hx => by
      have := log_le_sub_one_of_pos hx
      simp only [Pi.zero_apply]; linarith)]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hlim.trans_lt ENNReal.ofReal_lt_top)
    filter_upwards [hpos] with x hx
    refine (Tendsto.liminf_eq ((ENNReal.continuous_ofReal.tendsto _).comp ?_)).ge
    refine tendsto_const_nhds.sub ((continuousAt_log hx.ne').tendsto.comp ?_)
    simpa using tendsto_const_nhds.add het
  refine (hw1.sub hg).congr (ae_of_all _ fun x => ?_)
  simp

/-- The infimum is positive exactly if the weight is positive almost everywhere and has an
integrable logarithm. -/
theorem infimum_pos_iff (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x) (hw : Integrable w haarAddCircle) :
    0 < infimum w ↔
      (∀ᵐ x ∂haarAddCircle, 0 < w x) ∧ Integrable (fun x => log (w x)) haarAddCircle :=
  ⟨ae_pos_and_integrable_log_of_infimum_pos h0 hw, fun h => by
    rw [infimum_eq h.1 hw h.2]
    exact exp_pos _⟩

end Szego

end Cslib.ForMathlib
