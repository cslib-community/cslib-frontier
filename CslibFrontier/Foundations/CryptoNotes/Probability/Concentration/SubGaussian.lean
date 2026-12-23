/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.PMF
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.CryptoNotes.Probability.Bernoulli
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Exponential moments, sub-Gaussian variables and Hoeffding's lemma

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



open _root_.Real

open _root_.Real in
/-- On `[0, 1]` the exponential lies below its chord. -/
theorem Real.exp_mul_le_one_sub_add_mul_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (l : ℝ) :
    exp (l * x) ≤ 1 - x + x * exp l := by
  simpa [mul_comm] using convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ l) (sub_nonneg.2 h1) h0
      (sub_add_cancel 1 x)

namespace Law

variable {α β ι : Type*} {A : ι → Type*} {μ : Law α} {X : α → ℝ} {v w t : ℝ}

/-- Markov's inequality for the exponential moment. -/
theorem pr_ge_le_ex_exp (μ : Law α) (X : α → ℝ) {l : ℝ} (hl : 0 ≤ l) (t : ℝ) :
    (μ.pr fun a => t ≤ X a) ≤ (μ.ex fun a => exp (l * X a)) / exp (l * t) :=
  (μ.pr_mono fun _ h => exp_le_exp.2 (mul_le_mul_of_nonneg_left h hl)).trans
    (μ.pr_ge_le (fun _ => (exp_pos _).le) (exp_pos _))
theorem pr_ge_le_of_ex_exp_le {l c : ℝ} (hl : 0 ≤ l) (h : (μ.ex fun a =>
    exp (l * X a)) ≤ exp c) (t : ℝ) :
    (μ.pr fun a => t ≤ X a) ≤ exp (c - l * t) :=
  (μ.pr_ge_le_ex_exp X hl t).trans ((div_le_div_of_nonneg_right h (exp_pos _).le).trans_eq (exp_sub
      _ _).symm)
theorem pr_le_le_of_ex_exp_le {l c : ℝ} (hl : l ≤ 0) (h : (μ.ex fun a =>
    exp (l * X a)) ≤ exp c) (t : ℝ) :
    (μ.pr fun a => X a ≤ t) ≤ exp (c - l * t) := by
  simpa using pr_ge_le_of_ex_exp_le (μ := μ) (X := fun a =>
      -X a) (c := c) (neg_nonneg.2 hl) (by simpa using h) (-t)
/-- The exponential moment of a sum of independent terms. -/
theorem ex_pi_exp_sum_le [Finite ι] {μ : ∀ i, Law (A i)} {S : Finset ι} {X : ∀ i,
    A i → ℝ} {l : ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ S, ((μ i).ex fun a => exp (l * X i a)) ≤ exp (c i)) :
    ((pi μ).ex fun x => exp (l * ∑ i ∈ S, X i (x i))) ≤ exp (∑ i ∈ S, c i) := by
  simp only [Finset.mul_sum, exp_sum]
  rw [ex_pi_prod_finset μ S fun i a => exp (l * X i a)]
  exact Finset.prod_le_prod₀ (fun i _ => ex_nonneg _ _ fun _ => (exp_pos _).le) h
/-- Among variables in `[0, 1]` with a given mean, a coin has the largest exponential moments. -/
theorem ex_exp_le_coin (h : ∀ a ∈ μ.support, 0 ≤ X a ∧ X a ≤ 1) (l : ℝ) :
    (μ.ex fun a => exp (l * X a)) ≤ 1 - μ.ex X + μ.ex X * exp l :=
  (μ.ex_mono_support fun a ha =>
      Real.exp_mul_le_one_sub_add_mul_exp (h a ha).1 (h a ha).2 l).trans_eq
    (by rw [ex_add, ex_sub, ex_const, ex_mul_const])

/-- `X` is sub-Gaussian about its mean, with variance proxy `v`. -/
def SubGaussian (μ : Law α) (X : α → ℝ) (v : ℝ) : Prop :=
  ∀ l : ℝ, (μ.ex fun a => exp (l * (X a - μ.ex X))) ≤ exp (v * l ^ 2 / 2)

/-- This is Mathlib's `HasSubgaussianMGF`, for the centered variable. -/
theorem subGaussian_iff_hasSubgaussianMGF [MeasurableSpace α] [MeasurableSingletonClass α] {c :
    NNReal} :
    μ.SubGaussian X c ↔ ProbabilityTheory.HasSubgaussianMGF (fun a =>
        X a - μ.ex X) c μ.toPMF.toMeasure := by
  refine ⟨fun h => ⟨fun l => .of_integral_ne_zero ?_, fun l => (μ.integral_toPMF _).trans_le (h l)⟩,
    fun h l => (μ.integral_toPMF _).ge.trans (h.mgf_le l)⟩
  rw [integral_toPMF]
  exact (μ.ex_pos fun _ => exp_pos _).ne'

/-- **Hoeffding's lemma.** -/
theorem subGaussian_of_bounded {l u : ℝ} (h : ∀ a ∈ μ.support, l ≤ X a ∧ X a ≤ u) :
    μ.SubGaussian X ((u - l) ^ 2 / 4) := by
  let _ : MeasurableSpace α := ⊤
  have := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ.toPMF.toMeasure) (X := X) (a :=
      l) (b := u)
    measurable_from_top.aemeasurable (by
      rw [MeasureTheory.ae_iff, PMF.toMeasure_apply_eq_toOuterMeasure, toPMF_toOuterMeasure,
          ENNReal.ofReal_eq_zero]
      exact (pr_eq_zero_iff.2 fun a ha outside => outside (h a ha)).le)
  rw [integral_toPMF, ← subGaussian_iff_hasSubgaussianMGF] at this
  norm_num [div_pow] at this
  exact this
theorem subGaussian_of_abs_le {c : ℝ} (h : ∀ a ∈ μ.support, |X a| ≤ c) : μ.SubGaussian X (c ^ 2) :=
  (by ring : (c - -c) ^ 2 / 4 = c ^ 2) ▸ subGaussian_of_bounded fun a ha => abs_le.1 (h a ha)
theorem subGaussian_of_sub_le {c : ℝ} (h : ∀ a ∈ μ.support, ∀ b ∈ μ.support, X a - X b ≤ c) :
    μ.SubGaussian X (c ^ 2 / 4) := by
  obtain ⟨b, hb, least⟩ := μ.support.exists_min_image X μ.support_nonempty
  simpa using subGaussian_of_bounded (l := X b) (u := X b + c) fun a ha =>
      ⟨least a ha, by linarith [h a ha b hb]⟩

/-- A Gaussian bound on the exponential moments gives a Gaussian tail. -/
theorem pr_ge_le_of_forall_ex_exp_le (h : ∀ l, 0 ≤ l → (μ.ex fun a =>
    exp (l * X a)) ≤ exp (v * l ^ 2 / 2)) (ht : 0 ≤ t) :
    (μ.pr fun a => t ≤ X a) ≤ exp (-(t ^ 2 / (2 * v))) := by
  rcases le_or_gt v 0 with hv | hv
  · exact (μ.pr_le_one _).trans (one_le_exp (neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (sq_nonneg
      t) (by linarith))))
  refine (pr_ge_le_of_ex_exp_le (div_nonneg ht hv.le) (h _ (div_nonneg ht hv.le)) t).trans_eq
      (congrArg exp ?_)
  field_simp
  ring

namespace SubGaussian

theorem mono (h : μ.SubGaussian X v) (le : v ≤ w) : μ.SubGaussian X w := fun l =>
    (h l).trans (by gcongr)
theorem const_mul (h : μ.SubGaussian X v) (c : ℝ) : μ.SubGaussian (fun a =>
    c * X a) (c ^ 2 * v) := fun l => by
  simp only [ex_const_mul, ← mul_sub, ← mul_assoc]
  exact (h (l * c)).trans_eq (congrArg exp (by ring))
theorem div_const (h : μ.SubGaussian X v) (c : ℝ) : μ.SubGaussian (fun a =>
    X a / c) (v / c ^ 2) := by
  simpa only [inv_pow, inv_mul_eq_div] using h.const_mul c⁻¹
protected theorem neg (h : μ.SubGaussian X v) : μ.SubGaussian (fun a =>
    -X a) v := by simpa using h.const_mul (-1)
theorem add_const (h : μ.SubGaussian X v) (c : ℝ) : μ.SubGaussian (fun a =>
    X a + c) v := fun l => by
  simpa only [ex_add, ex_const, add_sub_add_right_eq_sub] using h l
/-- For independent terms, the variance proxies add. -/
theorem pi_sum [Finite ι] {μ : ∀ i, Law (A i)} {S : Finset ι} {X : ∀ i, A i → ℝ} {v : ι → ℝ}
    (h : ∀ i ∈ S, (μ i).SubGaussian (X i) (v i)) :
    (pi μ).SubGaussian (fun x => ∑ i ∈ S, X i (x i)) (∑ i ∈ S, v i) := fun l => by
  simp only [ex_pi_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
  exact ex_pi_exp_sum_le (X := fun i a => X i a - (μ i).ex (X i)) fun i hi => h i hi l
theorem sum_of_indep [Finite ι] {S : Finset ι} {X : ι → α → ℝ} {v : ι
    → ℝ} (indep : μ.MutuallyIndep X)
    (h : ∀ i ∈ S, μ.SubGaussian (X i) (v i)) : μ.SubGaussian (fun a =>
        ∑ i ∈ S, X i a) (∑ i ∈ S, v i) := by
  have := pi_sum (μ := fun i => μ.map (X i)) (X := fun _ x => x) h
  rwa [← show (μ.map fun a i => X i a) = _ from indep] at this
/-- The upper tail. -/
theorem upper (h : μ.SubGaussian X v) (ht : 0 ≤ t) : (μ.pr fun a =>
    μ.ex X + t ≤ X a) ≤ exp (-(t ^ 2 / (2 * v))) :=
  (μ.pr_mono fun _ => le_sub_iff_add_le'.2).trans (pr_ge_le_of_forall_ex_exp_le (fun l _ => h l) ht)
/-- The lower tail. -/
theorem lower (h : μ.SubGaussian X v) (ht : 0 ≤ t) : (μ.pr fun a =>
    X a ≤ μ.ex X - t) ≤ exp (-(t ^ 2 / (2 * v))) :=
  (μ.pr_mono fun a ha => by rw [ex_neg]; linarith).trans (h.neg.upper ht)
/-- Both tails. -/
protected theorem abs (h : μ.SubGaussian X v) (ht : 0 ≤ t) :
    (μ.pr fun a => t ≤ |X a - μ.ex X|) ≤ 2 * exp (-(t ^ 2 / (2 * v))) :=
  (μ.pr_le_add fun a ha => (le_abs.1 ha).imp (fun h => by linarith) fun h => by linarith).trans
    ((add_le_add (h.upper ht) (h.lower ht)).trans_eq (two_mul _).symm)

end SubGaussian

end Law

open _root_.Real Cslib.CryptoNotes.Real in
/-- Hoeffding's lemma for a coin. -/
theorem Real.one_sub_add_mul_exp_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ℝ) :
    1 - p + p * exp h ≤ exp (p * h + h ^ 2 / 8) := by
  have bound := Law.subGaussian_of_bounded (μ := coin p) (X := fun b =>
      if b then 1 else 0) (l := 0) (u := 1)
    (fun b _ => by cases b <;> simp) h
  simp only [ex_coin h0 h1, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero,
      mul_sub, exp_sub,
    exp_zero] at bound
  rw [exp_add, ← div_le_iff₀' (exp_pos _), mul_comm p h]
  exact le_of_eq_of_le (by ring) (bound.trans_eq (congrArg exp (by ring)))

end Cslib.CryptoNotes
