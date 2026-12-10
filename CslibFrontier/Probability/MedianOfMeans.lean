/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MedianTrick
public import CslibFrontier.Probability.PMF.Variance
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The median-of-means estimator

Given an estimator `g : Ω → ℝ` under a finite distribution `p : PMF Ω`, the **median-of-means**
estimator `Cslib.Probability.medianOfMeans g ω` draws `2 r` independent groups of `k` independent
samples `ω i l` (`Cslib.Probability.medianOfMeansPMF p r k`), averages each group, and reports the
median of the `2 r` averages. Each group average has `k` times smaller variance
(`Cslib.Probability.PMF.variance_iid_expect`, specialized to uniform averages as
`Cslib.Probability.expect_expect_sub_sq`), so by Chebyshev's inequality at most a third of the
groups miss the mean by more than `ε` once `3 * PMF.variance p g ≤ k * ε ^ 2`; the median trick
(`Cslib.Probability.pmf_iid_abs_median_sub_gt_le`) then gives failure probability at most
`(8 / 9) ^ r` (`Cslib.Probability.pmf_medianOfMeans_abs_sub_gt_le`, with simultaneous union bounds
`pmf_medianOfMeans_simultaneous_finset_le` and `pmf_medianOfMeans_simultaneous_le`, and uniform
density form `dens_abs_medianOfMeans_sub_gt_le`). This is the amplification step of the frequency
moment estimators of Alon, Matias and Szegedy [AlonMatiasSzegedy1999, Theorem 2.2].

## Main definitions

* `Cslib.Probability.medianOfMeans`: the median of `2 r` averages of `k` samples.
* `Cslib.Probability.medianOfMeansPMF`: joint `PMF` of `2 r` independent groups of `k` i.i.d.
  samples.

## Main results

* `Cslib.Probability.pmf_medianOfMeans_abs_sub_gt_le`: weighted-`PMF` median-of-means misses the
  mean by more than `ε` with probability at most `(8 / 9) ^ r`.
* `Cslib.Probability.pmf_medianOfMeans_simultaneous_finset_le`,
  `Cslib.Probability.pmf_medianOfMeans_simultaneous_le`: simultaneous union bounds over finitely
  many observables.
* `Cslib.Probability.expect_expect_sub_sq`: the variance of an average of `k` independent uniform
  samples.
* `Cslib.Probability.dens_abs_medianOfMeans_sub_gt_le`: uniform density median-of-means tail bound.

## References

* [N. Alon, Y. Matias, M. Szegedy, *The space complexity of approximating the frequency
  moments*, Theorem 2.2][AlonMatiasSzegedy1999]
* [A. Chakrabarti, *Data Stream Algorithms*, Section 2.4][Chakrabarti2025]
-/

public section

namespace Cslib.Probability

open Finset Fintype
open scoped BigOperators

/-- The **median-of-means** estimate from `2 r` groups of `k` samples of `g`: the median of the
`2 r` group averages. -/
@[expose] noncomputable def medianOfMeans {Ω : Type*} {r k : ℕ} (g : Ω → ℝ)
    (ω : Fin (2 * r) → Fin k → Ω) : ℝ :=
  median fun i => 𝔼 l, g (ω i l)

/-- Joint sampling distribution of `2 r` independent groups, each consisting of `K` i.i.d. draws
from `p`, matching the sample space of `medianOfMeans`. -/
@[expose] noncomputable def medianOfMeansPMF {α : Type*} (p : PMF α) (r K : ℕ) :
    PMF (Fin (2 * r) → Fin K → α) :=
  PMF.iid (PMF.iid p K) (2 * r)

/-- **Median of means for finite `PMF`** [AlonMatiasSzegedy1999, Theorem 2.2]: if `0 < K`,
`0 ≤ ε`, and `3 * PMF.variance p g ≤ K * ε ^ 2`, then `medianOfMeans g` misses `PMF.expect p g`
by more than `ε` under `medianOfMeansPMF p r K` with probability at most `(8 / 9) ^ r`. -/
theorem pmf_medianOfMeans_abs_sub_gt_le {α : Type*} [Fintype α] (p : PMF α)
    {r K : ℕ} (hK : 0 < K) (g : α → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 3 * PMF.variance p g ≤ (K : ℝ) * ε ^ 2) :
    ((medianOfMeansPMF p r K).toOuterMeasure
      {ω | ε < |medianOfMeans g ω - PMF.expect p g|}).toReal ≤ (8 / 9) ^ r := by
  have hbatch :
      ((PMF.iid p K).toOuterMeasure
        {v | ε < |(𝔼 l, g (v l)) - PMF.expect p g|}).toReal ≤ 1 / 3 := by
    rcases hε.eq_or_lt with rfl | hε'
    · have h0 : PMF.variance p g = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      have hconst : ∀ x ∈ p.support, g x = PMF.expect p g := fun x hx => by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).mp h0 x (mem_univ x)
        have hpos : (p x).toReal ≠ 0 :=
          ENNReal.toReal_ne_zero.mpr ⟨(p.mem_support_iff x).mp hx, p.apply_ne_top x⟩
        exact sub_eq_zero.mp <| (pow_eq_zero_iff two_ne_zero).mp <|
          (mul_eq_zero.mp hterm).resolve_left hpos
      have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      have hzero : (PMF.iid p K).toOuterMeasure
          {v | (0 : ℝ) < |(𝔼 l, g (v l)) - PMF.expect p g|} = 0 :=
        PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun v hv => by
          have hv' : ∀ l, g (v l) = PMF.expect p g :=
            fun l => hconst (v l) ((PMF.mem_support_iid_iff p v).mp hv l)
          simp [hv']
      rw [hzero, ENNReal.toReal_zero]
      positivity
    · have hdenom : 0 < (K : ℝ) * ε ^ 2 := mul_pos (Nat.cast_pos.mpr hK) (sq_pos_of_pos hε')
      refine (PMF.iid_expect_abs_sub_gt_le p hK g hε').trans ?_
      rw [div_le_div_iff₀ hdenom (by norm_num : (0 : ℝ) < 3)]
      linarith
  have hmed := pmf_iid_abs_median_sub_gt_le (PMF.iid p K)
    (fun v => 𝔼 l, g (v l)) hbatch (by norm_num) r
  simpa only [medianOfMeansPMF, medianOfMeans,
    show (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 8 / 9 by norm_num] using hmed

/-- Simultaneous weighted-`PMF` median-of-means bound over a finite index set `J`: if every
`j ∈ J` satisfies `PMF.variance p (g j) ≤ V` and `3 * V ≤ K * ε ^ 2`, then the probability that
any `j ∈ J` misses its mean by more than `ε` is at most `J.card * (8 / 9) ^ r`. -/
theorem pmf_medianOfMeans_simultaneous_finset_le {α γ : Type*} [Fintype α] (p : PMF α)
    (J : Finset γ) (g : γ → α → ℝ) {r K : ℕ} (hK : 0 < K) {V ε : ℝ} (hε : 0 ≤ ε)
    (hvar : ∀ j ∈ J, PMF.variance p (g j) ≤ V) (hKV : 3 * V ≤ (K : ℝ) * ε ^ 2) :
    ((medianOfMeansPMF p r K).toOuterMeasure
      {ω | ∃ j ∈ J, ε < |medianOfMeans (g j) ω - PMF.expect p (g j)|}).toReal ≤
      (J.card : ℝ) * (8 / 9) ^ r :=
  PMF.toOuterMeasure_toReal_le_card_mul (medianOfMeansPMF p r K) J
    (fun j => {ω | ε < |medianOfMeans (g j) ω - PMF.expect p (g j)|})
    (fun _ hω => hω)
    (fun j hj => pmf_medianOfMeans_abs_sub_gt_le p hK (g j) hε (by linarith [hvar j hj]))

/-- Simultaneous weighted-`PMF` median-of-means bound over a finite index type `β`. -/
theorem pmf_medianOfMeans_simultaneous_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : β → α → ℝ) {r K : ℕ} (hK : 0 < K) {V ε : ℝ} (hε : 0 ≤ ε)
    (hvar : ∀ j : β, PMF.variance p (g j) ≤ V) (hKV : 3 * V ≤ (K : ℝ) * ε ^ 2) :
    ((medianOfMeansPMF p r K).toOuterMeasure
      {ω | ∃ j : β, ε < |medianOfMeans (g j) ω - PMF.expect p (g j)|}).toReal ≤
      (Fintype.card β : ℝ) * (8 / 9) ^ r := by
  simpa only [Finset.mem_univ, true_and, Finset.card_univ] using
    pmf_medianOfMeans_simultaneous_finset_le p Finset.univ g (r := r) hK hε
      (fun j _ => hvar j) hKV

variable {Ω : Type*} [Fintype Ω]

/-- The average of `k` independent samples of `g` has `k` times smaller variance. -/
theorem expect_expect_sub_sq [Nonempty Ω] {k : ℕ} [NeZero k] (g : Ω → ℝ) :
    𝔼 ω : Fin k → Ω, (𝔼 l, g (ω l) - 𝔼 x, g x) ^ 2 = (𝔼 x, (g x - 𝔼 y, g y) ^ 2) / k := by
  have h := PMF.variance_iid_expect (PMF.uniformOfFintype Ω) (NeZero.pos k) g
  rw [PMF.variance, PMF.expect_iid_expect _ (NeZero.pos k), PMF.iid_uniformOfFintype,
    PMF.expect_uniformOfFintype, PMF.variance_uniformOfFintype] at h
  rw [← PMF.expect_uniformOfFintype]
  exact h

/-- **Median of means** [AlonMatiasSzegedy1999, Theorem 2.2]: if `g` has variance at most
`k t² / 3` (`0 ≤ t`), the median of `2 r` averages of `k` independent samples of `g` is farther
than `t` from the mean of `g` for at most an `(8 / 9) ^ r` fraction of the samples. -/
theorem dens_abs_medianOfMeans_sub_gt_le [Nonempty Ω] {r k : ℕ} [NeZero k] (g : Ω → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hvar : 3 * 𝔼 x, (g x - 𝔼 y, g y) ^ 2 ≤ k * t ^ 2) :
    (dens {ω : Fin (2 * r) → Fin k → Ω | t < |medianOfMeans g ω - 𝔼 x, g x|} : ℝ) ≤
      (8 / 9) ^ r := by
  classical
  have h := pmf_medianOfMeans_abs_sub_gt_le (PMF.uniformOfFintype Ω) (r := r) (NeZero.pos k) g
    ht (by rwa [PMF.variance_uniformOfFintype])
  rw [medianOfMeansPMF, PMF.iid_uniformOfFintype, PMF.iid_uniformOfFintype,
    PMF.expect_uniformOfFintype, PMF.toOuterMeasure_uniformOfFintype_toReal] at h
  simpa only [Finset.nnratCast_dens, Set.mem_ofPred_eq] using h

end Cslib.Probability
