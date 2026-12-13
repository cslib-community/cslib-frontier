/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.Probability.PMF.Variance
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Median-of-Means and Median Amplification on Finite PMFs

This module develops a finite-`PMF` Chebyshev inequality in terms of `PMF.expect` and
`PMF.variance` (from `CslibFrontier.Probability.PMF.RealExpect` and
`CslibFrontier.Probability.PMF.Variance`), the Hoeffding-based median-of-means concentration
inequality for arbitrary batch count `γ`, and the Hoeffding median-amplification bound for
arbitrary trial count `ξ`.

Whereas `CslibFrontier.Probability.MedianOfMeans` uses `2 * r` batches and the binomial
`(8 / 9) ^ r` median trick under `3 * variance p f ≤ K * ε ^ 2`, this module handles any batch
count `γ : ℕ` (even or odd) and proves the sharp Hoeffding exponent
`exp (-(γ / 2) * (1 - 2 * σ² / (ε² * β)) ^ 2)` whenever `2 * σ² ≤ ε² * β`.

## Main definitions

- `Cslib.Probability.PMF.medianOfMeansEst`: the median of `γ` disjoint batch means of size `β`.

## Main results

- `Cslib.Probability.PMF.pmf_chebyshev_le`: Chebyshev's inequality for finite `PMF`s in terms of
  `PMF.expect` and `PMF.variance`.
- `Cslib.Probability.PMF.pmf_medianOfMeans_le`: for `0 < β`, `0 < ε`, and `2 * σ² ≤ ε² * β`, the
  median-of-means estimator deviates by at least `ε` with probability at most
  `exp (-(γ / 2) * (1 - 2 * σ² / (ε² * β)) ^ 2)`.
- `Cslib.Probability.PMF.pmf_median_amplification_le_of_le` and
  `Cslib.Probability.PMF.pmf_median_amplification_le`: if each independent trial leaves `[a, b]`
  with probability at most `q ≤ 1 / 2` (in particular `q = 1 / 4`), the median of `ξ` trials leaves
  `[a, b]` with probability at most `exp (-2 * ξ * (1 / 2 - q) ^ 2)` (respectively
  `exp (-(ξ / 8))`).
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators

universe u

variable {α : Type u} [Fintype α]

/-- **Chebyshev's inequality** for a finite `PMF` in terms of `PMF.expect` and `PMF.variance`. -/
theorem pmf_chebyshev_le (p : PMF α) (f : α → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (p.toOuterMeasure {a | ε ≤ |f a - expect p f|}).toReal ≤ variance p f / ε ^ 2 := by
  classical
  rw [toOuterMeasure_toReal_eq_sum_ite]
  exact sum_mul_ite_le_sum_mul_sq_div p f (expect p f) hε
    (fun a => ε ≤ |f a - expect p f|) fun _ ha => ha

omit [Fintype α] in
/-- The median-of-means estimator grouping `β * γ` samples into `γ` disjoint batches of size `β`.
Unlike `Cslib.Probability.medianOfMeans`, the batch count `γ` need not be even. -/
@[expose] noncomputable def medianOfMeansEst {β γ : ℕ} (f : α → ℝ) (ω : Fin γ → Fin β → α) : ℝ :=
  Cslib.median fun i : Fin γ => 𝔼 j : Fin β, f (ω i j)

omit [Fintype α] in
@[simp]
theorem medianOfMeansEst_singleton_batch {γ : ℕ} (f : α → ℝ) (ω : Fin γ → Fin 1 → α) :
    medianOfMeansEst f ω = Cslib.median fun i : Fin γ => f (ω i 0) := by
  simp [medianOfMeansEst]

omit [Fintype α] in
/-- Hoeffding reduction for majority-bad events: if a single-trial bad event has probability at most
`q ≤ 1 / 2` and every outcome in `E` has at least `ξ / 2` bad trials, then `E` has probability at
most `exp (-2 * ξ * (1 / 2 - q) ^ 2)` under `ξ` i.i.d. draws. -/
private theorem pi_of_half_bad_le [Finite α] {ξ : ℕ} (p : PMF α) (bad : α → Prop)
    [DecidablePred bad] {q : ℝ} (hfail : (p.toOuterMeasure {x | bad x}).toReal ≤ q) (hq : q ≤ 1 / 2)
    {E : Set (Fin ξ → α)}
    (hE : ∀ ω ∈ E, ξ ≤ 2 * (Finset.univ.filter fun i : Fin ξ => bad (ω i)).card) :
    ((pi fun _ : Fin ξ => p).toOuterMeasure E).toReal ≤
      Real.exp (-2 * (ξ : ℝ) * (1 / 2 - q) ^ 2) := by
  have : Fintype α := Fintype.ofFinite α
  let score (x : α) : ℝ := if bad x then 1 else 0
  have hscore_mean : ∑ x : α, (p x).toReal * score x ≤ q := by
    rw [toOuterMeasure_toReal_eq_sum_ite] at hfail
    exact hfail
  have hsub : E ⊆
      {ω : Fin ξ → α | (∑ _i : Fin ξ, ∑ x, (p x).toReal * score x) +
        (Fintype.card (Fin ξ) : ℝ) * (1 / 2 - q) ≤ ∑ i : Fin ξ, score (ω i)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hcard : (ξ : ℝ) ≤ 2 * ((Finset.univ.filter fun i : Fin ξ => bad (ω i)).card : ℝ) := by
      exact_mod_cast hE ω hω
    have hsum_eq : ∑ i : Fin ξ, score (ω i) =
        ((Finset.univ.filter fun i : Fin ξ => bad (ω i)).card : ℝ) := by
      simp [score, Finset.sum_boole]
    have hmean_le : (ξ : ℝ) * ∑ x : α, (p x).toReal * score x ≤ (ξ : ℝ) * q :=
      mul_le_mul_of_nonneg_left hscore_mean (Nat.cast_nonneg ξ)
    linarith
  have hhoeff := pi_sum_ge_mean_add_card_mul (fun _ : Fin ξ => p) (fun _ x => score x)
    (fun _ x _ => by dsimp only [score]; split_ifs <;> simp) (sub_nonneg.mpr hq)
  simpa only [Fintype.card_fin] using (toOuterMeasure_toReal_mono _ hsub).trans hhoeff

/-- **Median-of-means concentration inequality** (sharp Hoeffding bound):
if `β > 0`, `ε > 0`, and `2 * σ² ≤ ε² * β`, then for any batch count `γ : ℕ`, the median of `γ`
disjoint batch means of size `β` deviates from the mean `μ` by at least `ε` with probability at
most `exp (-(γ / 2) * (1 - 2 * σ² / (ε² * β)) ^ 2)`. -/
theorem pmf_medianOfMeans_le {β γ : ℕ} (hβ : 0 < β) (p : PMF α) (f : α → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hvar : 2 * variance p f ≤ ε ^ 2 * β) :
    ((pi fun _ : Fin γ => pi fun _ : Fin β => p).toOuterMeasure
      {ω | ε ≤ |medianOfMeansEst f ω - expect p f|}).toReal ≤
        Real.exp (-((γ : ℝ) / 2) * (1 - 2 * variance p f / (ε ^ 2 * β)) ^ 2) := by
  classical
  set μ := expect p f
  set σ2 := variance p f
  set q : PMF (Fin β → α) := pi fun _ : Fin β => p
  let mean (u : Fin β → α) : ℝ := 𝔼 j : Fin β, f (u j)
  have hq_bad : (q.toOuterMeasure {u | ε ≤ |mean u - μ|}).toReal ≤ σ2 / (ε ^ 2 * β) := by
    have hc := pmf_chebyshev_le q mean hε
    have hq_eq : q = iid p β := (iid_eq_pi p β).symm
    rw [hq_eq, expect_iid_expect p hβ f, variance_iid_expect p hβ f, div_div,
      mul_comm (β : ℝ)] at hc
    rwa [hq_eq]
  have hq_half : σ2 / (ε ^ 2 * β) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hmaj : ∀ ω ∈ {ω : Fin γ → Fin β → α | ε ≤ |medianOfMeansEst f ω - μ|},
      γ ≤ 2 * (Finset.univ.filter fun i : Fin γ => ε ≤ |mean (ω i) - μ|).card := by
    intro ω hω
    by_contra hlt
    let good := Finset.univ.filter fun i : Fin γ => |mean (ω i) - μ| < ε
    have hgood_card : γ < 2 * good.card := by
      have hdisj := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin γ)))
        (fun i => ε ≤ |mean (ω i) - μ|)
      have hcompl : (Finset.univ.filter fun i : Fin γ => ¬ε ≤ |mean (ω i) - μ|) = good := by
        ext i; simp [good, not_le]
      rw [hcompl, Finset.card_univ, Fintype.card_fin] at hdisj
      omega
    obtain ⟨i₀, hi₀, hmax⟩ :=
      Finset.exists_max_image good (fun i => |mean (ω i) - μ|) (Finset.card_pos.mp (by omega))
    have hge : Fintype.card (Fin γ) <
        2 * (Finset.univ.filter fun i : Fin γ => |mean (ω i) - μ| ≤ |mean (ω i₀) - μ|).card := by
      rw [Fintype.card_fin]
      have hle_c := Finset.card_le_card (s := good)
        (t := Finset.univ.filter fun i : Fin γ => |mean (ω i) - μ| ≤ |mean (ω i₀) - μ|)
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmax i hi⟩
      omega
    exact not_lt_of_ge ((Set.mem_ofPred.mp hω).trans (Cslib.abs_median_sub_le hge))
      (Finset.mem_filter.mp hi₀).2
  refine (pi_of_half_bad_le q (fun u => ε ≤ |mean u - μ|) hq_bad hq_half hmaj).trans_eq ?_
  congr 1
  ring

omit [Fintype α] in
/-- **General Hoeffding median amplification bound**: if each of `ξ` independent trials leaves
`[a, b]` with probability at most `q ≤ 1 / 2`, then the median of the `ξ` trials leaves `[a, b]`
with probability at most `exp (-2 * ξ * (1 / 2 - q) ^ 2)`. -/
theorem pmf_median_amplification_le_of_le [Finite α] {ξ : ℕ} (p : PMF α) (f : α → ℝ) (a b : ℝ)
    {q : ℝ} (hfail : (p.toOuterMeasure {x | f x < a ∨ b < f x}).toReal ≤ q) (hq : q ≤ 1 / 2) :
    ((pi fun _ : Fin ξ => p).toOuterMeasure
      {ω | Cslib.median (fun i : Fin ξ => f (ω i)) < a ∨
        b < Cslib.median (fun i : Fin ξ => f (ω i))}).toReal ≤
        Real.exp (-2 * (ξ : ℝ) * (1 / 2 - q) ^ 2) := by
  classical
  refine pi_of_half_bad_le p (fun x => f x < a ∨ b < f x) hfail hq fun ω hω => ?_
  by_contra hlt
  have hgood : ξ < 2 * (Finset.univ.filter fun i : Fin ξ => a ≤ f (ω i) ∧ f (ω i) ≤ b).card := by
    have hdisj := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ξ)))
      (fun i => f (ω i) < a ∨ b < f (ω i))
    have hcompl : (Finset.univ.filter fun i : Fin ξ => ¬(f (ω i) < a ∨ b < f (ω i))) =
        Finset.univ.filter fun i : Fin ξ => a ≤ f (ω i) ∧ f (ω i) ≤ b := by
      ext i; simp [not_or, not_lt]
    rw [hcompl, Finset.card_univ, Fintype.card_fin] at hdisj
    omega
  have hlo : Fintype.card (Fin ξ) < 2 * (Finset.univ.filter fun i : Fin ξ => a ≤ f (ω i)).card := by
    rw [Fintype.card_fin]
    have hle := Finset.card_le_card
      (s := Finset.univ.filter fun i : Fin ξ => a ≤ f (ω i) ∧ f (ω i) ≤ b)
      (t := Finset.univ.filter fun i : Fin ξ => a ≤ f (ω i))
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
    omega
  have hhi : Fintype.card (Fin ξ) < 2 * (Finset.univ.filter fun i : Fin ξ => f (ω i) ≤ b).card := by
    rw [Fintype.card_fin]
    have hle := Finset.card_le_card
      (s := Finset.univ.filter fun i : Fin ξ => a ≤ f (ω i) ∧ f (ω i) ≤ b)
      (t := Finset.univ.filter fun i : Fin ξ => f (ω i) ≤ b)
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
    omega
  have h1 := Cslib.le_median hlo
  have h2 := Cslib.median_le hhi
  rcases Set.mem_ofPred.mp hω with hlt_a | hgt_b <;> linarith

omit [Fintype α] in
/-- **Median amplification bound**: if each of `ξ` independent trials lands in `[a, b]` with
probability at least `3 / 4` (failure probability at most `1 / 4`), then the median of the `ξ`
trials fails to lie in `[a, b]` with probability at most `exp (-(ξ / 8))`. -/
theorem pmf_median_amplification_le [Finite α] {ξ : ℕ} (p : PMF α) (f : α → ℝ) (a b : ℝ)
    (hfail : (p.toOuterMeasure {x | f x < a ∨ b < f x}).toReal ≤ 1 / 4) :
    ((pi fun _ : Fin ξ => p).toOuterMeasure
      {ω | Cslib.median (fun i : Fin ξ => f (ω i)) < a ∨
        b < Cslib.median (fun i : Fin ξ => f (ω i))}).toReal ≤
        Real.exp (-((ξ : ℝ) / 8)) := by
  refine (pmf_median_amplification_le_of_le p f a b hfail (by norm_num)).trans_eq ?_
  congr 1
  ring

private example :
    ((pi fun _ : Fin 3 => pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).toOuterMeasure
      {ω | (1 : ℝ) ≤ |medianOfMeansEst (fun b => if b then (1 : ℝ) else 0) ω -
        expect (PMF.uniformOfFintype Bool) (fun b => if b then (1 : ℝ) else 0)|}).toReal ≤
      Real.exp (-((3 : ℝ) / 2) * (1 - 2 * variance (PMF.uniformOfFintype Bool)
        (fun b => if b then (1 : ℝ) else 0) / ((1 : ℝ) ^ 2 * 4)) ^ 2) := by
  refine pmf_medianOfMeans_le (by decide) (PMF.uniformOfFintype Bool)
    (fun b => if b then (1 : ℝ) else 0) one_pos ?_
  have hvar : variance (PMF.uniformOfFintype Bool) (fun b => if b then (1 : ℝ) else 0) = 1 / 4 := by
    simp [variance, expect, PMF.uniformOfFintype_apply]
    norm_num
  rw [hvar]
  norm_num

end Cslib.Probability.PMF
