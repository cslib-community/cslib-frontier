/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Probability.Chernoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein–Chernoff Bounds, Sampling Without Replacement, and Fourier Sampling Tails

This module provides reusable finite-probability concentration inequalities on `PMF` spaces:

* **Bernoulli trials and multiplicative Chernoff bounds** (`bernoulliPMF`, `chernoff_lower_tail`).
* **Bernstein–Chernoff upper, lower, and two-sided tails** for independent `[0, 1]`-valued random
  variables (`pi_sum_ge_add_bernstein`, `pi_sum_le_sub_bernstein`,
  `bernoulli_sum_abs_sub_ge_bernstein`, `bernoulli_sum_ge_add_bernstein`).
* **Hoeffding's convex comparison for sampling without replacement** (`powersetCardPMF`,
  `hoeffding_without_replacement_convex`, `hoeffding_without_replacement_expect`,
  `hoeffding_without_replacement_ge`, `hoeffding_without_replacement_le`,
  `hoeffding_without_replacement_abs_sub_ge`): the average of any convex function of the sum over a
  uniformly random `t`-element subset of a finite population is bounded above by the corresponding
  expectation under independent sampling with replacement, yielding multiplicative concentration
  bounds for sampling without replacement.
* **Squared Fourier sampling tail bound** (`fourierSamplingPMF`, `fourier_sampling_large_coeff`):
  drawing a parity `S` from the squared Fourier spectrum `S ↦ f̂(S)^2` of a Boolean function
  `f : {0, 1}^n → {-1, +1}` produces `|f̂(S)| ≥ γ · 2^(-n/2)` with probability at least `1 - γ^2`.

## Main definitions

* `Cslib.Probability.PMF.bernoulliPMF`: Bernoulli distribution on `Bool`.
* `Cslib.Probability.PMF.powersetCardPMF`: uniform distribution on `t`-element subsets of a
  finite type.
* `Cslib.Probability.PMF.fourierSamplingPMF`: squared Fourier distribution on
  `Finset (Fin n)`.

## Main results

* `Cslib.Probability.PMF.chernoff_lower_tail`
* `Cslib.Probability.PMF.pi_sum_ge_add_bernstein`
* `Cslib.Probability.PMF.pi_sum_le_sub_bernstein`
* `Cslib.Probability.PMF.bernoulli_sum_abs_sub_ge_bernstein`
* `Cslib.Probability.PMF.hoeffding_without_replacement_convex`
* `Cslib.Probability.PMF.hoeffding_without_replacement_expect`
* `Cslib.Probability.PMF.hoeffding_without_replacement_abs_sub_ge`
* `Cslib.Probability.PMF.fourier_sampling_large_coeff`
-/

public section

namespace Cslib.Probability.PMF

open Finset Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Bernoulli trials and Bernstein–Chernoff bounds -/

/-- The Bernoulli distribution on `Bool` returning `true` with probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
      add_sub_cancel, ENNReal.ofReal_one]

@[simp]
theorem bernoulliPMF_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 true = ENNReal.ofReal p := by
  simp [bernoulliPMF]

@[simp]
theorem bernoulliPMF_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := by
  simp [bernoulliPMF]

/-- The `{0, 1}` indicator of a Boolean value as a real number. -/
def boolInd (b : Bool) : ℝ := if b then 1 else 0

@[simp]
theorem boolInd_true : boolInd true = 1 := by simp [boolInd]

@[simp]
theorem boolInd_false : boolInd false = 0 := by simp [boolInd]

theorem boolInd_mem_Icc (b : Bool) : boolInd b ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> norm_num [boolInd]

theorem sum_bernoulliPMF_mul_boolInd {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal * boolInd b = p := by
  rw [Fintype.sum_bool]
  simp [bernoulliPMF, boolInd, ENNReal.toReal_ofReal hp0]

/-- Lower-tail multiplicative Chernoff bound for `k` i.i.d. Bernoulli(`p`) random variables with
mean `μ = p * k`. -/
theorem chernoff_lower_tail (k : ℕ) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ) :
    ((pi fun _ : Fin k => bernoulliPMF p hp0 hp1).toOuterMeasure
      {x | ∑ i : Fin k, boolInd (x i) ≤ (1 - δ) * (p * k)}).toReal ≤
      Real.exp (-(δ ^ 2 * (p * k) / 2)) := by
  have hmean :
      ∑ _i : Fin k, ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal * boolInd b = p * k := by
    simp_rw [sum_bernoulliPMF_mul_boolInd hp0 hp1]
    simp [mul_comm]
  exact pi_sum_le_one_sub_mul (fun _ : Fin k => bernoulliPMF p hp0 hp1) (fun _ => boolInd)
    (fun _ b _ => boolInd_mem_Icc b) hmean.symm.le hδ

private theorem bernstein_log_ineq {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 * (1 + x / 3)) ≤ (1 + x) * Real.log (1 + x) - x := by
  let g : ℝ → ℝ := fun u => (1 + u) * Real.log (1 + u) - u - 3 * u ^ 2 / (6 + 2 * u)
  let g' : ℝ → ℝ := fun u => Real.log (1 + u) - (3 / 2) * (6 * u + u ^ 2) / (3 + u) ^ 2
  have hg'_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt g' (1 / (1 + u) - 27 / (3 + u) ^ 3) u := by
    intro u hu
    have h1 : (0 : ℝ) < 1 + u := by linarith [Set.mem_Ici.mp hu]
    have h3 : (0 : ℝ) < 3 + u := by linarith [Set.mem_Ici.mp hu]
    have hlog : HasDerivAt (fun v => Real.log (1 + v)) (1 / (1 + u)) u := by
      have h := ((hasDerivAt_id u).const_add 1).log h1.ne'
      simpa [one_div] using h
    have hnum : HasDerivAt (fun v => (3 / 2 : ℝ) * (6 * v + v ^ 2))
        ((3 / 2 : ℝ) * (6 + 2 * u)) u := by
      have ha : HasDerivAt (fun v : ℝ => 6 * v) 6 u := by simpa using (hasDerivAt_id u).const_mul 6
      have hb : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u)
      exact (ha.add hb).const_mul (3 / 2)
    have hden : HasDerivAt (fun v : ℝ => (3 + v) ^ 2) (2 * (3 + u)) u := by
      have h : HasDerivAt (fun v : ℝ => (3 + v) ^ 2) ((2 : ℕ) * (3 + u) ^ (2 - 1) * 1) u :=
        ((hasDerivAt_id u).const_add (3 : ℝ)).pow 2
      convert h using 1
      ring
    have hq := hnum.div hden (pow_ne_zero 2 h3.ne')
    have hsimp :
        ((3 / 2 : ℝ) * (6 + 2 * u) * (3 + u) ^ 2 -
            (3 / 2) * (6 * u + u ^ 2) * (2 * (3 + u))) / ((3 + u) ^ 2) ^ 2 =
          27 / (3 + u) ^ 3 := by
      have h3ne : (3 + u : ℝ) ≠ 0 := h3.ne'
      field_simp [h3ne]
      ring
    rw [hsimp] at hq
    exact hlog.sub hq
  have hg'_nonneg : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ g' u := by
    have hmono : MonotoneOn g' (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun u hu => (hg'_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hg'_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu0 : 0 ≤ u := interior_subset hu
        rw [(hg'_deriv u hu0).deriv]
        have h1 : (0 : ℝ) < 1 + u := by linarith
        have h3 : (0 : ℝ) < 3 + u := by linarith
        rw [sub_nonneg, div_le_div_iff₀ (pow_pos h3 3) h1]
        nlinarith [sq_nonneg u]
    intro u hu
    have h0 : g' 0 = 0 := by simp [g']
    simpa [h0] using hmono (Set.mem_Ici.mpr le_rfl) hu hu
  have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' u) u := by
    intro u hu
    have h1 : (0 : ℝ) < 1 + u := by linarith [Set.mem_Ici.mp hu]
    have h3 : (0 : ℝ) < 3 + u := by linarith [Set.mem_Ici.mp hu]
    have h6 : (0 : ℝ) < 6 + 2 * u := by linarith [Set.mem_Ici.mp hu]
    have hmul : HasDerivAt (fun v => (1 + v) * Real.log (1 + v)) (Real.log (1 + u) + 1) u := by
      have hl : HasDerivAt (fun v => 1 + v) 1 u := by simpa using (hasDerivAt_id u).const_add 1
      have hr : HasDerivAt (fun v => Real.log (1 + v)) (1 / (1 + u)) u := by
        simpa [one_div] using ((hasDerivAt_id u).const_add 1).log h1.ne'
      have h := hl.mul hr
      have hne : (1 + u : ℝ) ≠ 0 := h1.ne'
      convert h using 1
      field_simp [hne]
    have hsub := hmul.sub (hasDerivAt_id u)
    have hq : HasDerivAt (fun v => 3 * v ^ 2 / (6 + 2 * v))
        ((3 / 2 : ℝ) * (6 * u + u ^ 2) / (3 + u) ^ 2) u := by
      have hn : HasDerivAt (fun v : ℝ => 3 * v ^ 2) (6 * u) u := by
        convert (hasDerivAt_pow 2 u).const_mul (3 : ℝ) using 1
        ring
      have hd : HasDerivAt (fun v : ℝ => 6 + 2 * v) 2 u := by
        simpa using ((hasDerivAt_id u).const_mul 2).const_add 6
      have h := hn.div hd h6.ne'
      convert h using 1
      have h3ne : (3 + u : ℝ) ≠ 0 := h3.ne'
      have h6ne : (6 + 2 * u : ℝ) ≠ 0 := h6.ne'
      field_simp [h3ne, h6ne]
      ring
    have hg_eq : g = (fun v => (1 + v) * Real.log (1 + v)) - id -
        fun v => 3 * v ^ 2 / (6 + 2 * v) := by
      funext v; simp [g]
    have hg'_eq : g' u = Real.log (1 + u) + 1 - 1 - (3 / 2) * (6 * u + u ^ 2) / (3 + u) ^ 2 := by
      dsimp only [g']; ring
    rw [hg_eq, hg'_eq]
    exact hsub.sub hq
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hg_deriv u hu0).deriv]
      exact hg'_nonneg u hu0
  have hgx : 0 ≤ g x := by
    have h0 : g 0 = 0 := by simp [g]
    simpa [h0] using hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
  have heq : x ^ 2 / (2 * (1 + x / 3)) = 3 * x ^ 2 / (6 + 2 * x) := by
    have hne : (6 + 2 * x : ℝ) ≠ 0 := by linarith
    have hne2 : (2 * (1 + x / 3) : ℝ) ≠ 0 := by linarith
    field_simp [hne, hne2]
    ring
  rw [heq]
  linarith [hgx]

/-- **Bernstein–Chernoff upper tail** for independent `[0, 1]`-valued random variables:
`Pr[X - μ ≥ t] ≤ exp(-t^2 / (2 * (μ + t / 3)))` for all `t ≥ 0`. -/
theorem pi_sum_ge_add_bernstein {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    ((pi p).toOuterMeasure
      {x | (∑ i, ∑ a, (p i a).toReal * score i a) + t ≤ ∑ i, score i (x i)}).toReal ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, ∑ a, (p i a).toReal * score i a) + t / 3)))) := by
  set μ := ∑ i, ∑ a, (p i a).toReal * score i a
  have hμ0 : 0 ≤ μ := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => ?_
    by_cases ha : a ∈ (p i).support
    · exact mul_nonneg ENNReal.toReal_nonneg (hscore i a ha).1
    · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, ENNReal.toReal_zero, zero_mul]
  rcases eq_or_lt_of_le hμ0 with hμ_zero | hμ_pos
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · refine (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans ?_
      simp [← hμ_zero]
    · have hzero :
          (pi p).toOuterMeasure {x | μ + t ≤ ∑ i, score i (x i)} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro x hsupp hx
        have hxi (i : ι) : score i (x i) = 0 := by
          have hi : x i ∈ (p i).support := (mem_support_pi_iff p x).mp hsupp i
          have hterm_zero : ∑ a, (p i a).toReal * score i a = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (s := univ) fun j _ =>
              Finset.sum_nonneg fun a _ => by
                by_cases ha : a ∈ (p j).support
                · exact mul_nonneg ENNReal.toReal_nonneg (hscore j a ha).1
                · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, ENNReal.toReal_zero, zero_mul]).mp
              hμ_zero.symm i (mem_univ i)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg (s := univ) fun a _ => by
            by_cases ha : a ∈ (p i).support
            · exact mul_nonneg ENNReal.toReal_nonneg (hscore i a ha).1
            · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, ENNReal.toReal_zero, zero_mul]).mp
            hterm_zero (x i) (mem_univ (x i))
          have hp_pos : 0 < (p i (x i)).toReal :=
            ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hi) (PMF.apply_ne_top _ _)
          exact (mul_eq_zero.mp h2).resolve_left hp_pos.ne'
        have hsum0 : ∑ i, score i (x i) = 0 := Finset.sum_eq_zero fun i _ => hxi i
        linarith [Set.mem_ofPred.mp hx]
      rw [hzero, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · set δ := t / μ
    have hδ : 0 ≤ δ := div_nonneg ht hμ_pos.le
    have hμδ : (1 + δ) * μ = μ + t := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
    have hsharp := pi_sum_ge_one_add_mul_le_exp_log p score hscore (μ := μ) le_rfl hδ
    rw [hμδ] at hsharp
    refine hsharp.trans (Real.exp_le_exp.mpr ?_)
    have hineq := bernstein_log_ineq hδ
    have hmul := mul_le_mul_of_nonneg_left hineq hμ_pos.le
    have heq : μ * (δ ^ 2 / (2 * (1 + δ / 3))) = t ^ 2 / (2 * (μ + t / 3)) := by
      dsimp only [δ]
      have hden1 : (μ + t / 3 : ℝ) ≠ 0 := by linarith
      have hden2 : (1 + t / μ / 3 : ℝ) ≠ 0 := by positivity
      field_simp [hμ_pos.ne', hden1, hden2]
    linarith

/-- **Bernstein–Chernoff lower tail** for independent `[0, 1]`-valued random variables:
`Pr[X ≤ μ - t] ≤ exp(-t^2 / (2 * (μ + t / 3)))` for all `t ≥ 0`. -/
theorem pi_sum_le_sub_bernstein {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    ((pi p).toOuterMeasure
      {x | ∑ i, score i (x i) ≤ (∑ i, ∑ a, (p i a).toReal * score i a) - t}).toReal ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, ∑ a, (p i a).toReal * score i a) + t / 3)))) := by
  set μ := ∑ i, ∑ a, (p i a).toReal * score i a
  have hμ0 : 0 ≤ μ := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => ?_
    by_cases ha : a ∈ (p i).support
    · exact mul_nonneg ENNReal.toReal_nonneg (hscore i a ha).1
    · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, ENNReal.toReal_zero, zero_mul]
  rcases eq_or_lt_of_le hμ0 with hμ_zero | hμ_pos
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · refine (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans ?_
      simp [← hμ_zero]
    · have hzero : (pi p).toOuterMeasure {x | ∑ i, score i (x i) ≤ μ - t} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro x hsupp hx
        have hnonneg : 0 ≤ ∑ i, score i (x i) :=
          Finset.sum_nonneg fun i _ => (hscore i (x i) ((mem_support_pi_iff p x).mp hsupp i)).1
        linarith [Set.mem_ofPred.mp hx]
      rw [hzero, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · set δ := t / μ
    have hδ : 0 ≤ δ := div_nonneg ht hμ_pos.le
    have hμδ : (1 - δ) * μ = μ - t := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
    have hlow := pi_sum_le_one_sub_mul p score hscore (μ := μ) le_rfl hδ
    rw [hμδ] at hlow
    refine hlow.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_le_neg_iff]
    have hsq : δ ^ 2 * μ / 2 = t ^ 2 / (2 * μ) := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
    rw [hsq]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)

/-- Two-sided Bernstein–Chernoff bound for `k` i.i.d. Bernoulli(`p`) random variables with mean
`μ = p * k`: `Pr[|X - μ| ≥ t] ≤ 2 * exp(-t^2 / (2 * (μ + t / 3)))` for all `t ≥ 0`. -/
theorem bernoulli_sum_abs_sub_ge_bernstein (k : ℕ) {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : 0 ≤ t) :
    ((pi fun _ : Fin k => bernoulliPMF p hp0 hp1).toOuterMeasure
      {x | t ≤ |∑ i : Fin k, boolInd (x i) - p * k|}).toReal ≤
      2 * Real.exp (-(t ^ 2 / (2 * (p * k + t / 3)))) := by
  have hmean :
      ∑ _i : Fin k, ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal * boolInd b = p * k := by
    simp_rw [sum_bernoulliPMF_mul_boolInd hp0 hp1]
    simp [mul_comm]
  have hunion := toOuterMeasure_abs_sub_ge_toReal_le
    (pi fun _ : Fin k => bernoulliPMF p hp0 hp1) (fun x => ∑ i : Fin k, boolInd (x i)) (p * k) t
  have hup := pi_sum_ge_add_bernstein (fun _ : Fin k => bernoulliPMF p hp0 hp1)
    (fun _ => boolInd) (fun _ b _ => boolInd_mem_Icc b) ht
  have hlo := pi_sum_le_sub_bernstein (fun _ : Fin k => bernoulliPMF p hp0 hp1)
    (fun _ => boolInd) (fun _ b _ => boolInd_mem_Icc b) ht
  rw [hmean] at hup hlo
  linarith

/-- One-sided upper-tail Bernstein–Chernoff bound for `k` i.i.d. Bernoulli(`p`) random variables. -/
theorem bernoulli_sum_ge_add_bernstein (k : ℕ) {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : 0 ≤ t) :
    ((pi fun _ : Fin k => bernoulliPMF p hp0 hp1).toOuterMeasure
      {x | p * k + t ≤ ∑ i : Fin k, boolInd (x i)}).toReal ≤
      Real.exp (-(t ^ 2 / (2 * (p * k + t / 3)))) := by
  have hmean :
      ∑ _i : Fin k, ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal * boolInd b = p * k := by
    simp_rw [sum_bernoulliPMF_mul_boolInd hp0 hp1]
    simp [mul_comm]
  have hup := pi_sum_ge_add_bernstein (fun _ : Fin k => bernoulliPMF p hp0 hp1)
    (fun _ => boolInd) (fun _ b _ => boolInd_mem_Icc b) ht
  rwa [hmean] at hup

/-! ### Sampling without replacement: Hoeffding's convex comparison and concentration -/

/-- The uniform distribution on `t`-element subsets of a finite type `V` (for `t ≤ card V`). -/
noncomputable def powersetCardPMF (V : Type*) [Fintype V] (t : ℕ) (ht : t ≤ Fintype.card V) :
    PMF {R : Finset V // R ∈ (univ : Finset V).powersetCard t} :=
  have : Nonempty {R : Finset V // R ∈ (univ : Finset V).powersetCard t} := by
    obtain ⟨R, hR⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V)) (by simpa using ht)
    exact ⟨⟨R, Finset.mem_powersetCard.mpr hR⟩⟩
  uniformOfFintype _

private theorem card_filter_subset_powersetCard {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (S : Finset V) (hS : S.card ≤ t) :
    ((univ : Finset V).powersetCard t |>.filter (fun R => S ⊆ R)).card =
      (Fintype.card V - S.card).choose (t - S.card) := by
  have hcard : ((univ \ S).powersetCard (t - S.card)).card =
      (Fintype.card V - S.card).choose (t - S.card) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ]
  rw [← hcard]
  refine Finset.card_bij (fun R _ => R \ S) ?_ ?_ ?_
  · intro R hR
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ R) subset_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hR.2, hR.1.2]
  · intro R₁ hR₁ R₂ hR₂ heq
    rw [Finset.mem_filter] at hR₁ hR₂
    rw [← Finset.sdiff_union_of_subset hR₁.2, ← Finset.sdiff_union_of_subset hR₂.2, heq]
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hdisj : Disjoint T S := by
      rw [Finset.disjoint_left]
      intro x hxT hxS
      exact (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxS
    refine ⟨T ∪ S, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hT.2, Nat.sub_add_cancel hS]
    · exact Finset.union_sdiff_cancel_right hdisj

/-- **Hoeffding's convex comparison theorem**: for any convex function `φ : ℝ → ℝ`, any real-valued
function `F` on a finite set `V`, and `0 < t ≤ card V`, the average of `φ (∑_{x ∈ R} F x)` over
`t`-element subsets `R ⊆ V` is at most the average of `φ (∑_{i : Fin t} F (w i))` over independent
uniform tuples `w : Fin t → V`. -/
theorem hoeffding_without_replacement_convex {V : Type*} [Fintype V]
    (F : V → ℝ) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {t : ℕ}
    (ht0 : 0 < t) (ht : t ≤ Fintype.card V) :
    (∑ R ∈ (univ : Finset V).powersetCard t, φ (∑ x ∈ R, F x)) /
        ((Fintype.card V).choose t : ℝ) ≤
      (∑ w : Fin t → V, φ (∑ i : Fin t, F (w i))) / ((Fintype.card V : ℝ) ^ t) := by
  classical
  set N := Fintype.card V
  have hN_pos : 0 < N := lt_of_lt_of_le ht0 ht
  have hchoose_pos : 0 < (N.choose t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hNt_pos : (0 : ℝ) < (N : ℝ) ^ t := by positivity
  let img (w : Fin t → V) : Finset V := univ.image w
  let K (R : Finset V) (w : Fin t → V) : ℝ :=
    if img w ⊆ R then
      (N.choose t : ℝ) / ((N : ℝ) ^ t * ((N - (img w).card).choose (t - (img w).card) : ℝ))
    else 0
  have himg_le (w : Fin t → V) : (img w).card ≤ t := by
    simpa [img] using Finset.card_image_le (s := (univ : Finset (Fin t))) (f := w)
  have hK_nonneg (R : Finset V) (w : Fin t → V) : 0 ≤ K R w := by
    dsimp only [K]
    split_ifs
    · positivity
    · exact le_rfl
  have hK_col (w : Fin t → V) :
      ∑ R ∈ (univ : Finset V).powersetCard t, K R w = (N.choose t : ℝ) / (N : ℝ) ^ t := by
    have hk_le : (img w).card ≤ t := himg_le w
    have hdenom_pos : 0 < ((N - (img w).card).choose (t - (img w).card) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right ht _))
    dsimp only [K]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_subset_powersetCard t (img w) hk_le]
    change (((N - (img w).card).choose (t - (img w).card) : ℕ) : ℝ) *
      ((N.choose t : ℝ) / ((N : ℝ) ^ t * ((N - (img w).card).choose (t - (img w).card) : ℝ))) =
      (N.choose t : ℝ) / (N : ℝ) ^ t
    field_simp [hdenom_pos.ne', hNt_pos.ne']
  have hK_row_eq (R₁ R₂ : Finset V) (hR₁ : R₁.card = t) (hR₂ : R₂.card = t) :
      ∑ w : Fin t → V, K R₁ w = ∑ w : Fin t → V, K R₂ w := by
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm V, R₁.map σ.toEmbedding = R₂ := by
      have hc1 : (univ \ R₁).card = (univ \ R₂).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_sdiff_of_subset (Finset.subset_univ _), hR₁, hR₂]
      let e₁ : {x // x ∈ R₁} ≃ {x // x ∈ R₂} :=
        Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using hR₁.trans hR₂.symm)
      let e₂ : {x // x ∉ R₁} ≃ {x // x ∉ R₂} :=
        Fintype.equivOfCardEq (by
          have h1 : Fintype.card {x // x ∉ R₁} = (univ \ R₁).card := by
            rw [Fintype.card_subtype]
            congr 1; ext x; simp
          have h2 : Fintype.card {x // x ∉ R₂} = (univ \ R₂).card := by
            rw [Fintype.card_subtype]
            congr 1; ext x; simp
          rw [h1, h2, hc1])
      let f : V → V := fun x => if h : x ∈ R₁ then (e₁ ⟨x, h⟩).val else (e₂ ⟨x, h⟩).val
      have hf_bij : Function.Bijective f := by
        refine ⟨?_, ?_⟩
        · intro x y hxy
          dsimp only [f] at hxy
          by_cases hx : x ∈ R₁ <;> by_cases hy : y ∈ R₁
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact congrArg Subtype.val (e₁.injective (Subtype.ext hxy))
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact absurd (hxy ▸ (e₁ ⟨x, hx⟩).property) (e₂ ⟨y, hy⟩).property
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact absurd (hxy.symm ▸ (e₁ ⟨y, hy⟩).property) (e₂ ⟨x, hx⟩).property
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact congrArg Subtype.val (e₂.injective (Subtype.ext hxy))
        · intro y
          by_cases hy : y ∈ R₂
          · refine ⟨(e₁.symm ⟨y, hy⟩).val, ?_⟩
            dsimp only [f]
            rw [dite_eq_left (e₁.symm ⟨y, hy⟩).property]
            simp
          · refine ⟨(e₂.symm ⟨y, hy⟩).val, ?_⟩
            dsimp only [f]
            rw [dite_eq_right (e₂.symm ⟨y, hy⟩).property]
            simp
      refine ⟨Equiv.ofBijective f hf_bij, ?_⟩
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        change (if h : x ∈ R₁ then (e₁ ⟨x, h⟩).val else (e₂ ⟨x, h⟩).val) ∈ R₂
        rw [dite_eq_left hx]
        exact (e₁ ⟨x, hx⟩).property
      · intro hy
        refine ⟨(e₁.symm ⟨y, hy⟩).val, (e₁.symm ⟨y, hy⟩).property, ?_⟩
        change (if h : (e₁.symm ⟨y, hy⟩).val ∈ R₁ then (e₁ ⟨_, h⟩).val else (e₂ ⟨_, h⟩).val) = y
        rw [dite_eq_left (e₁.symm ⟨y, hy⟩).property]
        simp
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin t)) σ) _ _ fun w => ?_
    have himg_eq : img (σ ∘ w) = (img w).map σ.toEmbedding := by
      ext y
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding, Function.comp_apply]
      constructor
      · rintro ⟨a, ha⟩; exact ⟨w a, ⟨a, rfl⟩, ha⟩
      · rintro ⟨_, ⟨a, rfl⟩, ha⟩; exact ⟨a, ha⟩
    have hcard_eq : (img (σ ∘ w)).card = (img w).card := by
      rw [himg_eq, Finset.card_map]
    have hsub_iff : img (σ ∘ w) ⊆ R₂ ↔ img w ⊆ R₁ := by
      rw [himg_eq, ← hσ]
      constructor
      · intro h x hx
        obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp (h (Finset.mem_map_of_mem _ hx))
        exact (σ.injective hzx) ▸ hz
      · intro h y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact Finset.mem_map_of_mem _ (h hx)
    change K R₁ w = K R₂ (σ ∘ w)
    dsimp only [K]
    simp only [hcard_eq, hsub_iff]
  have hK_row (R : Finset V) (hR : R ∈ (univ : Finset V).powersetCard t) :
      ∑ w : Fin t → V, K R w = 1 := by
    have hcardR : R.card = t := (Finset.mem_powersetCard.mp hR).2
    have htot :
        ∑ R' ∈ (univ : Finset V).powersetCard t, ∑ w : Fin t → V, K R' w =
          (N.choose t : ℝ) := by
      rw [Finset.sum_comm]
      simp only [hK_col, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      change (N : ℝ) ^ t * ((N.choose t : ℝ) / (N : ℝ) ^ t) = (N.choose t : ℝ)
      field_simp [hNt_pos.ne']
    have hconst :
        ∑ R' ∈ (univ : Finset V).powersetCard t, ∑ w : Fin t → V, K R' w =
          (N.choose t : ℝ) * ∑ w : Fin t → V, K R w := by
      calc ∑ R' ∈ (univ : Finset V).powersetCard t, ∑ w : Fin t → V, K R' w
          = ∑ _R' ∈ (univ : Finset V).powersetCard t, ∑ w : Fin t → V, K R w :=
            Finset.sum_congr rfl fun R' hR' =>
              hK_row_eq R' R (Finset.mem_powersetCard.mp hR').2 hcardR
        _ = (N.choose t : ℝ) * ∑ w : Fin t → V, K R w := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
    nlinarith
  have hK_mean (R : Finset V) (hR : R ∈ (univ : Finset V).powersetCard t) :
      ∑ w : Fin t → V, K R w * ∑ i : Fin t, F (w i) = ∑ x ∈ R, F x := by
    have hcardR : R.card = t := (Finset.mem_powersetCard.mp hR).2
    have hmarg (i : Fin t) (x y : V) (hx : x ∈ R) (hy : y ∈ R) :
        ∑ w : Fin t → V, (if w i = x then K R w else 0) =
          ∑ w : Fin t → V, (if w i = y then K R w else 0) := by
      let σ : Equiv.Perm V := Equiv.swap x y
      refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin t)) σ) _ _ fun w => ?_
      have hK_inv : K R (σ ∘ w) = K R w := by
        have himg_eq : img (σ ∘ w) = (img w).map σ.toEmbedding := by
          ext z
          simp only [img, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
            Equiv.coe_toEmbedding, Function.comp_apply]
          constructor
          · rintro ⟨a, ha⟩; exact ⟨w a, ⟨a, rfl⟩, ha⟩
          · rintro ⟨_, ⟨a, rfl⟩, ha⟩; exact ⟨a, ha⟩
        have hcard_eq : (img (σ ∘ w)).card = (img w).card := by rw [himg_eq, Finset.card_map]
        have hR_inv : R.map σ.toEmbedding = R := by
          ext z
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨a, ha, rfl⟩
            by_cases hax : a = x
            · subst hax; simpa [σ] using hy
            · by_cases hay : a = y
              · subst hay; simpa [σ] using hx
              · simpa [σ, Equiv.swap_apply_of_ne_of_ne hax hay] using ha
          · intro hz
            refine ⟨σ z, ?_, by simp [σ]⟩
            by_cases hzx : z = x
            · subst hzx; simpa [σ] using hy
            · by_cases hzy : z = y
              · subst hzy; simpa [σ] using hx
              · simpa [σ, Equiv.swap_apply_of_ne_of_ne hzx hzy] using hz
        have hsub_iff : img (σ ∘ w) ⊆ R ↔ img w ⊆ R := by
          rw [himg_eq]
          conv_lhs => rw [← hR_inv]
          constructor
          · intro h a ha
            obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp (h (Finset.mem_map_of_mem _ ha))
            exact (σ.injective hba) ▸ hb
          · intro h b hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
            exact Finset.mem_map_of_mem _ (h ha)
        dsimp only [K]
        simp only [hcard_eq, hsub_iff]
      have hwi : σ (w i) = y ↔ w i = x := by
        constructor
        · intro h
          have := congrArg σ h
          simpa [σ] using this
        · intro h; simp [σ, h]
      change (if w i = x then K R w else 0) = (if σ (w i) = y then K R (σ ∘ w) else 0)
      rw [hK_inv, hwi]
    have hmarg_val (i : Fin t) (x : V) (hx : x ∈ R) :
        ∑ w : Fin t → V, (if w i = x then K R w else 0) = (t : ℝ)⁻¹ := by
      have hsum_R :
          ∑ y ∈ R, ∑ w : Fin t → V, (if w i = y then K R w else 0) = 1 := by
        rw [Finset.sum_comm]
        calc ∑ w : Fin t → V, ∑ y ∈ R, (if w i = y then K R w else 0)
            = ∑ w : Fin t → V, K R w := by
              refine Finset.sum_congr rfl fun w _ => ?_
              by_cases hwi : w i ∈ R
              · simp [hwi]
              · have hnot : ¬ img w ⊆ R := fun hsub =>
                  hwi (hsub (Finset.mem_image.mpr ⟨i, mem_univ i, rfl⟩))
                simp [K, hnot]
          _ = 1 := hK_row R hR
      have hconst :
          ∑ y ∈ R, ∑ w : Fin t → V, (if w i = y then K R w else 0) =
            (t : ℝ) * ∑ w : Fin t → V, (if w i = x then K R w else 0) := by
        calc ∑ y ∈ R, ∑ w : Fin t → V, (if w i = y then K R w else 0)
            = ∑ _y ∈ R, ∑ w : Fin t → V, (if w i = x then K R w else 0) :=
              Finset.sum_congr rfl fun y hy => hmarg i y x hy hx
          _ = (t : ℝ) * ∑ w : Fin t → V, (if w i = x then K R w else 0) := by
              rw [Finset.sum_const, hcardR, nsmul_eq_mul]
      rw [hconst] at hsum_R
      exact eq_inv_of_mul_eq_one_right hsum_R
    calc ∑ w : Fin t → V, K R w * ∑ i : Fin t, F (w i)
        = ∑ i : Fin t, ∑ w : Fin t → V, K R w * F (w i) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ i : Fin t, ∑ x ∈ R, (∑ w : Fin t → V, if w i = x then K R w else 0) * F x := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hwi : w i ∈ R
          · simp [hwi]
          · have hnot : ¬ img w ⊆ R := fun hsub =>
              hwi (hsub (Finset.mem_image.mpr ⟨i, mem_univ i, rfl⟩))
            simp [K, hnot]
      _ = ∑ _i : Fin t, ∑ x ∈ R, (t : ℝ)⁻¹ * F x := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x hx => ?_
          rw [hmarg_val i x hx]
      _ = ∑ x ∈ R, F x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ht0.ne'),
            one_mul]
  have hjensen (R : Finset V) (hR : R ∈ (univ : Finset V).powersetCard t) :
      φ (∑ x ∈ R, F x) ≤ ∑ w : Fin t → V, K R w * φ (∑ i : Fin t, F (w i)) := by
    rw [← hK_mean R hR]
    simpa only [smul_eq_mul] using
      hφ.map_sum_le (t := (univ : Finset (Fin t → V))) (w := fun w => K R w)
        (p := fun w => ∑ i : Fin t, F (w i))
        (fun w _ => hK_nonneg R w) (hK_row R hR) (fun _ _ => Set.mem_univ _)
  have hsum_le :
      ∑ R ∈ (univ : Finset V).powersetCard t, φ (∑ x ∈ R, F x) ≤
        ((N.choose t : ℝ) / (N : ℝ) ^ t) * ∑ w : Fin t → V, φ (∑ i : Fin t, F (w i)) := by
    calc ∑ R ∈ (univ : Finset V).powersetCard t, φ (∑ x ∈ R, F x)
        ≤ ∑ R ∈ (univ : Finset V).powersetCard t,
            ∑ w : Fin t → V, K R w * φ (∑ i : Fin t, F (w i)) :=
          Finset.sum_le_sum hjensen
      _ = ∑ w : Fin t → V,
            (∑ R ∈ (univ : Finset V).powersetCard t, K R w) * φ (∑ i : Fin t, F (w i)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
      _ = ((N.choose t : ℝ) / (N : ℝ) ^ t) * ∑ w : Fin t → V, φ (∑ i : Fin t, F (w i)) := by
          simp_rw [hK_col, ← Finset.mul_sum]
  rw [div_le_iff₀ hchoose_pos]
  calc ∑ R ∈ (univ : Finset V).powersetCard t, φ (∑ x ∈ R, F x)
      ≤ ((N.choose t : ℝ) / (N : ℝ) ^ t) * ∑ w : Fin t → V, φ (∑ i : Fin t, F (w i)) := hsum_le
    _ = (∑ w : Fin t → V, φ (∑ i : Fin t, F (w i))) / (N : ℝ) ^ t * (N.choose t : ℝ) := by
        ring

/-- Expected sum of `F` over a uniformly random `t`-element subset of `V` equals
`t * 𝔼_{x ∼ V}[F x]`. -/
theorem hoeffding_without_replacement_expect {V : Type*} [Fintype V] [Nonempty V]
    (F : V → ℝ) {t : ℕ} (ht : t ≤ Fintype.card V) :
    (∑ R ∈ (univ : Finset V).powersetCard t, ∑ x ∈ R, F x) / ((Fintype.card V).choose t : ℝ) =
      (𝔼 x : V, F x) * t := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simp
  · have h1 := hoeffding_without_replacement_convex F (convexOn_id convex_univ) ht0 ht
    have h2 := hoeffding_without_replacement_convex (fun x => -F x)
      (convexOn_id convex_univ) ht0 ht
    have havg :
        (∑ w : Fin t → V, ∑ i : Fin t, F (w i)) / (Fintype.card V : ℝ) ^ t =
          (𝔼 x : V, F x) * t := by
      have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      have hpi :
          ∑ w : Fin t → V, ∑ i : Fin t, F (w i) =
            (t : ℝ) * ((Fintype.card V : ℝ) ^ (t - 1) * ∑ x : V, F x) := by
        rw [Finset.sum_comm]
        have hcoord (i : Fin t) :
            ∑ w : Fin t → V, F (w i) = (Fintype.card V : ℝ) ^ (t - 1) * ∑ x : V, F x := by
          have hfiber :
              ∑ w : Fin t → V, F (w i) =
                ∑ x : V, ∑ w : Fin t → V, if w i = x then F x else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            simp
          rw [hfiber]
          have hcnt (x : V) :
              ((univ : Finset (Fin t → V)).filter fun w => w i = x).card =
                (Fintype.card V) ^ (t - 1) := by
            let e : {w : Fin t → V // w i = x} ≃ ({j : Fin t // j ≠ i} → V) :=
              { toFun := fun w j => w.val j.val
                invFun := fun f => ⟨fun j => if h : j = i then x else f ⟨j, h⟩, by simp⟩
                left_inv := fun w => by
                  ext j
                  by_cases h : j = i
                  · subst h; simp [w.property]
                  · simp [h]
                right_inv := fun f => by ext ⟨j, hj⟩; simp [hj] }
            have huniq : Fintype.card {j : Fin t // j = i} = 1 := Fintype.card_unique
            rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
              Fintype.card_subtype_compl, Fintype.card_fin, huniq]
          calc ∑ x : V, ∑ w : Fin t → V, (if w i = x then F x else 0)
              = ∑ x : V, ((Fintype.card V : ℝ) ^ (t - 1)) * F x := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt x, Nat.cast_pow]
            _ = (Fintype.card V : ℝ) ^ (t - 1) * ∑ x : V, F x := (Finset.mul_sum _ _ _).symm
        simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hpi, Fintype.expect_eq_sum_div_card]
      have hpow : (Fintype.card V : ℝ) ^ t = (Fintype.card V : ℝ) ^ (t - 1) * Fintype.card V := by
        rw [← pow_succ, Nat.sub_add_cancel ht0]
      rw [hpow]
      field_simp [hcard_pos.ne']
    simp only [id_eq, Finset.sum_neg_distrib, neg_div] at h1 h2
    rw [havg] at h1 h2
    linarith

private theorem mgf_without_replacement_le {V : Type*} [Fintype V] [Nonempty V]
    (F : V → ℝ) (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) {t : ℕ}
    (ht0 : 0 < t) (ht : t ≤ Fintype.card V) (s : ℝ) :
    (∑ R ∈ (univ : Finset V).powersetCard t, Real.exp (s * ∑ x ∈ R, F x)) /
        ((Fintype.card V).choose t : ℝ) ≤
      Real.exp (((𝔼 x : V, F x) * t) * (Real.exp s - 1)) := by
  have hconv : ConvexOn ℝ Set.univ (fun z : ℝ => Real.exp (s * z)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h := convexOn_exp.2 (Set.mem_univ (s * x)) (Set.mem_univ (s * y)) ha hb hab
    simpa [smul_eq_mul, mul_add, mul_left_comm] using h
  refine (hoeffding_without_replacement_convex F hconv ht0 ht).trans ?_
  have hfactor :
      (∑ w : Fin t → V, Real.exp (s * ∑ i : Fin t, F (w i))) / (Fintype.card V : ℝ) ^ t =
        ((∑ x : V, Real.exp (s * F x)) / Fintype.card V) ^ t := by
    have hprod :
        ∑ w : Fin t → V, Real.exp (s * ∑ i : Fin t, F (w i)) =
          (∑ x : V, Real.exp (s * F x)) ^ t := by
      simp_rw [Finset.mul_sum, Real.exp_sum]
      rw [← Fintype.prod_sum (fun (_ : Fin t) (x : V) => Real.exp (s * F x)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, div_pow]
  rw [hfactor]
  have h1coord :
      (∑ x : V, Real.exp (s * F x)) / Fintype.card V ≤
        Real.exp ((𝔼 x : V, F x) * (Real.exp s - 1)) := by
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hchord (x : V) : Real.exp (s * F x) ≤ 1 + F x * (Real.exp s - 1) := by
      have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ s)
        (sub_nonneg.mpr (hF x).2) (hF x).1 (sub_add_cancel 1 (F x))
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm (F x) s] at h
      linarith
    calc (∑ x : V, Real.exp (s * F x)) / Fintype.card V
        ≤ (∑ x : V, (1 + F x * (Real.exp s - 1))) / Fintype.card V :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hchord x) hcard_pos.le
      _ = 1 + (𝔼 x : V, F x) * (Real.exp s - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            ← Finset.sum_mul, add_div, div_self hcard_pos.ne', mul_div_right_comm,
            Fintype.expect_eq_sum_div_card]
      _ ≤ Real.exp ((𝔼 x : V, F x) * (Real.exp s - 1)) := by
          linarith [Real.add_one_le_exp ((𝔼 x : V, F x) * (Real.exp s - 1))]
  calc ((∑ x : V, Real.exp (s * F x)) / Fintype.card V) ^ t
      ≤ (Real.exp ((𝔼 x : V, F x) * (Real.exp s - 1))) ^ t :=
        pow_le_pow_left₀ (by positivity) h1coord t
    _ = Real.exp (((𝔼 x : V, F x) * t) * (Real.exp s - 1)) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring

/-- Multiplicative Chernoff upper tail for sampling without replacement from a finite set `V`:
`Pr[∑_{x ∈ R} F x ≥ (1 + γ) μ] ≤ exp(-γ^2 * μ / (2 + γ))` for all `γ ≥ 0`. -/
theorem hoeffding_without_replacement_ge {V : Type*} [Fintype V] [Nonempty V]
    (F : V → ℝ) (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : t ≤ Fintype.card V)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let μ := (𝔼 x : V, F x) * t
    ((powersetCardPMF V t ht).toOuterMeasure
      {R | (1 + γ) * μ ≤ ∑ x ∈ R.val, F x}).toReal ≤
      Real.exp (-(γ ^ 2 * μ / (2 + γ))) := by
  intro μ
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · refine (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans ?_
    simp [μ]
  · set s := Real.log (1 + γ)
    have h1γ : 0 < 1 + γ := by linarith
    have hs : 0 ≤ s := Real.log_nonneg (by linarith)
    have hchoose_pos : 0 < ((Fintype.card V).choose t : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos ht)
    have hcard_sub :
        Fintype.card {R : Finset V // R ∈ (univ : Finset V).powersetCard t} =
          (Fintype.card V).choose t := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
    have hprob_eq :
        ((powersetCardPMF V t ht).toOuterMeasure
          {R | (1 + γ) * μ ≤ ∑ x ∈ R.val, F x}).toReal =
          (∑ R ∈ (univ : Finset V).powersetCard t,
            if (1 + γ) * μ ≤ ∑ x ∈ R, F x then (1 : ℝ) else 0) /
            ((Fintype.card V).choose t : ℝ) := by
      rw [toOuterMeasure_apply_toReal, Finset.sum_div]
      simp only [powersetCardPMF, uniformOfFintype_apply, hcard_sub, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Set.mem_ofPred_eq]
      rw [← Finset.sum_coe_sort ((univ : Finset V).powersetCard t)]
      refine Finset.sum_congr rfl fun R _ => ?_
      split_ifs <;> simp [div_eq_inv_mul]
    have hmarkov :
        (∑ R ∈ (univ : Finset V).powersetCard t,
            if (1 + γ) * μ ≤ ∑ x ∈ R, F x then (1 : ℝ) else 0) /
            ((Fintype.card V).choose t : ℝ) ≤
          Real.exp (-s * ((1 + γ) * μ)) *
            ((∑ R ∈ (univ : Finset V).powersetCard t, Real.exp (s * ∑ x ∈ R, F x)) /
              ((Fintype.card V).choose t : ℝ)) := by
      rw [mul_div_assoc', Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun R _ => ?_) hchoose_pos.le
      split_ifs with hR
      · rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      · positivity
    have hmgf := mgf_without_replacement_le F hF ht0 ht s
    have hμ0 : 0 ≤ μ :=
      mul_nonneg (Finset.expect_nonneg fun x _ => (hF x).1) (Nat.cast_nonneg t)
    rw [hprob_eq]
    calc _ ≤ Real.exp (-s * ((1 + γ) * μ)) * Real.exp (μ * (Real.exp s - 1)) :=
          hmarkov.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
      _ = Real.exp (μ * (γ - (1 + γ) * Real.log (1 + γ))) := by
          rw [← Real.exp_add, Real.exp_log h1γ]
          congr 1; dsimp only [s]; ring
      _ ≤ Real.exp (-(γ ^ 2 * μ / (2 + γ))) := by
          apply Real.exp_le_exp.mpr
          have hlog := Real.le_log_one_add_of_nonneg hγ
          calc μ * (γ - (1 + γ) * Real.log (1 + γ))
              ≤ μ * (γ - (1 + γ) * (2 * γ / (γ + 2))) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_left
                  (mul_le_mul_of_nonneg_left hlog (by linarith)) γ) hμ0
            _ = -(γ ^ 2 * μ / (2 + γ)) := by
                have h2γ : (0 : ℝ) < 2 + γ := by linarith
                field_simp [h2γ.ne']
                ring

/-- Multiplicative Chernoff lower tail for sampling without replacement from a finite set `V`:
`Pr[∑_{x ∈ R} F x ≤ (1 - γ) μ] ≤ exp(-γ^2 * μ / 2)` for all `γ ≥ 0`. -/
theorem hoeffding_without_replacement_le {V : Type*} [Fintype V] [Nonempty V]
    (F : V → ℝ) (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : t ≤ Fintype.card V)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let μ := (𝔼 x : V, F x) * t
    ((powersetCardPMF V t ht).toOuterMeasure
      {R | ∑ x ∈ R.val, F x ≤ (1 - γ) * μ}).toReal ≤
      Real.exp (-(γ ^ 2 * μ / 2)) := by
  intro μ
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · refine (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans ?_
    simp [μ]
  · have hchoose_pos : 0 < ((Fintype.card V).choose t : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos ht)
    have hcard_sub :
        Fintype.card {R : Finset V // R ∈ (univ : Finset V).powersetCard t} =
          (Fintype.card V).choose t := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
    have hprob_eq :
        ((powersetCardPMF V t ht).toOuterMeasure
          {R | ∑ x ∈ R.val, F x ≤ (1 - γ) * μ}).toReal =
          (∑ R ∈ (univ : Finset V).powersetCard t,
            if ∑ x ∈ R, F x ≤ (1 - γ) * μ then (1 : ℝ) else 0) /
            ((Fintype.card V).choose t : ℝ) := by
      rw [toOuterMeasure_apply_toReal, Finset.sum_div]
      simp only [powersetCardPMF, uniformOfFintype_apply, hcard_sub, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Set.mem_ofPred_eq]
      rw [← Finset.sum_coe_sort ((univ : Finset V).powersetCard t)]
      refine Finset.sum_congr rfl fun R _ => ?_
      split_ifs <;> simp [div_eq_inv_mul]
    have hmarkov :
        (∑ R ∈ (univ : Finset V).powersetCard t,
            if ∑ x ∈ R, F x ≤ (1 - γ) * μ then (1 : ℝ) else 0) /
            ((Fintype.card V).choose t : ℝ) ≤
          Real.exp (γ * ((1 - γ) * μ)) *
            ((∑ R ∈ (univ : Finset V).powersetCard t, Real.exp ((-γ) * ∑ x ∈ R, F x)) /
              ((Fintype.card V).choose t : ℝ)) := by
      rw [mul_div_assoc', Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun R _ => ?_) hchoose_pos.le
      split_ifs with hR
      · rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      · positivity
    have hmgf := mgf_without_replacement_le F hF ht0 ht (-γ)
    have hμ0 : 0 ≤ μ :=
      mul_nonneg (Finset.expect_nonneg fun x _ => (hF x).1) (Nat.cast_nonneg t)
    rw [hprob_eq]
    calc _ ≤ Real.exp (γ * ((1 - γ) * μ)) * Real.exp (μ * (Real.exp (-γ) - 1)) :=
          hmarkov.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
      _ = Real.exp (γ * ((1 - γ) * μ) + μ * (Real.exp (-γ) - 1)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(γ ^ 2 * μ / 2)) := by
          apply Real.exp_le_exp.mpr
          have hexp := Real.exp_neg_le_one_sub_add_sq_div_two hγ
          nlinarith

/-- Two-sided multiplicative concentration bound for sampling without replacement from a finite set
`V`: for `F : V → [0, 1]`, `μ = (𝔼_{x ∼ V}[F x]) * t`, and `0 ≤ γ ≤ 1`,
`Pr[|∑_{x ∈ R} F x - μ| ≥ γ * μ] ≤ 2 * exp(-γ^2 * μ / 3)`. -/
theorem hoeffding_without_replacement_abs_sub_ge {V : Type*} [Fintype V]
    [Nonempty V] (F : V → ℝ) (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) {t : ℕ}
    (ht : t ≤ Fintype.card V) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let μ := (𝔼 x : V, F x) * t
    ((powersetCardPMF V t ht).toOuterMeasure
      {R | γ * μ ≤ |∑ x ∈ R.val, F x - μ|}).toReal ≤
      2 * Real.exp (-(γ ^ 2 * μ / 3)) := by
  intro μ
  have hμ0 : 0 ≤ μ :=
    mul_nonneg (Finset.expect_nonneg fun x _ => (hF x).1) (Nat.cast_nonneg t)
  have hunion := toOuterMeasure_abs_sub_ge_toReal_le (powersetCardPMF V t ht)
    (fun R => ∑ x ∈ R.val, F x) μ (γ * μ)
  simp only [show μ + γ * μ = (1 + γ) * μ by ring,
    show μ - γ * μ = (1 - γ) * μ by ring] at hunion
  have hup :
      ((powersetCardPMF V t ht).toOuterMeasure
        {R | (1 + γ) * μ ≤ ∑ x ∈ R.val, F x}).toReal ≤
        Real.exp (-(γ ^ 2 * μ / 3)) := by
    refine (hoeffding_without_replacement_ge F hF ht hγ0).trans (Real.exp_le_exp.mpr ?_)
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hlo :
      ((powersetCardPMF V t ht).toOuterMeasure
        {R | ∑ x ∈ R.val, F x ≤ (1 - γ) * μ}).toReal ≤
        Real.exp (-(γ ^ 2 * μ / 3)) := by
    refine (hoeffding_without_replacement_le F hF ht hγ0).trans (Real.exp_le_exp.mpr ?_)
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  linarith

/-! ### Squared Fourier sampling tail bound -/

/-- The squared Fourier probability distribution `S ↦ f̂(S)^2` of a Boolean function
`f : (Fin n → Bool) → Bool` (interpreted in `{-1, +1}` via `Cslib.BitString.signVal`). -/
noncomputable def fourierSamplingPMF {n : ℕ} (f : (Fin n → Bool) → Bool) :
    PMF (Finset (Fin n)) :=
  PMF.ofFintype (fun S =>
      ENNReal.ofReal (Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S ^ 2))
    <| by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        Cslib.BitString.sum_fourierCoeff_sq_signVal f, ENNReal.ofReal_one]

/-- Lower bound on the probability that a parity `S` drawn from the squared Fourier distribution
`{f̂(S)^2}` satisfies `|f̂(S)| ≥ γ * 2^(-n/2)`: at least `1 - γ^2` for every `γ : ℝ`. -/
theorem fourier_sampling_large_coeff {n : ℕ} (f : (Fin n → Bool) → Bool) (γ : ℝ) :
    1 - γ ^ 2 ≤
      ((fourierSamplingPMF f).toOuterMeasure
        {S | γ * (2 : ℝ) ^ (-(n : ℝ) / 2) ≤
          |Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S|}).toReal := by
  let E : Set (Finset (Fin n)) :=
    {S | γ * (2 : ℝ) ^ (-(n : ℝ) / 2) ≤
      |Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S|}
  have hcompl := toOuterMeasure_toReal_add_compl (fourierSamplingPMF f) E
  have htwo_pow : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
    have hexp : -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hsmall :
      ((fourierSamplingPMF f).toOuterMeasure Eᶜ).toReal ≤ γ ^ 2 := by
    rw [toOuterMeasure_apply_toReal]
    have hle :
        (∑ S : Finset (Fin n),
            @ite ℝ (S ∈ Eᶜ) (Classical.propDecidable _) ((fourierSamplingPMF f) S).toReal 0) ≤
          ∑ _S : Finset (Fin n), γ ^ 2 * ((2 : ℝ) ^ n)⁻¹ := by
      refine Finset.sum_le_sum fun S _ => ?_
      split_ifs with hS
      · simp only [fourierSamplingPMF, PMF.ofFintype_apply,
          ENNReal.toReal_ofReal (sq_nonneg _)]
        have hlt : |Cslib.BitString.fourierCoeff
            (fun x => Cslib.BitString.signVal (f x)) S| <
            γ * (2 : ℝ) ^ (-(n : ℝ) / 2) := not_le.mp hS
        have hsq := sq_le_sq'
          (by linarith [abs_nonneg (Cslib.BitString.fourierCoeff
            (fun x => Cslib.BitString.signVal (f x)) S), hlt]) hlt.le
        rw [sq_abs, mul_pow, htwo_pow] at hsq
        exact hsq
      · positivity
    refine hle.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    field_simp [h2n]
  linarith

end Cslib.Probability.PMF
