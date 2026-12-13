/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Probability.BennettStep
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein–Chernoff Bounds, Sampling Without Replacement, and Fourier Sampling Tails

This module provides reusable finite-probability concentration inequalities on `PMF` spaces:

* **Multiplicative Chernoff lower tail** for i.i.d. biased coins `PMF.coin` (`chernoff_lower_tail`).
* **Bernstein–Chernoff upper, lower, and two-sided tails** for independent `[0, 1]`-valued random
  variables (`pi_sum_ge_add_bernstein`, `pi_sum_le_sub_bernstein`,
  `bernoulli_sum_abs_sub_ge_bernstein`, `bernoulli_sum_ge_add_bernstein`), reusing
  `InformationTheory.sq_div_two_mul_le_klFun_one_add` from `CslibFrontier.Probability.BennettStep`.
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

* `Cslib.Probability.PMF.powersetCardPMF`: uniform distribution on `t`-element subsets of a
  finite type.
* `Cslib.Probability.PMF.fourierSamplingPMF`: squared Fourier distribution on
  `Finset (Fin n)`.

## Main results

* `Cslib.Probability.PMF.chernoff_lower_tail`
* `Cslib.Probability.PMF.pi_sum_ge_add_bernstein`
* `Cslib.Probability.PMF.pi_sum_le_sub_bernstein`
* `Cslib.Probability.PMF.bernoulli_sum_abs_sub_ge_bernstein`
* `Cslib.Probability.PMF.bernoulli_sum_ge_add_bernstein`
* `Cslib.Probability.PMF.hoeffding_without_replacement_convex`
* `Cslib.Probability.PMF.hoeffding_without_replacement_expect`
* `Cslib.Probability.PMF.hoeffding_without_replacement_ge`
* `Cslib.Probability.PMF.hoeffding_without_replacement_le`
* `Cslib.Probability.PMF.hoeffding_without_replacement_abs_sub_ge`
* `Cslib.Probability.PMF.fourier_sampling_large_coeff`
-/

public section

namespace Cslib.Probability.PMF

open Finset Cslib.Probability.PMF
open scoped BigOperators ENNReal unitInterval

/-! ### Biased coins and Bernstein–Chernoff bounds -/

private theorem sum_coin_mul_ite (p : I) :
    ∑ b : Bool, (coin p b).toReal * (if b then (1 : ℝ) else 0) = p := by
  rw [Fintype.sum_bool]
  simp [coin_apply_toReal]

private theorem sum_pi_score_nonneg {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) :
    0 ≤ ∑ i, ∑ a, (p i a).toReal * score i a :=
  Finset.sum_nonneg fun i _ => sum_toReal_mul_nonneg (p i) fun a ha => (hscore i a ha).1

/-- Lower-tail multiplicative Chernoff bound for `k` i.i.d. `coin p` random variables with
mean `μ = p * k`. -/
theorem chernoff_lower_tail (k : ℕ) (p : I) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((pi fun _ : Fin k => coin p).toOuterMeasure
      {x | ∑ i : Fin k, (if x i then (1 : ℝ) else 0) ≤ (1 - δ) * ((p : ℝ) * k)}).toReal ≤
      Real.exp (-(δ ^ 2 * ((p : ℝ) * k) / 2)) := by
  have hmean :
      ∑ _i : Fin k, ∑ b : Bool, (coin p b).toReal * (if b then (1 : ℝ) else 0) = (p : ℝ) * k := by
    simp_rw [sum_coin_mul_ite p]
    simp [mul_comm]
  exact pi_sum_le_one_sub_mul (fun _ : Fin k => coin p) (fun _ b => if b then (1 : ℝ) else 0)
    (fun _ b _ => by cases b <;> simp) hmean.symm.le hδ

/-- **Bernstein–Chernoff upper tail** for independent `[0, 1]`-valued random variables:
`Pr[X - μ ≥ t] ≤ exp(-t^2 / (2 * (μ + t / 3)))` for all `t ≥ 0`. -/
theorem pi_sum_ge_add_bernstein {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    ((pi p).toOuterMeasure
      {x | (∑ i, ∑ a, (p i a).toReal * score i a) + t ≤ ∑ i, score i (x i)}).toReal ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, ∑ a, (p i a).toReal * score i a) + t / 3)))) := by
  set μ := ∑ i, ∑ a, (p i a).toReal * score i a
  have hμ0 : 0 ≤ μ := sum_pi_score_nonneg p score hscore
  rcases eq_or_lt_of_le hμ0 with hμ_zero | hμ_pos
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · refine (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans ?_
      simp [← hμ_zero]
    · have hzero : (pi p).toOuterMeasure {x | μ + t ≤ ∑ i, score i (x i)} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro x hsupp hx
        have hxi (i : ι) : score i (x i) = 0 := by
          have hi : x i ∈ (p i).support := (mem_support_pi_iff p x).mp hsupp i
          have hterm_zero : ∑ a, (p i a).toReal * score i a = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
              sum_toReal_mul_nonneg (p j) fun a ha => (hscore j a ha).1).mp
              hμ_zero.symm i (mem_univ i)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => by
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
    have hineq := InformationTheory.sq_div_two_mul_le_klFun_one_add hδ
    rw [InformationTheory.klFun_apply] at hineq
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
  have hμ0 : 0 ≤ μ := sum_pi_score_nonneg p score hscore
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

/-- Two-sided Bernstein–Chernoff bound for `k` i.i.d. `coin p` random variables with mean
`μ = p * k`: `Pr[|X - μ| ≥ t] ≤ 2 * exp(-t^2 / (2 * (μ + t / 3)))` for all `t ≥ 0`. -/
theorem bernoulli_sum_abs_sub_ge_bernstein (k : ℕ) (p : I) {t : ℝ} (ht : 0 ≤ t) :
    ((pi fun _ : Fin k => coin p).toOuterMeasure
      {x | t ≤ |∑ i : Fin k, (if x i then (1 : ℝ) else 0) - (p : ℝ) * k|}).toReal ≤
      2 * Real.exp (-(t ^ 2 / (2 * ((p : ℝ) * k + t / 3)))) := by
  have hmean :
      ∑ _i : Fin k, ∑ b : Bool, (coin p b).toReal * (if b then (1 : ℝ) else 0) = (p : ℝ) * k := by
    simp_rw [sum_coin_mul_ite p]
    simp [mul_comm]
  have hunion := toOuterMeasure_abs_sub_ge_toReal_le
    (pi fun _ : Fin k => coin p) (fun x => ∑ i : Fin k, if x i then (1 : ℝ) else 0)
    ((p : ℝ) * k) t
  have hup := pi_sum_ge_add_bernstein (fun _ : Fin k => coin p)
    (fun _ b => if b then (1 : ℝ) else 0) (fun _ b _ => by cases b <;> simp) ht
  have hlo := pi_sum_le_sub_bernstein (fun _ : Fin k => coin p)
    (fun _ b => if b then (1 : ℝ) else 0) (fun _ b _ => by cases b <;> simp) ht
  rw [hmean] at hup hlo
  linarith

/-- One-sided upper-tail Bernstein–Chernoff bound for `k` i.i.d. `coin p` random variables. -/
theorem bernoulli_sum_ge_add_bernstein (k : ℕ) (p : I) {t : ℝ} (ht : 0 ≤ t) :
    ((pi fun _ : Fin k => coin p).toOuterMeasure
      {x | (p : ℝ) * k + t ≤ ∑ i : Fin k, if x i then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-(t ^ 2 / (2 * ((p : ℝ) * k + t / 3)))) := by
  have hmean :
      ∑ _i : Fin k, ∑ b : Bool, (coin p b).toReal * (if b then (1 : ℝ) else 0) = (p : ℝ) * k := by
    simp_rw [sum_coin_mul_ite p]
    simp [mul_comm]
  have hup := pi_sum_ge_add_bernstein (fun _ : Fin k => coin p)
    (fun _ b => if b then (1 : ℝ) else 0) (fun _ b _ => by cases b <;> simp) ht
  rwa [hmean] at hup

/-! ### Sampling without replacement: Hoeffding's convex comparison and concentration -/

/-- The uniform distribution on `t`-element subsets of a finite type `V` (for `t ≤ card V`). -/
@[expose] noncomputable def powersetCardPMF (V : Type*) [Fintype V] (t : ℕ)
    (ht : t ≤ Fintype.card V) :
    PMF {R : Finset V // R ∈ (univ : Finset V).powersetCard t} :=
  have : Nonempty {R : Finset V // R ∈ (univ : Finset V).powersetCard t} := by
    obtain ⟨R, hR⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V)) (by simpa using ht)
    exact ⟨⟨R, Finset.mem_powersetCard.mpr hR⟩⟩
  uniformOfFintype _

/-- Event probability under `powersetCardPMF V t ht` as an indicator average over `powersetCard`. -/
theorem powersetCardPMF_toOuterMeasure_toReal {V : Type*} [Fintype V] (t : ℕ)
    (ht : t ≤ Fintype.card V) (P : Finset V → Prop) [DecidablePred P] :
    ((powersetCardPMF V t ht).toOuterMeasure {R | P R.val}).toReal =
      (∑ R ∈ (univ : Finset V).powersetCard t, if P R then (1 : ℝ) else 0) /
        ((Fintype.card V).choose t : ℝ) := by
  have hcard_sub :
      Fintype.card {R : Finset V // R ∈ (univ : Finset V).powersetCard t} =
        (Fintype.card V).choose t := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  rw [toOuterMeasure_apply_toReal, Finset.sum_div]
  simp only [powersetCardPMF, uniformOfFintype_apply, hcard_sub, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Set.mem_ofPred_eq]
  rw [← Finset.sum_coe_sort ((univ : Finset V).powersetCard t)]
  refine Finset.sum_congr rfl fun R _ => ?_
  split_ifs <;> simp [div_eq_inv_mul]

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
    have hdisj : Disjoint T S := Finset.disjoint_left.mpr fun x hxT hxS =>
      (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxS
    refine ⟨T ∪ S, ?_, Finset.union_sdiff_cancel_right hdisj⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by
      rw [Finset.card_union_of_disjoint hdisj, hT.2, Nat.sub_add_cancel hS]⟩,
      Finset.subset_union_right⟩

/-- Hoeffding's coupling kernel between `t`-element subsets `R` and ordered `t`-tuples `w`:
weight `(N choose t) / (N^t * (N - |img w| choose t - |img w|))` when `img w ⊆ R`, else `0`. -/
private noncomputable def withoutReplKernel {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (R : Finset V) (w : Fin t → V) : ℝ :=
  if univ.image w ⊆ R then
    ((Fintype.card V).choose t : ℝ) /
      ((Fintype.card V : ℝ) ^ t *
        ((Fintype.card V - (univ.image w).card).choose (t - (univ.image w).card) : ℝ))
  else 0

private theorem withoutReplKernel_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (R : Finset V) (w : Fin t → V) : 0 ≤ withoutReplKernel t R w := by
  unfold withoutReplKernel
  split_ifs
  · positivity
  · exact le_rfl

private theorem withoutReplKernel_perm {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (π : Equiv.Perm V) {R₁ R₂ : Finset V} (hπ : R₁.map π.toEmbedding = R₂)
    (w : Fin t → V) :
    withoutReplKernel t R₂ (π ∘ w) = withoutReplKernel t R₁ w := by
  have himg : (univ : Finset (Fin t)).image (π ∘ w) = (univ.image w).map π.toEmbedding := by
    rw [Finset.map_eq_image, ← Finset.image_image]
    rfl
  unfold withoutReplKernel
  simp only [himg, ← hπ, Finset.map_subset_map, Finset.card_map]

private theorem withoutReplKernel_col_sum {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (ht0 : 0 < t) (ht : t ≤ Fintype.card V) (w : Fin t → V) :
    ∑ R ∈ (univ : Finset V).powersetCard t, withoutReplKernel t R w =
      ((Fintype.card V).choose t : ℝ) / (Fintype.card V : ℝ) ^ t := by
  have hN_pos : 0 < Fintype.card V := lt_of_lt_of_le ht0 ht
  have hk_le : (univ.image w).card ≤ t := by
    simpa using Finset.card_image_le (s := (univ : Finset (Fin t))) (f := w)
  have hdenom_pos : 0 < ((Fintype.card V - (univ.image w).card).choose
      (t - (univ.image w).card) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right ht _))
  unfold withoutReplKernel
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_filter_subset_powersetCard t (univ.image w) hk_le]
  have hNt_ne : ((Fintype.card V : ℝ) ^ t) ≠ 0 := by positivity
  field_simp [hdenom_pos.ne', hNt_ne]

private theorem withoutReplKernel_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (ht0 : 0 < t) (ht : t ≤ Fintype.card V) {R : Finset V}
    (hR : R ∈ (univ : Finset V).powersetCard t) :
    ∑ w : Fin t → V, withoutReplKernel t R w = 1 := by
  have hN_pos : 0 < Fintype.card V := lt_of_lt_of_le ht0 ht
  have hchoose_pos : 0 < ((Fintype.card V).choose t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hcardR : R.card = t := (Finset.mem_powersetCard.mp hR).2
  have hrow_eq (R' : Finset V) (hR' : R' ∈ (univ : Finset V).powersetCard t) :
      ∑ w : Fin t → V, withoutReplKernel t R' w = ∑ w : Fin t → V, withoutReplKernel t R w := by
    obtain ⟨π, hπ, -⟩ := Equiv.Perm.exists_map_disjoint_eq (s₁ := R') (t₁ := ∅) (s₂ := R) (t₂ := ∅)
      ((Finset.mem_powersetCard.mp hR').2.trans hcardR.symm) rfl
      (Finset.disjoint_empty_right R') (Finset.disjoint_empty_right R)
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin t)) π) _ _ fun w => ?_
    exact (withoutReplKernel_perm t π hπ w).symm
  have htot :
      ∑ R' ∈ (univ : Finset V).powersetCard t, ∑ w : Fin t → V, withoutReplKernel t R' w =
        ((Fintype.card V).choose t : ℝ) := by
    rw [Finset.sum_comm]
    simp only [withoutReplKernel_col_sum ht0 ht, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have hNt_ne : ((Fintype.card V : ℝ) ^ t) ≠ 0 := by positivity
    field_simp [hNt_ne]
  have hconst :
      ∑ R' ∈ (univ : Finset V).powersetCard t, ∑ w : Fin t → V, withoutReplKernel t R' w =
        ((Fintype.card V).choose t : ℝ) * ∑ w : Fin t → V, withoutReplKernel t R w := by
    rw [Finset.sum_congr rfl hrow_eq, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, nsmul_eq_mul]
  nlinarith

private theorem withoutReplKernel_mean {V : Type*} [Fintype V] [DecidableEq V]
    (F : V → ℝ) {t : ℕ} (ht0 : 0 < t) (ht : t ≤ Fintype.card V) {R : Finset V}
    (hR : R ∈ (univ : Finset V).powersetCard t) :
    ∑ w : Fin t → V, withoutReplKernel t R w * ∑ i : Fin t, F (w i) = ∑ x ∈ R, F x := by
  have hcardR : R.card = t := (Finset.mem_powersetCard.mp hR).2
  have hzero (w : Fin t → V) (i : Fin t) (hwi : w i ∉ R) : withoutReplKernel t R w = 0 := by
    have hnot : ¬ univ.image w ⊆ R := fun hsub =>
      hwi (hsub (Finset.mem_image.mpr ⟨i, mem_univ i, rfl⟩))
    simp [withoutReplKernel, hnot]
  have hmarg (i : Fin t) (x y : V) (hx : x ∈ R) (hy : y ∈ R) :
      ∑ w : Fin t → V, (if w i = x then withoutReplKernel t R w else 0) =
        ∑ w : Fin t → V, (if w i = y then withoutReplKernel t R w else 0) := by
    let π : Equiv.Perm V := Equiv.swap x y
    have hmem (a : V) (ha : a ∈ R) : π a ∈ R := by
      rcases eq_or_ne a x with rfl | hax
      · simpa [π] using hy
      · rcases eq_or_ne a y with rfl | hay
        · simpa [π] using hx
        · simpa [π, Equiv.swap_apply_of_ne_of_ne hax hay] using ha
    have hR_inv : R.map π.toEmbedding = R := by
      ext z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ha, h⟩ => h ▸ hmem a ha, fun hz => ⟨π z, hmem z hz, by simp [π]⟩⟩
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin t)) π) _ _ fun w => ?_
    have hwi : π (w i) = y ↔ w i = x := by
      simpa [π] using (Equiv.eq_symm_apply π (x := y) (y := w i)).symm
    change (if w i = x then withoutReplKernel t R w else 0) =
      (if π (w i) = y then withoutReplKernel t R (π ∘ w) else 0)
    simp only [withoutReplKernel_perm t π hR_inv w, hwi]
  have hmarg_val (i : Fin t) (x : V) (hx : x ∈ R) :
      ∑ w : Fin t → V, (if w i = x then withoutReplKernel t R w else 0) = (t : ℝ)⁻¹ := by
    have hsum_R :
        ∑ y ∈ R, ∑ w : Fin t → V, (if w i = y then withoutReplKernel t R w else 0) = 1 := by
      rw [Finset.sum_comm]
      calc ∑ w : Fin t → V, ∑ y ∈ R, (if w i = y then withoutReplKernel t R w else 0)
          = ∑ w : Fin t → V, withoutReplKernel t R w := Finset.sum_congr rfl fun w _ => by
              by_cases hwi : w i ∈ R
              · simp [hwi]
              · simp [hzero w i hwi]
        _ = 1 := withoutReplKernel_row_sum ht0 ht hR
    have hconst : ∑ y ∈ R, ∑ w : Fin t → V, (if w i = y then withoutReplKernel t R w else 0) =
        (t : ℝ) * ∑ w : Fin t → V, (if w i = x then withoutReplKernel t R w else 0) := by
      rw [Finset.sum_congr rfl fun y hy => hmarg i y x hy hx, Finset.sum_const, hcardR,
        nsmul_eq_mul]
    rw [hconst] at hsum_R
    exact eq_inv_of_mul_eq_one_right hsum_R
  calc ∑ w : Fin t → V, withoutReplKernel t R w * ∑ i : Fin t, F (w i)
      = ∑ i : Fin t, ∑ w : Fin t → V, withoutReplKernel t R w * F (w i) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ i : Fin t, ∑ x ∈ R,
          (∑ w : Fin t → V, if w i = x then withoutReplKernel t R w else 0) * F x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hwi : w i ∈ R
        · simp [hwi]
        · simp [hzero w i hwi]
    _ = ∑ _i : Fin t, ∑ x ∈ R, (t : ℝ)⁻¹ * F x :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x hx => by
          rw [hmarg_val i x hx]
    _ = ∑ x ∈ R, F x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ht0.ne'), one_mul]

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
  have hchoose_pos : 0 < ((Fintype.card V).choose t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hjensen (R : Finset V) (hR : R ∈ (univ : Finset V).powersetCard t) :
      φ (∑ x ∈ R, F x) ≤ ∑ w : Fin t → V, withoutReplKernel t R w * φ (∑ i : Fin t, F (w i)) := by
    rw [← withoutReplKernel_mean F ht0 ht hR]
    simpa only [smul_eq_mul] using
      hφ.map_sum_le (t := (univ : Finset (Fin t → V))) (w := fun w => withoutReplKernel t R w)
        (p := fun w => ∑ i : Fin t, F (w i))
        (fun w _ => withoutReplKernel_nonneg t R w) (withoutReplKernel_row_sum ht0 ht hR)
        (fun _ _ => Set.mem_univ _)
  rw [div_le_iff₀ hchoose_pos]
  calc ∑ R ∈ (univ : Finset V).powersetCard t, φ (∑ x ∈ R, F x)
      ≤ ∑ R ∈ (univ : Finset V).powersetCard t,
          ∑ w : Fin t → V, withoutReplKernel t R w * φ (∑ i : Fin t, F (w i)) :=
        Finset.sum_le_sum hjensen
    _ = ∑ w : Fin t → V,
          (∑ R ∈ (univ : Finset V).powersetCard t, withoutReplKernel t R w) *
            φ (∑ i : Fin t, F (w i)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
    _ = (((Fintype.card V).choose t : ℝ) / (Fintype.card V : ℝ) ^ t) *
          ∑ w : Fin t → V, φ (∑ i : Fin t, F (w i)) := by
        simp_rw [withoutReplKernel_col_sum ht0 ht, ← Finset.mul_sum]
    _ = (∑ w : Fin t → V, φ (∑ i : Fin t, F (w i))) / (Fintype.card V : ℝ) ^ t *
          ((Fintype.card V).choose t : ℝ) := by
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
      have h := sum_pi_mul_sum (fun _ : Fin t => uniformOfFintype V) (fun _ => F)
      simp_rw [pi_uniformOfFintype, sum_uniformOfFintype_toReal_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
      linarith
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
  classical
  intro μ
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · refine (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans ?_
    simp [μ]
  · set s := Real.log (1 + γ)
    have h1γ : 0 < 1 + γ := by linarith
    have hs : 0 ≤ s := Real.log_nonneg (by linarith)
    have hchoose_pos : 0 < ((Fintype.card V).choose t : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos ht)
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
    have hμ0 : 0 ≤ μ :=
      mul_nonneg (Finset.expect_nonneg fun x _ => (hF x).1) (Nat.cast_nonneg t)
    rw [powersetCardPMF_toOuterMeasure_toReal t ht fun R => (1 + γ) * μ ≤ ∑ x ∈ R, F x]
    calc _ ≤ Real.exp (-s * ((1 + γ) * μ)) * Real.exp (μ * (Real.exp s - 1)) :=
          hmarkov.trans (mul_le_mul_of_nonneg_left
            (mgf_without_replacement_le F hF ht0 ht s) (Real.exp_pos _).le)
      _ = Real.exp (μ * (γ - (1 + γ) * Real.log (1 + γ))) := by
          rw [← Real.exp_add, Real.exp_log h1γ]
          congr 1; dsimp only [s]; ring
      _ ≤ Real.exp (-(γ ^ 2 * μ / (2 + γ))) := by
          apply Real.exp_le_exp.mpr
          calc μ * (γ - (1 + γ) * Real.log (1 + γ))
              ≤ μ * (γ - (1 + γ) * (2 * γ / (γ + 2))) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_left
                  (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hγ) (by linarith))
                  γ) hμ0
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
  classical
  intro μ
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · refine (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans ?_
    simp [μ]
  · have hchoose_pos : 0 < ((Fintype.card V).choose t : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos ht)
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
    have hμ0 : 0 ≤ μ :=
      mul_nonneg (Finset.expect_nonneg fun x _ => (hF x).1) (Nat.cast_nonneg t)
    rw [powersetCardPMF_toOuterMeasure_toReal t ht fun R => ∑ x ∈ R, F x ≤ (1 - γ) * μ]
    calc _ ≤ Real.exp (γ * ((1 - γ) * μ)) * Real.exp (μ * (Real.exp (-γ) - 1)) :=
          hmarkov.trans (mul_le_mul_of_nonneg_left
            (mgf_without_replacement_le F hF ht0 ht (-γ)) (Real.exp_pos _).le)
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
@[expose] noncomputable def fourierSamplingPMF {n : ℕ} (f : (Fin n → Bool) → Bool) :
    PMF (Finset (Fin n)) :=
  PMF.ofFintype (fun S =>
      ENNReal.ofReal (Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S ^ 2))
    <| by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        Cslib.BitString.sum_fourierCoeff_sq_signVal f, ENNReal.ofReal_one]

@[simp]
theorem fourierSamplingPMF_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourierSamplingPMF f S =
      ENNReal.ofReal
        (Cslib.BitString.fourierCoeff (fun x => Cslib.BitString.signVal (f x)) S ^ 2) :=
  PMF.ofFintype_apply _ S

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
      · simp only [fourierSamplingPMF_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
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

private example :
    (∑ R ∈ (univ : Finset (Fin 3)).powersetCard 2, ∑ x ∈ R, (x.val : ℝ)) /
        ((Fintype.card (Fin 3)).choose 2 : ℝ) = (𝔼 x : Fin 3, (x.val : ℝ)) * 2 :=
  hoeffding_without_replacement_expect (fun x : Fin 3 => (x.val : ℝ)) (by decide)

end Cslib.Probability.PMF
