/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Chernoff Bounds for Hypergeometric Sampling

This module establishes the falling-factorial moment identity, exponential-moment dominance, and
multiplicative upper-tail Chernoff inequality for uniform sampling without replacement from a
finite set.

## Main results

- `sum_choose_card_inter_powersetCard`: exact binomial moment sum over `ℓ`-element subsets of
  `Fin n`,
  `∑_{T ∈ powersetCard ℓ univ} (S ∩ T).card.choose r = S.card.choose r * (n - r).choose (ℓ - r)`.
- `hypergeometric_sum_exp_le`: exponential-moment dominance
  `∑_{T ∈ powersetCard ℓ univ} exp (t * |S ∩ T|) ≤ n.choose ℓ * exp (μ * (exp t - 1))`.
- `chernoff_exponent_le`: elementary real inequality
  `δ ^ 2 / (2 + δ) ≤ (1 + δ) * log (1 + δ) - δ` for all `δ ≥ 0`.
- `without_replacement_chernoff`: multiplicative upper-tail Chernoff bound
  `#{T ∈ powersetCard ℓ univ | (1 + δ) * μ ≤ |S ∩ T|} ≤ n.choose ℓ * exp (-δ² μ / (2 + δ))`.
-/

public section

namespace Cslib.Hypergeometric

open Finset

/-- Double-counting falling-factorial identity for sampling without replacement:
`∑_{T ∈ powersetCard ℓ univ} (S ∩ T).card.choose r = S.card.choose r * (n - r).choose (ℓ - r)`. -/
public theorem sum_choose_card_inter_powersetCard {n : ℕ} (S : Finset (Fin n)) (ℓ r : ℕ)
    (hr : r ≤ ℓ) :
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, (S ∩ T).card.choose r =
      S.card.choose r * (n - r).choose (ℓ - r) := by
  let Ω := (Finset.univ : Finset (Fin n)).powersetCard ℓ
  let ℛ := S.powersetCard r
  have hL : ∑ T ∈ Ω, (S ∩ T).card.choose r =
      ∑ T ∈ Ω, (ℛ.filter fun R ↦ R ⊆ T).card := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.card_powersetCard]
    congr 1; ext R
    simp only [ℛ, Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]
    tauto
  have hR : ∑ R ∈ ℛ, (Ω.filter fun T ↦ R ⊆ T).card =
      S.card.choose r * (n - r).choose (ℓ - r) := by
    have hconst : ∀ R ∈ ℛ, (Ω.filter fun T ↦ R ⊆ T).card = (n - r).choose (ℓ - r) := by
      intro R hR
      have hRcard : R.card = r := (Finset.mem_powersetCard.mp hR).2
      have hcompl : (Finset.univ \ R).card = n - r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin,
          hRcard]
      rw [← hcompl, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun T _ ↦ T \ R) ?_ ?_ ?_
      · intro T hT
        simp only [Ω, Finset.mem_filter, Finset.mem_powersetCard] at hT
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · simp only [Finset.mem_sdiff] at hx ⊢
          exact ⟨Finset.mem_univ x, hx.2⟩
        · rw [Finset.card_sdiff_of_subset hT.2, hT.1.2, hRcard]
      · intro T₁ hT₁ T₂ hT₂ heq
        simp only [Finset.mem_filter] at hT₁ hT₂
        have h1 : T₁ \ R ∪ R = T₁ := Finset.sdiff_union_of_subset hT₁.2
        have h2 : T₂ \ R ∪ R = T₂ := Finset.sdiff_union_of_subset hT₂.2
        rw [← h1, ← h2, heq]
      · intro U hU
        rw [Finset.mem_powersetCard] at hU
        have hdisj : Disjoint U R := by
          rw [Finset.disjoint_left]
          intro x hxU hxR
          have := hU.1 hxU
          simp [hxR] at this
        refine ⟨U ∪ R, ?_, Finset.union_sdiff_cancel_right hdisj⟩
        simp only [Ω, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hU.2, hRcard]
        omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  rw [hL, ← hR]
  simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow] using
    (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := ℛ) (t := Ω)
      (r := fun R T ↦ R ⊆ T)).symm

private theorem choose_mul_pow_le_choose_mul_pow {m n r : ℕ} (hmn : m ≤ n) :
    m.choose r * n ^ r ≤ n.choose r * m ^ r := by
  have hdesc : m.descFactorial r * n ^ r ≤ n.descFactorial r * m ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have hstep : (m - r) * n ≤ (n - r) * m := by
        by_cases hrm : r ≤ m
        · have hrn : r ≤ n := hrm.trans hmn
          zify [hrm, hrn]; nlinarith
        · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul]; exact Nat.zero_le _
      calc
        (m - r) * m.descFactorial r * (n ^ r * n)
          = ((m - r) * n) * (m.descFactorial r * n ^ r) := by ring
        _ ≤ ((n - r) * m) * (n.descFactorial r * m ^ r) := Nat.mul_le_mul hstep ih
        _ = (n - r) * n.descFactorial r * (m ^ r * m) := by ring
  have hfac : 0 < r.factorial := Nat.factorial_pos r
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  exact Nat.le_of_mul_le_mul_left (by linarith) hfac

private theorem choose_mul_choose_eq {n ℓ r : ℕ} (hr : r ≤ ℓ) (_hℓ : ℓ ≤ n) :
    ℓ.choose r * n.choose ℓ = n.choose r * (n - r).choose (ℓ - r) := by
  have h1 := Nat.choose_mul (n := n) (k := ℓ) (s := r) hr
  linarith

private theorem hypergeometric_moment_le {n ℓ r : ℕ} (S : Finset (Fin n)) (hn : 0 < n)
    (hr : r ≤ ℓ) (hℓ : ℓ ≤ n) :
    ((S.card.choose r * (n - r).choose (ℓ - r) : ℕ) : ℝ) ≤
      (n.choose ℓ : ℝ) * (ℓ.choose r : ℝ) * ((S.card : ℝ) / n) ^ r := by
  have hS : S.card ≤ n := by
    have := S.card_le_univ
    rwa [Fintype.card_fin] at this
  have hnat : S.card.choose r * (n - r).choose (ℓ - r) * n ^ r ≤
      n.choose ℓ * ℓ.choose r * S.card ^ r := by
    have h1 := choose_mul_pow_le_choose_mul_pow (r := r) hS
    have h2 := choose_mul_choose_eq hr hℓ
    calc
      S.card.choose r * (n - r).choose (ℓ - r) * n ^ r
        = (S.card.choose r * n ^ r) * (n - r).choose (ℓ - r) := by ring
      _ ≤ (n.choose r * S.card ^ r) * (n - r).choose (ℓ - r) := Nat.mul_le_mul_right _ h1
      _ = (n.choose r * (n - r).choose (ℓ - r)) * S.card ^ r := by ring
      _ = (ℓ.choose r * n.choose ℓ) * S.card ^ r := by rw [← h2]
      _ = n.choose ℓ * ℓ.choose r * S.card ^ r := by ring
  have hreal : ((S.card.choose r * (n - r).choose (ℓ - r) : ℕ) : ℝ) * (n : ℝ) ^ r ≤
      (n.choose ℓ : ℝ) * (ℓ.choose r : ℝ) * (S.card : ℝ) ^ r := by
    exact_mod_cast hnat
  have hnp : (0 : ℝ) < (n : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hn) r
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ hnp]
  exact hreal

/-- Exponential-moment dominance for sampling without replacement:
for any `t ≥ 0` and `ℓ ≤ n` (`n > 0`),
`∑_{T ∈ powersetCard ℓ univ} exp (t * |S ∩ T|) ≤ n.choose ℓ * exp (μ * (exp t - 1))`,
where `μ = (ℓ / n) * |S|`. -/
public theorem hypergeometric_sum_exp_le {n ℓ : ℕ} (S : Finset (Fin n)) (hℓ : ℓ ≤ n) (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
      Real.exp (t * ((S ∩ T).card : ℝ)) ≤
      (n.choose ℓ : ℝ) * Real.exp (((ℓ : ℝ) / n * S.card) * (Real.exp t - 1)) := by
  let Ω := (Finset.univ : Finset (Fin n)).powersetCard ℓ
  let u : ℝ := Real.exp t - 1
  have hu : 0 ≤ u := sub_nonneg.mpr (Real.one_le_exp ht)
  let p : ℝ := (S.card : ℝ) / n
  have h1 : ∀ T ∈ Ω, Real.exp (t * ((S ∩ T).card : ℝ)) =
      ∑ r ∈ Finset.range (ℓ + 1), (((S ∩ T).card.choose r : ℕ) : ℝ) * u ^ r := by
    intro T hT
    have hTcard : (S ∩ T).card ≤ ℓ :=
      (Finset.card_le_card Finset.inter_subset_right).trans (Finset.mem_powersetCard.mp hT).2.le
    have hexp : Real.exp (t * ((S ∩ T).card : ℝ)) = (1 + u) ^ (S ∩ T).card := by
      rw [mul_comm, Real.exp_natCast_mul]; simp [u]
    rw [hexp, add_comm 1 u, add_pow]
    have hsub : Finset.range ((S ∩ T).card + 1) ⊆ Finset.range (ℓ + 1) :=
      Finset.range_mono (by omega)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r _ ↦ by ring
    · intro r hr1 hr2
      simp only [Finset.mem_range] at hr1 hr2
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  calc
    ∑ r ∈ Finset.range (ℓ + 1), ∑ T ∈ Ω, (((S ∩ T).card.choose r : ℕ) : ℝ) * u ^ r
      = ∑ r ∈ Finset.range (ℓ + 1),
          ((∑ T ∈ Ω, (S ∩ T).card.choose r : ℕ) : ℝ) * u ^ r := by
        refine Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_mul, Nat.cast_sum]
    _ = ∑ r ∈ Finset.range (ℓ + 1),
          ((S.card.choose r * (n - r).choose (ℓ - r) : ℕ) : ℝ) * u ^ r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [sum_choose_card_inter_powersetCard S ℓ r hle]
    _ ≤ ∑ r ∈ Finset.range (ℓ + 1),
          ((n.choose ℓ : ℝ) * (ℓ.choose r : ℝ) * p ^ r) * u ^ r := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact mul_le_mul_of_nonneg_right (hypergeometric_moment_le S hn hle hℓ) (pow_nonneg hu r)
    _ = (n.choose ℓ : ℝ) * (1 + p * u) ^ ℓ := by
        rw [add_comm 1 (p * u), add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, one_pow, mul_one]; ring
    _ ≤ (n.choose ℓ : ℝ) * Real.exp (((ℓ : ℝ) / n * S.card) * u) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hstep : 1 + p * u ≤ Real.exp (p * u) := by linarith [Real.add_one_le_exp (p * u)]
        calc
          (1 + p * u) ^ ℓ ≤ Real.exp (p * u) ^ ℓ := pow_le_pow_left₀ (by positivity) hstep ℓ
          _ = Real.exp ((ℓ : ℝ) * (p * u)) := by rw [← Real.exp_natCast_mul]
          _ = Real.exp (((ℓ : ℝ) / n * S.card) * u) := by congr 1; simp only [p]; ring

/-- Elementary Chernoff exponent inequality: `δ ^ 2 / (2 + δ) ≤ (1 + δ) * log (1 + δ) - δ`
for every `δ ≥ 0`. -/
public theorem chernoff_exponent_le {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 / (2 + δ) ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  have hlog : ∀ x : ℝ, 0 ≤ x → 2 * x / (2 + x) ≤ Real.log (1 + x) := by
    intro x hx
    let g : ℝ → ℝ := fun y ↦ Real.log (1 + y) - 2 * y / (2 + y)
    have hg0 : g 0 = 0 := by simp [g]
    have hderiv : ∀ y ∈ Set.Ici (0 : ℝ),
        HasDerivAt g (y ^ 2 / ((1 + y) * (2 + y) ^ 2)) y := by
      intro y hy
      have hy0 : 0 ≤ y := hy
      have h1 : HasDerivAt (fun z ↦ 1 + z) (0 + 1) y :=
        (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
      have hlog' := h1.log (by linarith : 1 + y ≠ 0)
      have hnum : HasDerivAt (fun z ↦ 2 * z) (2 * 1) y := (hasDerivAt_id y).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun z ↦ 2 + z) (0 + 1) y :=
        (hasDerivAt_const y (2 : ℝ)).add (hasDerivAt_id y)
      have hdiv := hnum.div hden (by linarith : 2 + y ≠ 0)
      convert hlog'.sub hdiv using 1
      field_simp [show (1 + y : ℝ) ≠ 0 by linarith, show (2 + y : ℝ) ≠ 0 by linarith]
      ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt)
        (fun y hy ↦ (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          rw [(hderiv y (interior_subset hy)).deriv]
          have hy0 : 0 ≤ y := interior_subset hy
          positivity)
    have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
    rw [hg0] at hle
    dsimp [g] at hle
    linarith
  let f : ℝ → ℝ := fun y ↦ (1 + y) * Real.log (1 + y) - y - y ^ 2 / (2 + y)
  have hf0 : f 0 = 0 := by simp [f]
  have hfderiv : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (Real.log (1 + y) - (y ^ 2 + 4 * y) / (2 + y) ^ 2) y := by
    intro y hy
    have hy0 : 0 ≤ y := hy
    have h1 : HasDerivAt (fun z ↦ 1 + z) (0 + 1) y :=
      (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
    have hlog' := h1.log (by linarith : 1 + y ≠ 0)
    have hprod := h1.mul hlog'
    have hsq := hasDerivAt_pow 2 y
    have hden : HasDerivAt (fun z ↦ 2 + z) (0 + 1) y :=
      (hasDerivAt_const y (2 : ℝ)).add (hasDerivAt_id y)
    have hdiv := hsq.div hden (by linarith : 2 + y ≠ 0)
    have htot : HasDerivAt f
        (((0 + 1) * Real.log (1 + y) + (1 + y) * ((0 + 1) / (1 + y))) - 1 -
          ((↑2 * y ^ (2 - 1)) * (2 + y) - y ^ 2 * (0 + 1)) / (2 + y) ^ 2) y := by
      exact (hprod.sub (hasDerivAt_id y)).sub hdiv
    refine htot.congr_deriv ?_
    norm_num
    field_simp [show (1 + y : ℝ) ≠ 0 by linarith, show (2 + y : ℝ) ≠ 0 by linarith]
    ring
  have hfmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy ↦ (hfderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hfderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [(hfderiv y (interior_subset hy)).deriv]
        have hy0 : 0 ≤ y := interior_subset hy
        have hl := hlog y hy0
        have hgap : (y ^ 2 + 4 * y) / (2 + y) ^ 2 ≤ 2 * y / (2 + y) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith)
  have hle := hfmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hδ hδ
  rw [hf0] at hle
  dsimp [f] at hle
  linarith

/-- Multiplicative upper-tail Chernoff bound for sampling without replacement:
for `0 < n`, `ℓ ≤ n`, `S ⊆ Fin n`, `μ = (ℓ / n) * |S|`, and `δ > 0`, the number of `ℓ`-element
subsets `T ⊆ Fin n` with `|S ∩ T| ≥ (1 + δ) * μ` is at most
`n.choose ℓ * exp (-δ² μ / (2 + δ))`. -/
public theorem without_replacement_chernoff {n ℓ : ℕ} (S : Finset (Fin n)) (hn : 0 < n)
    (hℓ : ℓ ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    let Ω := (Finset.univ : Finset (Fin n)).powersetCard ℓ
    let μ : ℝ := ((ℓ : ℝ) / n) * S.card
    ((Ω.filter fun T ↦ (1 + δ) * μ ≤ ((S ∩ T).card : ℝ)).card : ℝ) ≤
      (n.choose ℓ : ℝ) * Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
  intro Ω μ
  let t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hexpt : Real.exp t = 1 + δ := Real.exp_log (by linarith)
  have hmarkov : ((Ω.filter fun T ↦ (1 + δ) * μ ≤ ((S ∩ T).card : ℝ)).card : ℝ) *
      Real.exp (t * ((1 + δ) * μ)) ≤
      ∑ T ∈ Ω, Real.exp (t * ((S ∩ T).card : ℝ)) := by
    calc
      ((Ω.filter fun T ↦ (1 + δ) * μ ≤ ((S ∩ T).card : ℝ)).card : ℝ) *
          Real.exp (t * ((1 + δ) * μ))
        = ∑ _T ∈ Ω.filter fun T ↦ (1 + δ) * μ ≤ ((S ∩ T).card : ℝ),
            Real.exp (t * ((1 + δ) * μ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ Ω.filter fun T ↦ (1 + δ) * μ ≤ ((S ∩ T).card : ℝ),
            Real.exp (t * ((S ∩ T).card : ℝ)) :=
          Finset.sum_le_sum fun T hT ↦ Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hT).2 ht)
      _ ≤ ∑ T ∈ Ω, Real.exp (t * ((S ∩ T).card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            le_of_lt (Real.exp_pos _)
  have hmgf := hypergeometric_sum_exp_le S hℓ hn ht
  rw [hexpt, add_sub_cancel_left] at hmgf
  have hcomb : ((Ω.filter fun T ↦ (1 + δ) * μ ≤ ((S ∩ T).card : ℝ)).card : ℝ) *
      Real.exp (t * ((1 + δ) * μ)) ≤ (n.choose ℓ : ℝ) * Real.exp (μ * δ) :=
    hmarkov.trans hmgf
  have hpos : 0 < Real.exp (t * ((1 + δ) * μ)) := Real.exp_pos _
  rw [← le_div_iff₀ hpos, mul_div_assoc, ← Real.exp_sub] at hcomb
  refine hcomb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have hce := chernoff_exponent_le (le_of_lt hδ)
  have hμ0 : 0 ≤ μ := by positivity
  have hmul : μ * (δ ^ 2 / (2 + δ)) ≤ μ * ((1 + δ) * Real.log (1 + δ) - δ) :=
    mul_le_mul_of_nonneg_left hce hμ0
  have heq1 : δ ^ 2 * μ / (2 + δ) = μ * (δ ^ 2 / (2 + δ)) := by ring
  have heq2 : t * ((1 + δ) * μ) - μ * δ = μ * ((1 + δ) * Real.log (1 + δ) - δ) := by
    dsimp only [t]; ring
  linarith

end Cslib.Hypergeometric
