/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Product, Mixture, and Conditioning Bounds for Statistical Distance

This module proves quantitative lower bounds and conditioning stability estimates for total
variation distance (`dist` on finite `PMF`s):

## Main results

* `Cslib.Probability.tvDist_eq_sSup_event` and
  `Cslib.Probability.tvDist_eq_sInf_coupling`: event-supremum and
  optimal-coupling variational formulas for total variation distance.
* `Cslib.Probability.prob_eq_le_one_sub_dist`: agreement probability
  upper bound `Pr[X = Y] ≤ 1 - dist P Q` for any coupling.
* `Cslib.Probability.tvDist_product_lower_bound`: heterogeneous
  product polarization lower bound `dist P W ≥ 1 - 2 * exp (-(ε ^ 2 * |B| / 2))` when the
  marginals on a subset `B` of coordinates are independent products with coordinatewise distance
  at least `ε`.
* `Cslib.Probability.tvDist_mixture_of_tv_or_expect`: lower bound on
  the distance between a mixture `w.bind P` and a target distribution `Q` when each mixture
  component is either close to maximal distance from `Q` or separated in expectation by a bounded
  test function.
* `Cslib.Probability.tvDist_filter_le` and
  `Cslib.Probability.tvDist_map_filter_le`: conditioning stability of
  total variation distance under restricting to an event `E` and deterministic postprocessing.
-/

public section

namespace Cslib.Probability

open Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

private theorem toOuterMeasure_toReal_mono' {α : Type*} (p : PMF α) {s t : Set α} (h : s ⊆ t) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top p t) (MeasureTheory.measure_mono h)

private theorem toOuterMeasure_toReal_le_one' {α : Type*} (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal ≤ 1 := by
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one p s)

private theorem sum_sub_le_mul_dist {α : Type*} [Fintype α] (P Q : PMF α) (f : α → ℝ)
    {M : ℝ} (hf0 : ∀ a, 0 ≤ f a) (hfM : ∀ a, f a ≤ M) :
    (∑ a, (Q a).toReal * f a) - (∑ a, (P a).toReal * f a) ≤ M * dist P Q := by
  classical
  rw [← Finset.sum_sub_distrib, dist_comm, dist_eq_sum_filter_lt, Finset.mul_sum,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← sub_mul]
  split_ifs with hlt
  · have hpos : 0 ≤ (Q a).toReal - (P a).toReal := sub_nonneg.mpr hlt.le
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hfM a) hpos
  · have hnp : (Q a).toReal - (P a).toReal ≤ 0 := sub_nonpos.mpr (not_lt.mp hlt)
    exact mul_nonpos_of_nonpos_of_nonneg hnp (hf0 a)

/-- Event-supremum variational characterization of total variation distance. -/
theorem tvDist_eq_sSup_event {α : Type*} [Fintype α] (P Q : PMF α) :
    dist P Q =
      sSup (Set.range fun E : Set α ↦
        (P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal) := by
  classical
  set S : Set α := {a | (Q a).toReal < (P a).toReal}
  have hS : (P.toOuterMeasure S).toReal - (Q.toOuterMeasure S).toReal = dist P Q := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, dist_eq_sum_filter_lt,
      ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [S, Set.mem_ofPred_eq]
    split_ifs <;> ring
  symm
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨E, rfl⟩
    exact (le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist P Q E)
  · rw [← hS]
    refine le_csSup ?_ ⟨S, rfl⟩
    refine ⟨dist P Q, ?_⟩
    rintro _ ⟨E, rfl⟩
    exact (le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist P Q E)

/-- Optimal-coupling variational characterization of total variation distance. -/
theorem tvDist_eq_sInf_coupling {α : Type*} [Fintype α] (P Q : PMF α) :
    dist P Q =
      sInf {r : ℝ | ∃ ω : PMF (α × α), ω.map Prod.fst = P ∧ ω.map Prod.snd = Q ∧
        r = (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal} := by
  obtain ⟨ω₀, h1, h2, h3⟩ := exists_coupling_toReal_eq_dist P Q
  have hmem : dist P Q ∈ {r : ℝ | ∃ ω : PMF (α × α), ω.map Prod.fst = P ∧ ω.map Prod.snd = Q ∧
      r = (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal} := ⟨ω₀, h1, h2, h3.symm⟩
  have hlb : ∀ r ∈ {r : ℝ | ∃ ω : PMF (α × α), ω.map Prod.fst = P ∧ ω.map Prod.snd = Q ∧
      r = (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal}, dist P Q ≤ r := by
    rintro r ⟨ω, hfst, hsnd, rfl⟩
    have hc : CoupledWithin P Q (ω.toOuterMeasure {p | p.1 ≠ p.2}) := ⟨ω, hfst, hsnd, le_rfl⟩
    exact hc.dist_le (toOuterMeasure_ne_top _ _)
  symm
  exact le_antisymm (csInf_le ⟨dist P Q, hlb⟩ hmem) (le_csInf ⟨dist P Q, hmem⟩ hlb)

/-- For any coupling `(X, Y)` with marginals `P` and `Q`, `Pr[X = Y] ≤ 1 - dist P Q`. -/
theorem prob_eq_le_one_sub_dist {α : Type*} [Fintype α] {P Q : PMF α}
    (ω : PMF (α × α)) (hfst : ω.map Prod.fst = P) (hsnd : ω.map Prod.snd = Q) :
    (ω.toOuterMeasure {p : α × α | p.1 = p.2}).toReal ≤ 1 - dist P Q := by
  have hc : CoupledWithin P Q (ω.toOuterMeasure {p | p.1 ≠ p.2}) := ⟨ω, hfst, hsnd, le_rfl⟩
  have hdist : dist P Q ≤ (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal :=
    hc.dist_le (toOuterMeasure_ne_top _ _)
  have hcompl : ({p : α × α | p.1 = p.2} : Set (α × α))ᶜ = {p : α × α | p.1 ≠ p.2} := by
    ext p; simp
  have hsum := toOuterMeasure_toReal_add_compl ω {p : α × α | p.1 = p.2}
  rw [hcompl] at hsum
  linarith

/-- Heterogeneous product lower bound for total variation distance: if the marginals of `P` and `W`
on a coordinate subset `B` are independent products whose coordinate marginals are all at distance
at least `ε ≥ 0`, then `dist P W ≥ 1 - 2 * exp (-(ε ^ 2 * |B| / 2))`. -/
theorem tvDist_product_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (P W : PMF (∀ i, α i)) (B : Finset ι)
    (pB wB : ∀ i : B, PMF (α i))
    (hP : P.map (fun x (i : B) ↦ x i) = pi pB)
    (hW : W.map (fun x (i : B) ↦ x i) = pi wB)
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∀ i : B, ε ≤ dist (pB i) (wB i)) :
    1 - 2 * Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2)) ≤ dist P W := by
  classical
  let S : ∀ i : B, Set (α i) := fun i ↦ {a | (wB i a).toReal < (pB i a).toReal}
  let score : ∀ i : B, α i → ℝ := fun i a ↦ if a ∈ S i then 1 else 0
  have hscore_range : ∀ (i : B) (a : α i), score i a ∈ Set.Icc (0 : ℝ) 1 := fun i a ↦ by
    by_cases ha : a ∈ S i <;> simp [score, ha]
  let μP : ℝ := ∑ i : B, ∑ a : α i, (pB i a).toReal * score i a
  let μW : ℝ := ∑ i : B, ∑ a : α i, (wB i a).toReal * score i a
  have hgap_coord (i : B) :
      (∑ a : α i, (pB i a).toReal * score i a) - (∑ a : α i, (wB i a).toReal * score i a) =
        dist (pB i) (wB i) := by
    rw [← Finset.sum_sub_distrib, dist_eq_sum_filter_lt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [score, S, Set.mem_ofPred_eq]
    split_ifs <;> ring
  have hgap : (B.card : ℝ) * ε ≤ μP - μW := by
    have hsum : μP - μW = ∑ i : B, dist (pB i) (wB i) := by
      simp only [μP, μW, ← Finset.sum_sub_distrib, hgap_coord]
    rw [hsum]
    calc (B.card : ℝ) * ε
        = ∑ _i : B, ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ∑ i : B, dist (pB i) (wB i) := Finset.sum_le_sum fun i _ ↦ hdist i
  let τ : ℝ := (μP + μW) / 2
  let E : Set (∀ i : B, α i) := {x | τ ≤ ∑ i : B, score i (x i)}
  have hexp :
      -2 * (Fintype.card B : ℝ) * (ε / 2) ^ 2 = -(ε ^ 2 * (B.card : ℝ) / 2) := by
    rw [Fintype.card_coe]; ring
  have hW_tail : ((pi wB).toOuterMeasure E).toReal ≤ Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2)) := by
    have hsub : E ⊆ {x | μW + (Fintype.card B : ℝ) * (ε / 2) ≤ ∑ i : B, score i (x i)} := by
      intro x hx
      simp only [E, Set.mem_ofPred_eq, τ, Fintype.card_coe] at hx ⊢
      linarith
    have hhoeff := pi_sum_ge_mean_add_card_mul wB score (fun i a _ ↦ hscore_range i a)
      (show 0 ≤ ε / 2 by linarith)
    rw [hexp] at hhoeff
    exact (toOuterMeasure_toReal_mono' (pi wB) hsub).trans hhoeff
  have hP_tail : ((pi pB).toOuterMeasure Eᶜ).toReal ≤ Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2)) := by
    have hsub : Eᶜ ⊆ {x | ∑ i : B, score i (x i) ≤ μP - (Fintype.card B : ℝ) * (ε / 2)} := by
      intro x hx
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, τ, Fintype.card_coe] at hx ⊢
      linarith
    have hhoeff := pi_sum_le_mean_sub_card_mul pB score (fun i a _ ↦ hscore_range i a)
      (show 0 ≤ ε / 2 by linarith)
    rw [hexp] at hhoeff
    exact (toOuterMeasure_toReal_mono' (pi pB) hsub).trans hhoeff
  have hP_event :
      1 - Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2)) ≤ ((pi pB).toOuterMeasure E).toReal := by
    linarith [toOuterMeasure_toReal_add_compl (pi pB) E]
  have hB_dist : 1 - 2 * Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2)) ≤ dist (pi pB) (pi wB) := by
    linarith [(le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist (pi pB) (pi wB) E)]
  calc 1 - 2 * Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2))
      ≤ dist (pi pB) (pi wB) := hB_dist
    _ = dist (P.map (fun x (i : B) ↦ x i)) (W.map (fun x (i : B) ↦ x i)) := by rw [hP, hW]
    _ ≤ dist P W := dist_map_le P W _

/-- Mixture total variation lower bound from a componentwise dichotomy: if every mixture component
`P i` is either `(1 - η₁)`-far from `Q` or separated from `Q` in expectation by at least `η₂` under
an `[a, b]`-valued test function `φ`, then
`dist (w.bind P) Q ≥ η₂ / (b - a) - (|ι| + 1) * η₁`. -/
theorem tvDist_mixture_of_tv_or_expect {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → PMF α) (w : PMF ι) (Q : PMF α) (φ : α → ℝ) {a b η₁ η₂ : ℝ}
    (hab : a < b) (hφ : ∀ x, φ x ∈ Set.Icc a b) (hη₁ : 0 ≤ η₁) (hη₂ : η₂ ≤ b - a)
    (hcase : ∀ i : ι,
      (1 - η₁ ≤ dist (P i) Q) ∨
      (η₂ ≤ (∑ x, (Q x).toReal * φ x) - (∑ x, (P i x).toReal * φ x))) :
    η₂ / (b - a) - ((Fintype.card ι : ℝ) + 1) * η₁ ≤ dist (w.bind P) Q := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab
  let I₁ : Finset ι := Finset.univ.filter fun i ↦ 1 - η₁ ≤ dist (P i) Q
  let E_i : ι → Set α := fun i ↦ {x | (P i x).toReal < (Q x).toReal}
  have hEi_gap (i : ι) :
      (Q.toOuterMeasure (E_i i)).toReal - ((P i).toOuterMeasure (E_i i)).toReal = dist (P i) Q := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, dist_comm, dist_eq_sum_filter_lt,
      ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [E_i, Set.mem_ofPred_eq]
    split_ifs <;> ring
  have hEi_Q (i : ι) (hi : i ∈ I₁) : (Q.toOuterMeasure (E_i i)ᶜ).toReal ≤ η₁ := by
    have hd : 1 - η₁ ≤ dist (P i) Q := (Finset.mem_filter.mp hi).2
    have h1 := hEi_gap i
    have h2 := toOuterMeasure_toReal_add_compl Q (E_i i)
    have h3 : 0 ≤ ((P i).toOuterMeasure (E_i i)).toReal := ENNReal.toReal_nonneg
    linarith
  have hEi_P (i : ι) (hi : i ∈ I₁) : ((P i).toOuterMeasure (E_i i)).toReal ≤ η₁ := by
    have hd : 1 - η₁ ≤ dist (P i) Q := (Finset.mem_filter.mp hi).2
    have h1 := hEi_gap i
    have h2 : (Q.toOuterMeasure (E_i i)).toReal ≤ 1 := toOuterMeasure_toReal_le_one' Q _
    linarith
  let E : Set α := ⋂ i ∈ I₁, E_i i
  have hQ_Ec : (Q.toOuterMeasure Eᶜ).toReal ≤ (Fintype.card ι : ℝ) * η₁ := by
    have hcompl : Eᶜ = ⋃ i ∈ I₁, (E_i i)ᶜ := by simp [E]
    rw [hcompl]
    have hsub : (Q.toOuterMeasure (⋃ i ∈ I₁, (E_i i)ᶜ)).toReal ≤
        ∑ i ∈ I₁, (Q.toOuterMeasure (E_i i)ᶜ).toReal := by
      have hle : Q.toOuterMeasure (⋃ i ∈ I₁, (E_i i)ᶜ) ≤
          ∑ i ∈ I₁, Q.toOuterMeasure (E_i i)ᶜ := by
        simpa using MeasureTheory.measure_biUnion_finset_le (μ := Q.toOuterMeasure) I₁
          (fun i ↦ (E_i i)ᶜ)
      calc (Q.toOuterMeasure (⋃ i ∈ I₁, (E_i i)ᶜ)).toReal
          ≤ (∑ i ∈ I₁, Q.toOuterMeasure (E_i i)ᶜ).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _) hle
        _ = ∑ i ∈ I₁, (Q.toOuterMeasure (E_i i)ᶜ).toReal :=
            ENNReal.toReal_sum fun _ _ ↦ toOuterMeasure_ne_top _ _
    calc (Q.toOuterMeasure (⋃ i ∈ I₁, (E_i i)ᶜ)).toReal
        ≤ ∑ i ∈ I₁, (Q.toOuterMeasure (E_i i)ᶜ).toReal := hsub
      _ ≤ ∑ _i ∈ I₁, η₁ := Finset.sum_le_sum fun i hi ↦ hEi_Q i hi
      _ = (I₁.card : ℝ) * η₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * η₁ := by gcongr; exact_mod_cast I₁.card_le_univ
  have hP_E (i : ι) (hi : i ∈ I₁) : ((P i).toOuterMeasure E).toReal ≤ η₁ :=
    (toOuterMeasure_toReal_mono' (P i) (Set.biInter_subset_of_mem hi)).trans (hEi_P i hi)
  by_cases hI₂ : ∃ i : ι, i ∉ I₁
  · obtain ⟨i₀, hi₀⟩ := hI₂
    have hi₀_gap : η₂ ≤ (∑ x, (Q x).toReal * φ x) - (∑ x, (P i₀ x).toReal * φ x) := by
      rcases hcase i₀ with h | h
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h⟩) hi₀
      · exact h
    have hQ_shift : η₂ ≤ ∑ x, (Q x).toReal * (φ x - a) := by
      have hPi₀ : a ≤ ∑ x, (P i₀ x).toReal * φ x := by
        calc a = ∑ x, (P i₀ x).toReal * a := by rw [← Finset.sum_mul, sum_toReal, one_mul]
          _ ≤ ∑ x, (P i₀ x).toReal * φ x :=
              Finset.sum_le_sum fun x _ ↦
                mul_le_mul_of_nonneg_left (hφ x).1 ENNReal.toReal_nonneg
      have hQsub : ∑ x, (Q x).toReal * (φ x - a) = (∑ x, (Q x).toReal * φ x) - a := by
        simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal]
      linarith
    let ψ : α → ℝ := fun x ↦ if x ∈ E then φ x - a else 0
    have hψ0 (x : α) : 0 ≤ ψ x := by
      dsimp only [ψ]; split_ifs
      · linarith [(hφ x).1]
      · exact le_rfl
    have hψM (x : α) : ψ x ≤ b - a := by
      dsimp only [ψ]; split_ifs
      · linarith [(hφ x).2]
      · exact hba.le
    have hQ_ψ : (∑ x, (Q x).toReal * (φ x - a)) - (Fintype.card ι : ℝ) * η₁ * (b - a) ≤
        ∑ x, (Q x).toReal * ψ x := by
      have hdiff : (∑ x, (Q x).toReal * (φ x - a)) - (∑ x, (Q x).toReal * ψ x) =
          ∑ x : α, (Q x).toReal * (if x ∈ Eᶜ then φ x - a else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ E <;> simp [ψ, hx]
      have hbound : ∑ x : α, (Q x).toReal * (if x ∈ Eᶜ then φ x - a else 0) ≤
          (Q.toOuterMeasure Eᶜ).toReal * (b - a) := by
        rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left (by linarith [(hφ x).2]) ENNReal.toReal_nonneg
        · simp
      have hmul := mul_le_mul_of_nonneg_right hQ_Ec hba.le
      linarith
    have hcomp (i : ι) :
        η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a) ≤
          (∑ x, (Q x).toReal * ψ x) - (∑ x, (P i x).toReal * ψ x) := by
      by_cases hi : i ∈ I₁
      · have hPi_ψ : ∑ x, (P i x).toReal * ψ x ≤ η₁ * (b - a) := by
          calc ∑ x, (P i x).toReal * ψ x
              ≤ ∑ x : α, (if x ∈ E then (P i x).toReal else 0) * (b - a) := by
                refine Finset.sum_le_sum fun x _ ↦ ?_
                by_cases hx : x ∈ E
                · simp only [ψ, hx, ↓reduceIte]
                  exact mul_le_mul_of_nonneg_left (by linarith [(hφ x).2]) ENNReal.toReal_nonneg
                · simp [ψ, hx]
            _ = ((P i).toOuterMeasure E).toReal * (b - a) := by
                rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
            _ ≤ η₁ * (b - a) := mul_le_mul_of_nonneg_right (hP_E i hi) hba.le
        linarith
      · have hi_gap : η₂ ≤ (∑ x, (Q x).toReal * φ x) - (∑ x, (P i x).toReal * φ x) := by
          rcases hcase i with h | h
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hi
          · exact h
        have hPi_le : ∑ x, (P i x).toReal * ψ x ≤ ∑ x, (P i x).toReal * (φ x - a) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (by
            dsimp only [ψ]; split_ifs
            · exact le_rfl
            · linarith [(hφ x).1]) ENNReal.toReal_nonneg
        have hshift_eq :
            (∑ x, (Q x).toReal * (φ x - a)) - (∑ x, (P i x).toReal * (φ x - a)) =
              (∑ x, (Q x).toReal * φ x) - (∑ x, (P i x).toReal * φ x) := by
          simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal]
        have hηba : 0 ≤ η₁ * (b - a) := mul_nonneg hη₁ hba.le
        linarith
    have hmix_gap :
        η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a) ≤
          (∑ x, (Q x).toReal * ψ x) - (∑ x, ((w.bind P) x).toReal * ψ x) := by
      rw [sum_bind_mul w P ψ]
      have hrew : (∑ x, (Q x).toReal * ψ x) - (∑ i, (w i).toReal * ∑ x, (P i x).toReal * ψ x) =
          ∑ i, (w i).toReal * ((∑ x, (Q x).toReal * ψ x) - (∑ x, (P i x).toReal * ψ x)) := by
        simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal]
      rw [hrew]
      calc η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a)
          = ∑ i, (w i).toReal * (η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a)) := by
            rw [← Finset.sum_mul, sum_toReal, one_mul]
        _ ≤ ∑ i, (w i).toReal * ((∑ x, (Q x).toReal * ψ x) - (∑ x, (P i x).toReal * ψ x)) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hcomp i) ENNReal.toReal_nonneg
    have hdist_mul := sum_sub_le_mul_dist (w.bind P) Q ψ hψ0 hψM
    have hdiv := (div_le_iff₀ hba).mpr (show η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a) ≤
        dist (w.bind P) Q * (b - a) by linarith)
    have hlhs : (η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a)) / (b - a) =
        η₂ / (b - a) - ((Fintype.card ι : ℝ) + 1) * η₁ := by field_simp
    linarith
  · push Not at hI₂
    have hP_mix_E : ((w.bind P).toOuterMeasure E).toReal ≤ η₁ := by
      have hEq : ((w.bind P).toOuterMeasure E).toReal =
          ∑ i, (w i).toReal * ((P i).toOuterMeasure E).toReal := by
        rw [toOuterMeasure_apply_toReal]
        simp only [bind_apply_toReal, toOuterMeasure_apply_toReal, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ E <;> simp [hx]
      rw [hEq]
      calc ∑ i, (w i).toReal * ((P i).toOuterMeasure E).toReal
          ≤ ∑ i, (w i).toReal * η₁ :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hP_E i (hI₂ i)) ENNReal.toReal_nonneg
        _ = η₁ := by rw [← Finset.sum_mul, sum_toReal, one_mul]
    have hQ_E : 1 - (Fintype.card ι : ℝ) * η₁ ≤ (Q.toOuterMeasure E).toReal := by
      linarith [toOuterMeasure_toReal_add_compl Q E]
    have hdist_E : (Q.toOuterMeasure E).toReal - ((w.bind P).toOuterMeasure E).toReal ≤
        dist (w.bind P) Q := by
      rw [dist_comm]
      exact (le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist Q (w.bind P) E)
    have hη2_div : η₂ / (b - a) ≤ 1 := (div_le_one hba).mpr hη₂
    linarith

/-- Conditioning two `ε`-close distributions on an event `E` multiplies their total variation
distance by at most `2 / Q(E)`. -/
theorem tvDist_filter_le {α : Type*} [Fintype α] (P Q : PMF α) (E : Set α)
    (hP : ∃ a ∈ E, a ∈ P.support) (hQ : ∃ a ∈ E, a ∈ Q.support)
    {ε : ℝ} (hε : dist P Q ≤ ε) :
    dist (P.filter E hP) (Q.filter E hQ) ≤ 2 * ε / (Q.toOuterMeasure E).toReal := by
  classical
  have hPpos : 0 < (P.toOuterMeasure E).toReal := (toOuterMeasure_toReal_pos_iff P E).mpr hP
  have hQpos : 0 < (Q.toOuterMeasure E).toReal := (toOuterMeasure_toReal_pos_iff Q E).mpr hQ
  have hsum_P : ∑ a : α, (if a ∈ E then (P a).toReal else 0) = (P.toOuterMeasure E).toReal :=
    (toOuterMeasure_apply_toReal P E).symm
  have hterm (a : α) :
      |((P.filter E hP) a).toReal - ((Q.filter E hQ) a).toReal| =
        (Q.toOuterMeasure E).toReal⁻¹ *
          if a ∈ E then
            |((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal
              - (Q a).toReal|
          else 0 := by
    rw [filter_apply_toReal, filter_apply_toReal]
    by_cases ha : a ∈ E
    · simp only [ha, ↓reduceIte]
      have hfactor :
          (P a).toReal / (P.toOuterMeasure E).toReal - (Q a).toReal / (Q.toOuterMeasure E).toReal =
            (Q.toOuterMeasure E).toReal⁻¹ *
              (((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal -
                (Q a).toReal) := by field_simp
      rw [hfactor, abs_mul, abs_of_pos (inv_pos.mpr hQpos)]
    · simp [ha]
  have hsum_le :
      ∑ a : α, (if a ∈ E then
          |((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal
            - (Q a).toReal|
        else 0) ≤
        |(Q.toOuterMeasure E).toReal - (P.toOuterMeasure E).toReal| + 2 * dist P Q := by
    have htri (a : α) :
        (if a ∈ E then
          |((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal
            - (Q a).toReal|
        else 0) ≤
          |(Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal - 1| *
            (if a ∈ E then (P a).toReal else 0) + |(P a).toReal - (Q a).toReal| := by
      by_cases ha : a ∈ E
      · simp only [ha, ↓reduceIte]
        have hsp :
            ((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal -
                (Q a).toReal =
              ((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal - 1) * (P a).toReal +
                ((P a).toReal - (Q a).toReal) := by ring
        rw [hsp]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      · simp only [ha, ↓reduceIte, mul_zero, zero_add, abs_nonneg]
    calc ∑ a : α, (if a ∈ E then
            |((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal -
              (Q a).toReal|
          else 0)
        ≤ ∑ a : α, (|(Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal - 1| *
            (if a ∈ E then (P a).toReal else 0) + |(P a).toReal - (Q a).toReal|) :=
          Finset.sum_le_sum fun a _ ↦ htri a
      _ = |(Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal - 1| *
            (P.toOuterMeasure E).toReal + 2 * dist P Q := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_P, dist_eq]; ring
      _ = |(Q.toOuterMeasure E).toReal - (P.toOuterMeasure E).toReal| + 2 * dist P Q := by
          congr 1
          have hPabs : |(P.toOuterMeasure E).toReal| = (P.toOuterMeasure E).toReal :=
            abs_of_pos hPpos
          rw [← hPabs, ← abs_mul, hPabs, sub_mul, div_mul_cancel₀ _ hPpos.ne', one_mul]
  have hev : |(Q.toOuterMeasure E).toReal - (P.toOuterMeasure E).toReal| ≤ dist P Q := by
    rw [abs_sub_comm]
    exact abs_toOuterMeasure_toReal_sub_le_dist P Q E
  rw [dist_eq]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have h1 : (Q.toOuterMeasure E).toReal⁻¹ *
      (∑ a : α, if a ∈ E then
        |((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal - (Q a).toReal|
      else 0) / 2 ≤
      (Q.toOuterMeasure E).toReal⁻¹ * (3 * dist P Q) / 2 := by
    have h3 : (∑ a : α, if a ∈ E then
        |((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal - (Q a).toReal|
      else 0) ≤ 3 * dist P Q := by linarith
    have hinv : 0 ≤ (Q.toOuterMeasure E).toReal⁻¹ := (inv_pos.mpr hQpos).le
    nlinarith
  have h2 : (Q.toOuterMeasure E).toReal⁻¹ * (3 * dist P Q) / 2 ≤
      2 * ε / (Q.toOuterMeasure E).toReal := by
    have hnn : 0 ≤ dist P Q := dist_nonneg
    rw [div_eq_mul_inv (2 * ε), mul_comm (2 * ε)]
    have hinv : 0 ≤ (Q.toOuterMeasure E).toReal⁻¹ := (inv_pos.mpr hQpos).le
    nlinarith
  exact h1.trans h2

/-- Conditioning stability of total variation distance with deterministic postprocessing. -/
theorem tvDist_map_filter_le {α β : Type*} [Fintype α] [Fintype β]
    (P Q : PMF α) (E : Set α)
    (hP : ∃ a ∈ E, a ∈ P.support) (hQ : ∃ a ∈ E, a ∈ Q.support)
    (f : α → β) {ε : ℝ} (hε : dist P Q ≤ ε) :
    dist ((P.filter E hP).map f) ((Q.filter E hQ).map f) ≤
      2 * ε / (Q.toOuterMeasure E).toReal :=
  (dist_map_le _ _ f).trans (tvDist_filter_le P Q E hP hQ hε)

end Cslib.Probability
