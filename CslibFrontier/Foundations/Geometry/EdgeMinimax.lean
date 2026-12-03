/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import CslibFrontier.Foundations.Geometry.NegativeOrthant

/-!
# Edge weights from a bounded demand

The convex minimax step in the proof of [OpenAI2026HamiltonianPermanent, Lemma 7.3]. Let `K` be a
convex cone of pairs `(y, d)` of nonnegative edge loads `y : E → ℝ` and a demand `d`, such that
loads at most one on every edge force demand at most `B > 0`. Then some probability weighting `w`
of the edges bounds every demand by `B` times the weighted load
(`Cslib.Geometry.exists_edgeWeights`). The proof separates the vectors `e ↦ B * y e - d` from the
open negative orthant.

## Main results

* `Cslib.Geometry.exists_edgeWeights`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Lemma 7.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.Geometry

variable {E : Type*} [Fintype E]

/-- **Edge weights from a bounded demand** [OpenAI2026HamiltonianPermanent, proof of Lemma 7.3]:
for a convex cone `K` of nonnegative edge loads with demands, in which loads at most one on every
edge force demand at most `B > 0`, some probability weighting of the edges bounds every demand by
`B` times the weighted load. -/
theorem exists_edgeWeights [Nonempty E] (K : Set ((E → ℝ) × ℝ)) (hconv : Convex ℝ K)
    (hcone : ∀ p ∈ K, ∀ c : ℝ, 0 < c → c • p ∈ K) (hnonneg : ∀ p ∈ K, ∀ e, 0 ≤ p.1 e)
    {B : ℝ} (hB : 0 < B) (hbound : ∀ p ∈ K, (∀ e, p.1 e ≤ 1) → p.2 ≤ B) :
    ∃ w : E → ℝ, (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ ∀ p ∈ K, p.2 ≤ B * ∑ e, w e * p.1 e := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨fun _ => 1 / Fintype.card E, fun _ => by positivity,
      by simp [Fintype.card_ne_zero], by simp⟩
  let L : ((E → ℝ) × ℝ) →ₗ[ℝ] (E → ℝ) :=
    B • LinearMap.fst ℝ (E → ℝ) ℝ - LinearMap.pi (fun _ => LinearMap.snd ℝ (E → ℝ) ℝ)
  have hL (p : (E → ℝ) × ℝ) (e : E) : L p e = B * p.1 e - p.2 := rfl
  have hdisj : Disjoint (negOrthant E) (L '' K) := by
    rw [Set.disjoint_left]
    rintro _ hO ⟨p, hp, rfl⟩
    have hload (e : E) : p.1 e < p.2 / B := by
      have he : L p e < 0 := mem_negOrthant.mp hO e
      rw [hL] at he
      rw [lt_div_iff₀ hB, mul_comm]
      linarith
    let M := univ.sup' univ_nonempty p.1
    have hM : M < p.2 / B := (sup'_lt_iff _).2 fun e _ => hload e
    obtain ⟨e₀⟩ := ‹Nonempty E›
    have hM₀ : 0 ≤ M := (hnonneg p hp e₀).trans (le_sup' p.1 (mem_univ e₀))
    obtain ⟨s, hMs, hsd⟩ := exists_between hM
    have hs : 0 < s := hM₀.trans_lt hMs
    have hscaled := hbound _ (hcone p hp _ (inv_pos.mpr hs)) fun e => by
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hs, mul_one]
      exact (le_sup' p.1 (mem_univ e)).trans hMs.le
    simp only [Prod.smul_snd, smul_eq_mul, inv_mul_le_iff₀ hs] at hscaled
    rw [lt_div_iff₀ hB] at hsd
    linarith
  have hzero : (0 : E → ℝ) ∈ closure (L '' K) := by
    have h₀ : (0 : ℝ) ∈ closure (Set.Ioi 0) := by simp
    simpa using map_mem_closure (t := L '' K) (f := fun c : ℝ => c • L p₀)
      (continuous_id.smul continuous_const) h₀
      (fun c hc => ⟨c • p₀, hcone p₀ hp₀ c hc, L.map_smul c p₀⟩)
  obtain ⟨w, hw, ⟨e, he⟩, hge⟩ :=
    exists_weights_of_disjoint_negOrthant (hconv.linear_image L) hdisj hzero
  have hsum : 0 < ∑ e, w e := he.trans_le (single_le_sum (fun i _ => hw i) (mem_univ e))
  refine ⟨fun e => w e / ∑ e, w e, fun e => div_nonneg (hw e) hsum.le, ?_, fun p hp => ?_⟩
  · rw [← sum_div, div_self hsum.ne']
  have h := hge _ ⟨p, hp, rfl⟩
  simp_rw [hL, mul_sub, sum_sub_distrib, ← sum_mul, mul_left_comm _ B, ← mul_sum] at h
  simp_rw [div_mul_eq_mul_div, ← sum_div, mul_div_assoc', le_div_iff₀ hsum]
  linarith

end Cslib.Geometry
