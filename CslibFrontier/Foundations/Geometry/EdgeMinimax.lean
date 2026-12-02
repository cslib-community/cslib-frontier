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
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Pi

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
  let O : Set (E → ℝ) := Set.univ.pi fun _ => Set.Iio 0
  have hdisj : Disjoint O (L '' K) := by
    rw [Set.disjoint_left]
    rintro _ hO ⟨p, hp, rfl⟩
    have hload (e : E) : p.1 e < p.2 / B := by
      have he : L p e < 0 := hO e (Set.mem_univ e)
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
  obtain ⟨f, u, hlt, hge⟩ := geometric_hahn_banach_open
    (convex_pi fun _ _ => convex_Iio _) (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio)
    (hconv.linear_image L) hdisj
  have hclosed (x : E → ℝ) (hx : ∀ e, x e ≤ 0) : f x ≤ u := by
    apply closure_minimal (t := f ⁻¹' Set.Iic u) (fun y hy => (hlt y hy).le)
      (isClosed_Iic.preimage f.continuous)
    simpa only [O, closure_pi_set, closure_Iio, Set.mem_pi, Set.mem_Iic] using fun e _ => hx e
  have hu₀ : 0 ≤ u := by simpa using hclosed 0 (fun _ => le_rfl)
  have hu₁ : u ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let c := ε / (|f (L p₀)| + 1)
    have hc : 0 < c := div_pos hε (by positivity)
    have h := hge _ ⟨c • p₀, hcone p₀ hp₀ c hc, rfl⟩
    rw [map_smul, map_smul, smul_eq_mul] at h
    have hε' : c * (|f (L p₀)| + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (f (L p₀))) hc.le, h]
  let w : E → ℝ := fun e => f (Pi.single e 1)
  have hw (e : E) : 0 ≤ w e := by
    have h := hclosed (-Pi.single e 1) fun j => by
      simp only [Pi.neg_apply, neg_nonpos, Pi.single_apply]
      split_ifs <;> norm_num
    simpa [w, le_antisymm hu₁ hu₀] using h
  have hf (x : E → ℝ) : f x = ∑ e, w e * x e := by
    change f.toLinearMap x = _
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine sum_congr rfl fun e _ => ?_
    have hb : (fun j : E => if e = j then (1 : ℝ) else 0) = Pi.single e 1 := by
      funext j
      simp only [Pi.single_apply, eq_comm]
    rw [hb, smul_eq_mul, mul_comm]
    rfl
  have hsum : 0 < ∑ e, w e := by
    have h := hlt (fun _ => -1) (fun _ _ => neg_lt_zero.mpr zero_lt_one)
    simp only [hf, mul_neg, mul_one, Finset.sum_neg_distrib, le_antisymm hu₁ hu₀] at h
    exact neg_neg_iff_pos.mp h
  refine ⟨fun e => w e / ∑ e, w e, fun e => div_nonneg (hw e) hsum.le, ?_, fun p hp => ?_⟩
  · rw [← sum_div, div_self hsum.ne']
  have h := hu₀.trans (hge _ ⟨p, hp, rfl⟩)
  simp_rw [hf, hL, mul_sub, sum_sub_distrib, ← sum_mul, mul_left_comm _ B, ← mul_sum] at h
  simp_rw [div_mul_eq_mul_div, ← sum_div, mul_div_assoc', le_div_iff₀ hsum]
  linarith

end Cslib.Geometry
