/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Edge weights from a bounded demand

The convex minimax step in the proof of [OpenAI2026HamiltonianPermanent, Lemma 7.3]. Let `K` be a
convex cone of pairs `(y, d)` of nonnegative edge loads `y : E → ℝ` and a demand `d`, such that
loads at most one on every edge force demand at most `B > 0`. Then some probability weighting `w`
of the edges bounds every demand by `B` times the weighted load
(`Cslib.Geometry.exists_edgeWeights`). The proof separates the slice of demand one from the open
set of loads below `1 / B` on every edge.

## Main results

* `Cslib.Geometry.exists_edgeWeights`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Lemma 7.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.Geometry

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A continuous linear functional on `E → ℝ` is the weighted sum with weights its values on the
coordinate vectors. -/
theorem dual_apply_eq_sum (f : StrongDual ℝ (E → ℝ)) (x : E → ℝ) :
    f x = ∑ e, f (Pi.single e 1) * x e := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [show (Pi.single e (x e) : E → ℝ) = x e • Pi.single e 1 by
    rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]

omit [DecidableEq E] in
/-- **Edge weights from a bounded demand** [OpenAI2026HamiltonianPermanent, proof of Lemma 7.3]:
for a convex cone `K` of nonnegative edge loads with demands, in which loads at most one on every
edge force demand at most `B > 0`, some probability weighting of the edges bounds every demand by
`B` times the weighted load. -/
theorem exists_edgeWeights [Nonempty E] (K : Set ((E → ℝ) × ℝ)) (hconv : Convex ℝ K)
    (hcone : ∀ p ∈ K, ∀ c : ℝ, 0 < c → c • p ∈ K) (hnonneg : ∀ p ∈ K, ∀ e, 0 ≤ p.1 e)
    {B : ℝ} (hB : 0 < B) (hbound : ∀ p ∈ K, (∀ e, p.1 e ≤ 1) → p.2 ≤ B) :
    ∃ w : E → ℝ, (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ ∀ p ∈ K, p.2 ≤ B * ∑ e, w e * p.1 e := by
  classical
  -- The slice of demand one, as loads.
  set C : Set (E → ℝ) := Prod.fst '' {p ∈ K | p.2 = 1}
  set O : Set (E → ℝ) := {x | ∀ e, x e < 1 / B}
  by_cases hC : C.Nonempty
  swap
  · -- No positive demand: any weighting works.
    refine ⟨fun _ => 1 / Fintype.card E, fun _ => by positivity, ?_, fun p hp => ?_⟩
    · simp [Fintype.card_ne_zero]
    have hle : p.2 ≤ 0 := by
      by_contra h
      push Not at h
      refine hC ⟨(p.2)⁻¹ • p.1, (p.2)⁻¹ • p, ⟨hcone p hp _ (inv_pos.mpr h), ?_⟩, rfl⟩
      simp [h.ne']
    have : 0 ≤ B * ∑ e, 1 / (Fintype.card E : ℝ) * p.1 e :=
      mul_nonneg hB.le (sum_nonneg fun e _ => mul_nonneg (by positivity) (hnonneg p hp e))
    linarith
  -- Separation.
  have hCconv : Convex ℝ C := by
    have h := (hconv.inter (convex_hyperplane (f := Prod.snd)
      (LinearMap.snd ℝ (E → ℝ) ℝ).isLinear (1 : ℝ))).linear_image (LinearMap.fst ℝ (E → ℝ) ℝ)
    exact h
  have hOconv : Convex ℝ O := by
    simp only [O, Set.ofPred_forall]
    exact convex_iInter fun e => convex_halfSpace_lt (f := fun x : E → ℝ => x e)
      (by exact (LinearMap.proj e : (E → ℝ) →ₗ[ℝ] ℝ).isLinear) _
  have hOopen : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun e => isOpen_lt (continuous_apply e) continuous_const
  have hdisj : Disjoint O C := by
    rw [Set.disjoint_left]
    rintro x hxO ⟨p, ⟨hpK, hp1⟩, rfl⟩
    -- Scale the loads up to the constraints.
    set M := univ.sup' univ_nonempty p.1
    have hM : M < 1 / B := (sup'_lt_iff _).mpr fun e _ => hxO e
    rcases le_or_gt M 0 with hM0 | hM0
    · have h := hbound _ (hcone p hpK (2 * B) (by positivity)) fun e => by
        have : p.1 e ≤ 0 := (le_sup' p.1 (mem_univ e)).trans hM0
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
        nlinarith
      simp only [Prod.smul_snd, smul_eq_mul, hp1, mul_one] at h
      linarith
    · have h := hbound _ (hcone p hpK M⁻¹ (inv_pos.mpr hM0)) fun e => by
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
        rw [inv_mul_le_iff₀ hM0, mul_one]
        exact le_sup' p.1 (mem_univ e)
      simp only [Prod.smul_snd, smul_eq_mul, hp1, mul_one] at h
      rw [lt_div_iff₀ hB] at hM
      rw [inv_le_iff_one_le_mul₀ hM0] at h
      linarith
  obtain ⟨f, u, hfO, hfC⟩ := geometric_hahn_banach_open hOconv hOopen hCconv hdisj
  set w : E → ℝ := fun e => f (Pi.single e 1)
  have hf : ∀ x, f x = ∑ e, w e * x e := dual_apply_eq_sum f
  have hconst : ∀ k : ℝ, f (fun _ => k) = k * ∑ e, w e := fun k => by
    rw [hf, mul_sum]; exact sum_congr rfl fun e _ => mul_comm _ _
  -- The weights are nonnegative.
  have hw0 : ∀ e, 0 ≤ w e := by
    intro e
    by_contra hneg
    push Not at hneg
    set K0 := 1 / (2 * B) * ∑ e, w e
    set lam := max 0 ((u - K0) / (-w e))
    have hmem : (fun e' => 1 / (2 * B) - lam * (Pi.single e 1 : E → ℝ) e') ∈ O := fun e' => by
      have : 0 ≤ lam * (Pi.single e 1 : E → ℝ) e' :=
        mul_nonneg (le_max_left _ _) (by by_cases h : e' = e <;> simp [h])
      have : 1 / (2 * B) < 1 / B := by
        rw [div_lt_div_iff₀ (by positivity) hB]; linarith
      linarith
    have hval : f (fun e' => 1 / (2 * B) - lam * (Pi.single e 1 : E → ℝ) e') = K0 - lam * w e := by
      rw [hf]
      simp only [mul_sub, sum_sub_distrib, K0, mul_sum]
      congr 1
      · exact sum_congr rfl fun _ _ => mul_comm _ _
      · rw [sum_eq_single e (fun b _ hb => by simp [hb]) (by simp)]
        simp
        ring
    have h1 := hfO _ hmem
    rw [hval] at h1
    have h2 : (u - K0) / (-w e) ≤ lam := le_max_right _ _
    rw [div_le_iff₀ (by linarith)] at h2
    linarith
  -- The total weight is positive and controls the threshold.
  obtain ⟨x₀, hx₀⟩ := hC
  have hsum_pos : 0 < ∑ e, w e := by
    rcases (sum_nonneg fun e (_ : e ∈ univ) => hw0 e).lt_or_eq with h | h
    · exact h
    · have hw : ∀ e, w e = 0 := fun e =>
        (sum_eq_zero_iff_of_nonneg fun e _ => hw0 e).mp h.symm e (mem_univ e)
      have h1 := hfC x₀ hx₀
      have h2 := hfO (fun _ => 0) fun e => by positivity
      rw [hf] at h1 h2
      simp only [hw, zero_mul, sum_const_zero] at h1 h2
      linarith
  have hu : 1 / B * ∑ e, w e ≤ u := by
    by_contra hlt
    push Not at hlt
    set ε := (1 / B * ∑ e, w e - u) / (2 * ∑ e, w e)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have h1 := hfO (fun _ => 1 / B - ε) fun e => by linarith
    rw [hconst] at h1
    have : (1 / B - ε) * ∑ e, w e = 1 / B * ∑ e, w e - (1 / B * ∑ e, w e - u) / 2 := by
      simp only [ε]; field_simp
    linarith
  set Wt := ∑ e, w e
  refine ⟨fun e => w e / Wt, fun e => div_nonneg (hw0 e) hsum_pos.le, ?_, fun p hp => ?_⟩
  · simp only [div_eq_mul_inv]
    rw [← sum_mul, mul_inv_cancel₀ hsum_pos.ne']
  have hsplit : ∑ e, w e / Wt * p.1 e = (∑ e, w e * p.1 e) / Wt := by
    simp only [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun e _ => by ring
  rw [hsplit]
  have hS : 0 ≤ B * ((∑ e, w e * p.1 e) / Wt) :=
    mul_nonneg hB.le (div_nonneg (sum_nonneg fun e _ => mul_nonneg (hw0 e) (hnonneg p hp e))
      hsum_pos.le)
  rcases le_or_gt p.2 0 with hp0 | hp0
  · linarith
  -- Normalize the demand to one.
  have hmem : (p.2)⁻¹ • p.1 ∈ C :=
    ⟨(p.2)⁻¹ • p, ⟨hcone p hp _ (inv_pos.mpr hp0), by simp [hp0.ne']⟩, rfl⟩
  have h1 := hfC _ hmem
  rw [hf] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have h2 : ∑ e, w e * ((p.2)⁻¹ * p.1 e) = (p.2)⁻¹ * ∑ e, w e * p.1 e := by
    rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
  rw [h2] at h1
  have h4 : 1 / B * Wt ≤ (p.2)⁻¹ * ∑ e, w e * p.1 e := hu.trans h1
  rw [mul_div_assoc', le_div_iff₀ hsum_pos]
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hB.le hp0.le)
  have h6 : B * p.2 * (1 / B * Wt) = p.2 * Wt := by field_simp
  have h7 : B * p.2 * ((p.2)⁻¹ * ∑ e, w e * p.1 e) = B * ∑ e, w e * p.1 e := by field_simp
  linarith

end Cslib.Geometry
