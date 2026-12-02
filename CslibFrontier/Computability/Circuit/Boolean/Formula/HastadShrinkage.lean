/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Khrapchenko
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Håstad's `p²` De Morgan Formula Shrinkage Theorem

This file formalizes Håstad's `p²` shrinkage theorem for De Morgan formulas under random
restrictions `R_p` [Hastad1998, Theorem 7.1], proving Lemma 6.1, Lemmas 7.4, 7.3, 7.2, and
Theorem 7.1.
-/

@[expose] public section

namespace Cslib.Circuits.Formula.Hastad

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Finset Function

section ExpectationsAndEvents

variable {n : ℕ}

theorem DMFormula.NoConst.leafSize_pos {φ : DMFormula n} (hφ : φ.NoConst) : 1 ≤ φ.leafSize := by
  induction φ with
  | const _ => exact hφ.elim
  | lit _ _ => simp [DMFormula.leafSize]
  | and _ _ ih₁ ih₂ => exact le_trans (by norm_num) (Nat.add_le_add (ih₁ hφ.1) (ih₂ hφ.2))
  | or _ _ ih₁ ih₂ => exact le_trans (by norm_num) (Nat.add_le_add (ih₁ hφ.1) (ih₂ hφ.2))

theorem DMFormula.NoConst.dual {φ : DMFormula n} (hφ : φ.NoConst) : φ.dual.NoConst := by
  induction φ with
  | const _ => exact hφ.elim
  | lit _ _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩

theorem DMFormula.IsConstOrNoConst.eq_const_of_leafSize_eq_zero {φ : DMFormula n}
    (h : φ.IsConstOrNoConst) (hz : φ.leafSize = 0) : ∃ b, φ = .const b := by
  rcases h with ⟨b, rfl⟩ | hnc
  · exact ⟨b, rfl⟩
  · have := hnc.leafSize_pos; omega

/-- Expectation of a real-valued function on restrictions under `R_p`. -/
noncomputable def rpExpect (p : ℝ) (f : PartialAssignment (Fin n) → ℝ) : ℝ :=
  ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * f ρ

theorem rpExpect_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : PartialAssignment (Fin n) → ℝ} (hf : ∀ ρ, 0 ≤ f ρ) :
    0 ≤ rpExpect p f :=
  Finset.sum_nonneg fun ρ _ => mul_nonneg (rpWeight_nonneg hp0 hp1 ρ) (hf ρ)

theorem rpExpect_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : PartialAssignment (Fin n) → ℝ} (h : ∀ ρ, f ρ ≤ g ρ) :
    rpExpect p f ≤ rpExpect p g :=
  Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (h ρ) (rpWeight_nonneg hp0 hp1 ρ)

theorem rpExpect_add (p : ℝ) (f g : PartialAssignment (Fin n) → ℝ) :
    rpExpect p (fun ρ => f ρ + g ρ) = rpExpect p f + rpExpect p g := by
  unfold rpExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem rpExpect_sub (p : ℝ) (f g : PartialAssignment (Fin n) → ℝ) :
    rpExpect p (fun ρ => f ρ - g ρ) = rpExpect p f - rpExpect p g := by
  unfold rpExpect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

theorem rpExpect_const_mul (p c : ℝ) (f : PartialAssignment (Fin n) → ℝ) :
    rpExpect p (fun ρ => c * f ρ) = c * rpExpect p f := by
  unfold rpExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  ring

theorem rpExpect_const (p c : ℝ) : rpExpect (n := n) p (fun _ => c) = c := by
  unfold rpExpect
  rw [← Finset.sum_mul, sum_rpWeight_eq_one, one_mul]

theorem rpExpect_indicator (p : ℝ) (S : Finset (PartialAssignment (Fin n))) :
    rpExpect p (fun ρ => if ρ ∈ S then (1 : ℝ) else 0) = rpProb p S := by
  unfold rpExpect rpProb
  classical
  calc
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (if ρ ∈ S then 1 else 0)
        = ∑ ρ : PartialAssignment (Fin n), if ρ ∈ S then rpWeight p ρ else 0 := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          split_ifs <;> simp
    _ = ∑ ρ ∈ S, rpWeight p ρ := by rw [← Finset.sum_filter]; simp

/-- Restrictions leaving at least `s` leaves in `φ|_ρ`. -/
def sizeGe (φ : DMFormula n) (s : ℕ) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ => s ≤ (simplifyRestrict ρ φ).leafSize

/-- Restrictions making `φ|_ρ` equal a single literal `(i, neg)`. -/
def isLitSet (φ : DMFormula n) (i : Fin n) (neg : Bool) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ => simplifyRestrict ρ φ = .lit i neg

/-- `L₂(φ|_ρ)`: equals `L(φ|_ρ)` when `L(φ|_ρ) ≥ 2` and `0` otherwise. -/
noncomputable def excessSize (φ : DMFormula n) (ρ : PartialAssignment (Fin n)) : ℝ :=
  if 2 ≤ (simplifyRestrict ρ φ).leafSize then ((simplifyRestrict ρ φ).leafSize : ℝ) else 0

/-- `E[L₂(φ|_ρ)]` under `R_p`. -/
noncomputable def E2 (p : ℝ) (φ : DMFormula n) : ℝ :=
  rpExpect p (excessSize φ)

theorem excessSize_nonneg (φ : DMFormula n) (ρ : PartialAssignment (Fin n)) :
    0 ≤ excessSize φ ρ := by
  unfold excessSize
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem E2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DMFormula n) :
    0 ≤ E2 p φ :=
  rpExpect_nonneg hp0 hp1 (excessSize_nonneg φ)

@[simp] theorem excessSize_dual (φ : DMFormula n) (ρ : PartialAssignment (Fin n)) :
    excessSize φ.dual ρ = excessSize φ ρ := by
  simp [excessSize, simplifyRestrict_dual, DMFormula.leafSize_dual]

@[simp] theorem E2_dual (p : ℝ) (φ : DMFormula n) : E2 p φ.dual = E2 p φ := by
  unfold E2 rpExpect
  simp

@[simp] theorem sizeGe_dual (φ : DMFormula n) (s : ℕ) : sizeGe φ.dual s = sizeGe φ s := by
  ext ρ
  simp [sizeGe, simplifyRestrict_dual, DMFormula.leafSize_dual]

theorem sizeGe_and_comm (φ₁ φ₂ : DMFormula n) (s : ℕ) :
    sizeGe (φ₁.and φ₂) s = sizeGe (φ₂.and φ₁) s := by
  ext ρ
  simp only [sizeGe, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [(simplifyRestrict_and_comm_leafSize ρ φ₁ φ₂).1]

theorem E2_and_comm (p : ℝ) (φ₁ φ₂ : DMFormula n) : E2 p (φ₁.and φ₂) = E2 p (φ₂.and φ₁) := by
  unfold E2 rpExpect excessSize
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [(simplifyRestrict_and_comm_leafSize ρ φ₁ φ₂).1]

theorem excessSize_lit (i : Fin n) (neg : Bool) (ρ : PartialAssignment (Fin n)) :
    excessSize (.lit i neg) ρ = 0 := by
  have hle : (simplifyRestrict ρ (.lit i neg)).leafSize ≤ 1 := by
    rw [simplifyRestrict_lit]
    cases ρ i <;> simp
  unfold excessSize
  split_ifs with h
  · omega
  · rfl

theorem E2_lit {p : ℝ} (i : Fin n) (neg : Bool) : E2 p (.lit i neg) = 0 := by
  unfold E2 rpExpect
  simp [excessSize_lit]

theorem leafSize_eq_excessSize_add_cset (φ : DMFormula n) (ρ : PartialAssignment (Fin n)) :
    ((simplifyRestrict ρ φ).leafSize : ℝ) =
      excessSize φ ρ + (if ρ ∈ Cset φ Finset.univ then (1 : ℝ) else 0) := by
  have hc : ρ ∈ Cset φ Finset.univ ↔ (simplifyRestrict ρ φ).leafSize = 1 := by
    simp [Cset]
  simp only [excessSize]
  split_ifs with h2 h1 h1
  · rw [hc] at h1; omega
  · rw [add_zero]
  · rw [hc] at h1; rw [h1]; norm_num
  · rw [hc] at h1
    have h0 : (simplifyRestrict ρ φ).leafSize = 0 := by omega
    rw [h0]; norm_num

theorem rpExpect_leafSize_eq_E2_add_Cset (p : ℝ) (φ : DMFormula n) :
    rpExpect p (fun ρ => ((simplifyRestrict ρ φ).leafSize : ℝ)) =
      E2 p φ + rpProb p (Cset φ Finset.univ) := by
  have hfn : (fun ρ => ((simplifyRestrict ρ φ).leafSize : ℝ)) =
      fun ρ => excessSize φ ρ + (if ρ ∈ Cset φ Finset.univ then 1 else 0) :=
    funext (leafSize_eq_excessSize_add_cset φ)
  rw [hfn, rpExpect_add, rpExpect_indicator]
  rfl

theorem rpCondProb_univ (p : ℝ) (E : Finset (PartialAssignment (Fin n))) :
    rpCondProb p E Finset.univ = rpProb p E := by
  unfold rpCondProb
  have h1 : rpProb (n := n) p Finset.univ = 1 := sum_rpWeight_eq_one p
  simp [h1]

theorem isFilter_isLitSet_liftFilter {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ)
    (φ : DMFormula n) (i : Fin n) (neg : Bool) :
    IsFilter (liftFilter (Δ ∩ isLitSet φ i neg) i) := by
  have heq : Δ ∩ isLitSet φ i neg = Δ.filter fun ρ => simplifyRestrict ρ φ = .lit i neg := by
    ext ρ
    simp [isLitSet]
  rw [heq]
  exact isFilter_liftFilter_eq_lit hΔ φ i neg

theorem simplifyRestrict_single_neg_simplifyRestrict {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {i : Fin n} {neg : Bool} (h1 : simplifyRestrict ρ φ₁ = .lit i neg) :
    simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂) =
      simplifyRestrict ρ (simplifyRestrict (single i (!neg)) φ₂) := by
  have hfree : ρ i = none := eq_none_of_simplifyRestrict_eq_lit h1
  have hcomp : Compatible ρ (single i (!neg)) := (compatible_single_of_eq_none hfree).symm
  rw [simplifyRestrict_simplifyRestrict hcomp φ₂,
    simplifyRestrict_simplifyRestrict hcomp.symm φ₂, hcomp.union_comm]

theorem one_le_logb_two {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
  simpa using hx

theorem logb_two_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Real.logb 2 x :=
  Real.logb_nonneg one_lt_two hx

end ExpectationsAndEvents

section Lemma61

variable {n : ℕ}

private theorem rpCondProb_sizeGe_one_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n} (hφ : φ.NoConst)
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ)
    (hs2 : rpCondProb p (sizeGe φ 2) Δ ≤
      (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)))
    (hq : 2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) ≤ 1) :
    rpCondProb p (sizeGe φ 1) Δ ≤ qParam p * Real.sqrt (φ.leafSize : ℝ) := by
  have hsub : sizeGe φ 1 ⊆ Cset φ Finset.univ ∪ sizeGe φ 2 := by
    intro ρ hρ
    simp only [sizeGe, Cset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hρ ⊢
    by_cases h2 : 2 ≤ (simplifyRestrict ρ φ).leafSize
    · exact Or.inr h2
    · exact Or.inl (by omega)
  have hmono := rpCondProb_mono hp0 hp1.le hsub Δ
  have hunion := rpCondProb_union_le hp0 hp1.le (Cset φ Finset.univ) (sizeGe φ 2) Δ
  have hC : rpCondProb p (Cset φ Finset.univ) Δ ≤ qParam p * Real.sqrt (φ.leafSize : ℝ) / 2 := by
    have h1 := rpCondProb_leafSize_eq_one_le_half hp0 hp1 hφ hΔ
    have hceq : Cset φ Finset.univ ∩ Δ = Cset φ Δ := by
      ext ρ; simp [Cset, and_comm]
    have hce : rpCondProb p (Cset φ Finset.univ) Δ = rpCondProb p (Cset φ Δ) Δ := by
      unfold rpCondProb
      rw [hceq, Finset.inter_eq_left.mpr Cset_subset]
    rw [hce]
    exact h1
  have hs2_half :
      (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)) ≤
        qParam p * Real.sqrt (φ.leafSize : ℝ) / 2 := by
    have hq0 : 0 ≤ qParam p := qParam_nonneg hp0 hp1
    have hL1 : (1 : ℝ) ≤ (φ.leafSize : ℝ) := by exact_mod_cast hφ.leafSize_pos
    have hlog0 : 0 ≤ Real.logb 2 (φ.leafSize : ℝ) := logb_two_nonneg hL1
    have hmul := mul_le_mul_of_nonneg_left hq (mul_nonneg hq0 (Real.sqrt_nonneg (φ.leafSize : ℝ)))
    have hrw : qParam p * Real.sqrt (φ.leafSize : ℝ) *
        (2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ))) =
        2 * ((qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ))) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      calc
        qParam p * Real.sqrt (φ.leafSize : ℝ) *
            (2 * qParam p * (Real.sqrt (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ))))
            = 2 * ((qParam p) ^ 2 * (Real.sqrt (φ.leafSize : ℝ) * Real.sqrt (φ.leafSize : ℝ)) *
                Real.sqrt (Real.logb 2 (φ.leafSize : ℝ))) := by ring
        _ = 2 * ((qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ))) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    linarith
  linarith

private theorem sqrt_log_step_bound {L₁ L₂ : ℕ} (h1 : 1 ≤ L₁) (h2 : 2 ≤ L₂) (h12 : L₁ ≤ L₂) :
    Real.sqrt (Real.logb 2 (L₁ : ℝ)) + 1 / (4 * Real.sqrt (Real.logb 2 (L₂ : ℝ))) ≤
      Real.sqrt (Real.logb 2 ((L₁ + L₂ : ℕ) : ℝ)) := by
  have hlog2 : 1 ≤ Real.logb 2 (L₂ : ℝ) := one_le_logb_two (by exact_mod_cast h2)
  have hsqrt2_pos : 0 < Real.sqrt (Real.logb 2 (L₂ : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hLsum : (L₁ + L₂ : ℝ) = ((L₁ + L₂ : ℕ) : ℝ) := by norm_cast
  rw [← hLsum]
  rcases eq_or_lt_of_le h1 with rfl | h1lt
  · simp only [Nat.cast_one, Real.logb_one, Real.sqrt_zero, zero_add]
    have hge2 : (2 : ℝ) ≤ 1 + (L₂ : ℝ) := by
      have : (2 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast h2
      linarith
    have hlog_sum : 1 ≤ Real.sqrt (Real.logb 2 (1 + (L₂ : ℝ))) := by
      simpa using Real.sqrt_le_sqrt (one_le_logb_two hge2)
    have hfour : 1 / (4 * Real.sqrt (Real.logb 2 (L₂ : ℝ))) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 1 ≤ Real.sqrt (Real.logb 2 (L₂ : ℝ)) := by
        simpa using Real.sqrt_le_sqrt hlog2
      linarith
    exact hfour.trans hlog_sum
  · have hL1_2 : (2 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast h1lt
    have hL2_pos : (0 : ℝ) < (L₂ : ℝ) := by exact_mod_cast (by omega : 0 < L₂)
    have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by linarith
    have h1_le_log1 : 1 ≤ Real.logb 2 (L₁ : ℝ) := one_le_logb_two hL1_2
    have h2L1_le : 2 * (L₁ : ℝ) ≤ (L₁ : ℝ) + (L₂ : ℝ) := by
      have : (L₁ : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast h12
      linarith
    have hsum_le_2L2 : (L₁ : ℝ) + (L₂ : ℝ) ≤ 2 * (L₂ : ℝ) := by
      have : (L₁ : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast h12
      linarith
    have hlog_lower : Real.logb 2 (L₁ : ℝ) + 1 ≤ Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ)) := by
      calc
        Real.logb 2 (L₁ : ℝ) + 1
            = Real.logb 2 (L₁ : ℝ) + Real.logb 2 2 := by rw [Real.logb_self_eq_one one_lt_two]
        _ = Real.logb 2 (2 * (L₁ : ℝ)) := by
              rw [mul_comm, Real.logb_mul hL1_pos.ne' two_ne_zero]
        _ ≤ Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ)) :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) h2L1_le
    have hlog_upper : Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ)) ≤ 4 * Real.logb 2 (L₂ : ℝ) := by
      calc
        Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ))
            ≤ Real.logb 2 (2 * (L₂ : ℝ)) :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) hsum_le_2L2
        _ = 1 + Real.logb 2 (L₂ : ℝ) := by
              rw [Real.logb_mul two_ne_zero hL2_pos.ne', Real.logb_self_eq_one one_lt_two]
        _ ≤ 4 * Real.logb 2 (L₂ : ℝ) := by linarith
    set u := Real.sqrt (Real.logb 2 (L₁ : ℝ))
    set v := Real.sqrt (Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ)))
    set w := Real.sqrt (Real.logb 2 (L₂ : ℝ))
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hv1 : 1 ≤ v := by
      have : 1 ≤ Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ)) := by linarith
      simpa [v] using Real.sqrt_le_sqrt this
    have huv : u ^ 2 + 1 ≤ v ^ 2 := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      exact hlog_lower
    have hv_le_2w : v ≤ 2 * w := by
      have hsq : Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ)) ≤ (2 * w) ^ 2 := by
        have hwsq : w ^ 2 = Real.logb 2 (L₂ : ℝ) := Real.sq_sqrt (by linarith)
        nlinarith [hwsq, hlog_upper]
      exact (Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩)
    have hvu : 1 ≤ (v - u) * (2 * v) := by nlinarith [hu0, hv1, huv]
    have h1_step : 1 / (2 * v) ≤ v - u := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h2_step : 1 / (4 * w) ≤ 1 / (2 * v) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith

private theorem qParam_sqrt_quad_le {q L₁ L₂ log₂ t : ℝ}
    (_hq : 0 ≤ q) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hlog : 0 < log₂) (ht : 0 ≤ t) :
    (1 - t) * (q ^ 2 * L₂ * Real.sqrt log₂) + q ^ 2 * Real.sqrt (L₁ * L₂) * Real.sqrt t ≤
      q ^ 2 * L₂ * Real.sqrt log₂ + q ^ 2 * L₁ / (4 * Real.sqrt log₂) := by
  have hslog : 0 < Real.sqrt log₂ := Real.sqrt_pos.mpr hlog
  have hquad : 0 ≤ (2 * Real.sqrt (L₂ * Real.sqrt log₂) * Real.sqrt t -
      Real.sqrt L₁ / Real.sqrt (Real.sqrt log₂)) ^ 2 := sq_nonneg _
  have h1 : 4 * (L₂ * Real.sqrt log₂) * t + L₁ / Real.sqrt log₂ -
      4 * Real.sqrt (L₁ * L₂) * Real.sqrt t ≥ 0 := by
    have hr1 : (2 * Real.sqrt (L₂ * Real.sqrt log₂) * Real.sqrt t) ^ 2 =
        4 * (L₂ * Real.sqrt log₂) * t := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hL₂ hslog.le), Real.sq_sqrt ht]
      norm_num
    have hr2 : (Real.sqrt L₁ / Real.sqrt (Real.sqrt log₂)) ^ 2 = L₁ / Real.sqrt log₂ := by
      rw [div_pow, Real.sq_sqrt hL₁, Real.sq_sqrt hslog.le]
    have hr3 : 2 * (2 * Real.sqrt (L₂ * Real.sqrt log₂) * Real.sqrt t) *
        (Real.sqrt L₁ / Real.sqrt (Real.sqrt log₂)) = 4 * Real.sqrt (L₁ * L₂) * Real.sqrt t := by
      have hss : Real.sqrt (L₂ * Real.sqrt log₂) / Real.sqrt (Real.sqrt log₂) = Real.sqrt L₂ := by
        rw [Real.sqrt_mul hL₂, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hslog).ne']
      calc
        2 * (2 * Real.sqrt (L₂ * Real.sqrt log₂) * Real.sqrt t) *
            (Real.sqrt L₁ / Real.sqrt (Real.sqrt log₂))
            = 4 * (Real.sqrt L₁ * (Real.sqrt (L₂ * Real.sqrt log₂) /
                Real.sqrt (Real.sqrt log₂))) * Real.sqrt t := by ring
        _ = 4 * (Real.sqrt L₁ * Real.sqrt L₂) * Real.sqrt t := by rw [hss]
        _ = 4 * Real.sqrt (L₁ * L₂) * Real.sqrt t := by rw [Real.sqrt_mul hL₁]
    linarith [hquad]
  have h2 : - t * (L₂ * Real.sqrt log₂) + Real.sqrt (L₁ * L₂) * Real.sqrt t ≤
      L₁ / (4 * Real.sqrt log₂) := by
    have h4 : 4 * (- t * (L₂ * Real.sqrt log₂) + Real.sqrt (L₁ * L₂) * Real.sqrt t) =
        - (4 * (L₂ * Real.sqrt log₂) * t - 4 * Real.sqrt (L₁ * L₂) * Real.sqrt t) := by ring
    have hdiv : L₁ / Real.sqrt log₂ = 4 * (L₁ / (4 * Real.sqrt log₂)) := by ring
    linarith [h1, h4, hdiv]
  have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg q)
  have hrhs : q ^ 2 * (L₁ / (4 * Real.sqrt log₂)) = q ^ 2 * L₁ / (4 * Real.sqrt log₂) := by
    ring
  linarith

private theorem cond_threshold_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {M N : ℕ}
    (h1 : 1 ≤ M) (hMN : M ≤ N)
    (hq : 2 * qParam p * Real.sqrt ((N : ℝ) * Real.logb 2 (N : ℝ)) ≤ 1) :
    2 * qParam p * Real.sqrt ((M : ℝ) * Real.logb 2 (M : ℝ)) ≤ 1 := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
  have hMNr : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
  have hlog : Real.logb 2 (M : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) hMNr
  have hprod : (M : ℝ) * Real.logb 2 (M : ℝ) ≤ (N : ℝ) * Real.logb 2 (N : ℝ) :=
    mul_le_mul hMNr hlog (logb_two_nonneg hM1) (by linarith)
  have hle : 2 * qParam p * Real.sqrt ((M : ℝ) * Real.logb 2 (M : ℝ)) ≤
      2 * qParam p * Real.sqrt ((N : ℝ) * Real.logb 2 (N : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod)
      (mul_nonneg zero_le_two (qParam_nonneg hp0 hp1))
  exact hle.trans hq

/-- **Håstad (1998) Lemma 6.1:** Probability bound `Pr[L(φ|_ρ) ≥ 2 | Δ] ≤ q² L √(log₂ L)`
under any filter `Δ`, provided `2 q √(L log₂ L) ≤ 1`. -/
theorem rpCondProb_sizeGe_two_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ : DMFormula n} (hφ : φ.NoConst)
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ)
    (hq : 2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) ≤ 1) :
    rpCondProb p (sizeGe φ 2) Δ ≤
      (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)) := by
  induction hN : φ.leafSize using Nat.strong_induction_on generalizing φ Δ with
  | _ N ih =>
    have hand_ordered : ∀ {ψ₁ ψ₂ : DMFormula n}, ψ₁.NoConst → ψ₂.NoConst →
        ψ₁.leafSize + ψ₂.leafSize = N → ψ₁.leafSize ≤ ψ₂.leafSize →
        ∀ {Δ' : Finset (PartialAssignment (Fin n))}, IsFilter Δ' →
        2 * qParam p * Real.sqrt (((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) ≤ 1 →
        rpCondProb p (sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
          (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
            Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
      intro ψ₁ ψ₂ hψ₁ hψ₂ hsum h12 Δ' hΔ' hq'
      have hL1_pos : 1 ≤ ψ₁.leafSize := hψ₁.leafSize_pos
      have hL2_pos : 1 ≤ ψ₂.leafSize := hψ₂.leafSize_pos
      have hL1_lt : ψ₁.leafSize < N := by omega
      have hL2_lt : ψ₂.leafSize < N := by omega
      have hL_eq : (ψ₁.and ψ₂).leafSize = ψ₁.leafSize + ψ₂.leafSize := rfl
      have hq1 : 2 * qParam p * Real.sqrt ((ψ₁.leafSize : ℝ) * Real.logb 2 (ψ₁.leafSize : ℝ)) ≤
          1 := cond_threshold_mono hp0.le hp1 hL1_pos (by omega) hq'
      have hq2 : 2 * qParam p * Real.sqrt ((ψ₂.leafSize : ℝ) * Real.logb 2 (ψ₂.leafSize : ℝ)) ≤
          1 := cond_threshold_mono hp0.le hp1 hL2_pos (by omega) hq'
      have hC_sub_eq : ∀ {ψ : DMFormula n}, ψ.NoConst → ∀ {ρ : PartialAssignment (Fin n)},
          (simplifyRestrict ρ ψ).leafSize = 1 →
          ∃ i neg, simplifyRestrict ρ ψ = .lit i neg := fun {_ψ} _ {ρ} h1 =>
        (isConstOrNoConst_simplifyRestrict ρ _ψ).eq_lit_of_leafSize_eq_one h1
      have hsplit_lit : ∀ {Δ₀ : Finset (PartialAssignment (Fin n))}, IsFilter Δ₀ →
          rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ₀ ≤
            rpCondProb p (Cset ψ₁ Finset.univ) Δ₀ *
              (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := by
        intro Δ₀ hΔ₀
        by_cases hΔ0 : rpProb p Δ₀ = 0
        · simp [rpCondProb, hΔ0]
        have hstep : ∀ (i : Fin n) (neg : Bool),
            rpProb p ((Δ₀ ∩ isLitSet ψ₁ i neg) ∩ sizeGe (ψ₁.and ψ₂) 2) ≤
              rpProb p (Δ₀ ∩ isLitSet ψ₁ i neg) *
                (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := by
          intro i neg
          let χ := simplifyRestrict (single i (!neg)) ψ₂
          have hsub_ev : (Δ₀ ∩ isLitSet ψ₁ i neg) ∩ sizeGe (ψ₁.and ψ₂) 2 ⊆
              sizeGe χ 1 ∩ (Δ₀ ∩ isLitSet ψ₁ i neg) := by
            intro ρ hρ
            simp only [Finset.mem_inter, sizeGe, isLitSet, Finset.mem_filter, Finset.mem_univ,
              true_and] at hρ ⊢
            rcases hρ with ⟨⟨hρΔ, hρlit⟩, hs2⟩
            refine ⟨?_, hρΔ, hρlit⟩
            rw [← simplifyRestrict_single_neg_simplifyRestrict hρlit]
            by_contra hlt
            have h0 : (simplifyRestrict (single i (!neg)) (simplifyRestrict ρ ψ₂)).leafSize = 0 :=
              by omega
            obtain ⟨c, hc_res⟩ :=
              (isConstOrNoConst_simplifyRestrict (single i (!neg))
                (simplifyRestrict ρ ψ₂)).eq_const_of_leafSize_eq_zero h0
            by_cases hc : ∃ b, simplifyRestrict ρ ψ₂ = .const b
            · obtain ⟨b, hb⟩ := hc
              rw [simplifyRestrict_and, hρlit, hb] at hs2
              cases b <;> simp at hs2
            · push Not at hc
              rw [simplifyRestrict_and_lit_nonconst hρlit hc, hc_res] at hs2
              cases c <;> simp at hs2
          have hprob_mono : rpProb p ((Δ₀ ∩ isLitSet ψ₁ i neg) ∩ sizeGe (ψ₁.and ψ₂) 2) ≤
              rpProb p (sizeGe χ 1 ∩ (Δ₀ ∩ isLitSet ψ₁ i neg)) :=
            rpProb_mono hp0.le hp1.le hsub_ev
          have hSfree : ∀ ρ ∈ Δ₀ ∩ isLitSet ψ₁ i neg, ρ i = none := by
            intro ρ hρ
            simp only [Finset.mem_inter, isLitSet, Finset.mem_filter, Finset.mem_univ,
              true_and] at hρ
            exact eq_none_of_simplifyRestrict_eq_lit hρ.2
          have hEindep : ∀ ρ x, update ρ i x ∈ sizeGe χ 1 ↔ ρ ∈ sizeGe χ 1 := by
            intro ρ x
            have hnotin : i ∉ χ.vars := not_mem_vars_simplifyRestrict_of_eq_some
              (show (single i (!neg)) i = some (!neg) by simp [single]) ψ₂
            simp only [sizeGe, Finset.mem_filter, Finset.mem_univ, true_and,
              simplifyRestrict_update_of_not_mem_vars ρ hnotin x]
          have hcond_eq : rpCondProb p (sizeGe χ 1) (Δ₀ ∩ isLitSet ψ₁ i neg) =
              rpCondProb p (sizeGe χ 1) (liftFilter (Δ₀ ∩ isLitSet ψ₁ i neg) i) :=
            rpCondProb_eq_liftFilter hp0 hp1.le hSfree hEindep
          have hlift_filt : IsFilter (liftFilter (Δ₀ ∩ isLitSet ψ₁ i neg) i) :=
            isFilter_isLitSet_liftFilter hΔ₀ ψ₁ i neg
          have hcond_le : rpCondProb p (sizeGe χ 1) (Δ₀ ∩ isLitSet ψ₁ i neg) ≤
              qParam p * Real.sqrt (ψ₂.leafSize : ℝ) := by
            rw [hcond_eq]
            rcases isConstOrNoConst_simplifyRestrict (single i (!neg)) ψ₂ with ⟨b, hb⟩ | hχnc
            · have h0 : sizeGe χ 1 = ∅ := by
                ext ρ
                simp [sizeGe, χ, hb]
              rw [h0]
              unfold rpCondProb
              split_ifs
              · exact mul_nonneg (qParam_nonneg hp0.le hp1) (Real.sqrt_nonneg _)
              · simp only [Finset.empty_inter, rpProb, Finset.sum_empty, zero_div]
                exact mul_nonneg (qParam_nonneg hp0.le hp1) (Real.sqrt_nonneg _)
            · have hχ_le : χ.leafSize ≤ ψ₂.leafSize :=
                leafSize_simplifyRestrict_le (single i (!neg)) ψ₂
              have hχ_lt : χ.leafSize < N := lt_of_le_of_lt hχ_le hL2_lt
              have hχq : 2 * qParam p * Real.sqrt ((χ.leafSize : ℝ) *
                  Real.logb 2 (χ.leafSize : ℝ)) ≤ 1 :=
                cond_threshold_mono hp0.le hp1 hχnc.leafSize_pos (hχ_le.trans (by omega)) hq'
              have hih_χ := ih χ.leafSize hχ_lt hχnc hlift_filt hχq rfl
              have hs1 := rpCondProb_sizeGe_one_le_mul hp0.le hp1 hχnc hlift_filt hih_χ hχq
              have hsqrt_le : Real.sqrt (χ.leafSize : ℝ) ≤ Real.sqrt (ψ₂.leafSize : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast hχ_le)
              exact hs1.trans (mul_le_mul_of_nonneg_left hsqrt_le (qParam_nonneg hp0.le hp1))
          have hmul_cond : rpCondProb p (sizeGe χ 1) (Δ₀ ∩ isLitSet ψ₁ i neg) *
              rpProb p (Δ₀ ∩ isLitSet ψ₁ i neg) =
              rpProb p (sizeGe χ 1 ∩ (Δ₀ ∩ isLitSet ψ₁ i neg)) :=
            rpCondProb_mul_rpProb p (sizeGe χ 1) (Δ₀ ∩ isLitSet ψ₁ i neg)
              (rpProb_inter_eq_zero_of_rpProb_eq_zero hp0.le hp1.le _ _)
          calc
            rpProb p ((Δ₀ ∩ isLitSet ψ₁ i neg) ∩ sizeGe (ψ₁.and ψ₂) 2)
                ≤ rpProb p (sizeGe χ 1 ∩ (Δ₀ ∩ isLitSet ψ₁ i neg)) := hprob_mono
            _ = rpCondProb p (sizeGe χ 1) (Δ₀ ∩ isLitSet ψ₁ i neg) *
                  rpProb p (Δ₀ ∩ isLitSet ψ₁ i neg) := hmul_cond.symm
            _ ≤ (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) *
                  rpProb p (Δ₀ ∩ isLitSet ψ₁ i neg) :=
                mul_le_mul_of_nonneg_right hcond_le (rpProb_nonneg hp0.le hp1.le _)
            _ = rpProb p (Δ₀ ∩ isLitSet ψ₁ i neg) *
                  (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := mul_comm _ _
        let pairs : Finset (Fin n × Bool) := Finset.univ
        have hpart_ev : (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) ∩ Δ₀ ⊆
            pairs.biUnion fun p => (Δ₀ ∩ isLitSet ψ₁ p.1 p.2) ∩ sizeGe (ψ₁.and ψ₂) 2 := by
          intro ρ hρ
          simp only [Finset.mem_inter, Cset, Finset.mem_filter, Finset.mem_univ,
            true_and] at hρ
          obtain ⟨i, neg, hlit⟩ := hC_sub_eq hψ₁ hρ.1.1
          exact Finset.mem_biUnion.mpr ⟨⟨i, neg⟩, Finset.mem_univ _,
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hρ.2, by simp [isLitSet, hlit]⟩, hρ.1.2⟩⟩
        have hdisj_lit : (pairs : Set (Fin n × Bool)).PairwiseDisjoint
            fun p => Δ₀ ∩ isLitSet ψ₁ p.1 p.2 := by
          intro p₁ _ p₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro ρ h1 h2
          simp only [Finset.mem_inter, isLitSet, Finset.mem_filter, Finset.mem_univ,
            true_and] at h1 h2
          have heq := h1.2.symm.trans h2.2
          have : p₁ = p₂ := Prod.ext (by injection heq) (by injection heq)
          exact hne this
        have hpart_cset : pairs.biUnion (fun p => Δ₀ ∩ isLitSet ψ₁ p.1 p.2) ⊆
            Cset ψ₁ Finset.univ ∩ Δ₀ := by
          intro ρ hρ
          rw [Finset.mem_biUnion] at hρ
          rcases hρ with ⟨⟨i, neg⟩, _, hmem⟩
          simp only [Finset.mem_inter, isLitSet, Cset, Finset.mem_filter, Finset.mem_univ,
            true_and] at hmem ⊢
          exact ⟨by rw [hmem.2]; rfl, hmem.1⟩
        have hsum_bi_le : rpProb p ((Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) ∩ Δ₀) ≤
            ∑ qpair ∈ pairs, rpProb p ((Δ₀ ∩ isLitSet ψ₁ qpair.1 qpair.2) ∩
              sizeGe (ψ₁.and ψ₂) 2) := by
          unfold rpProb
          calc
            ∑ ρ ∈ (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) ∩ Δ₀, rpWeight p ρ
                ≤ ∑ ρ ∈ pairs.biUnion
                    (fun p => (Δ₀ ∩ isLitSet ψ₁ p.1 p.2) ∩ sizeGe (ψ₁.and ψ₂) 2),
                    rpWeight p ρ :=
                  Finset.sum_le_sum_of_subset_of_nonneg hpart_ev
                    fun ρ _ _ => rpWeight_nonneg hp0.le hp1.le ρ
            _ ≤ ∑ qpair ∈ pairs, ∑ ρ ∈ (Δ₀ ∩ isLitSet ψ₁ qpair.1 qpair.2) ∩
                    sizeGe (ψ₁.and ψ₂) 2, rpWeight p ρ := by
                  have hgen : ∀ s : Finset (Fin n × Bool),
                      ∑ ρ ∈ s.biUnion (fun p => (Δ₀ ∩ isLitSet ψ₁ p.1 p.2) ∩
                        sizeGe (ψ₁.and ψ₂) 2), rpWeight p ρ ≤
                        ∑ qpair ∈ s, ∑ ρ ∈ (Δ₀ ∩ isLitSet ψ₁ qpair.1 qpair.2) ∩
                          sizeGe (ψ₁.and ψ₂) 2, rpWeight p ρ := by
                    intro s
                    classical
                    induction s using Finset.induction_on with
                    | empty => simp
                    | insert a s ha ihs =>
                      rw [Finset.biUnion_insert, Finset.sum_insert ha]
                      have hle := rpProb_union_le hp0.le hp1.le
                        ((Δ₀ ∩ isLitSet ψ₁ a.1 a.2) ∩ sizeGe (ψ₁.and ψ₂) 2)
                        (s.biUnion fun p => (Δ₀ ∩ isLitSet ψ₁ p.1 p.2) ∩ sizeGe (ψ₁.and ψ₂) 2)
                      unfold rpProb at hle
                      linarith
                  exact hgen pairs
        have hsum_step :
            ∑ qpair ∈ pairs, rpProb p ((Δ₀ ∩ isLitSet ψ₁ qpair.1 qpair.2) ∩
                sizeGe (ψ₁.and ψ₂) 2) ≤
              (∑ qpair ∈ pairs, rpProb p (Δ₀ ∩ isLitSet ψ₁ qpair.1 qpair.2)) *
                (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun qpair _ => hstep qpair.1 qpair.2
        have hsum_cset :
            ∑ qpair ∈ pairs, rpProb p (Δ₀ ∩ isLitSet ψ₁ qpair.1 qpair.2) ≤
              rpProb p (Cset ψ₁ Finset.univ ∩ Δ₀) := by
          unfold rpProb
          rw [← Finset.sum_biUnion hdisj_lit]
          exact Finset.sum_le_sum_of_subset_of_nonneg hpart_cset
            fun ρ _ _ => rpWeight_nonneg hp0.le hp1.le ρ
        have hprob_total : rpProb p ((Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) ∩ Δ₀) ≤
            rpProb p (Cset ψ₁ Finset.univ ∩ Δ₀) * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) :=
          hsum_bi_le.trans (hsum_step.trans
            (mul_le_mul_of_nonneg_right hsum_cset
              (mul_nonneg (qParam_nonneg hp0.le hp1) (Real.sqrt_nonneg _))))
        unfold rpCondProb
        split_ifs
        · rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hprob_total (rpProb_nonneg hp0.le hp1.le _)
      by_cases hL2_1 : ψ₂.leafSize = 1
      · have hL1_1 : ψ₁.leafSize = 1 := by omega
        have hsum_2 : (ψ₁.and ψ₂).leafSize = 2 := by rw [hL_eq, hL1_1, hL2_1]
        have hsub2 : sizeGe (ψ₁.and ψ₂) 2 ⊆ Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2 := by
          intro ρ hρ
          simp only [Finset.mem_inter, sizeGe, Cset, Finset.mem_filter, Finset.mem_univ,
            true_and] at hρ ⊢
          refine ⟨?_, hρ⟩
          have hle := leafSize_simplifyRestrict_and_le ρ ψ₁ ψ₂
          have hle1 : (simplifyRestrict ρ ψ₁).leafSize ≤ 1 := by
            rw [← hL1_1]; exact leafSize_simplifyRestrict_le ρ ψ₁
          have hle2 : (simplifyRestrict ρ ψ₂).leafSize ≤ 1 := by
            rw [← hL2_1]; exact leafSize_simplifyRestrict_le ρ ψ₂
          omega
        have hmono := rpCondProb_mono hp0.le hp1.le hsub2 Δ'
        have hs := hsplit_lit hΔ'
        have hC : rpCondProb p (Cset ψ₁ Finset.univ) Δ' ≤ qParam p / 2 := by
          have h1 := rpCondProb_leafSize_eq_one_le_half hp0.le hp1 hψ₁ hΔ'
          have hceq : Cset ψ₁ Finset.univ ∩ Δ' = Cset ψ₁ Δ' := by
            ext ρ; simp [Cset, and_comm]
          have hce : rpCondProb p (Cset ψ₁ Finset.univ) Δ' = rpCondProb p (Cset ψ₁ Δ') Δ' := by
            unfold rpCondProb; rw [hceq, Finset.inter_eq_left.mpr Cset_subset]
          rw [hce]
          simpa [hL1_1] using h1
        have hcomb : rpCondProb p (Cset ψ₁ Finset.univ) Δ' *
            (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) ≤ (qParam p) ^ 2 / 2 := by
          have h0 : 0 ≤ qParam p := qParam_nonneg hp0.le hp1
          calc
            rpCondProb p (Cset ψ₁ Finset.univ) Δ' * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ))
                = rpCondProb p (Cset ψ₁ Finset.univ) Δ' * qParam p := by
                  rw [hL2_1]; simp
            _ ≤ (qParam p / 2) * qParam p := mul_le_mul_of_nonneg_right hC h0
            _ = (qParam p) ^ 2 / 2 := by ring
        have hgoal_rhs : (qParam p) ^ 2 / 2 ≤
            (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
              Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
          rw [hsum_2]
          simp only [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, Real.sqrt_one, mul_one]
          nlinarith [sq_nonneg (qParam p)]
        exact hmono.trans (hs.trans (hcomb.trans hgoal_rhs))
      · have hL2_ge2 : 2 ≤ ψ₂.leafSize := by omega
        have hdecomp : sizeGe (ψ₁.and ψ₂) 2 ⊆
            sizeGe ψ₁ 2 ∪ (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2) ∪
              (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) := by
          intro ρ hρ
          simp only [Finset.mem_union, Finset.mem_inter, sizeGe, Bset, Cset, Finset.mem_filter,
            Finset.mem_univ, true_and] at hρ ⊢
          rcases lt_trichotomy (simplifyRestrict ρ ψ₁).leafSize 1 with h0 | h1 | hgt1
          · have h0' : (simplifyRestrict ρ ψ₁).leafSize = 0 := by omega
            obtain ⟨b, hb⟩ :=
              (isConstOrNoConst_simplifyRestrict ρ ψ₁).eq_const_of_leafSize_eq_zero h0'
            cases b <;> rw [simplifyRestrict_and, hb] at hρ
            · cases hρ
            · exact Or.inl (Or.inr ⟨hb, hρ⟩)
          · exact Or.inr ⟨h1, hρ⟩
          · exact Or.inl (Or.inl hgt1)
        have hmono := rpCondProb_mono hp0.le hp1.le hdecomp Δ'
        have hu1 := rpCondProb_union_le hp0.le hp1.le
          (sizeGe ψ₁ 2 ∪ (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2))
          (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ'
        have hu2 := rpCondProb_union_le hp0.le hp1.le
          (sizeGe ψ₁ 2) (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2) Δ'
        have h1_ih := ih ψ₁.leafSize hL1_lt hψ₁ hΔ' hq1 rfl
        let b := rpCondProb p (Bset ψ₁ Finset.univ) Δ'
        have hb0 : 0 ≤ b := rpCondProb_nonneg hp0.le hp1.le _ _
        have hb1 : b ≤ 1 := rpCondProb_le_one hp0.le hp1.le _ _
        have hBfilt : IsFilter (Bset ψ₁ Finset.univ ∩ Δ') :=
          isFilter_inter (isFilter_filter_simplifyRestrict_eq_const ψ₁ true) hΔ'
        have h2_chain : rpCondProb p (sizeGe ψ₂ 2 ∩ Bset ψ₁ Finset.univ) Δ' =
            b * rpCondProb p (sizeGe ψ₂ 2) (Bset ψ₁ Finset.univ ∩ Δ') :=
          rpCondProb_inter_eq_mul hp0.le hp1.le (sizeGe ψ₂ 2) (Bset ψ₁ Finset.univ) Δ'
        have h2_comm : Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2 = sizeGe ψ₂ 2 ∩ Bset ψ₁ Finset.univ :=
          Finset.inter_comm _ _
        have h2_ih := ih ψ₂.leafSize hL2_lt hψ₂ hBfilt hq2 rfl
        have h2_bound : rpCondProb p (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2) Δ' ≤
            b * ((qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
              Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ))) := by
          rw [h2_comm, h2_chain]
          exact mul_le_mul_of_nonneg_left h2_ih hb0
        have hC_kw : rpCondProb p (Cset ψ₁ Finset.univ) Δ' ≤
            qParam p * Real.sqrt ((ψ₁.leafSize : ℝ) *
              rpCondProb p (Aset ψ₁ Finset.univ) Δ' *
              rpCondProb p (Bset ψ₁ Finset.univ) Δ') := by
          have hkw := rpCondProb_leafSize_eq_one_le hp0.le hp1 hψ₁ hΔ'
          have hceq : Cset ψ₁ Finset.univ ∩ Δ' = Cset ψ₁ Δ' := by
            ext ρ; simp [Cset, and_comm]
          have haeq : Aset ψ₁ Finset.univ ∩ Δ' = Aset ψ₁ Δ' := by
            ext ρ; simp [Aset, and_comm]
          have hbeq : Bset ψ₁ Finset.univ ∩ Δ' = Bset ψ₁ Δ' := by
            ext ρ; simp [Bset, and_comm]
          have hce : rpCondProb p (Cset ψ₁ Finset.univ) Δ' = rpCondProb p (Cset ψ₁ Δ') Δ' := by
            unfold rpCondProb; rw [hceq, Finset.inter_eq_left.mpr Cset_subset]
          have hae : rpCondProb p (Aset ψ₁ Finset.univ) Δ' = rpCondProb p (Aset ψ₁ Δ') Δ' := by
            unfold rpCondProb; rw [haeq, Finset.inter_eq_left.mpr Aset_subset]
          have hbe : rpCondProb p (Bset ψ₁ Finset.univ) Δ' = rpCondProb p (Bset ψ₁ Δ') Δ' := by
            unfold rpCondProb; rw [hbeq, Finset.inter_eq_left.mpr Bset_subset]
          rw [hce, hae, hbe]
          exact hkw
        have ha_le : rpCondProb p (Aset ψ₁ Finset.univ) Δ' ≤ 1 - b := by
          have hdisj : Disjoint (Aset ψ₁ Finset.univ) (Bset ψ₁ Finset.univ) :=
            Aset_disjoint_Bset ψ₁ Finset.univ
          have hsumab := rpCondProb_disjoint_add_le_one hp0.le hp1.le hdisj Δ'
          linarith
        have hab_le : rpCondProb p (Aset ψ₁ Finset.univ) Δ' * b ≤ 1 - b := by
          have h1 : rpCondProb p (Aset ψ₁ Finset.univ) Δ' * b ≤ (1 - b) * 1 :=
            mul_le_mul ha_le hb1 hb0 (by linarith)
          linarith
        have hC_le_t : rpCondProb p (Cset ψ₁ Finset.univ) Δ' ≤
            qParam p * Real.sqrt ((ψ₁.leafSize : ℝ) * (1 - b)) := by
          have hsq_le : (ψ₁.leafSize : ℝ) * rpCondProb p (Aset ψ₁ Finset.univ) Δ' * b ≤
              (ψ₁.leafSize : ℝ) * (1 - b) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hab_le (Nat.cast_nonneg _)
          exact hC_kw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le)
            (qParam_nonneg hp0.le hp1))
        have h3_bound : rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
            (qParam p) ^ 2 * Real.sqrt ((ψ₁.leafSize : ℝ) * (ψ₂.leafSize : ℝ)) *
              Real.sqrt (1 - b) := by
          have hs := hsplit_lit hΔ'
          have h0 : 0 ≤ qParam p * Real.sqrt (ψ₂.leafSize : ℝ) :=
            mul_nonneg (qParam_nonneg hp0.le hp1) (Real.sqrt_nonneg _)
          calc
            rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ'
                ≤ rpCondProb p (Cset ψ₁ Finset.univ) Δ' *
                    (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := hs
            _ ≤ (qParam p * Real.sqrt ((ψ₁.leafSize : ℝ) * (1 - b))) *
                    (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) :=
                  mul_le_mul_of_nonneg_right hC_le_t h0
            _ = (qParam p) ^ 2 * Real.sqrt ((ψ₁.leafSize : ℝ) * (ψ₂.leafSize : ℝ)) *
                    Real.sqrt (1 - b) := by
                  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
                  ring
        have h23_quad := qParam_sqrt_quad_le (qParam_nonneg hp0.le hp1)
          (Nat.cast_nonneg ψ₁.leafSize) (Nat.cast_nonneg ψ₂.leafSize)
          (lt_of_lt_of_le zero_lt_one
            (one_le_logb_two (show (2 : ℝ) ≤ (ψ₂.leafSize : ℝ) by exact_mod_cast hL2_ge2)))
          (show 0 ≤ 1 - b by linarith)
        have h23_bound : rpCondProb p (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2) Δ' +
            rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
            (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)) +
              (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) /
                (4 * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ))) := by
          have hsub_eq : 1 - (1 - b) = b := by ring
          have h23' : (1 - (1 - b)) * ((qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
                Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ))) +
              (qParam p) ^ 2 * Real.sqrt ((ψ₁.leafSize : ℝ) * (ψ₂.leafSize : ℝ)) *
                Real.sqrt (1 - b) ≤
              (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)) +
                (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) /
                  (4 * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ))) := h23_quad
          rw [hsub_eq] at h23'
          linarith [h2_bound, h3_bound]
        have hstep1 := sqrt_log_step_bound hL1_pos hL2_ge2 h12
        have hL1_step : (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
              Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)) +
            (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) /
              (4 * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ))) ≤
            (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
              Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hstep1
            (mul_nonneg (sq_nonneg (qParam p)) (Nat.cast_nonneg ψ₁.leafSize))
          rw [← hL_eq, mul_add] at hmul
          have hr : (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
                (1 / (4 * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)))) =
              (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) /
                (4 * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ))) := by ring
          linarith
        have hL2_step : (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
              Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)) ≤
            (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
              Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
          have hlog_le : Real.logb 2 (ψ₂.leafSize : ℝ) ≤
              Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) :=
            Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hL2_pos)
              (by exact_mod_cast (by omega : ψ₂.leafSize ≤ (ψ₁.and ψ₂).leafSize))
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le)
            (mul_nonneg (sq_nonneg (qParam p)) (Nat.cast_nonneg _))
        have hsplit : (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
              Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) =
            (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
                Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) +
              (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
                Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
          rw [hL_eq]; push_cast; ring
        linarith [hmono, hu1, hu2, h1_ih, h23_bound, hL1_step, hL2_step, hsplit]
    have hand_any : ∀ {ψ₁ ψ₂ : DMFormula n}, ψ₁.NoConst → ψ₂.NoConst →
        ψ₁.leafSize + ψ₂.leafSize = N →
        ∀ {Δ' : Finset (PartialAssignment (Fin n))}, IsFilter Δ' →
        2 * qParam p * Real.sqrt (((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) ≤ 1 →
        rpCondProb p (sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
          (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
            Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
      intro ψ₁ ψ₂ hψ₁ hψ₂ hsum Δ' hΔ' hq'
      rcases le_or_gt ψ₁.leafSize ψ₂.leafSize with h12 | h21
      · exact hand_ordered hψ₁ hψ₂ hsum h12 hΔ' hq'
      · have hcomm : (ψ₂.and ψ₁).leafSize = (ψ₁.and ψ₂).leafSize := by
          simp [DMFormula.leafSize, Nat.add_comm]
        rw [sizeGe_and_comm, ← hcomm]
        exact hand_ordered hψ₂ hψ₁ (by omega) h21.le hΔ' (by rwa [hcomm])
    subst hN
    cases φ with
    | const _ => exact hφ.elim
    | lit i neg =>
      have h0 : sizeGe (.lit i neg) 2 = ∅ := by
        ext ρ
        have hle : (simplifyRestrict ρ (.lit i neg)).leafSize ≤ 1 := by
          rw [simplifyRestrict_lit]; cases ρ i <;> simp
        simp only [sizeGe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]
        omega
      rw [h0]
      simp only [DMFormula.leafSize, Nat.cast_one, Real.logb_one, Real.sqrt_zero, mul_zero]
      unfold rpCondProb
      split_ifs
      · exact le_rfl
      · simp [rpProb]
    | and φ₁ φ₂ => exact hand_any hφ.1 hφ.2 rfl hΔ hq
    | or φ₁ φ₂ =>
      have hsz : (φ₁.dual.and φ₂.dual).leafSize = (φ₁.or φ₂).leafSize := by
        simp [DMFormula.leafSize]
      have hsg : sizeGe (φ₁.or φ₂) 2 = sizeGe (φ₁.dual.and φ₂.dual) 2 := by
        simpa [DMFormula.dual_or] using (sizeGe_dual (φ₁.or φ₂) 2).symm
      rw [hsg, ← hsz]
      exact hand_any hφ.1.dual hφ.2.dual (by simp [DMFormula.leafSize]) hΔ
        (by simpa only [DMFormula.leafSize, DMFormula.leafSize_dual] using hq)

end Lemma61

section NineCaseAndBadCases

variable {n : ℕ}

/-- Case 3: `φ₁|_ρ` is a literal `x_i^d`, `L(φ₂|_ρ) = 1`, and `x_i ∉ vars(φ₂|_ρ)`. -/
def case3 (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ =>
    ∃ i neg, simplifyRestrict ρ φ₁ = .lit i neg ∧
      (simplifyRestrict ρ φ₂).leafSize = 1 ∧ i ∉ (simplifyRestrict ρ φ₂).vars

/-- Case 4: `φ₁|_ρ` is a literal `x_i^d`, `L(φ₂|_ρ) ≥ 2`, and `x_i ∉ vars(φ₂|_ρ)`. -/
def case4 (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ =>
    ∃ i neg, simplifyRestrict ρ φ₁ = .lit i neg ∧
      2 ≤ (simplifyRestrict ρ φ₂).leafSize ∧ i ∉ (simplifyRestrict ρ φ₂).vars

/-- Case 5: `L(φ₁|_ρ) ≥ 2`, `φ₂|_ρ` is a literal `x_j^d`, and `x_j ∉ vars(φ₁|_ρ)`. -/
def case5 (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ =>
    2 ≤ (simplifyRestrict ρ φ₁).leafSize ∧
      ∃ j neg, simplifyRestrict ρ φ₂ = .lit j neg ∧ j ∉ (simplifyRestrict ρ φ₁).vars

/-- Case 6: `φ₁|_ρ = false` while `L(φ₂|_ρ) ≥ 2`. -/
def case6 (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ =>
    simplifyRestrict ρ φ₁ = .const false ∧ 2 ≤ (simplifyRestrict ρ φ₂).leafSize

theorem case5_subset_sizeGe (φ₁ φ₂ : DMFormula n) : case5 φ₁ φ₂ ⊆ sizeGe φ₁ 2 := by
  intro ρ hρ
  simp only [case5, sizeGe, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
  exact hρ.1

theorem excessSize_and_le_add_two (φ₁ φ₂ : DMFormula n) (ρ : PartialAssignment (Fin n)) :
    excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + excessSize φ₂ ρ + 2 := by
  have hle := leafSize_simplifyRestrict_and_le ρ φ₁ φ₂
  unfold excessSize
  split_ifs with h12 h1 h2
  · have : ((simplifyRestrict ρ (φ₁.and φ₂)).leafSize : ℝ) ≤
        ((simplifyRestrict ρ φ₁).leafSize : ℝ) + ((simplifyRestrict ρ φ₂).leafSize : ℝ) := by
      exact_mod_cast hle
    linarith
  · have : (simplifyRestrict ρ φ₂).leafSize ≤ 1 := by omega
    have : ((simplifyRestrict ρ (φ₁.and φ₂)).leafSize : ℝ) ≤
        ((simplifyRestrict ρ φ₁).leafSize : ℝ) + 1 := by
      exact_mod_cast hle.trans (Nat.add_le_add_left this _)
    linarith
  · have : (simplifyRestrict ρ φ₁).leafSize ≤ 1 := by omega
    have : ((simplifyRestrict ρ (φ₁.and φ₂)).leafSize : ℝ) ≤
        1 + ((simplifyRestrict ρ φ₂).leafSize : ℝ) := by
      exact_mod_cast hle.trans (Nat.add_le_add_right this _)
    linarith
  · have : (simplifyRestrict ρ φ₁).leafSize ≤ 1 := by omega
    have : (simplifyRestrict ρ φ₂).leafSize ≤ 1 := by omega
    have : ((simplifyRestrict ρ (φ₁.and φ₂)).leafSize : ℝ) ≤ 2 := by
      exact_mod_cast hle.trans (by omega)
    linarith
  all_goals linarith [Nat.cast_nonneg (α := ℝ) (simplifyRestrict ρ φ₁).leafSize,
    Nat.cast_nonneg (α := ℝ) (simplifyRestrict ρ φ₂).leafSize]

theorem E2_and_le_add_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ₁ φ₂ : DMFormula n) :
    E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ + 2 := by
  unfold E2
  have h1 := rpExpect_mono hp0 hp1 (excessSize_and_le_add_two φ₁ φ₂)
  rw [rpExpect_add, rpExpect_add, rpExpect_const] at h1
  exact h1

theorem excessSize_and_le_nine_cases {φ₁ φ₂ : DMFormula n}
    (ρ : PartialAssignment (Fin n)) :
    excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + excessSize φ₂ ρ +
      (if ρ ∈ case3 φ₁ φ₂ then 2 else 0) +
      (if ρ ∈ case4 φ₁ φ₂ then 1 else 0) +
      (if ρ ∈ case5 φ₁ φ₂ then 1 else 0) -
      (if ρ ∈ case6 φ₁ φ₂ then 2 else 0) := by
  have h3non : 0 ≤ (if ρ ∈ case3 φ₁ φ₂ then (2 : ℝ) else 0) := by split_ifs <;> norm_num
  have h4non : 0 ≤ (if ρ ∈ case4 φ₁ φ₂ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h5non : 0 ≤ (if ρ ∈ case5 φ₁ φ₂ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hc1 := isConstOrNoConst_simplifyRestrict ρ φ₁
  have hc2 := isConstOrNoConst_simplifyRestrict ρ φ₂
  have hle_and := leafSize_simplifyRestrict_and_le ρ φ₁ φ₂
  rcases lt_trichotomy (simplifyRestrict ρ φ₁).leafSize 1 with h1z | h1eq1 | h1ge2
  · have h10 : (simplifyRestrict ρ φ₁).leafSize = 0 := by omega
    obtain ⟨b₁, h1⟩ := hc1.eq_const_of_leafSize_eq_zero h10
    have hl1 : excessSize φ₁ ρ = 0 := by simp [excessSize, h1]
    cases b₁
    · have h0 : simplifyRestrict ρ (φ₁.and φ₂) = .const false := by
        rw [simplifyRestrict_and, h1]
      have hl0 : excessSize (φ₁.and φ₂) ρ = 0 := by simp [excessSize, h0]
      rw [hl0, hl1, zero_add]
      by_cases hs2 : 2 ≤ (simplifyRestrict ρ φ₂).leafSize
      · have h6 : ρ ∈ case6 φ₁ φ₂ := by simp [case6, h1, hs2]
        have he2 : excessSize φ₂ ρ = ((simplifyRestrict ρ φ₂).leafSize : ℝ) := by
          simp [excessSize, hs2]
        have hs2r : (2 : ℝ) ≤ (simplifyRestrict ρ φ₂).leafSize := by exact_mod_cast hs2
        simp only [h6, ↓reduceIte, he2]
        linarith
      · have h6n : ρ ∉ case6 φ₁ φ₂ := by simp [case6, h1, hs2]
        have he2 : excessSize φ₂ ρ = 0 := by simp [excessSize, hs2]
        simp only [h6n, ↓reduceIte, he2, sub_zero]
        linarith
    · have htr : simplifyRestrict ρ (φ₁.and φ₂) = simplifyRestrict ρ φ₂ := by
        rw [simplifyRestrict_and, h1]
      have hl12 : excessSize (φ₁.and φ₂) ρ = excessSize φ₂ ρ := by simp [excessSize, htr]
      have h6n : ρ ∉ case6 φ₁ φ₂ := by simp [case6, h1]
      rw [hl12, hl1, zero_add]
      simp only [h6n, ↓reduceIte, sub_zero]
      linarith
  · obtain ⟨i, neg, h1⟩ := hc1.eq_lit_of_leafSize_eq_one h1eq1
    have hl1 : excessSize φ₁ ρ = 0 := by simp [excessSize, h1]
    have h6n : ρ ∉ case6 φ₁ φ₂ := by simp [case6, h1]
    rw [hl1, zero_add]
    simp only [h6n, ↓reduceIte, sub_zero]
    rcases lt_trichotomy (simplifyRestrict ρ φ₂).leafSize 1 with h2z | h2eq1 | h2ge2
    · have h20 : (simplifyRestrict ρ φ₂).leafSize = 0 := by omega
      obtain ⟨b₂, h2⟩ := hc2.eq_const_of_leafSize_eq_zero h20
      have hl2 : excessSize φ₂ ρ = 0 := by simp [excessSize, h2]
      cases b₂
      · have h0 : simplifyRestrict ρ (φ₁.and φ₂) = .const false :=
          simplifyRestrict_and_of_right_eq_false h2
        have hl12 : excessSize (φ₁.and φ₂) ρ = 0 := by simp [excessSize, h0]
        rw [hl12, hl2]
        linarith
      · have htr : simplifyRestrict ρ (φ₁.and φ₂) = .lit i neg := by
          rw [simplifyRestrict_and_of_right_eq_true h2, h1]
        have hl12 : excessSize (φ₁.and φ₂) ρ = 0 := by simp [excessSize, htr]
        rw [hl12, hl2]
        linarith
    · obtain ⟨k, neg₂, h2⟩ := hc2.eq_lit_of_leafSize_eq_one h2eq1
      have hl2 : excessSize φ₂ ρ = 0 := by simp [excessSize, h2]
      rw [hl2]
      by_cases hi : i ∈ (simplifyRestrict ρ φ₂).vars
      · have hki : k = i := by
          rw [h2] at hi
          simp only [DMFormula.vars, Finset.mem_singleton] at hi
          exact hi.symm
        subst hki
        have hne : ∀ b, simplifyRestrict ρ φ₂ ≠ .const b := fun b hb => by rw [hb] at h2; cases h2
        have hch := simplifyRestrict_and_lit_nonconst h1 hne
        rw [h2, simplifyRestrict_lit] at hch
        simp only [single] at hch
        have hle1 : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤ 1 := by
          rw [hch]
          cases neg <;> cases neg₂ <;> simp
        have hl12 : excessSize (φ₁.and φ₂) ρ = 0 := by
          unfold excessSize; split_ifs with h <;> first | omega | rfl
        rw [hl12]
        linarith
      · have h3 : ρ ∈ case3 φ₁ φ₂ := by
          simp only [case3, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i, neg, h1, h2eq1, hi⟩
        have hle2 : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤ 2 := by
          have := hle_and; rw [h1, h2] at this; exact this
        have hex2 : excessSize (φ₁.and φ₂) ρ ≤ 2 := by
          unfold excessSize; split_ifs <;> first | exact_mod_cast hle2 | norm_num
        simp only [h3, ↓reduceIte]
        linarith
    · have hs2 : 2 ≤ (simplifyRestrict ρ φ₂).leafSize := h2ge2
      have hne2 : ∀ b, simplifyRestrict ρ φ₂ ≠ .const b := fun b hb => by
        rw [hb, DMFormula.leafSize] at hs2; omega
      have he2 : excessSize φ₂ ρ = ((simplifyRestrict ρ φ₂).leafSize : ℝ) := by
        simp [excessSize, hs2]
      by_cases hi : i ∈ (simplifyRestrict ρ φ₂).vars
      · have hnc2 : (simplifyRestrict ρ φ₂).NoConst := by
          rcases hc2 with ⟨b, hb⟩ | hnc
          · exact absurd hb (hne2 b)
          · exact hnc
        have hlt := leafSize_simplifyRestrict_single_lt_of_mem_vars hnc2 hi (!neg)
        have hand := simplifyRestrict_and_lit_nonconst h1 hne2
        have hle_s : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤
            (simplifyRestrict ρ φ₂).leafSize := by
          rw [hand]
          cases hres : simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂) with
          | const c =>
            cases c
            · simp [DMFormula.leafSize]
            · rw [hres] at hlt; simp only [DMFormula.leafSize] at hlt ⊢; omega
          | lit _ _ => rw [hres] at hlt; simp only [DMFormula.leafSize] at hlt ⊢; omega
          | and _ _ => rw [hres] at hlt; simp only [DMFormula.leafSize] at hlt ⊢; omega
          | or _ _ => rw [hres] at hlt; simp only [DMFormula.leafSize] at hlt ⊢; omega
        have hex_le : excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₂ ρ := by
          rw [he2]
          unfold excessSize
          split_ifs
          · exact_mod_cast hle_s
          · exact Nat.cast_nonneg _
        linarith
      · have h4 : ρ ∈ case4 φ₁ φ₂ := by
          simp only [case4, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i, neg, h1, hs2, hi⟩
        have hle_s : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤
            1 + (simplifyRestrict ρ φ₂).leafSize := by
          have := hle_and; rw [h1] at this; simpa [DMFormula.leafSize] using this
        have hex_le : excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₂ ρ + 1 := by
          rw [he2]
          unfold excessSize
          split_ifs
          · exact_mod_cast (by omega : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤
              (simplifyRestrict ρ φ₂).leafSize + 1)
          · linarith [Nat.cast_nonneg (α := ℝ) (simplifyRestrict ρ φ₂).leafSize]
        simp only [h4, ↓reduceIte]
        linarith
  · have hs1 : 2 ≤ (simplifyRestrict ρ φ₁).leafSize := h1ge2
    have hne1 : ∀ b, simplifyRestrict ρ φ₁ ≠ .const b := fun b hb => by
      rw [hb, DMFormula.leafSize] at hs1; omega
    have hnl1 : ∀ i neg₁, simplifyRestrict ρ φ₁ ≠ .lit i neg₁ := fun i n₁ hl => by
      rw [hl, DMFormula.leafSize] at hs1; omega
    have hnc1 : (simplifyRestrict ρ φ₁).NoConst := by
      rcases hc1 with ⟨b, hb⟩ | hnc
      · exact absurd hb (hne1 b)
      · exact hnc
    have he1 : excessSize φ₁ ρ = ((simplifyRestrict ρ φ₁).leafSize : ℝ) := by
      simp [excessSize, hs1]
    have h6n : ρ ∉ case6 φ₁ φ₂ := by
      simp only [case6, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro h; exact absurd h (hne1 false)
    simp only [h6n, ↓reduceIte, sub_zero]
    rcases lt_trichotomy (simplifyRestrict ρ φ₂).leafSize 1 with h2z | h2eq1 | h2ge2
    · have h20 : (simplifyRestrict ρ φ₂).leafSize = 0 := by omega
      obtain ⟨b₂, h2⟩ := hc2.eq_const_of_leafSize_eq_zero h20
      have hl2 : excessSize φ₂ ρ = 0 := by simp [excessSize, h2]
      cases b₂
      · have h0 : simplifyRestrict ρ (φ₁.and φ₂) = .const false :=
          simplifyRestrict_and_of_right_eq_false h2
        have hl12 : excessSize (φ₁.and φ₂) ρ = 0 := by simp [excessSize, h0]
        rw [hl12, hl2]
        linarith [excessSize_nonneg φ₁ ρ]
      · have htr : simplifyRestrict ρ (φ₁.and φ₂) = simplifyRestrict ρ φ₁ :=
          simplifyRestrict_and_of_right_eq_true h2
        rw [show excessSize (φ₁.and φ₂) ρ = excessSize φ₁ ρ by simp [excessSize, htr], hl2]
        linarith
    · obtain ⟨j, neg, h2⟩ := hc2.eq_lit_of_leafSize_eq_one h2eq1
      have hl2 : excessSize φ₂ ρ = 0 := by simp [excessSize, h2]
      rw [hl2, add_zero]
      by_cases hj : j ∈ (simplifyRestrict ρ φ₁).vars
      · have hlt := leafSize_simplifyRestrict_single_lt_of_mem_vars hnc1 hj (!neg)
        have hand := simplifyRestrict_and_nonconst_lit hne1 hnl1 h2
        have hle_s : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤
            (simplifyRestrict ρ φ₁).leafSize := by
          rw [hand]
          cases hres : simplifyRestrict (single j (!neg)) (simplifyRestrict ρ φ₁) with
          | const c =>
            cases c
            · simp [DMFormula.leafSize]
            · rw [hres] at hlt; simp only [DMFormula.leafSize] at hlt ⊢; omega
          | lit _ _ => rw [hres] at hlt; simp only [DMFormula.leafSize] at hlt ⊢; omega
          | and _ _ => rw [hres] at hlt; simp only [DMFormula.leafSize] at hlt ⊢; omega
          | or _ _ => rw [hres] at hlt; simp only [DMFormula.leafSize] at hlt ⊢; omega
        have hex_le : excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ := by
          rw [he1]
          unfold excessSize
          split_ifs
          · exact_mod_cast hle_s
          · exact Nat.cast_nonneg _
        linarith
      · have h5 : ρ ∈ case5 φ₁ φ₂ := by
          simp only [case5, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hs1, j, neg, h2, hj⟩
        have hle_s : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤
            (simplifyRestrict ρ φ₁).leafSize + 1 := by
          have := hle_and; rw [h2] at this; exact this
        have hex_le : excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + 1 := by
          rw [he1]
          unfold excessSize
          split_ifs
          · exact_mod_cast hle_s
          · linarith [Nat.cast_nonneg (α := ℝ) (simplifyRestrict ρ φ₁).leafSize]
        simp only [h5, ↓reduceIte]
        linarith
    · have hs2 : 2 ≤ (simplifyRestrict ρ φ₂).leafSize := h2ge2
      have he2 : excessSize φ₂ ρ = ((simplifyRestrict ρ φ₂).leafSize : ℝ) := by
        simp [excessSize, hs2]
      have hex_le : excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + excessSize φ₂ ρ := by
        rw [he1, he2]
        unfold excessSize
        split_ifs
        · exact_mod_cast hle_and
        · positivity
      linarith

theorem E2_and_le_nine_cases {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ₁ φ₂ : DMFormula n) :
    E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ +
      2 * rpProb p (case3 φ₁ φ₂) + rpProb p (case4 φ₁ φ₂) +
      rpProb p (case5 φ₁ φ₂) - 2 * rpProb p (case6 φ₁ φ₂) := by
  unfold E2
  have h1 := rpExpect_mono hp0 hp1 (excessSize_and_le_nine_cases (φ₁ := φ₁) (φ₂ := φ₂))
  rw [rpExpect_sub, rpExpect_add, rpExpect_add, rpExpect_add, rpExpect_add] at h1
  have h3eq : rpExpect p (fun ρ => if ρ ∈ case3 φ₁ φ₂ then (2 : ℝ) else 0) =
      2 * rpProb p (case3 φ₁ φ₂) := by
    rw [← rpExpect_indicator, ← rpExpect_const_mul]
    congr 1; ext ρ; split_ifs <;> ring
  have h6eq : rpExpect p (fun ρ => if ρ ∈ case6 φ₁ φ₂ then (2 : ℝ) else 0) =
      2 * rpProb p (case6 φ₁ φ₂) := by
    rw [← rpExpect_indicator, ← rpExpect_const_mul]
    congr 1; ext ρ; split_ifs <;> ring
  rw [h3eq, h6eq, rpExpect_indicator, rpExpect_indicator] at h1
  linarith

private theorem simplifyRestrict_update_of_free_not_mem_vars {ρ : PartialAssignment (Fin n)}
    {φ : DMFormula n} {i : Fin n} (hi_free : ρ i = none)
    (hnotin : i ∉ (simplifyRestrict ρ φ).vars) (b : Bool) :
    simplifyRestrict (update ρ i (some b)) φ = simplifyRestrict ρ φ := by
  have hcomp : Compatible ρ (single i b) := fun k b₁ b₂ h1 h2 => by
    by_cases hki : k = i
    · subst hki; rw [hi_free] at h1; cases h1
    · rw [single_of_ne hki] at h2; cases h2
  have hun : union ρ (single i b) = update ρ i (some b) := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [union_apply, hi_free]
    · simp [union_apply, hki]
  rw [← hun, ← simplifyRestrict_simplifyRestrict hcomp φ]
  exact simplifyRestrict_single_of_not_mem_vars b hnotin

/-- **Håstad (1998) Lemma 7.4:** `Pr[Case 4] ≤ q² L₁ + Pr[Case 6]`. -/
theorem rpProb_case4_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} (hφ₁ : φ₁.NoConst) :
    rpProb p (case4 φ₁ φ₂) ≤ (qParam p) ^ 2 * (φ₁.leafSize : ℝ) + rpProb p (case6 φ₁ φ₂) := by
  let case4j : φ₁.Leaf → Finset (PartialAssignment (Fin n)) := fun j =>
    (Cj φ₁ Finset.univ j).filter fun ρ =>
      2 ≤ (simplifyRestrict ρ φ₂).leafSize ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars
  have hcov : case4 φ₁ φ₂ ⊆ (Finset.univ : Finset φ₁.Leaf).biUnion case4j := by
    intro ρ hρ
    simp only [case4, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    rcases hρ with ⟨i, neg, hlit, hs2, hnotin⟩
    have hC : ρ ∈ Cset φ₁ Finset.univ := by simp [Cset, hlit]
    obtain ⟨j, hj⟩ := mem_Cset_exists_leaf hφ₁ isFilter_univ hC
    have hjl : simplifyRestrict ρ φ₁ = .lit j.var j.neg := (Finset.mem_filter.mp hj).2.1
    have hji : j.var = i := (DMFormula.lit.inj (hlit.symm.trans hjl)).1.symm
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp only [case4j, Finset.mem_filter]
    exact ⟨hj, hs2, hji ▸ hnotin⟩
  have hsum_cov : rpProb p (case4 φ₁ φ₂) ≤ ∑ j : φ₁.Leaf, rpProb p (case4j j) := by
    unfold rpProb
    calc
      ∑ ρ ∈ case4 φ₁ φ₂, rpWeight p ρ
          ≤ ∑ ρ ∈ (Finset.univ : Finset φ₁.Leaf).biUnion case4j, rpWeight p ρ :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov
              fun ρ _ _ => rpWeight_nonneg hp0 hp1.le ρ
      _ ≤ ∑ j : φ₁.Leaf, ∑ ρ ∈ case4j j, rpWeight p ρ := by
            have hgen : ∀ s : Finset φ₁.Leaf,
                ∑ ρ ∈ s.biUnion case4j, rpWeight p ρ ≤ ∑ j ∈ s, ∑ ρ ∈ case4j j, rpWeight p ρ := by
              intro s
              classical
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.biUnion_insert, Finset.sum_insert ha]
                have hle := rpProb_union_le hp0 hp1.le (case4j a) (s.biUnion case4j)
                unfold rpProb at hle
                linarith
            exact hgen Finset.univ
  have hmap_j : ∀ j : φ₁.Leaf, rpProb p (case4j j) ≤
      qParam p * rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) := by
    intro j
    have hp1_ne : p ≠ 1 := ne_of_lt hp1
    let f : PartialAssignment (Fin n) → PartialAssignment (Fin n) :=
      fun ρ => update ρ j.var (some j.neg)
    have hsub : (case4j j).image f ⊆ Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂ := by
      intro σ hσ
      rcases Finset.mem_image.mp hσ with ⟨ρ, hρ, rfl⟩
      simp only [case4j, Finset.mem_filter] at hρ
      rcases hρ with ⟨hCj, hs2, hnotin⟩
      rcases Finset.mem_filter.mp hCj with ⟨_, hlit, hL, _⟩
      have hfree : ρ j.var = none := eq_none_of_simplifyRestrict_eq_lit hlit
      have hext := update_extends_of_eq_none hfree (some j.neg)
      have hsr1 : simplifyRestrict (f ρ) φ₁ = .const false := by
        change simplifyRestrict (update ρ j.var (some j.neg)) φ₁ = .const false
        rw [simplifyRestrict_of_extends hext φ₁, hlit, simplifyRestrict_lit, update_self]
        cases j.neg <;> rfl
      have hsr2 : simplifyRestrict (f ρ) φ₂ = simplifyRestrict ρ φ₂ :=
        simplifyRestrict_update_of_free_not_mem_vars hfree hnotin j.neg
      have hs2' : 2 ≤ (simplifyRestrict (f ρ) φ₂).leafSize := by rwa [hsr2]
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr1⟩, hL⟩,
          by simp [case6, hsr1, hs2']⟩
    have hinj : Set.InjOn f ↑(case4j j) := by
      intro ρ₁ hρ₁ ρ₂ hρ₂ heq
      have h1 := eq_none_of_simplifyRestrict_eq_lit
        (Finset.mem_filter.mp (Finset.mem_filter.mp hρ₁).1).2.1
      have h2 := eq_none_of_simplifyRestrict_eq_lit
        (Finset.mem_filter.mp (Finset.mem_filter.mp hρ₂).1).2.1
      funext k
      by_cases hk : k = j.var
      · subst hk; rw [h1, h2]
      · have := congrFun heq k; simpa [f, hk] using this
    unfold rpProb
    calc
      ∑ ρ ∈ case4j j, rpWeight p ρ
          = ∑ ρ ∈ case4j j, qParam p * rpWeight p (f ρ) := by
            refine Finset.sum_congr rfl fun ρ hρ => ?_
            have hfree := eq_none_of_simplifyRestrict_eq_lit
              (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2.1
            exact rpWeight_eq_qParam_mul_update hp1_ne hfree j.neg
      _ = qParam p * ∑ ρ ∈ case4j j, rpWeight p (f ρ) := (Finset.mul_sum _ _ _).symm
      _ = qParam p * ∑ σ ∈ (case4j j).image f, rpWeight p σ := by rw [Finset.sum_image hinj]
      _ ≤ qParam p * ∑ σ ∈ Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂, rpWeight p σ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun σ _ _ => rpWeight_nonneg hp0 hp1.le σ)
              (qParam_nonneg hp0 hp1)
  have hsmall_j : ∀ j : φ₁.Leaf, rpProb p (Bj φ₁ Finset.univ j) ≤ qParam p →
      rpProb p (case4j j) ≤ (qParam p) ^ 2 := by
    intro j hb
    have hcase_sub_cj : case4j j ⊆ Cj φ₁ Finset.univ j := Finset.filter_subset _ _
    have hle1 := rpProb_mono hp0 hp1.le hcase_sub_cj
    have hle2 := rpProb_Cj_le_qParam_mul_Bj hp0 hp1 isFilter_univ j
    calc
      rpProb p (case4j j) ≤ rpProb p (Cj φ₁ Finset.univ j) := hle1
      _ ≤ qParam p * rpProb p (Bj φ₁ Finset.univ j) := hle2
      _ ≤ qParam p * qParam p := mul_le_mul_of_nonneg_left hb (qParam_nonneg hp0 hp1)
      _ = (qParam p) ^ 2 := by ring
  have hlarge_j : ∀ j : φ₁.Leaf, qParam p < rpProb p (Bj φ₁ Finset.univ j) →
      rpProb p (case4j j) ≤
        rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) * rpProb p (Bj φ₁ Finset.univ j) := by
    intro j hb
    have hle := hmap_j j
    have hnn := rpProb_nonneg hp0 hp1.le (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂)
    calc
      rpProb p (case4j j)
          ≤ qParam p * rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) := hle
      _ ≤ rpProb p (Bj φ₁ Finset.univ j) *
            rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) :=
          mul_le_mul_of_nonneg_right hb.le hnn
      _ = rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) *
            rpProb p (Bj φ₁ Finset.univ j) := mul_comm _ _
  let smallJ := (Finset.univ : Finset φ₁.Leaf).filter fun j =>
    rpProb p (Bj φ₁ Finset.univ j) ≤ qParam p
  let largeJ := (Finset.univ : Finset φ₁.Leaf).filter fun j =>
    qParam p < rpProb p (Bj φ₁ Finset.univ j)
  have hsplit_sum : ∑ j : φ₁.Leaf, rpProb p (case4j j) =
      (∑ j ∈ smallJ, rpProb p (case4j j)) + ∑ j ∈ largeJ, rpProb p (case4j j) := by
    have hrw : (Finset.univ : Finset φ₁.Leaf) = smallJ ∪ largeJ := by
      ext j
      simp only [smallJ, largeJ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using le_or_gt (rpProb p (Bj φ₁ Finset.univ j)) (qParam p)
    have hdisj : Disjoint smallJ largeJ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [smallJ, largeJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      linarith
    conv_lhs => rw [hrw, Finset.sum_union hdisj]
  have hsmall_sum : ∑ j ∈ smallJ, rpProb p (case4j j) ≤ (qParam p) ^ 2 * (φ₁.leafSize : ℝ) := by
    calc
      ∑ j ∈ smallJ, rpProb p (case4j j)
          ≤ ∑ _j ∈ smallJ, (qParam p) ^ 2 := Finset.sum_le_sum fun j hj =>
            hsmall_j j (Finset.mem_filter.mp hj).2
      _ = (smallJ.card : ℝ) * (qParam p) ^ 2 := by simp
      _ ≤ (φ₁.leafSize : ℝ) * (qParam p) ^ 2 := by
            have hc : smallJ.card ≤ Fintype.card φ₁.Leaf :=
              (Finset.card_le_univ _).trans_eq rfl
            rw [φ₁.card_leaf] at hc
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
      _ = (qParam p) ^ 2 * (φ₁.leafSize : ℝ) := mul_comm _ _
  have hlarge_sum : ∑ j ∈ largeJ, rpProb p (case4j j) ≤ rpProb p (case6 φ₁ φ₂) := by
    calc
      ∑ j ∈ largeJ, rpProb p (case4j j)
          ≤ ∑ j ∈ largeJ,
              rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) *
                rpProb p (Bj φ₁ Finset.univ j) :=
            Finset.sum_le_sum fun j hj => hlarge_j j (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j : φ₁.Leaf,
            rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) *
              rpProb p (Bj φ₁ Finset.univ j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ => mul_nonneg (rpProb_nonneg hp0 hp1.le _) (rpProb_nonneg hp0 hp1.le _)
      _ = ∑ σ ∈ case6 φ₁ φ₂, rpWeight p σ *
            ∑ j ∈ (Finset.univ : Finset φ₁.Leaf).filter
              (fun j => σ ∈ Aj φ₁ Finset.univ j), rpProb p (Bj φ₁ Finset.univ j) := by
            simp_rw [rpProb, Finset.sum_mul]
            calc
              ∑ j : φ₁.Leaf, ∑ σ ∈ Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂,
                  rpWeight p σ * rpProb p (Bj φ₁ Finset.univ j)
                  = ∑ j : φ₁.Leaf, ∑ σ ∈ case6 φ₁ φ₂,
                      if σ ∈ Aj φ₁ Finset.univ j then
                        rpWeight p σ * rpProb p (Bj φ₁ Finset.univ j) else 0 := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [← Finset.sum_filter]
                    refine Finset.sum_congr (by ext σ; simp [and_comm]) (fun _ _ => rfl)
              _ = ∑ σ ∈ case6 φ₁ φ₂, ∑ j : φ₁.Leaf,
                      if σ ∈ Aj φ₁ Finset.univ j then
                        rpWeight p σ * rpProb p (Bj φ₁ Finset.univ j) else 0 :=
                    Finset.sum_comm
              _ = ∑ σ ∈ case6 φ₁ φ₂, rpWeight p σ *
                      ∑ j ∈ (Finset.univ : Finset φ₁.Leaf).filter
                        (fun j => σ ∈ Aj φ₁ Finset.univ j), rpProb p (Bj φ₁ Finset.univ j) := by
                    refine Finset.sum_congr rfl fun σ _ => ?_
                    rw [Finset.mul_sum, ← Finset.sum_filter]
      _ ≤ ∑ σ ∈ case6 φ₁ φ₂, rpWeight p σ * rpProb p (Bset φ₁ Finset.univ) :=
            Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
              (sum_rpProb_Bj_le_Bset_of_mem hp0 hp1.le φ₁ Finset.univ σ)
              (rpWeight_nonneg hp0 hp1.le σ)
      _ ≤ ∑ σ ∈ case6 φ₁ φ₂, rpWeight p σ * 1 :=
            Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
              (rpProb_le_one hp0 hp1.le _) (rpWeight_nonneg hp0 hp1.le σ)
      _ = rpProb p (case6 φ₁ φ₂) := by unfold rpProb; simp
  linarith

private theorem orderedPairs_card {n : ℕ} (S : Finset (Fin n)) :
    2 * (((S ×ˢ S).filter fun p => p.1 < p.2).card : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
  let ltSet := (S ×ˢ S).filter fun p => p.1 < p.2
  let eqSet := (S ×ˢ S).filter fun p => p.1 = p.2
  let gtSet := (S ×ˢ S).filter fun p => p.2 < p.1
  have hgt_eq : gtSet.card = ltSet.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have heq_card : eqSet.card = S.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [eqSet, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p₁ hp1 p₂ hp2 heq
      simp only [eqSet, Finset.mem_filter] at hp1 hp2
      exact Prod.ext heq (hp1.2.symm.trans (heq.trans hp2.2))
    · intro x hx
      exact ⟨(x, x), by simp [eqSet, hx], rfl⟩
  have hunion : S ×ˢ S = ltSet ∪ eqSet ∪ gtSet := by
    ext p
    simp only [ltSet, eqSet, gtSet, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint ltSet eqSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [ltSet, eqSet, Finset.mem_filter] at h1 h2
    exact ne_of_lt h1.2 h2.2
  have hd2 : Disjoint (ltSet ∪ eqSet) gtSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [ltSet, eqSet, gtSet, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1
    · exact lt_asymm h1.2 h2.2
    · exact ne_of_gt h2.2 h1.2
  have hcard : S.card * S.card = 2 * ltSet.card + S.card := by
    rw [← Finset.card_product, hunion, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hgt_eq, heq_card]
    ring
  have hcr : (S.card : ℝ) * (S.card : ℝ) = 2 * (ltSet.card : ℝ) + (S.card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- **Håstad (1998) Lemma 7.3:** If `2 q √(L₁ log₂ L₁) ≤ 1`, then
`Pr[Case 3] ≤ 24 q² L₁ + (1 / 2) q² L₁ √(log₂ L₁) + (1 / 2) Pr[Case 6]`. -/
theorem rpProb_case3_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} (hφ₁ : φ₁.NoConst)
    (hq : 2 * qParam p * Real.sqrt ((φ₁.leafSize : ℝ) * Real.logb 2 (φ₁.leafSize : ℝ)) ≤ 1) :
    rpProb p (case3 φ₁ φ₂) ≤
      24 * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) +
      (1 / 2) * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ₁.leafSize : ℝ)) +
      (1 / 2) * rpProb p (case6 φ₁ φ₂) := by
  let case3j : φ₁.Leaf → Finset (PartialAssignment (Fin n)) := fun j =>
    (Cj φ₁ Finset.univ j).filter fun ρ =>
      (simplifyRestrict ρ φ₂).leafSize = 1 ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars
  have hcov : case3 φ₁ φ₂ ⊆ (Finset.univ : Finset φ₁.Leaf).biUnion case3j := by
    intro ρ hρ
    simp only [case3, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    rcases hρ with ⟨i, neg, hlit, hs1, hnotin⟩
    have hC : ρ ∈ Cset φ₁ Finset.univ := by simp [Cset, hlit]
    obtain ⟨j, hj⟩ := mem_Cset_exists_leaf hφ₁ isFilter_univ hC
    have hjl : simplifyRestrict ρ φ₁ = .lit j.var j.neg := (Finset.mem_filter.mp hj).2.1
    have hji : j.var = i := (DMFormula.lit.inj (hlit.symm.trans hjl)).1.symm
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp only [case3j, Finset.mem_filter]
    exact ⟨hj, hs1, hji ▸ hnotin⟩
  have hsum_cov : rpProb p (case3 φ₁ φ₂) ≤ ∑ j : φ₁.Leaf, rpProb p (case3j j) := by
    unfold rpProb
    calc
      ∑ ρ ∈ case3 φ₁ φ₂, rpWeight p ρ
          ≤ ∑ ρ ∈ (Finset.univ : Finset φ₁.Leaf).biUnion case3j, rpWeight p ρ :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov
              fun ρ _ _ => rpWeight_nonneg hp0.le hp1.le ρ
      _ ≤ ∑ j : φ₁.Leaf, ∑ ρ ∈ case3j j, rpWeight p ρ := by
            have hgen : ∀ s : Finset φ₁.Leaf,
                ∑ ρ ∈ s.biUnion case3j, rpWeight p ρ ≤ ∑ j ∈ s, ∑ ρ ∈ case3j j, rpWeight p ρ := by
              intro s
              classical
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.biUnion_insert, Finset.sum_insert ha]
                have hle := rpProb_union_le hp0.le hp1.le (case3j a) (s.biUnion case3j)
                unfold rpProb at hle
                linarith
            exact hgen Finset.univ
  let q := qParam p
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  let smallJ := (Finset.univ : Finset φ₁.Leaf).filter fun j =>
    rpProb p (case3j j) * rpProb p (Bj φ₁ Finset.univ j) ≤
      24 * q * rpProb p (Cj φ₁ Finset.univ j)
  let largeJ := (Finset.univ : Finset φ₁.Leaf).filter fun j =>
    24 * q * rpProb p (Cj φ₁ Finset.univ j) <
      rpProb p (case3j j) * rpProb p (Bj φ₁ Finset.univ j)
  have hsmall_j : ∀ j ∈ smallJ, rpProb p (case3j j) ≤ 24 * q ^ 2 := by
    intro j hj
    have hmb := (Finset.mem_filter.mp hj).2
    have hcb : rpProb p (Cj φ₁ Finset.univ j) ≤ q * rpProb p (Bj φ₁ Finset.univ j) :=
      rpProb_Cj_le_qParam_mul_Bj hp0.le hp1 isFilter_univ j
    have hmc : rpProb p (case3j j) ≤ rpProb p (Cj φ₁ Finset.univ j) :=
      rpProb_mono hp0.le hp1.le (Finset.filter_subset _ _)
    by_cases hb0 : rpProb p (Bj φ₁ Finset.univ j) = 0
    · have hc0 : rpProb p (Cj φ₁ Finset.univ j) ≤ 0 := by rwa [hb0, mul_zero] at hcb
      have hm0 : rpProb p (case3j j) ≤ 0 := hmc.trans hc0
      exact hm0.trans (mul_nonneg (by norm_num) (sq_nonneg q))
    · have hb_pos : 0 < rpProb p (Bj φ₁ Finset.univ j) :=
        lt_of_le_of_ne (rpProb_nonneg hp0.le hp1.le _) (Ne.symm hb0)
      have hmul : rpProb p (case3j j) * rpProb p (Bj φ₁ Finset.univ j) ≤
          24 * q ^ 2 * rpProb p (Bj φ₁ Finset.univ j) := by
        calc
          rpProb p (case3j j) * rpProb p (Bj φ₁ Finset.univ j)
              ≤ 24 * q * rpProb p (Cj φ₁ Finset.univ j) := hmb
          _ ≤ 24 * q * (q * rpProb p (Bj φ₁ Finset.univ j)) :=
              mul_le_mul_of_nonneg_left hcb (by positivity)
          _ = 24 * q ^ 2 * rpProb p (Bj φ₁ Finset.univ j) := by ring
      exact le_of_mul_le_mul_right hmul hb_pos
  have hsmall_sum : ∑ j ∈ smallJ, rpProb p (case3j j) ≤ 24 * q ^ 2 * (φ₁.leafSize : ℝ) := by
    calc
      ∑ j ∈ smallJ, rpProb p (case3j j)
          ≤ ∑ _j ∈ smallJ, 24 * q ^ 2 := Finset.sum_le_sum hsmall_j
      _ = (smallJ.card : ℝ) * (24 * q ^ 2) := by simp
      _ ≤ (φ₁.leafSize : ℝ) * (24 * q ^ 2) := by
            have hc : smallJ.card ≤ Fintype.card φ₁.Leaf :=
              (Finset.card_le_univ _).trans_eq rfl
            rw [φ₁.card_leaf] at hc
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = 24 * q ^ 2 * (φ₁.leafSize : ℝ) := by ring
  let critVars₂ : PartialAssignment (Fin n) → Finset (Fin n) := fun σ =>
    Finset.univ.filter fun k =>
      σ k = none ∧ (simplifyRestrict (update σ k (some true)) φ₂).leafSize = 1
  let goodSigmas : Finset (PartialAssignment (Fin n)) :=
    (case6 φ₁ φ₂ ∪ sizeGe φ₁ 2).filter fun σ => (critVars₂ σ).card = 2
  let α : PartialAssignment (Fin n) → PartialAssignment (Fin n) := fun σ =>
    if h : (critVars₂ σ).Nonempty then update σ ((critVars₂ σ).min' h) (some true) else σ
  have hlarge_j : ∀ j ∈ largeJ, ∃ S : Finset (PartialAssignment (Fin n)),
      S ⊆ goodSigmas ∧
      (∀ σ ∈ S, α σ ∈ Aj φ₁ Finset.univ j) ∧
      2 * rpProb p (case3j j) ≤ rpProb p (Bj φ₁ Finset.univ j) * rpProb p S := by
    intro j hj
    have hmb := (Finset.mem_filter.mp hj).2
    have hb0 : 0 ≤ rpProb p (Bj φ₁ Finset.univ j) := rpProb_nonneg hp0.le hp1.le _
    have hm0 : 0 ≤ rpProb p (case3j j) := rpProb_nonneg hp0.le hp1.le _
    have hc0 : 0 ≤ rpProb p (Cj φ₁ Finset.univ j) := rpProb_nonneg hp0.le hp1.le _
    have hmb_pos : 0 < rpProb p (case3j j) * rpProb p (Bj φ₁ Finset.univ j) :=
      lt_of_le_of_lt (by positivity) hmb
    have hm_pos : 0 < rpProb p (case3j j) := by
      by_contra h
      have : rpProb p (case3j j) = 0 := le_antisymm (not_lt.mp h) hm0
      rw [this, zero_mul] at hmb_pos
      exact lt_irrefl _ hmb_pos
    have hb_pos : 0 < rpProb p (Bj φ₁ Finset.univ j) := by
      by_contra h
      have : rpProb p (Bj φ₁ Finset.univ j) = 0 := le_antisymm (not_lt.mp h) hb0
      rw [this, mul_zero] at hmb_pos
      exact lt_irrefl _ hmb_pos
    have hmc : rpProb p (case3j j) ≤ rpProb p (Cj φ₁ Finset.univ j) :=
      rpProb_mono hp0.le hp1.le (Finset.filter_subset _ _)
    have hc_pos : 0 < rpProb p (Cj φ₁ Finset.univ j) := lt_of_lt_of_le hm_pos hmc
    let Efalse := (case3j j).filter fun ρ => ∃ k, simplifyRestrict ρ φ₂ = .lit k false
    let Etrue := (case3j j).filter fun ρ => ∃ k, simplifyRestrict ρ φ₂ = .lit k true
    have hE_cov : case3j j ⊆ Efalse ∪ Etrue := by
      intro ρ hρ
      have hs1 : (simplifyRestrict ρ φ₂).leafSize = 1 := (Finset.mem_filter.mp hρ).2.1
      obtain ⟨k, neg₂, hlit₂⟩ :=
        (isConstOrNoConst_simplifyRestrict ρ φ₂).eq_lit_of_leafSize_eq_one hs1
      cases neg₂
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, k, hlit₂⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, k, hlit₂⟩)
    have hE_sum : rpProb p (case3j j) ≤ rpProb p Efalse + rpProb p Etrue :=
      (rpProb_mono hp0.le hp1.le hE_cov).trans (rpProb_union_le hp0.le hp1.le _ _)
    have hexists_neg2 : ∃ neg₂ : Bool,
        rpProb p (case3j j) / 2 ≤
          rpProb p ((case3j j).filter fun ρ => ∃ k, simplifyRestrict ρ φ₂ = .lit k neg₂) := by
      rcases le_or_gt (rpProb p (case3j j) / 2) (rpProb p Efalse) with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, by linarith⟩
    obtain ⟨neg₂, hEj⟩ := hexists_neg2
    let Ej := (case3j j).filter fun ρ => ∃ k, simplifyRestrict ρ φ₂ = .lit k neg₂
    let targetBool := !neg₂
    let Uj := (Cj φ₁ Finset.univ j).filter fun π => simplifyRestrict π φ₂ = .const targetBool
    let Crit : PartialAssignment (Fin n) → Finset (Fin n) := fun π =>
      Finset.univ.filter fun k =>
        π k = some true ∧ update π k none ∈ Ej ∧ simplifyRestrict (update π k none) φ₂ = .lit k neg₂
    have hBij : ∀ ρ ∈ Ej, ∃ k : Fin n, simplifyRestrict ρ φ₂ = .lit k neg₂ ∧
        update ρ k (some true) ∈ Uj ∧ k ∈ Crit (update ρ k (some true)) := by
      intro ρ hρ
      rcases Finset.mem_filter.mp hρ with ⟨h3j, k, hk_lit⟩
      rcases Finset.mem_filter.mp h3j with ⟨hCj, _, hnotin⟩
      rcases Finset.mem_filter.mp hCj with ⟨_, hlit1, hL, hR⟩
      have hk_free : ρ k = none := eq_none_of_simplifyRestrict_eq_lit hk_lit
      have hj_free : ρ j.var = none := eq_none_of_simplifyRestrict_eq_lit hlit1
      have hkj : k ≠ j.var := fun h => by
        subst h; rw [hk_lit] at hnotin; exact hnotin (by simp)
      let π := update ρ k (some true)
      have hext_π : PartialAssignment.Extends π ρ := update_extends_of_eq_none hk_free (some true)
      have hsr1 : simplifyRestrict π φ₁ = .lit j.var j.neg := by
        rw [simplifyRestrict_of_extends hext_π φ₁, hlit1, simplifyRestrict_lit]
        dsimp only [π]
        rw [update_of_ne hkj.symm, hj_free]
      have hsr2 : simplifyRestrict π φ₂ = .const targetBool := by
        rw [simplifyRestrict_of_extends hext_π φ₂, hk_lit, simplifyRestrict_lit]
        dsimp only [π]
        rw [update_self]
        cases neg₂ <;> rfl
      have hct₀ : completeTrue (update π j.var (some j.neg)) =
          completeTrue (update ρ j.var (some j.neg)) := by
        funext r
        by_cases hrj : r = j.var
        · simp [hrj, completeTrue]
        · by_cases hrk : r = k
          · simp [hrk, π, completeTrue, hk_free, hkj]
          · simp [hrj, hrk, π, completeTrue]
      have hct₁ : completeTrue (update π j.var (some (!j.neg))) =
          completeTrue (update ρ j.var (some (!j.neg))) := by
        funext r
        by_cases hrj : r = j.var
        · simp [hrj, completeTrue]
        · by_cases hrk : r = k
          · simp [hrk, π, completeTrue, hk_free, hkj]
          · simp [hrj, hrk, π, completeTrue]
      have hπ_Cj : π ∈ Cj φ₁ Finset.univ j := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsr1]⟩,
          hsr1, ?_, ?_⟩
        · rwa [hct₀]
        · rwa [hct₁]
      have hπ_un : update π k none = ρ := by
        funext r
        by_cases hrk : r = k
        · subst hrk; simp [hk_free]
        · simp [π, hrk]
      have h1_crit : update π k none ∈ Ej := by rwa [hπ_un]
      have h2_crit : simplifyRestrict (update π k none) φ₂ = .lit k neg₂ := by rwa [hπ_un]
      refine ⟨k, hk_lit, Finset.mem_filter.mpr ⟨hπ_Cj, hsr2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, h1_crit, h2_crit⟩⟩
    have hEj_eq : rpProb p Ej =
        ∑ π ∈ Uj, q * rpWeight p π * ((Crit π).card : ℝ) := by
      have hp1_ne : p ≠ 1 := ne_of_lt hp1
      let P := Uj.sigma Crit
      have hP_card : ∑ π ∈ Uj, q * rpWeight p π * ((Crit π).card : ℝ) =
          ∑ x ∈ P, q * rpWeight p x.1 := by
        symm
        dsimp only [P]
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun π _ => ?_
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]
      rw [hP_card]
      unfold rpProb
      refine Finset.sum_bij' (fun ρ hρ => ⟨update ρ (hBij ρ hρ).choose (some true),
          (hBij ρ hρ).choose⟩)
        (fun x _ => update x.1 x.2 none)
        (fun ρ hρ => Finset.mem_sigma.mpr ⟨(hBij ρ hρ).choose_spec.2.1,
          (hBij ρ hρ).choose_spec.2.2⟩)
        (fun x hx => (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2.2.1)
        (fun ρ hρ => by
          have hk := (hBij ρ hρ).choose_spec.1
          have hk_free := eq_none_of_simplifyRestrict_eq_lit hk
          funext r
          by_cases hr : r = (hBij ρ hρ).choose
          · subst hr; simp [hk_free]
          · simp [hr])
        (fun x hx => by
          have hmem := Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2
          let ρ := update x.1 x.2 none
          have hlit_x : simplifyRestrict ρ φ₂ = .lit x.2 neg₂ := hmem.2.2.2
          have hρE : ρ ∈ Ej := hmem.2.2.1
          have hch_lit : simplifyRestrict ρ φ₂ = .lit (hBij ρ hρE).choose neg₂ :=
            (hBij ρ hρE).choose_spec.1
          have hk_eq : (hBij ρ hρE).choose = x.2 := by
            have heq := hch_lit.symm.trans hlit_x
            injection heq
          have hx_up : update ρ x.2 (some true) = x.1 := by
            funext r
            by_cases hr : r = x.2
            · subst hr; simp [hmem.2.1]
            · simp [ρ, hr]
          have hfst : update ρ (hBij ρ hρE).choose (some true) = x.1 := by
            rw [hk_eq]; exact hx_up
          exact Sigma.ext hfst (heq_of_eq hk_eq))
        (fun ρ hρ => by
          have hk := (hBij ρ hρ).choose_spec.1
          have hk_free := eq_none_of_simplifyRestrict_eq_lit hk
          exact rpWeight_eq_qParam_mul_update hp1_ne hk_free true)
    let X := rpProb p Ej
    have hX_lo : rpProb p (case3j j) / 2 ≤ X := hEj
    have hX_pos : 0 < X := lt_of_lt_of_le (by linarith) hX_lo
    have hUj_le : rpProb p Uj ≤ rpProb p (Cj φ₁ Finset.univ j) :=
      rpProb_mono hp0.le hp1.le (Finset.filter_subset _ _)
    have hCS := weighted_sq_sum_le Uj (fun π => rpWeight p π) (fun π => ((Crit π).card : ℝ))
      (fun π _ => rpWeight_nonneg hp0.le hp1.le π)
    have hsum_s : ∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) = X / q := by
      have hrw : X = q * ∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) := by
        dsimp only [X]
        rw [hEj_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => by ring
      rw [hrw, mul_div_cancel_left₀ _ hq_pos.ne']
    rw [hsum_s] at hCS
    have hsum_sq_ge : X ^ 2 / (q ^ 2 * rpProb p (Cj φ₁ Finset.univ j)) ≤
        ∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2 := by
      have hU_le_C : (∑ π ∈ Uj, rpWeight p π) ≤ rpProb p (Cj φ₁ Finset.univ j) := hUj_le
      have hU_pos : 0 < ∑ π ∈ Uj, rpWeight p π := by
        by_contra hle
        have h0 : ∑ π ∈ Uj, rpWeight p π = 0 :=
          le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun π _ => rpWeight_nonneg hp0.le hp1.le π)
        rw [h0, zero_mul] at hCS
        have : 0 < (X / q) ^ 2 := sq_pos_of_pos (div_pos hX_pos hq_pos)
        linarith
      have h1 : (X / q) ^ 2 ≤ rpProb p (Cj φ₁ Finset.univ j) *
          ∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2 := by
        have hsum_nn : 0 ≤ ∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2 :=
          Finset.sum_nonneg fun π _ => mul_nonneg (rpWeight_nonneg hp0.le hp1.le π) (sq_nonneg _)
        exact hCS.trans (mul_le_mul_of_nonneg_right hU_le_C hsum_nn)
      rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hq_pos) hc_pos)]
      calc
        X ^ 2 = q ^ 2 * (X / q) ^ 2 := by field_simp [hq_pos.ne']
        _ ≤ q ^ 2 * (rpProb p (Cj φ₁ Finset.univ j) *
              ∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg q)
        _ = (∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2) *
              (q ^ 2 * rpProb p (Cj φ₁ Finset.univ j)) := by ring
    let pairCount : PartialAssignment (Fin n) → ℝ := fun π =>
      (((Crit π ×ˢ Crit π).filter fun p => p.1 < p.2).card : ℝ)
    have hpairs_lb : 2 * rpProb p (case3j j) ≤
        rpProb p (Bj φ₁ Finset.univ j) *
          ∑ π ∈ Uj, q * rpWeight p π * pairCount π := by
      have hpc : ∀ π, 2 * pairCount π = ((Crit π).card : ℝ) ^ 2 - ((Crit π).card : ℝ) := by
        intro π
        have := orderedPairs_card (Crit π)
        dsimp only [pairCount]
        linarith
      have hsum_pairs : ∑ π ∈ Uj, q * rpWeight p π * pairCount π =
          (q / 2) * (∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2) - X / 2 := by
        have hx2 : X / 2 = (1 / 2) * ∑ π ∈ Uj, q * rpWeight p π * ((Crit π).card : ℝ) := by
          rw [← hEj_eq]; ring
        rw [hx2]
        calc
          ∑ π ∈ Uj, q * rpWeight p π * pairCount π
              = ∑ π ∈ Uj, (q / 2) * (rpWeight p π * ((Crit π).card : ℝ) ^ 2) -
                  ∑ π ∈ Uj, (1 / 2) * (q * rpWeight p π * ((Crit π).card : ℝ)) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun π _ => ?_
                calc
                  q * rpWeight p π * pairCount π
                      = (q * rpWeight p π / 2) * (2 * pairCount π) := by ring
                  _ = (q * rpWeight p π / 2) * (((Crit π).card : ℝ) ^ 2 - ((Crit π).card : ℝ)) := by
                        rw [hpc π]
                  _ = (q / 2) * (rpWeight p π * ((Crit π).card : ℝ) ^ 2) -
                        (1 / 2) * (q * rpWeight p π * ((Crit π).card : ℝ)) := by ring
          _ = (q / 2) * (∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2) -
                (1 / 2) * ∑ π ∈ Uj, q * rpWeight p π * ((Crit π).card : ℝ) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hsum_pairs_lb : X ^ 2 / (2 * q * rpProb p (Cj φ₁ Finset.univ j)) - X / 2 ≤
          ∑ π ∈ Uj, q * rpWeight p π * pairCount π := by
        rw [hsum_pairs]
        have hmul := mul_le_mul_of_nonneg_left hsum_sq_ge (by positivity : 0 ≤ q / 2)
        have hl : (q / 2) * (X ^ 2 / (q ^ 2 * rpProb p (Cj φ₁ Finset.univ j))) =
            X ^ 2 / (2 * q * rpProb p (Cj φ₁ Finset.univ j)) := by
          field_simp [hq_pos.ne']
        linarith [hmul, hl]
      have hmul_b := mul_le_mul_of_nonneg_left hsum_pairs_lb hb0
      have hb_m : 2 * rpProb p (case3j j) ≤
          rpProb p (Bj φ₁ Finset.univ j) *
            (X ^ 2 / (2 * q * rpProb p (Cj φ₁ Finset.univ j)) - X / 2) := by
        have hm := rpProb p (case3j j)
        have hX_quad : (rpProb p (case3j j) / 2) ^ 2 ≤ X ^ 2 := by
          nlinarith [hX_lo, hm_pos]
        have hX_le_m : X ≤ rpProb p (case3j j) := rpProb_mono hp0.le hp1.le
          (Finset.filter_subset _ _)
        have hdiv : rpProb p (case3j j) ^ 2 / (8 * q * rpProb p (Cj φ₁ Finset.univ j)) ≤
            X ^ 2 / (2 * q * rpProb p (Cj φ₁ Finset.univ j)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hX_quad, mul_pos hq_pos hc_pos]
        have hb_le1 : rpProb p (Bj φ₁ Finset.univ j) ≤ 1 := rpProb_le_one hp0.le hp1.le _
        have h3_gt : 3 * rpProb p (case3j j) ≤
            rpProb p (Bj φ₁ Finset.univ j) *
              (rpProb p (case3j j) ^ 2 / (8 * q * rpProb p (Cj φ₁ Finset.univ j))) := by
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
          nlinarith [hmb, hm_pos]
        have hhalf : rpProb p (Bj φ₁ Finset.univ j) * (X / 2) ≤ rpProb p (case3j j) / 2 := by
          nlinarith [hb_le1, hb0, hX_le_m]
        have hstep : 2 * rpProb p (case3j j) ≤
            rpProb p (Bj φ₁ Finset.univ j) *
              (rpProb p (case3j j) ^ 2 / (8 * q * rpProb p (Cj φ₁ Finset.univ j))) -
              rpProb p (Bj φ₁ Finset.univ j) * (X / 2) := by linarith [h3_gt, hhalf]
        have hstep2 : rpProb p (Bj φ₁ Finset.univ j) *
              (rpProb p (case3j j) ^ 2 / (8 * q * rpProb p (Cj φ₁ Finset.univ j))) ≤
            rpProb p (Bj φ₁ Finset.univ j) *
              (X ^ 2 / (2 * q * rpProb p (Cj φ₁ Finset.univ j))) :=
          mul_le_mul_of_nonneg_left hdiv hb0
        linarith
      exact hb_m.trans hmul_b
    let Triples := Uj.sigma fun π => (Crit π ×ˢ Crit π).filter fun p => p.1 < p.2
    let makeSigma : (Σ π : PartialAssignment (Fin n), Fin n × Fin n) →
        PartialAssignment (Fin n) := fun t =>
      update (update (update t.1 t.2.1 none) t.2.2 none) j.var (some j.neg)
    have hTriples_props : ∀ t ∈ Triples,
        makeSigma t ∈ goodSigmas ∧
        critVars₂ (makeSigma t) = {t.2.1, t.2.2} ∧
        (update (makeSigma t) t.2.1 (some true)) ∈ Aj φ₁ Finset.univ j ∧
        rpWeight p (makeSigma t) = q * rpWeight p t.1 := by
      intro t ht
      rcases t with ⟨π, k₁, k₂⟩
      dsimp only at ht ⊢
      rcases Finset.mem_sigma.mp ht with ⟨hπU, hk12⟩
      rcases Finset.mem_filter.mp hπU with ⟨hπC, hsr2_π⟩
      rcases Finset.mem_filter.mp hk12 with ⟨hk12', hk_lt⟩
      rcases Finset.mem_product.mp hk12' with ⟨hk₁, hk₂⟩
      rcases Finset.mem_filter.mp hk₁ with ⟨_, ⟨hπk₁, hρ1E, hρ1_lit⟩⟩
      rcases Finset.mem_filter.mp hk₂ with ⟨_, ⟨hπk₂, hρ2E, hρ2_lit⟩⟩
      rcases Finset.mem_filter.mp hπC with ⟨_, hπ_lit1, _, _⟩
      dsimp only at hπk₁ hπk₂ hρ1E hρ2E hρ1_lit hρ2_lit
      have hj_free : π j.var = none := eq_none_of_simplifyRestrict_eq_lit hπ_lit1
      have hjk₁ : j.var ≠ k₁ := fun h => by rw [h, hπk₁] at hj_free; cases hj_free
      have hjk₂ : j.var ≠ k₂ := fun h => by rw [h, hπk₂] at hj_free; cases hj_free
      have hk_ne : k₁ ≠ k₂ := ne_of_lt hk_lt
      let ρ₁ := update π k₁ none
      let ρ₂ := update π k₂ none
      let σ := makeSigma ⟨π, k₁, k₂⟩
      have hρ1_var : j.var ∉ (simplifyRestrict ρ₁ φ₂).vars :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hρ1E).1).2.2
      have hρ2_var : j.var ∉ (simplifyRestrict ρ₂ φ₂).vars :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hρ2E).1).2.2
      have hσ_k1_free : σ k₁ = none := by
        dsimp only [σ, makeSigma]
        rw [update_of_ne hjk₁.symm, update_of_ne hk_ne, update_self]
      have hσ_k2_free : σ k₂ = none := by
        dsimp only [σ, makeSigma]
        rw [update_of_ne hjk₂.symm, update_self]
      have hσ_j_some : σ j.var = some j.neg := by
        dsimp only [σ, makeSigma]
        rw [update_self]
      have hup_k1 : update σ k₁ (some true) = update ρ₂ j.var (some j.neg) := by
        funext r
        by_cases hrj : r = j.var
        · subst hrj; dsimp only [σ, makeSigma]; rw [update_of_ne hjk₁, update_self, update_self]
        · by_cases hr2 : r = k₂
          · subst hr2; dsimp only [σ, makeSigma, ρ₂]
            rw [update_of_ne hk_ne.symm, update_of_ne hrj, update_self, update_of_ne hrj,
              update_self]
          · by_cases hr1 : r = k₁
            · subst hr1; dsimp only [σ, makeSigma, ρ₂]
              rw [update_self, update_of_ne hrj, update_of_ne hr2, hπk₁]
            · dsimp only [σ, makeSigma, ρ₂]
              rw [update_of_ne hr1, update_of_ne hrj, update_of_ne hr2, update_of_ne hr1,
                update_of_ne hrj, update_of_ne hr2]
      have hup_k2 : update σ k₂ (some true) = update ρ₁ j.var (some j.neg) := by
        funext r
        by_cases hrj : r = j.var
        · subst hrj; dsimp only [σ, makeSigma]; rw [update_of_ne hjk₂, update_self, update_self]
        · by_cases hr2 : r = k₂
          · subst hr2; dsimp only [σ, makeSigma, ρ₁]
            rw [update_self, update_of_ne hrj, update_of_ne hk_ne.symm, hπk₂]
          · by_cases hr1 : r = k₁
            · subst hr1; dsimp only [σ, makeSigma, ρ₁]
              rw [update_of_ne hr2, update_of_ne hrj, update_of_ne hr2, update_self,
                update_of_ne hrj, update_self]
            · dsimp only [σ, makeSigma, ρ₁]
              rw [update_of_ne hr2, update_of_ne hrj, update_of_ne hr2, update_of_ne hr1,
                update_of_ne hrj, update_of_ne hr1]
      have hsr2_up1 : simplifyRestrict (update σ k₁ (some true)) φ₂ = .lit k₂ neg₂ := by
        rw [hup_k1, simplifyRestrict_update_of_free_not_mem_vars
          (by simp [ρ₂, hj_free, hjk₂]) hρ2_var j.neg, hρ2_lit]
      have hsr2_up2 : simplifyRestrict (update σ k₂ (some true)) φ₂ = .lit k₁ neg₂ := by
        rw [hup_k2, simplifyRestrict_update_of_free_not_mem_vars
          (by simp [ρ₁, hj_free, hjk₁]) hρ1_var j.neg, hρ1_lit]
      have hk1_mem_crit : k₁ ∈ critVars₂ σ := by
        simp [critVars₂, hσ_k1_free, hsr2_up1]
      have hk2_mem_crit : k₂ ∈ critVars₂ σ := by
        simp [critVars₂, hσ_k2_free, hsr2_up2]
      have hcrit_eq : critVars₂ σ = {k₁, k₂} := by
        ext r
        simp only [critVars₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hr_free, hr_sz⟩
          by_contra hr_not
          push Not at hr_not
          have hrk₁ : r ≠ k₁ := hr_not.1
          have hrk₂ : r ≠ k₂ := hr_not.2
          have hrj : r ≠ j.var := fun h => by rw [h, hσ_j_some] at hr_free; cases hr_free
          let τ := update σ r (some true)
          have hτ_k1_free : τ k₁ = none := by simp [τ, hrk₁.symm, hσ_k1_free]
          have hτ_k2_free : τ k₂ = none := by simp [τ, hrk₂.symm, hσ_k2_free]
          have hτ_up1 : update τ k₁ (some true) = update (update ρ₂ j.var (some j.neg)) r
            (some true) := by
            funext m
            by_cases hmr : m = r
            · subst hmr; dsimp only [τ]; rw [update_of_ne hrk₁, update_self, update_self]
            · by_cases hm1 : m = k₁
              · rw [hm1]; dsimp only [τ]
                rw [update_of_ne hrk₁.symm, update_self, ← update_self (f := σ) k₁ (some true),
                  hup_k1]
              · dsimp only [τ]
                rw [update_of_ne hm1, update_of_ne hmr, update_of_ne hmr,
                  ← update_of_ne hm1 (f := σ) (v := some true), hup_k1]
          have hτ_up2 : update τ k₂ (some true) = update (update ρ₁ j.var (some j.neg)) r
            (some true) := by
            funext m
            by_cases hmr : m = r
            · subst hmr; dsimp only [τ]; rw [update_of_ne hrk₂, update_self, update_self]
            · by_cases hm2 : m = k₂
              · rw [hm2]; dsimp only [τ]
                rw [update_of_ne hrk₂.symm, update_self, ← update_self (f := σ) k₂ (some true),
                  hup_k2]
              · dsimp only [τ]
                rw [update_of_ne hm2, update_of_ne hmr, update_of_ne hmr,
                  ← update_of_ne hm2 (f := σ) (v := some true), hup_k2]
          have hcomp1 : Compatible (single k₁ true) τ := compatible_single_of_eq_none hτ_k1_free
          have hcomp2 : Compatible (single k₂ true) τ := compatible_single_of_eq_none hτ_k2_free
          have hu1 : union τ (single k₁ true) = update τ k₁ (some true) := by
            funext m; by_cases hm : m = k₁ <;> simp [union, single, hm, hτ_k1_free]
          have hu2 : union τ (single k₂ true) = update τ k₂ (some true) := by
            funext m; by_cases hm : m = k₂ <;> simp [union, single, hm, hτ_k2_free]
          have hπ_r : π r = none := by
            have hsr := hr_free
            dsimp only [σ, makeSigma] at hsr
            rwa [update_of_ne hrj, update_of_ne hrk₂, update_of_ne hrk₁] at hsr
          have hsr_k2_in : k₂ ∈ (simplifyRestrict τ φ₂).vars := by
            have hsr_inner : simplifyRestrict (update ρ₂ j.var (some j.neg)) φ₂ = .lit k₂ neg₂ :=
              by rw [simplifyRestrict_update_of_free_not_mem_vars
                (by simp [ρ₂, hj_free, hjk₂]) hρ2_var j.neg, hρ2_lit]
            have hr_free2 : (update ρ₂ j.var (some j.neg)) r = none := by
              dsimp only [ρ₂]; rw [update_of_ne hrj, update_of_ne hrk₂, hπ_r]
            have hsr1' : simplifyRestrict (single k₁ true)
              (simplifyRestrict τ φ₂) = .lit k₂ neg₂ := by
              rw [simplifyRestrict_simplifyRestrict hcomp1.symm φ₂, hu1, hτ_up1,
                simplifyRestrict_update_of_free_not_mem_vars hr_free2
                  (by rw [hsr_inner]; simp [hrk₂]) true,
                hsr_inner]
            have hin := vars_simplifyRestrict_subset (single k₁ true) (simplifyRestrict τ φ₂)
            rw [hsr1'] at hin
            exact hin (by simp)
          have hsr_k1_in : k₁ ∈ (simplifyRestrict τ φ₂).vars := by
            have hsr_inner : simplifyRestrict (update ρ₁ j.var (some j.neg)) φ₂ = .lit k₁ neg₂ :=
              by rw [simplifyRestrict_update_of_free_not_mem_vars
                (by simp [ρ₁, hj_free, hjk₁]) hρ1_var j.neg, hρ1_lit]
            have hr_free1 : (update ρ₁ j.var (some j.neg)) r = none := by
              dsimp only [ρ₁]; rw [update_of_ne hrj, update_of_ne hrk₁, hπ_r]
            have hsr2' : simplifyRestrict (single k₂ true)
              (simplifyRestrict τ φ₂) = .lit k₁ neg₂ := by
              rw [simplifyRestrict_simplifyRestrict hcomp2.symm φ₂, hu2, hτ_up2,
                simplifyRestrict_update_of_free_not_mem_vars hr_free1
                  (by rw [hsr_inner]; simp [hrk₁]) true,
                hsr_inner]
            have hin := vars_simplifyRestrict_subset (single k₂ true) (simplifyRestrict τ φ₂)
            rw [hsr2'] at hin
            exact hin (by simp)
          have hcard2 : 2 ≤ (simplifyRestrict τ φ₂).vars.card := by
            have hsub : {k₁, k₂} ⊆ (simplifyRestrict τ φ₂).vars := by
              intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hk_ne] at hc
            exact hc
          have hle_sz := card_vars_le_leafSize (simplifyRestrict τ φ₂)
          dsimp only [τ] at hcard2 hle_sz
          omega
        · rintro (rfl | rfl)
          · exact ⟨hσ_k1_free, by simp [hsr2_up1]⟩
          · exact ⟨hσ_k2_free, by simp [hsr2_up2]⟩
      have hσ_sz2 : 2 ≤ (simplifyRestrict σ φ₂).leafSize := by
        have hcomp1 : Compatible (single k₁ true) σ := compatible_single_of_eq_none hσ_k1_free
        have hcomp2 : Compatible (single k₂ true) σ := compatible_single_of_eq_none hσ_k2_free
        have hu1 : union σ (single k₁ true) = update σ k₁ (some true) := by
          funext m; by_cases hm : m = k₁ <;> simp [union, single, hm, hσ_k1_free]
        have hu2 : union σ (single k₂ true) = update σ k₂ (some true) := by
          funext m; by_cases hm : m = k₂ <;> simp [union, single, hm, hσ_k2_free]
        have hk2_in : k₂ ∈ (simplifyRestrict σ φ₂).vars := by
          have hs := vars_simplifyRestrict_subset (single k₁ true) (simplifyRestrict σ φ₂)
          rw [simplifyRestrict_simplifyRestrict hcomp1.symm φ₂, hu1, hsr2_up1] at hs
          exact hs (by simp)
        have hk1_in : k₁ ∈ (simplifyRestrict σ φ₂).vars := by
          have hs := vars_simplifyRestrict_subset (single k₂ true) (simplifyRestrict σ φ₂)
          rw [simplifyRestrict_simplifyRestrict hcomp2.symm φ₂, hu2, hsr2_up2] at hs
          exact hs (by simp)
        have hsub : {k₁, k₂} ⊆ (simplifyRestrict σ φ₂).vars := by
          intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> assumption
        exact (Finset.card_pair hk_ne ▸ Finset.card_le_card hsub).trans (card_vars_le_leafSize _)
      have hρ2_C : simplifyRestrict ρ₂ φ₁ = .lit j.var j.neg ∧
          inLeft φ₁ j (completeTrue (update ρ₂ j.var (some j.neg))) := by
        have h := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hρ2E).1).1
        exact ⟨h.2.1, h.2.2.1⟩
      have hρ1_C : simplifyRestrict ρ₁ φ₁ = .lit j.var j.neg :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hρ1E).1).1).2.1
      have hAj_mem : update σ k₁ (some true) ∈ Aj φ₁ Finset.univ j := by
        rw [hup_k1]
        have hext₂ : PartialAssignment.Extends (update ρ₂ j.var (some j.neg)) ρ₂ :=
          update_extends_of_eq_none (eq_none_of_simplifyRestrict_eq_lit hρ2_C.1) (some j.neg)
        have hsr1_false : simplifyRestrict (update ρ₂ j.var (some j.neg)) φ₁ = .const false := by
          rw [simplifyRestrict_of_extends hext₂ φ₁, hρ2_C.1, simplifyRestrict_lit, update_self]
          cases j.neg <;> rfl
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr1_false⟩, hρ2_C.2⟩
      have hAj_false : simplifyRestrict (update σ k₁ (some true)) φ₁ = .const false :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hAj_mem).1).2
      have hσ_case : σ ∈ case6 φ₁ φ₂ ∪ sizeGe φ₁ 2 := by
        rcases isConstOrNoConst_simplifyRestrict σ φ₁ with ⟨b, hb⟩ | hσnc
        · have hext₁ : PartialAssignment.Extends (update σ k₁ (some true)) σ :=
            update_extends_of_eq_none hσ_k1_free (some true)
          have hfalse' : simplifyRestrict (update σ k₁ (some true)) φ₁ = .const b := by
            rw [simplifyRestrict_of_extends hext₁ φ₁, hb, simplifyRestrict_const]
          rw [hAj_false] at hfalse'
          have hb_f : false = b := DMFormula.const.inj hfalse'
          subst hb_f
          exact Finset.mem_union_left _ (by simp [case6, hb, hσ_sz2])
        · have hk1_vars : k₁ ∈ (simplifyRestrict σ φ₁).vars := by
            by_contra hnotin
            have hcomp1 : Compatible (single k₁ true) σ := compatible_single_of_eq_none hσ_k1_free
            have hu1 : union σ (single k₁ true) = update σ k₁ (some true) := by
              funext m; by_cases hm : m = k₁ <;> simp [union, single, hm, hσ_k1_free]
            have hsame : simplifyRestrict (update σ k₁ (some true)) φ₁ = simplifyRestrict σ φ₁ := by
              rw [← hu1, ← simplifyRestrict_simplifyRestrict hcomp1.symm φ₁,
                simplifyRestrict_single_of_not_mem_vars true hnotin]
            rw [hAj_false] at hsame
            rw [← hsame] at hσnc
            exact hσnc.elim
          have hk2_vars : k₂ ∈ (simplifyRestrict σ φ₁).vars := by
            by_contra hnotin
            have hcomp2 : Compatible (single k₂ true) σ := compatible_single_of_eq_none hσ_k2_free
            have hu2 : union σ (single k₂ true) = update σ k₂ (some true) := by
              funext m; by_cases hm : m = k₂ <;> simp [union, single, hm, hσ_k2_free]
            have hsame : simplifyRestrict (update σ k₂ (some true)) φ₁ = simplifyRestrict σ φ₁ := by
              rw [← hu2, ← simplifyRestrict_simplifyRestrict hcomp2.symm φ₁,
                simplifyRestrict_single_of_not_mem_vars true hnotin]
            have hsr1_false : simplifyRestrict
              (update ρ₁ j.var (some j.neg)) φ₁ = .const false := by
              have hext₁ := update_extends_of_eq_none
                (eq_none_of_simplifyRestrict_eq_lit hρ1_C) (some j.neg)
              rw [simplifyRestrict_of_extends hext₁ φ₁, hρ1_C, simplifyRestrict_lit, update_self]
              cases j.neg <;> rfl
            rw [hup_k2, hsr1_false] at hsame
            rw [← hsame] at hσnc
            exact hσnc.elim
          have hsub : {k₁, k₂} ⊆ (simplifyRestrict σ φ₁).vars := by
            intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> assumption
          have hmem_sz : 2 ≤ (simplifyRestrict σ φ₁).leafSize :=
            (Finset.card_pair hk_ne ▸ Finset.card_le_card hsub).trans (card_vars_le_leafSize _)
          refine Finset.mem_union_right _ ?_
          simpa only [sizeGe, Finset.mem_filter, Finset.mem_univ, true_and] using hmem_sz
      have hcard_crit : (critVars₂ σ).card = 2 := by
        rw [hcrit_eq, Finset.card_pair hk_ne]
      have hw : rpWeight p σ = q * rpWeight p π := by
        have hp1_ne : p ≠ 1 := ne_of_lt hp1
        let π' := update (update π k₁ none) k₂ none
        have h1 : rpWeight p (update π k₁ none) = q * rpWeight p π := by
          have := rpWeight_eq_qParam_mul_update hp1_ne (show (update π k₁ none) k₁ = none by simp)
            true
          have heq : update (update π k₁ none) k₁ (some true) = π := by
            funext m; by_cases hm : m = k₁ <;> simp [hm, hπk₁]
          rwa [heq] at this
        have h2 : rpWeight p π' = q * rpWeight p (update π k₁ none) := by
          have := rpWeight_eq_qParam_mul_update hp1_ne (show π' k₂ = none by simp [π']) true
          have heq : update π' k₂ (some true) = update π k₁ none := by
            funext m; by_cases hm : m = k₂ <;> simp [π', hm, hk_ne.symm, hπk₂]
          rwa [heq] at this
        have h3 : rpWeight p π' = q * rpWeight p σ := by
          have hπ'j : π' j.var = none := by simp [π', hjk₁, hjk₂, hj_free]
          exact rpWeight_eq_qParam_mul_update hp1_ne hπ'j j.neg
        dsimp only [q]
        have hmul : qParam p * rpWeight p σ = qParam p * (qParam p * rpWeight p π) := by
          rw [← h3, h2, h1]
        exact mul_left_cancel₀ hq_pos.ne' hmul
      exact ⟨Finset.mem_filter.mpr ⟨hσ_case, hcard_crit⟩, hcrit_eq, hAj_mem, hw⟩
    have hTriples_inj : Set.InjOn makeSigma ↑Triples := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hp1 := hTriples_props t₁ ht₁
      have hp2 := hTriples_props t₂ ht₂
      have hcrit12 : ({t₁.2.1, t₁.2.2} : Finset (Fin n)) = {t₂.2.1, t₂.2.2} := by
        rw [← hp1.2.1, ← hp2.2.1, heq]
      have hlt1 : t₁.2.1 < t₁.2.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp ht₁).2).2
      have hlt2 : t₂.2.1 < t₂.2.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp ht₂).2).2
      have hk1_eq : t₁.2.1 = t₂.2.1 := by
        have hm1 : t₁.2.1 ∈ ({t₂.2.1, t₂.2.2} : Finset (Fin n)) := hcrit12 ▸ by simp
        have hm2 : t₂.2.1 ∈ ({t₁.2.1, t₁.2.2} : Finset (Fin n)) := hcrit12.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h | h <;> rcases hm2 with h' | h' <;> omega
      have hk2_eq : t₁.2.2 = t₂.2.2 := by
        have hm1 : t₁.2.2 ∈ ({t₂.2.1, t₂.2.2} : Finset (Fin n)) := hcrit12 ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
        rcases hm1 with h | h
        · omega
        · exact h
      have hπ_eq : t₁.1 = t₂.1 := by
        rcases Finset.mem_sigma.mp ht₁ with ⟨h1U, hk12_1⟩
        rcases Finset.mem_sigma.mp ht₂ with ⟨h2U, hk12_2⟩
        rcases Finset.mem_filter.mp h1U with ⟨h1C, _⟩
        rcases Finset.mem_filter.mp h2U with ⟨h2C, _⟩
        have h1j : t₁.1 j.var = none :=
          eq_none_of_simplifyRestrict_eq_lit (Finset.mem_filter.mp h1C).2.1
        have h2j : t₂.1 j.var = none :=
          eq_none_of_simplifyRestrict_eq_lit (Finset.mem_filter.mp h2C).2.1
        have hk₁_t1 : t₁.1 t₁.2.1 = some true :=
          (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp hk12_1).1).1).2.1
        have hk₂_t1 : t₁.1 t₁.2.2 = some true :=
          (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp hk12_1).1).2).2.1
        have hk₁_t2 : t₂.1 t₂.2.1 = some true :=
          (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp hk12_2).1).1).2.1
        have hk₂_t2 : t₂.1 t₂.2.2 = some true :=
          (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp hk12_2).1).2).2.1
        funext r
        by_cases hrj : r = j.var
        · subst hrj; rw [h1j, h2j]
        · by_cases hr1 : r = t₁.2.1
          · subst hr1; rw [hk₁_t1, hk1_eq, hk₁_t2]
          · by_cases hr2 : r = t₁.2.2
            · subst hr2; rw [hk₂_t1, hk2_eq, hk₂_t2]
            · have := congrFun heq r
              simpa [makeSigma, hrj, hr1, hr2, ← hk1_eq, ← hk2_eq] using this
      exact Sigma.ext hπ_eq (by simp [Prod.ext hk1_eq hk2_eq])
    let S := Triples.image makeSigma
    have hS_sub : S ⊆ goodSigmas := by
      intro σ hσ
      rcases Finset.mem_image.mp hσ with ⟨t, ht, rfl⟩
      exact (hTriples_props t ht).1
    have hS_Aj : ∀ σ ∈ S, α σ ∈ Aj φ₁ Finset.univ j := by
      intro σ hσ
      rcases Finset.mem_image.mp hσ with ⟨⟨π, k₁, k₂⟩, ht, rfl⟩
      have hp := hTriples_props ⟨π, k₁, k₂⟩ ht
      have hlt : k₁ < k₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2).2
      have hmem_pair : critVars₂ (makeSigma ⟨π, k₁, k₂⟩) = {k₁, k₂} := hp.2.1
      have hne_crit : (critVars₂ (makeSigma ⟨π, k₁, k₂⟩)).Nonempty := by
        rw [hmem_pair]; exact ⟨k₁, by simp⟩
      have hmin : (critVars₂ (makeSigma ⟨π, k₁, k₂⟩)).min' hne_crit = k₁ := by
        have hle : ∀ y ∈ critVars₂ (makeSigma ⟨π, k₁, k₂⟩), k₁ ≤ y := by
          intro y hy
          rw [hmem_pair] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact le_rfl
          · exact hlt.le
        exact le_antisymm
          (Finset.min'_le _ _ (hmem_pair ▸ by simp))
          (Finset.le_min' _ _ _ hle)
      dsimp only [α]
      simp only [hne_crit, ↓reduceDIte, hmin]
      exact hp.2.2.1
    have hS_prob : ∑ π ∈ Uj, q * rpWeight p π * pairCount π = rpProb p S := by
      have hsum_tri : ∑ π ∈ Uj, q * rpWeight p π * pairCount π =
          ∑ t ∈ Triples, q * rpWeight p t.1 := by
        symm
        dsimp only [Triples]
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun π _ => ?_
        dsimp only [pairCount]
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]
      rw [hsum_tri]
      unfold rpProb S
      rw [Finset.sum_image hTriples_inj]
      refine Finset.sum_congr rfl fun t ht => ?_
      exact (hTriples_props t ht).2.2.2.symm
    exact ⟨S, hS_sub, hS_Aj, by rwa [← hS_prob]⟩
  choose S_fn hS_spec using hlarge_j
  let S_set : φ₁.Leaf → Finset (PartialAssignment (Fin n)) := fun j =>
    if h : j ∈ largeJ then S_fn j h else ∅
  have hlarge_sum : 2 * ∑ j ∈ largeJ, rpProb p (case3j j) ≤
      rpProb p (case6 φ₁ φ₂) +
        (qParam p) ^ 2 * (φ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ₁.leafSize : ℝ)) := by
    have h_each : ∀ j ∈ largeJ, 2 * rpProb p (case3j j) ≤
        rpProb p (Bj φ₁ Finset.univ j) *
          ∑ σ ∈ goodSigmas, (if σ ∈ S_set j then rpWeight p σ else 0) := by
      intro j hj
      have hs := (hS_spec j hj).2.2
      have hsub := (hS_spec j hj).1
      have hS_eq : S_set j = S_fn j hj := by simp only [S_set, hj, ↓reduceDIte]
      have heq : rpProb p (S_fn j hj) =
          ∑ σ ∈ goodSigmas, (if σ ∈ S_set j then rpWeight p σ else 0) := by
        rw [hS_eq]
        unfold rpProb
        rw [← Finset.sum_filter]
        have hset_eq : S_fn j hj = goodSigmas.filter (fun σ => σ ∈ S_fn j hj) := by
          ext σ
          simp only [Finset.mem_filter, iff_and_self]
          exact fun h => hsub h
        refine Finset.sum_congr hset_eq (fun _ _ => rfl)
      rwa [heq] at hs
    have hsum_large : 2 * ∑ j ∈ largeJ, rpProb p (case3j j) ≤
        ∑ σ ∈ goodSigmas, rpWeight p σ := by
      calc
        2 * ∑ j ∈ largeJ, rpProb p (case3j j)
            = ∑ j ∈ largeJ, 2 * rpProb p (case3j j) := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ largeJ, rpProb p (Bj φ₁ Finset.univ j) *
              ∑ σ ∈ goodSigmas, (if σ ∈ S_set j then rpWeight p σ else 0) :=
            Finset.sum_le_sum h_each
        _ = ∑ σ ∈ goodSigmas, rpWeight p σ *
              ∑ j ∈ largeJ, (if σ ∈ S_set j then rpProb p (Bj φ₁ Finset.univ j) else 0) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp [mul_comm]
        _ ≤ ∑ σ ∈ goodSigmas, rpWeight p σ *
              ∑ j ∈ (Finset.univ : Finset φ₁.Leaf).filter
                (fun j => α σ ∈ Aj φ₁ Finset.univ j), rpProb p (Bj φ₁ Finset.univ j) := by
            refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_
              (rpWeight_nonneg hp0.le hp1.le σ)
            calc
              ∑ j ∈ largeJ, (if σ ∈ S_set j then rpProb p (Bj φ₁ Finset.univ j) else 0)
                  ≤ ∑ j ∈ largeJ, (if α σ ∈ Aj φ₁ Finset.univ j then
                      rpProb p (Bj φ₁ Finset.univ j) else 0) := by
                    refine Finset.sum_le_sum fun j hj => ?_
                    have hS_eq : S_set j = S_fn j hj := by simp only [S_set, hj, ↓reduceDIte]
                    split_ifs with hs ha
                    · exact le_rfl
                    · exact absurd ((hS_spec j hj).2.1 σ (hS_eq ▸ hs)) ha
                    · exact rpProb_nonneg hp0.le hp1.le _
                    · exact le_rfl
              _ = ∑ j ∈ largeJ.filter (fun j => α σ ∈ Aj φ₁ Finset.univ j),
                    rpProb p (Bj φ₁ Finset.univ j) := by rw [← Finset.sum_filter]
              _ ≤ ∑ j ∈ (Finset.univ : Finset φ₁.Leaf).filter
                    (fun j => α σ ∈ Aj φ₁ Finset.univ j), rpProb p (Bj φ₁ Finset.univ j) :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.filter_subset_filter _ (Finset.subset_univ _))
                    fun j _ _ => rpProb_nonneg hp0.le hp1.le _
        _ ≤ ∑ σ ∈ goodSigmas, rpWeight p σ * rpProb p (Bset φ₁ Finset.univ) :=
            Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
              (sum_rpProb_Bj_le_Bset_of_mem hp0.le hp1.le φ₁ Finset.univ (α σ))
              (rpWeight_nonneg hp0.le hp1.le σ)
        _ ≤ ∑ σ ∈ goodSigmas, rpWeight p σ * 1 :=
            Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
              (rpProb_le_one hp0.le hp1.le _) (rpWeight_nonneg hp0.le hp1.le σ)
        _ = ∑ σ ∈ goodSigmas, rpWeight p σ := by simp
    have hgood_le : ∑ σ ∈ goodSigmas, rpWeight p σ ≤
        rpProb p (case6 φ₁ φ₂) + rpProb p (sizeGe φ₁ 2) := by
      calc
        rpProb p goodSigmas
            ≤ rpProb p (case6 φ₁ φ₂ ∪ sizeGe φ₁ 2) :=
              rpProb_mono hp0.le hp1.le (Finset.filter_subset _ _)
        _ ≤ rpProb p (case6 φ₁ φ₂) + rpProb p (sizeGe φ₁ 2) :=
              rpProb_union_le hp0.le hp1.le _ _
    have h61 := rpCondProb_sizeGe_two_le hp0 hp1 hφ₁ isFilter_univ hq
    rw [rpCondProb_univ] at h61
    exact hsum_large.trans (hgood_le.trans (add_le_add le_rfl h61))
  have hsplit_sum : ∑ j : φ₁.Leaf, rpProb p (case3j j) =
      (∑ j ∈ smallJ, rpProb p (case3j j)) + ∑ j ∈ largeJ, rpProb p (case3j j) := by
    have hrw : (Finset.univ : Finset φ₁.Leaf) = smallJ ∪ largeJ := by
      ext j
      simp only [smallJ, largeJ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        true_iff]
      exact le_or_gt _ _
    have hdisj : Disjoint smallJ largeJ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [smallJ, largeJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      linarith
    conv_lhs => rw [hrw, Finset.sum_union hdisj]
  linarith

end NineCaseAndBadCases

section MainShrinkage

variable {n : ℕ}

/-- Auxiliary algebraic inequality for Lemma 7.2 Part A:
`60 * (v^3 - u^3) ≥ 49 + 2 * u` whenever `u = 0` and `1 ≤ v`, or `1 ≤ u`, `1 ≤ v`, and
`u^2 + 1 ≤ v^2`. -/
private theorem sixty_cube_diff_ge {u v : ℝ} (hu0 : 0 ≤ u) (hv1 : 1 ≤ v)
    (huv : u ^ 2 + 1 ≤ v ^ 2) (hcase : u = 0 ∨ 1 ≤ u) :
    49 + 2 * u ≤ 60 * (v ^ 3 - u ^ 3) := by
  rcases hcase with rfl | hu1
  · nlinarith [hv1]
  · have h1 : (v + u) * (25 + u) ≤ 30 * (v ^ 2 + v * u + u ^ 2) := by
      nlinarith [hu1, hv1]
    have hvu_pos : 0 ≤ v - u := by
      have : u ≤ v := by nlinarith [hu0, hv1, huv]
      linarith
    have h2 : 2 * (v - u) * ((v + u) * (25 + u)) ≤ 2 * (v - u) * (30 * (v ^ 2 + v * u + u ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 2 * (v ^ 2 - u ^ 2) * (25 + u) ≤ 60 * (v ^ 3 - u ^ 3) := by linarith
    have h4 : 49 + 2 * u ≤ 2 * (v ^ 2 - u ^ 2) * (25 + u) := by
      nlinarith [huv, hu1]
    exact h4.trans h3

/-- Combined 9-case + Lemmas 7.4, 7.3, 6.1 bound for `E2 p (φ₁.and φ₂)` when
`2 q √(L₁ log₂ L₁) ≤ 1`. -/
private theorem E2_and_le_small_q_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} (hφ₁ : φ₁.NoConst)
    (hq1 : 2 * qParam p * Real.sqrt ((φ₁.leafSize : ℝ) * Real.logb 2 (φ₁.leafSize : ℝ)) ≤ 1) :
    E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ +
      49 * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) +
      2 * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ₁.leafSize : ℝ)) := by
  have h9 := E2_and_le_nine_cases hp0.le hp1.le φ₁ φ₂
  have h3 := rpProb_case3_le hp0 hp1 (φ₂ := φ₂) hφ₁ hq1
  have h4 := rpProb_case4_le hp0.le hp1 (φ₂ := φ₂) hφ₁
  have h5 := rpProb_mono hp0.le hp1.le (case5_subset_sizeGe φ₁ φ₂)
  have h61 := rpCondProb_sizeGe_two_le hp0 hp1 hφ₁ isFilter_univ hq1
  rw [rpCondProb_univ] at h61
  linarith

/-- **Håstad (1998) Lemma 7.2 (Part A, small `q`):**
If `2 q √(L log₂ L) ≤ 1`, then `E[L₂(φ|_ρ)] ≤ 60 q² L (log₂ L)^(3/2)`. -/
theorem E2_le_small_q {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ : DMFormula n} (hφ : φ.NoConst)
    (hq : 2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) ≤ 1) :
    E2 p φ ≤ 60 * (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ) *
      Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)) := by
  induction hN : φ.leafSize using Nat.strong_induction_on generalizing φ with
  | _ N ih =>
    have hand_ordered : ∀ {ψ₁ ψ₂ : DMFormula n}, ψ₁.NoConst → ψ₂.NoConst →
        ψ₁.leafSize + ψ₂.leafSize = N → ψ₁.leafSize ≤ ψ₂.leafSize →
        2 * qParam p * Real.sqrt (((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) ≤ 1 →
        E2 p (ψ₁.and ψ₂) ≤ 60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
      intro ψ₁ ψ₂ hψ₁ hψ₂ hsum h12 hq'
      have hL1_pos_nat := hψ₁.leafSize_pos
      have hL2_pos_nat := hψ₂.leafSize_pos
      have hL1_lt : ψ₁.leafSize < N := by omega
      have hL2_lt : ψ₂.leafSize < N := by omega
      have hq1 := cond_threshold_mono hp0.le hp1 hψ₁.leafSize_pos
        (by simp only [DMFormula.leafSize]; omega) hq'
      have hq2 := cond_threshold_mono hp0.le hp1 hψ₂.leafSize_pos
        (by simp only [DMFormula.leafSize]; omega) hq'
      have ih1 := ih ψ₁.leafSize hL1_lt hψ₁ hq1 rfl
      have ih2 := ih ψ₂.leafSize hL2_lt hψ₂ hq2 rfl
      have hcomb := E2_and_le_small_q_left hp0 hp1 (φ₂ := ψ₂) hψ₁ hq1
      have hL_eq : ((ψ₁.and ψ₂).leafSize : ℝ) = (ψ₁.leafSize : ℝ) + (ψ₂.leafSize : ℝ) := by
        simp [DMFormula.leafSize]
      have hL1_pos : (0 : ℝ) < (ψ₁.leafSize : ℝ) := by exact_mod_cast hψ₁.leafSize_pos
      have hL2_pos : (0 : ℝ) < (ψ₂.leafSize : ℝ) := by exact_mod_cast hψ₂.leafSize_pos
      have h2L1 : 2 * (ψ₁.leafSize : ℝ) ≤ ((ψ₁.and ψ₂).leafSize : ℝ) := by
        rw [hL_eq]
        have : (ψ₁.leafSize : ℝ) ≤ (ψ₂.leafSize : ℝ) := by exact_mod_cast h12
        linarith
      have hL_ge2 : 2 ≤ (ψ₁.and ψ₂).leafSize := by
        have := hψ₁.leafSize_pos; have := hψ₂.leafSize_pos; simp [DMFormula.leafSize]; omega
      set u := Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ))
      set v := Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ))
      have hlog1_0 : 0 ≤ Real.logb 2 (ψ₁.leafSize : ℝ) :=
        logb_two_nonneg (by exact_mod_cast hψ₁.leafSize_pos)
      have hlog_v_ge1 : 1 ≤ Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) :=
        one_le_logb_two (by exact_mod_cast hL_ge2)
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have hv1 : 1 ≤ v := by simpa [v] using Real.sqrt_le_sqrt hlog_v_ge1
      have huv : u ^ 2 + 1 ≤ v ^ 2 := by
        rw [Real.sq_sqrt hlog1_0, Real.sq_sqrt (by linarith)]
        calc
          Real.logb 2 (ψ₁.leafSize : ℝ) + 1
              = Real.logb 2 (2 * (ψ₁.leafSize : ℝ)) := by
                rw [Real.logb_mul two_ne_zero hL1_pos.ne', Real.logb_self_eq_one one_lt_two]; ring
          _ ≤ Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) :=
                Real.logb_le_logb_of_le one_lt_two (by positivity) h2L1
      have hcase : u = 0 ∨ 1 ≤ u := by
        rcases eq_or_lt_of_le hψ₁.leafSize_pos with h1 | hgt1
        · left; simp [u, ← h1]
        · right
          have hlog_ge1 : 1 ≤ Real.logb 2 (ψ₁.leafSize : ℝ) := one_le_logb_two
            (by exact_mod_cast hgt1)
          simpa [u] using Real.sqrt_le_sqrt hlog_ge1
      have hcube := sixty_cube_diff_ge hu0 hv1 huv hcase
      have hL1_term : 60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
            Real.logb 2 (ψ₁.leafSize : ℝ) * u +
          49 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) +
          2 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * u ≤
          60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
            Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v := by
        have hsq_u : Real.logb 2 (ψ₁.leafSize : ℝ) * u = u ^ 3 := by
          calc
            Real.logb 2 (ψ₁.leafSize : ℝ) * u = u ^ 2 * u := by rw [Real.sq_sqrt hlog1_0]
            _ = u ^ 3 := by ring
        have hsq_v : Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v = v ^ 3 := by
          calc
            Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v = v ^ 2 * v := by
              rw [Real.sq_sqrt (by linarith)]
            _ = v ^ 3 := by ring
        have hmul := mul_le_mul_of_nonneg_left hcube
          (mul_nonneg (sq_nonneg (qParam p)) hL1_pos.le)
        rw [← hsq_u, ← hsq_v] at hmul
        linarith
      have hL2_term : 60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
            Real.logb 2 (ψ₂.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)) ≤
          60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
            Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v := by
        have hlog_le : Real.logb 2 (ψ₂.leafSize : ℝ) ≤
            Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) :=
          Real.logb_le_logb_of_le one_lt_two hL2_pos (by rw [hL_eq]; linarith)
        have hlog2_0 : 0 ≤ Real.logb 2 (ψ₂.leafSize : ℝ) :=
          logb_two_nonneg (by exact_mod_cast hψ₂.leafSize_pos)
        have hmul_l : Real.logb 2 (ψ₂.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)) ≤
            Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v :=
          mul_le_mul hlog_le (Real.sqrt_le_sqrt hlog_le) (Real.sqrt_nonneg _) (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hmul_l
          (by positivity : 0 ≤ 60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ))
        rw [← mul_assoc, ← mul_assoc] at hmul
        exact hmul
      calc
        E2 p (ψ₁.and ψ₂)
            ≤ E2 p ψ₁ + E2 p ψ₂ + 49 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) +
                2 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * u := hcomb
        _ ≤ (60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * Real.logb 2 (ψ₁.leafSize : ℝ) * u +
                49 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) +
                2 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * u) +
              (60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
                Real.logb 2 (ψ₂.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ))) := by
              linarith [ih1, ih2]
        _ ≤ 60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
                Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v +
              60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
                Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v := add_le_add hL1_term hL2_term
        _ = 60 * (qParam p) ^ 2 * ((ψ₁.leafSize : ℝ) + (ψ₂.leafSize : ℝ)) *
                Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v := by ring
        _ = 60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
                Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v := by rw [← hL_eq]
    have hand_any : ∀ {ψ₁ ψ₂ : DMFormula n}, ψ₁.NoConst → ψ₂.NoConst →
        ψ₁.leafSize + ψ₂.leafSize = N →
        2 * qParam p * Real.sqrt (((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) ≤ 1 →
        E2 p (ψ₁.and ψ₂) ≤ 60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
      intro ψ₁ ψ₂ hψ₁ hψ₂ hsum hq'
      rcases le_or_gt ψ₁.leafSize ψ₂.leafSize with h12 | h21
      · exact hand_ordered hψ₁ hψ₂ hsum h12 hq'
      · have hcomm : (ψ₂.and ψ₁).leafSize = (ψ₁.and ψ₂).leafSize := by
          simp [DMFormula.leafSize, Nat.add_comm]
        rw [E2_and_comm, ← hcomm]
        exact hand_ordered hψ₂ hψ₁ (by omega) h21.le (by rwa [hcomm])
    subst hN
    cases φ with
    | const _ => exact hφ.elim
    | lit i neg =>
      rw [E2_lit]
      simp [DMFormula.leafSize]
    | and φ₁ φ₂ => exact hand_any hφ.1 hφ.2 rfl hq
    | or φ₁ φ₂ =>
      have hsz : (φ₁.dual.and φ₂.dual).leafSize = (φ₁.or φ₂).leafSize := by
        simp [DMFormula.leafSize]
      have hed : E2 p (φ₁.or φ₂) = E2 p (φ₁.dual.and φ₂.dual) := by
        simpa [DMFormula.dual_or] using (E2_dual p (φ₁.or φ₂)).symm
      rw [hed, ← hsz]
      exact hand_any hφ.1.dual hφ.2.dual (by simp [DMFormula.leafSize])
        (by simpa only [DMFormula.leafSize, DMFormula.leafSize_dual] using hq)

/-- **Håstad (1998) Lemma 7.2 (Part B, large `q`):**
If `0 < p ≤ 1 / 5` and `2 q √(L log₂ L) > 1`, then
`E[L₂(φ|_ρ)] ≤ 600 q² L (log₂ (1 / q))^(3/2) - 2`. -/
theorem E2_le_large_q {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {φ : DMFormula n} (hφ : φ.NoConst)
    (hq : 1 < 2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ))) :
    E2 p φ ≤ 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.logb 2 (1 / qParam p) *
      Real.sqrt (Real.logb 2 (1 / qParam p)) - 2 := by
  have hp1 : p < 1 := by linarith
  have hq_pos : 0 < qParam p := div_pos (by linarith) (by linarith)
  have hq_half : qParam p ≤ 1 / 2 := by
    unfold qParam
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hinv_ge2 : 2 ≤ 1 / qParam p := by
    rw [le_div_iff₀ hq_pos]
    linarith
  let M := Real.logb 2 (1 / qParam p)
  have hM1 : 1 ≤ M := one_le_logb_two hinv_ge2
  have hsM1 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
  have log_le_2M_of_small : ∀ {K : ℕ}, 1 ≤ K →
      2 * qParam p * Real.sqrt ((K : ℝ) * Real.logb 2 (K : ℝ)) ≤ 1 →
      Real.logb 2 (K : ℝ) ≤ 2 * M := by
    intro K hK hKq
    rcases eq_or_lt_of_le hK with rfl | hKgt1
    · simp only [Nat.cast_one, Real.logb_one]
      linarith
    · have hlog1 : 1 ≤ Real.logb 2 (K : ℝ) := one_le_logb_two (by exact_mod_cast hKgt1)
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hsq : (2 * qParam p * Real.sqrt ((K : ℝ) * Real.logb 2 (K : ℝ))) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ 2 * qParam p * Real.sqrt ((K : ℝ) * Real.logb 2 (K : ℝ)) :=
          mul_nonneg (mul_nonneg zero_le_two hq_pos.le) (Real.sqrt_nonneg _)
        nlinarith [hnn, hKq]
      have h4q : 4 * (qParam p) ^ 2 * ((K : ℝ) * Real.logb 2 (K : ℝ)) ≤ 1 := by
        have hrw : (2 * qParam p * Real.sqrt ((K : ℝ) * Real.logb 2 (K : ℝ))) ^ 2 =
            4 * (qParam p) ^ 2 * ((K : ℝ) * Real.logb 2 (K : ℝ)) := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hK_pos.le (by linarith))]
          ring
        linarith
      have hK_le : (K : ℝ) ≤ (1 / qParam p) ^ 2 := by
        have h1 : 4 * (qParam p) ^ 2 * (K : ℝ) ≤ 1 := by
          nlinarith [sq_nonneg (qParam p), hlog1, h4q]
        rw [div_pow, one_pow, le_div_iff₀ (sq_pos_of_pos hq_pos)]
        nlinarith [sq_nonneg (qParam p)]
      calc
        Real.logb 2 (K : ℝ)
            ≤ Real.logb 2 ((1 / qParam p) ^ 2) :=
              Real.logb_le_logb_of_le one_lt_two hK_pos hK_le
        _ = 2 * M := by
              rw [pow_two, Real.logb_mul (one_div_ne_zero hq_pos.ne') (one_div_ne_zero hq_pos.ne')]
              ring
  induction hN : φ.leafSize using Nat.strong_induction_on generalizing φ with
  | _ N ih =>
    have hand_ordered : ∀ {ψ₁ ψ₂ : DMFormula n}, ψ₁.NoConst → ψ₂.NoConst →
        ψ₁.leafSize + ψ₂.leafSize = N → ψ₁.leafSize ≤ ψ₂.leafSize →
        1 < 2 * qParam p * Real.sqrt (((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) →
        E2 p (ψ₁.and ψ₂) ≤ 600 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M *
          Real.sqrt M - 2 := by
      intro ψ₁ ψ₂ hψ₁ hψ₂ hsum h12 hq'
      have hL1_pos_nat := hψ₁.leafSize_pos
      have hL2_pos_nat := hψ₂.leafSize_pos
      have hL1_lt : ψ₁.leafSize < N := by omega
      have hL2_lt : ψ₂.leafSize < N := by omega
      have hL_eq : ((ψ₁.and ψ₂).leafSize : ℝ) = (ψ₁.leafSize : ℝ) + (ψ₂.leafSize : ℝ) := by
        simp [DMFormula.leafSize]
      by_cases hq2 : 2 * qParam p * Real.sqrt ((ψ₂.leafSize : ℝ) *
          Real.logb 2 (ψ₂.leafSize : ℝ)) ≤ 1
      · have hq1 := cond_threshold_mono hp0.le hp1 hψ₁.leafSize_pos h12 hq2
        have h1_bound := E2_le_small_q hp0 hp1 hψ₁ hq1
        have h2_bound := E2_le_small_q hp0 hp1 hψ₂ hq2
        have hcomb := E2_and_le_small_q_left hp0 hp1 (φ₂ := ψ₂) hψ₁ hq1
        have hL1_pos : (0 : ℝ) < (ψ₁.leafSize : ℝ) := by exact_mod_cast hψ₁.leafSize_pos
        have hL2_pos : (0 : ℝ) < (ψ₂.leafSize : ℝ) := by exact_mod_cast hψ₂.leafSize_pos
        have h2L1 : 2 * (ψ₁.leafSize : ℝ) ≤ ((ψ₁.and ψ₂).leafSize : ℝ) := by
          rw [hL_eq]
          have h12r : (ψ₁.leafSize : ℝ) ≤ (ψ₂.leafSize : ℝ) := by exact_mod_cast h12
          linarith
        have hL_ge2 : 2 ≤ (ψ₁.and ψ₂).leafSize := by
          simp only [DMFormula.leafSize]; omega
        set u := Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ))
        set v := Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ))
        have hlog1_0 : 0 ≤ Real.logb 2 (ψ₁.leafSize : ℝ) :=
          logb_two_nonneg (by exact_mod_cast hψ₁.leafSize_pos)
        have hlog_v_ge1 : 1 ≤ Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) :=
          one_le_logb_two (by exact_mod_cast hL_ge2)
        have hv1 : 1 ≤ v := by simpa [v] using Real.sqrt_le_sqrt hlog_v_ge1
        have huv : u ^ 2 + 1 ≤ v ^ 2 := by
          rw [Real.sq_sqrt hlog1_0, Real.sq_sqrt (by linarith)]
          calc
            Real.logb 2 (ψ₁.leafSize : ℝ) + 1
                = Real.logb 2 (2 * (ψ₁.leafSize : ℝ)) := by
                  rw [Real.logb_mul two_ne_zero hL1_pos.ne', Real.logb_self_eq_one one_lt_two]; ring
            _ ≤ Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) :=
                  Real.logb_le_logb_of_le one_lt_two (by positivity) h2L1
        have hcase : u = 0 ∨ 1 ≤ u := by
          rcases eq_or_lt_of_le hψ₁.leafSize_pos with h1 | hgt1
          · left; simp [u, ← h1]
          · right
            have hlog_ge1 : 1 ≤ Real.logb 2 (ψ₁.leafSize : ℝ) :=
              one_le_logb_two (by exact_mod_cast hgt1)
            exact by simpa [u] using Real.sqrt_le_sqrt hlog_ge1
        have hcube := sixty_cube_diff_ge (Real.sqrt_nonneg _) hv1 huv hcase
        have hE_sum_log : E2 p (ψ₁.and ψ₂) ≤
            60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
              Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v := by
          have hL1_term : 60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
                Real.logb 2 (ψ₁.leafSize : ℝ) * u +
              49 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) +
              2 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * u ≤
              60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
                Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v := by
            have hsq_u : Real.logb 2 (ψ₁.leafSize : ℝ) * u = u ^ 3 := by
              calc
                Real.logb 2 (ψ₁.leafSize : ℝ) * u = u ^ 2 * u := by rw [Real.sq_sqrt hlog1_0]
                _ = u ^ 3 := by ring
            have hsq_v : Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v = v ^ 3 := by
              calc
                Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v = v ^ 2 * v := by
                  rw [Real.sq_sqrt (by linarith)]
                _ = v ^ 3 := by ring
            have hmul := mul_le_mul_of_nonneg_left hcube
              (mul_nonneg (sq_nonneg (qParam p)) hL1_pos.le)
            rw [← hsq_u, ← hsq_v] at hmul
            linarith
          have hL2_term : 60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
                Real.logb 2 (ψ₂.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)) ≤
              60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
                Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v := by
            have hlog_le : Real.logb 2 (ψ₂.leafSize : ℝ) ≤
                Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) :=
              Real.logb_le_logb_of_le one_lt_two hL2_pos (by rw [hL_eq]; linarith)
            have hmul_l :
                Real.logb 2 (ψ₂.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)) ≤
                  Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v :=
              mul_le_mul hlog_le (Real.sqrt_le_sqrt hlog_le) (Real.sqrt_nonneg _) (by linarith)
            have hmul := mul_le_mul_of_nonneg_left hmul_l
              (by positivity : 0 ≤ 60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ))
            rw [← mul_assoc, ← mul_assoc] at hmul
            exact hmul
          have hsplit : 60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
                Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v =
              60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
                  Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v +
                60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
                  Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v := by
            rw [hL_eq]; ring
          linarith [hcomb, h1_bound, h2_bound, hL1_term, hL2_term, hsplit]
        have hlog_sum_le_2M : Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) ≤ 4 * M := by
          have hlog2_2M := log_le_2M_of_small hψ₂.leafSize_pos hq2
          have h2L2 : ((ψ₁.and ψ₂).leafSize : ℝ) ≤ 2 * (ψ₂.leafSize : ℝ) := by
            rw [hL_eq]
            have h12r : (ψ₁.leafSize : ℝ) ≤ (ψ₂.leafSize : ℝ) := by exact_mod_cast h12
            linarith
          calc
            Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)
                ≤ Real.logb 2 (2 * (ψ₂.leafSize : ℝ)) :=
                  Real.logb_le_logb_of_le one_lt_two (by positivity) h2L2
            _ = 1 + Real.logb 2 (ψ₂.leafSize : ℝ) := by
                  rw [Real.logb_mul two_ne_zero hL2_pos.ne', Real.logb_self_eq_one one_lt_two]
            _ ≤ 2 * M + 2 * M := by
                  nlinarith [hM1, hlog2_2M]
            _ = 4 * M := by ring
        have hv_le_2 : v ≤ 2 * Real.sqrt M := by
          have hsq : Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) ≤ (2 * Real.sqrt M) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]
            linarith [hlog_sum_le_2M]
          exact Real.sqrt_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg M], hsq⟩
        have h2_bound_M : (2 : ℝ) ≤ 32 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M *
            Real.sqrt M := by
          have hq_sq : 1 < 4 * (qParam p) ^ 2 * (((ψ₁.and ψ₂).leafSize : ℝ) *
              Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
            have hmul := mul_lt_mul' (le_refl (1 : ℝ)) hq' zero_le_one (by linarith)
            have hrw : (2 * qParam p * Real.sqrt (((ψ₁.and ψ₂).leafSize : ℝ) *
                  Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ))) ^ 2 =
                4 * (qParam p) ^ 2 * (((ψ₁.and ψ₂).leafSize : ℝ) *
                  Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
              rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (by linarith))]
              ring
            nlinarith
          have h16 : 1 < 16 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M := by
            have hmul_log : 4 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
                  Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) ≤
                4 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * (4 * M) :=
              mul_le_mul_of_nonneg_left hlog_sum_le_2M (by positivity)
            linarith
          have h16_sqrt : 1 ≤ 16 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M *
              Real.sqrt M := by
            have := mul_le_mul_of_nonneg_left hsM1 (by linarith :
              0 ≤ 16 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M)
            linarith
          linarith
        have h60_bound : 60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
            Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v ≤
            480 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M * Real.sqrt M := by
          have hmul_lv : Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v ≤ (4 * M) * (2 * Real.sqrt M) :=
            mul_le_mul hlog_sum_le_2M hv_le_2 (Real.sqrt_nonneg _) (by linarith)
          have hmul := mul_le_mul_of_nonneg_left hmul_lv
            (by positivity : 0 ≤ 60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ))
          rw [← mul_assoc] at hmul
          linarith
        linarith [hE_sum_log, h60_bound, h2_bound_M]
      · push Not at hq2
        have ih2 := ih ψ₂.leafSize hL2_lt hψ₂ hq2 rfl
        by_cases hq1 : 2 * qParam p * Real.sqrt ((ψ₁.leafSize : ℝ) *
            Real.logb 2 (ψ₁.leafSize : ℝ)) ≤ 1
        · have h1_bound := E2_le_small_q hp0 hp1 hψ₁ hq1
          have hcomb := E2_and_le_small_q_left hp0 hp1 (φ₂ := ψ₂) hψ₁ hq1
          have hlog1_2M := log_le_2M_of_small hψ₁.leafSize_pos hq1
          have hsqrt1_le : Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)) ≤
              (3 / 2 : ℝ) * Real.sqrt M := by
            have hsq : Real.logb 2 (ψ₁.leafSize : ℝ) ≤ ((3 / 2 : ℝ) * Real.sqrt M) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by linarith)]
              have hm_nn : 0 ≤ M := by linarith
              linarith [hlog1_2M, hM1, hm_nn]
            exact Real.sqrt_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg M], hsq⟩
          have hlog1_0 : 0 ≤ Real.logb 2 (ψ₁.leafSize : ℝ) :=
            logb_two_nonneg (by exact_mod_cast hψ₁.leafSize_pos)
          have hL1_0 : (0 : ℝ) ≤ (ψ₁.leafSize : ℝ) := Nat.cast_nonneg _
          have h60_le : 60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
                Real.logb 2 (ψ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)) ≤
              180 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * M * Real.sqrt M := by
            have hm := mul_le_mul hlog1_2M hsqrt1_le (Real.sqrt_nonneg _) (by linarith)
            have hm2 := mul_le_mul_of_nonneg_left hm
              (by positivity : 0 ≤ 60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ))
            rw [← mul_assoc] at hm2
            linarith
          have h49_le : 49 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) ≤
              49 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * M * Real.sqrt M := by
            have h1_le_MM : 1 ≤ M * Real.sqrt M := by
              simpa using mul_le_mul hM1 hsM1 zero_le_one (by linarith)
            have hm := mul_le_mul_of_nonneg_left h1_le_MM (mul_nonneg (sq_nonneg (qParam p)) hL1_0)
            linarith
          have h2_le : 2 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
                Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)) ≤
              3 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * M * Real.sqrt M := by
            have hs_m : Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)) ≤
                (3 / 2 : ℝ) * (M * Real.sqrt M) := by
              have hle : Real.sqrt M ≤ M * Real.sqrt M := by
                have := mul_le_mul_of_nonneg_right hM1 (Real.sqrt_nonneg M)
                linarith
              linarith
            have hm := mul_le_mul_of_nonneg_left hs_m (mul_nonneg (sq_nonneg (qParam p)) hL1_0)
            linarith
          rw [hL_eq]
          have hqL1_nn : 0 ≤ (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * M * Real.sqrt M :=
            mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hL1_0) (by linarith))
              (Real.sqrt_nonneg _)
          linarith [hcomb, h1_bound, ih2, h60_le, h49_le, h2_le, hqL1_nn]
        · push Not at hq1
          have ih1 := ih ψ₁.leafSize hL1_lt hψ₁ hq1 rfl
          have htriv := E2_and_le_add_two hp0.le hp1.le ψ₁ ψ₂
          rw [hL_eq]
          linarith
    have hand_any : ∀ {ψ₁ ψ₂ : DMFormula n}, ψ₁.NoConst → ψ₂.NoConst →
        ψ₁.leafSize + ψ₂.leafSize = N →
        1 < 2 * qParam p * Real.sqrt (((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) →
        E2 p (ψ₁.and ψ₂) ≤ 600 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M *
          Real.sqrt M - 2 := by
      intro ψ₁ ψ₂ hψ₁ hψ₂ hsum hq'
      rcases le_or_gt ψ₁.leafSize ψ₂.leafSize with h12 | h21
      · exact hand_ordered hψ₁ hψ₂ hsum h12 hq'
      · have hcomm : (ψ₂.and ψ₁).leafSize = (ψ₁.and ψ₂).leafSize := by
          simp [DMFormula.leafSize, Nat.add_comm]
        rw [E2_and_comm, ← hcomm]
        exact hand_ordered hψ₂ hψ₁ (by omega) h21.le (by rwa [hcomm])
    subst hN
    cases φ with
    | const _ => exact hφ.elim
    | lit i neg =>
      exfalso
      simp [DMFormula.leafSize] at hq
      linarith
    | and φ₁ φ₂ => exact hand_any hφ.1 hφ.2 rfl hq
    | or φ₁ φ₂ =>
      have hsz : (φ₁.dual.and φ₂.dual).leafSize = (φ₁.or φ₂).leafSize := by
        simp [DMFormula.leafSize]
      have hed : E2 p (φ₁.or φ₂) = E2 p (φ₁.dual.and φ₂.dual) := by
        simpa [DMFormula.dual_or] using (E2_dual p (φ₁.or φ₂)).symm
      rw [hed, ← hsz]
      exact hand_any hφ.1.dual hφ.2.dual (by simp [DMFormula.leafSize])
        (by simpa only [DMFormula.leafSize, DMFormula.leafSize_dual] using hq)

private theorem E2_le_of_le_one_fifth {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {φ : DMFormula n} (hφ : φ.NoConst) :
    E2 p φ ≤ 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.logb 2 (1 / qParam p) *
      Real.sqrt (Real.logb 2 (1 / qParam p)) := by
  have hp1 : p < 1 := by linarith
  have hq_pos : 0 < qParam p := div_pos (by linarith) (by linarith)
  have hq_half : qParam p ≤ 1 / 2 := by
    unfold qParam
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hinv_ge2 : 2 ≤ 1 / qParam p := by rw [le_div_iff₀ hq_pos]; linarith
  have hM1 : 1 ≤ Real.logb 2 (1 / qParam p) := one_le_logb_two hinv_ge2
  by_cases hq : 2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) ≤ 1
  · have hA := E2_le_small_q hp0 hp1 hφ hq
    rcases eq_or_lt_of_le hφ.leafSize_pos with h1 | hgt1
    · rw [← h1] at hA
      simp only [Nat.cast_one, Real.logb_one, Real.sqrt_zero, mul_zero] at hA
      have hrhs : 0 ≤ 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.logb 2 (1 / qParam p) *
          Real.sqrt (Real.logb 2 (1 / qParam p)) := by positivity
      exact hA.trans hrhs
    · have hlog1 : 1 ≤ Real.logb 2 (φ.leafSize : ℝ) := one_le_logb_two (by exact_mod_cast hgt1)
      have hL_pos : (0 : ℝ) < (φ.leafSize : ℝ) := by exact_mod_cast hφ.leafSize_pos
      have hsq : 4 * (qParam p) ^ 2 * ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) ≤ 1 := by
        have hnn : 0 ≤ 2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) :=
          mul_nonneg (mul_nonneg zero_le_two hq_pos.le) (Real.sqrt_nonneg _)
        have h1 : (2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) *
            Real.logb 2 (φ.leafSize : ℝ))) ^ 2 ≤ 1 := by nlinarith [hnn, hq]
        have h2 : (2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) *
              Real.logb 2 (φ.leafSize : ℝ))) ^ 2 =
            4 * (qParam p) ^ 2 * ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hL_pos.le (by linarith))]; ring
        linarith
      have hL_le : (φ.leafSize : ℝ) ≤ (1 / qParam p) ^ 2 := by
        have h1 : 4 * (qParam p) ^ 2 * (φ.leafSize : ℝ) ≤ 1 := by
          nlinarith [sq_nonneg (qParam p), hlog1, hsq]
        rw [div_pow, one_pow, le_div_iff₀ (sq_pos_of_pos hq_pos)]
        nlinarith [sq_nonneg (qParam p)]
      have hlog_le_2M : Real.logb 2 (φ.leafSize : ℝ) ≤ 2 * Real.logb 2 (1 / qParam p) := by
        calc
          Real.logb 2 (φ.leafSize : ℝ)
              ≤ Real.logb 2 ((1 / qParam p) ^ 2) :=
                Real.logb_le_logb_of_le one_lt_two hL_pos hL_le
          _ = 2 * Real.logb 2 (1 / qParam p) := by
                rw [pow_two, Real.logb_mul (one_div_ne_zero hq_pos.ne')
                  (one_div_ne_zero hq_pos.ne')]
                ring
      have hsqrt_le : Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)) ≤
          2 * Real.sqrt (Real.logb 2 (1 / qParam p)) := by
        have hsq' : Real.logb 2 (φ.leafSize : ℝ) ≤
            (2 * Real.sqrt (Real.logb 2 (1 / qParam p))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          linarith
        exact Real.sqrt_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg (Real.logb 2 (1 / qParam p))],
          hsq'⟩
      have hm := mul_le_mul hlog_le_2M hsqrt_le (Real.sqrt_nonneg _) (by linarith)
      have hm2 : 60 * (qParam p) ^ 2 * (φ.leafSize : ℝ) *
            (Real.logb 2 (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ))) ≤
          60 * (qParam p) ^ 2 * (φ.leafSize : ℝ) *
            (2 * Real.logb 2 (1 / qParam p) * (2 * Real.sqrt (Real.logb 2 (1 / qParam p)))) :=
        mul_le_mul_of_nonneg_left hm
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (qParam p))) hL_pos.le)
      have hm_nn : 0 ≤ (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.logb 2 (1 / qParam p) *
          Real.sqrt (Real.logb 2 (1 / qParam p)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hL_pos.le) (by linarith))
          (Real.sqrt_nonneg _)
      linarith [hA, hm2, hm_nn]
  · push Not at hq
    have hB := E2_le_large_q hp0 hp15 hφ hq
    linarith

/-- **Håstad (1998) Theorem 7.1 (regime `0 < p ≤ 1 / 5`):**
For every De Morgan formula `f` of leaf size `L(f)` and `0 < p ≤ 1 / 5`,
`E_{ρ ~ R_p}[L(f|_ρ)] ≤ 3750 * p² * L(f) * (log₂(1 / p))^(3/2) + 2 * p * √(L(f))`. -/
theorem expected_formulaSize_restrict_le_of_le_one_fifth {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    (f : Formula signature n) :
    rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ)) ≤
      3750 * p ^ 2 * (f.leafSize : ℝ) * Real.logb 2 (1 / p) *
        Real.sqrt (Real.logb 2 (1 / p)) +
      2 * p * Real.sqrt (f.leafSize : ℝ) := by
  have hp1 : p ≤ 1 := by linarith
  have hp1lt : p < 1 := by linarith
  let φ := DMFormula.ofFormula f
  have hφ_eval : ∀ x, φ.eval x = f.eval interpretation x := DMFormula.eval_ofFormula f
  have hφ_le : φ.leafSize ≤ f.leafSize := DMFormula.leafSize_ofFormula_le f
  have hdet : ∀ ρ : PartialAssignment (Fin n),
      (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ) ≤
        ((simplifyRestrict ρ φ).leafSize : ℝ) := fun ρ => by
    exact_mod_cast formulaSize_comp_fill_le_simplifyRestrict hφ_eval ρ
  have hexp_le : rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ)) ≤
      E2 p φ + rpProb p (Cset φ Finset.univ) := by
    rw [← rpExpect_leafSize_eq_E2_add_Cset]
    exact rpExpect_mono hp0.le hp1 hdet
  rcases DMFormula.isConstOrNoConst_ofFormula f with ⟨b, hb⟩ | hnc
  · have hc0 : ∀ ρ : PartialAssignment (Fin n), simplifyRestrict ρ φ = .const b := fun ρ => by
      dsimp only [φ]; rw [hb, simplifyRestrict_const]
    have hE2_0 : E2 p φ = 0 := by unfold E2 rpExpect; simp [excessSize, hc0]
    have hC_0 : rpProb p (Cset φ Finset.univ) = 0 := by
      have hce : Cset φ Finset.univ = ∅ := by ext ρ; simp [Cset, hc0]
      simp [hce, rpProb]
    have hrhs_nn : 0 ≤ 3750 * p ^ 2 * (f.leafSize : ℝ) * Real.logb 2 (1 / p) *
        Real.sqrt (Real.logb 2 (1 / p)) + 2 * p * Real.sqrt (f.leafSize : ℝ) := by
      have h1p : 1 ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
      exact add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (Nat.cast_nonneg _)) (logb_two_nonneg h1p)) (Real.sqrt_nonneg _))
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    linarith
  · have hq_le : qParam p ≤ (5 / 2 : ℝ) * p := by
      unfold qParam
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hp0, hp15]
    have hq_ge : 2 * p ≤ qParam p := by
      unfold qParam
      rw [le_div_iff₀ (by linarith)]
      nlinarith [hp0]
    have hq_pos : 0 < qParam p := by linarith
    have hinv_le : 1 / qParam p ≤ 1 / p :=
      one_div_le_one_div_of_le hp0 (by linarith)
    have hinv_ge2 : 2 ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
    have hinv_q_ge2 : 2 ≤ 1 / qParam p := by
      have hq_half : qParam p ≤ 1 / 2 := by linarith
      rw [le_div_iff₀ hq_pos]; linarith
    have hlog_le : Real.logb 2 (1 / qParam p) ≤ Real.logb 2 (1 / p) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) hinv_le
    have hlog_q_0 : 0 ≤ Real.logb 2 (1 / qParam p) := logb_two_nonneg (by linarith)
    have hE2 := E2_le_of_le_one_fifth hp0 hp15 hnc
    have hC : rpProb p (Cset φ Finset.univ) ≤ qParam p * Real.sqrt (φ.leafSize : ℝ) / 2 := by
      have h1 := rpCondProb_leafSize_eq_one_le_half hp0.le hp1lt hnc isFilter_univ
      rwa [rpCondProb_univ] at h1
    have hL_le_r : (φ.leafSize : ℝ) ≤ (f.leafSize : ℝ) := by exact_mod_cast hφ_le
    have hq_sq_le : (qParam p) ^ 2 ≤ (25 / 4 : ℝ) * p ^ 2 := by
      nlinarith [hq_le, hq_pos, hp0]
    have hterm1 : 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.logb 2 (1 / qParam p) *
          Real.sqrt (Real.logb 2 (1 / qParam p)) ≤
        3750 * p ^ 2 * (f.leafSize : ℝ) * Real.logb 2 (1 / p) * Real.sqrt
          (Real.logb 2 (1 / p)) := by
      have hm1 : 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) ≤ 3750 * p ^ 2 * (f.leafSize : ℝ) := by
        have := mul_le_mul hq_sq_le hL_le_r (Nat.cast_nonneg _) (by positivity)
        linarith
      have hm2 : Real.logb 2 (1 / qParam p) * Real.sqrt (Real.logb 2 (1 / qParam p)) ≤
          Real.logb 2 (1 / p) * Real.sqrt (Real.logb 2 (1 / p)) :=
        mul_le_mul hlog_le (Real.sqrt_le_sqrt hlog_le) (Real.sqrt_nonneg _)
          (logb_two_nonneg (by linarith))
      have hm := mul_le_mul hm1 hm2
        (mul_nonneg hlog_q_0 (Real.sqrt_nonneg _)) (by positivity)
      linarith
    have hterm2 : qParam p * Real.sqrt (φ.leafSize : ℝ) / 2 ≤ 2 * p * Real.sqrt
      (f.leafSize : ℝ) := by
      have hs : Real.sqrt (φ.leafSize : ℝ) ≤ Real.sqrt (f.leafSize : ℝ) :=
        Real.sqrt_le_sqrt hL_le_r
      have hm := mul_le_mul hq_le hs (Real.sqrt_nonneg _) (by positivity)
      linarith [hm, mul_nonneg hp0.le (Real.sqrt_nonneg (f.leafSize : ℝ))]
    linarith

/-- **Håstad (1998) Theorem 7.1 (general `0 < p ≤ 1`):**
`E_{ρ ~ R_p}[L(f|_ρ)] ≤ 12000 * p² * L(f) *
  (log₂(max 2 (min (1 / p) L(f))))^(3/2) + 2 * p * √(L(f))`. -/
theorem expected_formulaSize_restrict_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (f : Formula signature n) :
    rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ)) ≤
      12000 * p ^ 2 * (f.leafSize : ℝ) *
        Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) *
        Real.sqrt (Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ)))) +
      2 * p * Real.sqrt (f.leafSize : ℝ) := by
  let M_gen := Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ)))
  have hM_ge1 : 1 ≤ M_gen := one_le_logb_two (le_max_left 2 _)
  have hsM_ge1 : 1 ≤ Real.sqrt M_gen := by simpa using Real.sqrt_le_sqrt hM_ge1
  by_cases hp15 : p ≤ 1 / 5
  · let φ := DMFormula.ofFormula f
    have hφ_eval : ∀ x, φ.eval x = f.eval interpretation x := DMFormula.eval_ofFormula f
    have hφ_le : φ.leafSize ≤ f.leafSize := DMFormula.leafSize_ofFormula_le f
    have hdet : ∀ ρ : PartialAssignment (Fin n),
        (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ) ≤
          ((simplifyRestrict ρ φ).leafSize : ℝ) := fun ρ => by
      exact_mod_cast formulaSize_comp_fill_le_simplifyRestrict hφ_eval ρ
    have hexp_le : rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ)) ≤
        E2 p φ + rpProb p (Cset φ Finset.univ) := by
      rw [← rpExpect_leafSize_eq_E2_add_Cset]
      exact rpExpect_mono hp0.le hp1 hdet
    rcases DMFormula.isConstOrNoConst_ofFormula f with ⟨b, hb⟩ | hnc
    · have hc0 : ∀ ρ : PartialAssignment (Fin n), simplifyRestrict ρ φ = .const b := fun ρ => by
        dsimp only [φ]; rw [hb, simplifyRestrict_const]
      have hE2_0 : E2 p φ = 0 := by unfold E2 rpExpect; simp [excessSize, hc0]
      have hC_0 : rpProb p (Cset φ Finset.univ) = 0 := by
        have hce : Cset φ Finset.univ = ∅ := by ext ρ; simp [Cset, hc0]
        simp [hce, rpProb]
      have hrhs_nn : 0 ≤ 12000 * p ^ 2 * (f.leafSize : ℝ) * M_gen * Real.sqrt M_gen +
          2 * p * Real.sqrt (f.leafSize : ℝ) := by positivity
      linarith
    · have hp1lt : p < 1 := by linarith
      have hq_le : qParam p ≤ (5 / 2 : ℝ) * p := by
        unfold qParam; rw [div_le_iff₀ (by linarith)]; nlinarith [hp0, hp15]
      have hq_ge : 2 * p ≤ qParam p := by
        unfold qParam; rw [le_div_iff₀ (by linarith)]; nlinarith [hp0]
      have hq_pos : 0 < qParam p := by linarith
      have hC : rpProb p (Cset φ Finset.univ) ≤ 2 * p * Real.sqrt (f.leafSize : ℝ) := by
        have h1 := rpCondProb_leafSize_eq_one_le_half hp0.le hp1lt hnc isFilter_univ
        rw [rpCondProb_univ] at h1
        have hs : Real.sqrt (φ.leafSize : ℝ) ≤ Real.sqrt (f.leafSize : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hφ_le)
        have hm := mul_le_mul hq_le hs (Real.sqrt_nonneg _) (by positivity)
        linarith [h1, hm, mul_nonneg hp0.le (Real.sqrt_nonneg (f.leafSize : ℝ))]
      have hE2_le : E2 p φ ≤ 12000 * p ^ 2 * (f.leafSize : ℝ) * M_gen * Real.sqrt M_gen := by
        have hL_le_r : (φ.leafSize : ℝ) ≤ (f.leafSize : ℝ) := by exact_mod_cast hφ_le
        have hq_sq_le : (qParam p) ^ 2 ≤ (25 / 4 : ℝ) * p ^ 2 := by nlinarith [hq_le, hq_pos, hp0]
        by_cases hLf : (f.leafSize : ℝ) ≤ 1 / p
        · have hmax_eq : max 2 (min (1 / p) (f.leafSize : ℝ)) = max 2 (f.leafSize : ℝ) := by
            rw [min_eq_right hLf]
          rcases Nat.lt_or_ge φ.leafSize 2 with _hlt2 | _hge2
          · have h0 : E2 p φ = 0 := by
              unfold E2 rpExpect excessSize
              refine Finset.sum_eq_zero fun ρ _ => ?_
              have hle := leafSize_simplifyRestrict_le ρ φ
              have : ¬ (2 ≤ (simplifyRestrict ρ φ).leafSize) := by omega
              simp [this]
            rw [h0]
            positivity
          · have hq_lt_or_le := le_or_gt
              (2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ))) 1
            rcases hq_lt_or_le with hsm | hlg
            · have hA := E2_le_small_q hp0 hp1lt hnc hsm
              have hlog_le_M : Real.logb 2 (φ.leafSize : ℝ) ≤ M_gen := by
                refine Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hnc.leafSize_pos) ?_
                rw [hmax_eq]
                exact hL_le_r.trans (le_max_right _ _)
              have hlog0 : 0 ≤ Real.logb 2 (φ.leafSize : ℝ) :=
                logb_two_nonneg (by exact_mod_cast hnc.leafSize_pos)
              have hm1 : 60 * (qParam p) ^ 2 * (φ.leafSize : ℝ) ≤
                  375 * p ^ 2 * (f.leafSize : ℝ) := by
                have := mul_le_mul hq_sq_le hL_le_r (Nat.cast_nonneg _) (by positivity)
                linarith
              have hm2 : Real.logb 2 (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)) ≤
                  M_gen * Real.sqrt M_gen :=
                mul_le_mul hlog_le_M (Real.sqrt_le_sqrt hlog_le_M) (Real.sqrt_nonneg _)
                  (by linarith)
              have hm := mul_le_mul hm1 hm2 (mul_nonneg hlog0 (Real.sqrt_nonneg _))
                (by positivity)
              rw [← mul_assoc] at hm
              have hmm : 0 ≤ p ^ 2 * (f.leafSize : ℝ) * M_gen * Real.sqrt M_gen := by positivity
              linarith [hA, hm, hmm]
            · have hB := E2_le_large_q hp0 hp15 hnc hlg
              have hphi_pos : (0 : ℝ) < (φ.leafSize : ℝ) := by exact_mod_cast hnc.leafSize_pos
              have hlog_self : Real.logb 2 (φ.leafSize : ℝ) ≤ (φ.leafSize : ℝ) := by
                have hexp : (φ.leafSize : ℝ) ≤ (2 : ℝ) ^ φ.leafSize := by
                  exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self)
                rw [Real.logb_le_iff_le_rpow one_lt_two hphi_pos]
                simpa using hexp
              have hq_sq : 1 < 4 * (qParam p) ^ 2 * ((φ.leafSize : ℝ) *
                  Real.logb 2 (φ.leafSize : ℝ)) := by
                have hm := mul_lt_mul' (le_refl (1 : ℝ)) hlg zero_le_one (by linarith)
                have hrw : (2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) *
                      Real.logb 2 (φ.leafSize : ℝ))) ^ 2 =
                    4 * (qParam p) ^ 2 * ((φ.leafSize : ℝ) *
                      Real.logb 2 (φ.leafSize : ℝ)) := by
                  rw [mul_pow, Real.sq_sqrt (mul_nonneg hphi_pos.le
                    (logb_two_nonneg (by exact_mod_cast hnc.leafSize_pos)))]
                  ring
                nlinarith
              have hinvq_sq : (1 / qParam p) ^ 2 < 4 * (φ.leafSize : ℝ) ^ 2 := by
                rw [div_pow, one_pow, div_lt_iff₀ (sq_pos_of_pos hq_pos)]
                have h1 : (φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ) ≤
                    (φ.leafSize : ℝ) ^ 2 := by
                  nlinarith [hphi_pos, hlog_self]
                nlinarith [sq_nonneg (qParam p), hq_sq, h1]
              have hinvq_lt : 1 / qParam p < 2 * (φ.leafSize : ℝ) := by
                nlinarith [hq_pos, hphi_pos, hinvq_sq]
              have hlogq_le_2M : Real.logb 2 (1 / qParam p) ≤ 2 * M_gen := by
                calc
                  Real.logb 2 (1 / qParam p)
                      ≤ Real.logb 2 (2 * (φ.leafSize : ℝ)) :=
                        Real.logb_le_logb_of_le one_lt_two (by positivity) hinvq_lt.le
                  _ = 1 + Real.logb 2 (φ.leafSize : ℝ) := by
                        rw [Real.logb_mul two_ne_zero hphi_pos.ne',
                          Real.logb_self_eq_one one_lt_two]
                  _ ≤ M_gen + M_gen := by
                        have hm1 : Real.logb 2 (φ.leafSize : ℝ) ≤ M_gen := by
                          refine Real.logb_le_logb_of_le one_lt_two hphi_pos ?_
                          rw [hmax_eq]
                          exact hL_le_r.trans (le_max_right _ _)
                        linarith [hM_ge1, hm1]
                  _ = 2 * M_gen := by ring
              have hsqrtq_le : Real.sqrt (Real.logb 2 (1 / qParam p)) ≤
                  (3 / 2 : ℝ) * Real.sqrt M_gen := by
                have hsq' : Real.logb 2 (1 / qParam p) ≤ ((3 / 2 : ℝ) * Real.sqrt M_gen) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (by linarith)]
                  linarith [hlogq_le_2M, hM_ge1]
                exact Real.sqrt_le_iff.mpr ⟨by linarith [hsM_ge1], hsq'⟩
              have hm1 : 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) ≤
                  3750 * p ^ 2 * (f.leafSize : ℝ) := by
                have := mul_le_mul hq_sq_le hL_le_r (Nat.cast_nonneg _) (by positivity)
                linarith
              have hm2 : Real.logb 2 (1 / qParam p) * Real.sqrt (Real.logb 2 (1 / qParam p)) ≤
                  3 * M_gen * Real.sqrt M_gen := by
                have := mul_le_mul hlogq_le_2M hsqrtq_le (Real.sqrt_nonneg _) (by linarith)
                linarith
              have hm := mul_le_mul hm1 hm2
                (mul_nonneg (logb_two_nonneg (by rw [le_div_iff₀ hq_pos]; linarith))
                  (Real.sqrt_nonneg _)) (by positivity)
              rw [← mul_assoc] at hm
              have hmm : 0 ≤ p ^ 2 * (f.leafSize : ℝ) * M_gen * Real.sqrt M_gen := by positivity
              linarith [hB, hm, hmm]
        · have hLf_gt : 1 / p < (f.leafSize : ℝ) := lt_of_not_ge hLf
          have h1p_ge5 : 5 ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
          have hmax_eq : max 2 (min (1 / p) (f.leafSize : ℝ)) = 1 / p := by
            rw [min_eq_left hLf_gt.le, max_eq_right (by linarith)]
          have h5 := E2_le_of_le_one_fifth hp0 hp15 hnc
          have hinv_le : 1 / qParam p ≤ 1 / p := one_div_le_one_div_of_le hp0 (by linarith)
          have hlog_le : Real.logb 2 (1 / qParam p) ≤ M_gen := by
            dsimp only [M_gen]
            rw [hmax_eq]
            exact Real.logb_le_logb_of_le one_lt_two (by positivity) hinv_le
          have hm1 : 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) ≤
              3750 * p ^ 2 * (f.leafSize : ℝ) := by
            have := mul_le_mul hq_sq_le hL_le_r (Nat.cast_nonneg _) (by positivity)
            linarith
          have hinv_q2 : 2 ≤ 1 / qParam p := by rw [le_div_iff₀ hq_pos]; linarith
          have hm2 : Real.logb 2 (1 / qParam p) * Real.sqrt (Real.logb 2 (1 / qParam p)) ≤
              M_gen * Real.sqrt M_gen :=
            mul_le_mul hlog_le (Real.sqrt_le_sqrt hlog_le) (Real.sqrt_nonneg _)
              (logb_two_nonneg (by linarith))
          have hm := mul_le_mul hm1 hm2
            (mul_nonneg (logb_two_nonneg (by linarith)) (Real.sqrt_nonneg _)) (by positivity)
          have h3750_12000 : 3750 * p ^ 2 * (f.leafSize : ℝ) * M_gen * Real.sqrt M_gen ≤
              12000 * p ^ 2 * (f.leafSize : ℝ) * M_gen * Real.sqrt M_gen := by
            nlinarith [mul_nonneg (mul_nonneg (sq_nonneg p) (Nat.cast_nonneg (α := ℝ) f.leafSize))
              (mul_nonneg (by linarith : 0 ≤ M_gen) (Real.sqrt_nonneg M_gen))]
          linarith [h5, hm, h3750_12000]
      linarith
  · have hp_gt : 1 / 5 < p := lt_of_not_ge hp15
    have hdet_triv : ∀ ρ : PartialAssignment (Fin n),
        (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ) ≤ (f.leafSize : ℝ) := fun ρ => by
      have h1 : formulaSize (f.eval interpretation ∘ ρ.fill) ≤
          (simplifyRestrict ρ (DMFormula.ofFormula f)).leafSize :=
        formulaSize_comp_fill_le_simplifyRestrict (DMFormula.eval_ofFormula f) ρ
      have h2 := (leafSize_simplifyRestrict_le ρ (DMFormula.ofFormula f)).trans
        (DMFormula.leafSize_ofFormula_le f)
      exact_mod_cast h1.trans h2
    have hexp_le : rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ)) ≤
        (f.leafSize : ℝ) := by
      calc
        rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ))
            ≤ rpExpect p (fun _ => (f.leafSize : ℝ)) := rpExpect_mono hp0.le hp1 hdet_triv
        _ = (f.leafSize : ℝ) := rpExpect_const p _
    have hbig : (f.leafSize : ℝ) ≤ 12000 * p ^ 2 * (f.leafSize : ℝ) * M_gen * Real.sqrt M_gen := by
      have hp2 : (1 / 25 : ℝ) ≤ p ^ 2 := by nlinarith [hp_gt]
      have hL0 : 0 ≤ (f.leafSize : ℝ) := Nat.cast_nonneg _
      have hMM : 1 ≤ M_gen * Real.sqrt M_gen := by nlinarith [hM_ge1, hsM_ge1]
      nlinarith [mul_nonneg (sq_nonneg p) hL0, hL0, hp2, hMM]
    linarith [hexp_le, hbig, mul_nonneg (by positivity : 0 ≤ 2 *
        p) (Real.sqrt_nonneg (f.leafSize : ℝ))]

end MainShrinkage

end Cslib.Circuits.Formula.Hastad
