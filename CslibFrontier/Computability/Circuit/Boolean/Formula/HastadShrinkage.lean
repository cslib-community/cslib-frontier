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
restrictions `R_p` [Hastad1998, Theorem 7.1, author's PDF p. 9]. The proof develops the
size-tail and excess-size estimates in Lemmas 6.1 and 7.2–7.4.

## Main definitions

- `Cslib.Circuits.Formula.Hastad.sizeGe`: the event `{ρ | s ≤ L(φ|_ρ)}` of restrictions
  leaving at least `s` leaves in a simplified De Morgan formula.

## Main results

- `Cslib.Circuits.Formula.Hastad.rpCondProb_sizeGe_two_le`: a size-tail estimate from
  [Hastad1998, Lemma 6.1, author's PDF p. 7] bounding
  `Pr[L(φ|_ρ) ≥ 2 | Δ] ≤ q² L √(log₂ L)` under any filter `Δ` when `2 q √(L log₂ L) ≤ 1`.
- `Cslib.Circuits.Formula.Hastad.expected_formulaSize_restrict_le`: Håstad (1998) Theorem 7.1
  bounding `E_{ρ ~ R_p}[L(f|_ρ)] ≤ 12000 p² L (log₂ max 2 (min (1/p) L))^(3/2) + 2 p √L`
  for all `0 < p ≤ 1`.

## Implementation notes

- All formula shrinkage inductions operate on the binary `DMFormula` representation (`const`,
  `lit`, `and`, `or`) introduced in `Simplification.lean`, and transfer back to `Formula` at
  the top level via `DMFormula.ofFormula` and `formulaSize_comp_fill_le_simplifyRestrict`.
- In Lemma 7.3 (`rpProb_case3_le`), the case-split threshold is tightened to Håstad's exact
  constant `20` [Hastad1998, Lemma 7.3, author's PDF p. 11], yielding `41 = 2 * 20 + 1`
  in `E2_and_le_small_q_left`.
- The small- and large-`q` branches use constants `60` and `600`, respectively, in place of
  `30` and `200` in [Hastad1998, Lemma 7.2, author's PDF p. 9]. The final theorem gives
  explicit constants `12000` and `2` for the two terms in the source's big-O bound.

## References

- [Hastad1998] J. Håstad, *The shrinkage exponent of De Morgan formulas is 2*,
  SIAM J. Comput. 27(1), 48–64 (1998).
-/

public section

namespace Cslib.Circuits.Formula.Hastad

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Finset Function

section ExpectationsAndEvents

variable {n : ℕ}

/-- Restrictions leaving at least `s` leaves in `φ|_ρ`. -/
@[expose] def sizeGe (φ : DMFormula n) (s : ℕ) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ => s ≤ (simplifyRestrict ρ φ).leafSize

/-- Restrictions making `φ|_ρ` equal a single literal `(i, neg)`. -/
private def isLitSet (φ : DMFormula n) (i : Fin n) (neg : Bool) :
    Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ => simplifyRestrict ρ φ = .lit i neg

/-- `L₂(φ|_ρ)`: equals `L(φ|_ρ)` when `L(φ|_ρ) ≥ 2` and `0` otherwise. -/
private noncomputable def excessSize (φ : DMFormula n) (ρ : PartialAssignment (Fin n)) : ℝ :=
  if 2 ≤ (simplifyRestrict ρ φ).leafSize then ((simplifyRestrict ρ φ).leafSize : ℝ) else 0

/-- `E[L₂(φ|_ρ)]` under `R_p`. -/
private noncomputable def E2 (p : ℝ) (φ : DMFormula n) : ℝ :=
  rpExpect p (excessSize φ)

private theorem excessSize_nonneg (φ : DMFormula n) (ρ : PartialAssignment (Fin n)) :
    0 ≤ excessSize φ ρ := by
  unfold excessSize
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

@[local simp] private theorem excessSize_dual (φ : DMFormula n) (ρ : PartialAssignment (Fin n)) :
    excessSize φ.dual ρ = excessSize φ ρ := by
  simp [excessSize, simplifyRestrict_dual, DMFormula.leafSize_dual]

@[local simp] private theorem E2_dual (p : ℝ) (φ : DMFormula n) : E2 p φ.dual = E2 p φ := by
  unfold E2 rpExpect
  simp

@[local simp] private theorem sizeGe_dual (φ : DMFormula n) (s : ℕ) :
    sizeGe φ.dual s = sizeGe φ s := by
  ext ρ
  simp [sizeGe, simplifyRestrict_dual, DMFormula.leafSize_dual]

private theorem sizeGe_and_comm (φ₁ φ₂ : DMFormula n) (s : ℕ) :
    sizeGe (φ₁.and φ₂) s = sizeGe (φ₂.and φ₁) s := by
  ext ρ
  simp only [sizeGe, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [(simplifyRestrict_and_comm_leafSize ρ φ₁ φ₂).1]

private theorem E2_and_comm (p : ℝ) (φ₁ φ₂ : DMFormula n) :
    E2 p (φ₁.and φ₂) = E2 p (φ₂.and φ₁) := by
  unfold E2 rpExpect excessSize
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [(simplifyRestrict_and_comm_leafSize ρ φ₁ φ₂).1]

private theorem excessSize_lit (i : Fin n) (neg : Bool) (ρ : PartialAssignment (Fin n)) :
    excessSize (.lit i neg) ρ = 0 := by
  have hle : (simplifyRestrict ρ (.lit i neg)).leafSize ≤ 1 := by
    rw [simplifyRestrict_lit]
    cases ρ i <;> simp
  unfold excessSize
  split_ifs with h
  · omega
  · rfl

private theorem E2_lit {p : ℝ} (i : Fin n) (neg : Bool) : E2 p (.lit i neg) = 0 := by
  unfold E2 rpExpect
  simp [excessSize_lit]

private theorem leafSize_eq_excessSize_add_cset (φ : DMFormula n)
    (ρ : PartialAssignment (Fin n)) :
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

private theorem rpExpect_leafSize_eq_E2_add_Cset (p : ℝ) (φ : DMFormula n) :
    rpExpect p (fun ρ => ((simplifyRestrict ρ φ).leafSize : ℝ)) =
      E2 p φ + rpProb p (Cset φ Finset.univ) := by
  have hfn : (fun ρ => ((simplifyRestrict ρ φ).leafSize : ℝ)) =
      fun ρ => excessSize φ ρ + (if ρ ∈ Cset φ Finset.univ then 1 else 0) :=
    funext (leafSize_eq_excessSize_add_cset φ)
  rw [hfn, rpExpect_add, rpExpect_indicator]
  rfl

private theorem isFilter_isLitSet_liftFilter {Δ : Finset (PartialAssignment (Fin n))}
    (hΔ : IsFilter Δ) (φ : DMFormula n) (i : Fin n) (neg : Bool) :
    IsFilter (liftFilter (Δ ∩ isLitSet φ i neg) i) := by
  have heq : Δ ∩ isLitSet φ i neg = Δ.filter fun ρ => simplifyRestrict ρ φ = .lit i neg := by
    ext ρ
    simp [isLitSet]
  rw [heq]
  exact isFilter_liftFilter_eq_lit hΔ φ i neg

private theorem simplifyRestrict_single_neg_simplifyRestrict {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {i : Fin n} {neg : Bool}
    (h1 : simplifyRestrict ρ φ₁ = .lit i neg) :
    simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂) =
      simplifyRestrict ρ (simplifyRestrict (single i (!neg)) φ₂) := by
  have hfree : ρ i = none := eq_none_of_simplifyRestrict_eq_lit h1
  have hcomp : Compatible ρ (single i (!neg)) := (compatible_single_of_eq_none hfree).symm
  rw [simplifyRestrict_simplifyRestrict hcomp φ₂,
    simplifyRestrict_simplifyRestrict hcomp.symm φ₂, hcomp.union_comm]

private theorem one_le_logb_two {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
  simpa using hx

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
    rw [rpCondProb_Cset_univ]
    exact rpCondProb_leafSize_eq_one_le_half hp0 hp1 hφ hΔ
  have hs2_half :
      (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)) ≤
        qParam p * Real.sqrt (φ.leafSize : ℝ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hq
      (mul_nonneg (qParam_nonneg hp0 hp1) (Real.sqrt_nonneg (φ.leafSize : ℝ)))
    have hrw : qParam p * Real.sqrt (φ.leafSize : ℝ) *
        (2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ))) =
        2 * ((qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ))) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      calc
        qParam p * Real.sqrt (φ.leafSize : ℝ) *
            (2 * qParam p *
              (Real.sqrt (φ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ.leafSize : ℝ))))
            = 2 * ((qParam p) ^ 2 * (Real.sqrt (φ.leafSize : ℝ) * Real.sqrt (φ.leafSize : ℝ)) *
                Real.sqrt (Real.logb 2 (φ.leafSize : ℝ))) := by ring
        _ = 2 * ((qParam p) ^ 2 * (φ.leafSize : ℝ) *
              Real.sqrt (Real.logb 2 (φ.leafSize : ℝ))) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    linarith
  linarith

private theorem sqrt_log_step_bound_ge_two {L₁ L₂ : ℕ} (h1 : 2 ≤ L₁) (h2 : 2 ≤ L₂) (h12 : L₁ ≤ L₂) :
    Real.sqrt (Real.logb 2 (L₁ : ℝ)) + 1 / (4 * Real.sqrt (Real.logb 2 (L₂ : ℝ))) ≤
      Real.sqrt (Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ))) := by
  have hlog2 : 1 ≤ Real.logb 2 (L₂ : ℝ) := one_le_logb_two (by exact_mod_cast h2)
  have h1_le_log1 : 1 ≤ Real.logb 2 (L₁ : ℝ) := one_le_logb_two (by exact_mod_cast h1)
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by positivity
  have hL2_pos : (0 : ℝ) < (L₂ : ℝ) := by positivity
  have h2L1_le : 2 * (L₁ : ℝ) ≤ (L₁ : ℝ) + (L₂ : ℝ) := by
    have : (L₁ : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast h12
    linarith
  have hsum_le_2L2 : (L₁ : ℝ) + (L₂ : ℝ) ≤ 2 * (L₂ : ℝ) := by
    have : (L₁ : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast h12
    linarith
  have hlog_lower : Real.logb 2 (L₁ : ℝ) + 1 ≤ Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ)) := calc
    Real.logb 2 (L₁ : ℝ) + 1
        = Real.logb 2 (2 * (L₁ : ℝ)) := by
          rw [Real.logb_mul two_ne_zero hL1_pos.ne', Real.logb_self_eq_one one_lt_two]; ring
    _ ≤ Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ)) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) h2L1_le
  have hlog_upper : Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ)) ≤ 4 * Real.logb 2 (L₂ : ℝ) := calc
    Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ))
        ≤ Real.logb 2 (2 * (L₂ : ℝ)) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) hsum_le_2L2
    _ = 1 + Real.logb 2 (L₂ : ℝ) := by
          rw [Real.logb_mul two_ne_zero hL2_pos.ne', Real.logb_self_eq_one one_lt_two]
    _ ≤ 4 * Real.logb 2 (L₂ : ℝ) := by linarith
  set u := Real.sqrt (Real.logb 2 (L₁ : ℝ))
  set v := Real.sqrt (Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ)))
  set w := Real.sqrt (Real.logb 2 (L₂ : ℝ))
  have hv1 : 1 ≤ v := by simpa [v] using Real.sqrt_le_sqrt (show 1 ≤ Real.logb 2 _ by linarith)
  have huv : u ^ 2 + 1 ≤ v ^ 2 := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    exact hlog_lower
  have hv_le_2w : v ≤ 2 * w := by
    have hsq : Real.logb 2 ((L₁ : ℝ) + (L₂ : ℝ)) ≤ (2 * w) ^ 2 := by
      have hwsq : w ^ 2 = Real.logb 2 (L₂ : ℝ) := Real.sq_sqrt (by linarith)
      nlinarith [hwsq, hlog_upper]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hvu : 1 ≤ (v - u) * (2 * v) := by
    nlinarith [Real.sqrt_nonneg (Real.logb 2 (L₁ : ℝ)), hv1, huv]
  have h1_step : 1 / (2 * v) ≤ v - u := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2_step : 1 / (4 * w) ≤ 1 / (2 * v) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

private theorem sqrt_log_step_bound {L₁ L₂ : ℕ} (h1 : 1 ≤ L₁) (h2 : 2 ≤ L₂) (h12 : L₁ ≤ L₂) :
    Real.sqrt (Real.logb 2 (L₁ : ℝ)) + 1 / (4 * Real.sqrt (Real.logb 2 (L₂ : ℝ))) ≤
      Real.sqrt (Real.logb 2 ((L₁ + L₂ : ℕ) : ℝ)) := by
  have hLsum : (L₁ + L₂ : ℝ) = ((L₁ + L₂ : ℕ) : ℝ) := by norm_cast
  rw [← hLsum]
  rcases eq_or_lt_of_le h1 with rfl | h1lt
  · simp only [Nat.cast_one, Real.logb_one, Real.sqrt_zero, zero_add]
    have hlog2 : 1 ≤ Real.logb 2 (L₂ : ℝ) := one_le_logb_two (by exact_mod_cast h2)
    have hge2 : (2 : ℝ) ≤ 1 + (L₂ : ℝ) := by
      have : (2 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast h2
      linarith
    have hlog_sum : 1 ≤ Real.sqrt (Real.logb 2 (1 + (L₂ : ℝ))) := by
      simpa using Real.sqrt_le_sqrt (one_le_logb_two hge2)
    have hfour : 1 / (4 * Real.sqrt (Real.logb 2 (L₂ : ℝ))) ≤ 1 := by
      have hsqrt2 : 1 ≤ Real.sqrt (Real.logb 2 (L₂ : ℝ)) := by
        simpa using Real.sqrt_le_sqrt hlog2
      rw [div_le_one (by positivity)]
      linarith
    exact hfour.trans hlog_sum
  · exact sqrt_log_step_bound_ge_two h1lt h2 h12

private theorem qParam_sqrt_quad_le {q L₁ L₂ log₂ t : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hlog : 0 < log₂) (ht : 0 ≤ t) :
    (1 - t) * (q ^ 2 * L₂ * Real.sqrt log₂) + q ^ 2 * Real.sqrt (L₁ * L₂) * Real.sqrt t ≤
      q ^ 2 * L₂ * Real.sqrt log₂ + q ^ 2 * L₁ / (4 * Real.sqrt log₂) := by
  have hslog : 0 < Real.sqrt log₂ := Real.sqrt_pos.mpr hlog
  have hquad : 0 ≤ (2 * Real.sqrt (L₂ * Real.sqrt log₂) * Real.sqrt t -
      Real.sqrt L₁ / Real.sqrt (Real.sqrt log₂)) ^ 2 := sq_nonneg _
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
  have h1 : 4 * (L₂ * Real.sqrt log₂) * t + L₁ / Real.sqrt log₂ -
      4 * Real.sqrt (L₁ * L₂) * Real.sqrt t ≥ 0 := by linarith [hquad]
  have h2 : - t * (L₂ * Real.sqrt log₂) + Real.sqrt (L₁ * L₂) * Real.sqrt t ≤
      L₁ / (4 * Real.sqrt log₂) := by
    have hdiv : L₁ / Real.sqrt log₂ = 4 * (L₁ / (4 * Real.sqrt log₂)) := by ring
    linarith [h1, hdiv]
  have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg q)
  have hrhs : q ^ 2 * (L₁ / (4 * Real.sqrt log₂)) = q ^ 2 * L₁ / (4 * Real.sqrt log₂) := by ring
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
    mul_le_mul hMNr hlog (Real.logb_nonneg one_lt_two hM1) (by linarith)
  have hle : 2 * qParam p * Real.sqrt ((M : ℝ) * Real.logb 2 (M : ℝ)) ≤
      2 * qParam p * Real.sqrt ((N : ℝ) * Real.logb 2 (N : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod)
      (mul_nonneg zero_le_two (qParam_nonneg hp0 hp1))
  exact hle.trans hq

private theorem simplifyRestrict_and_lit_nonconst_pos {ρ : PartialAssignment (Fin n)}
    {ψ₁ ψ₂ : DMFormula n} {i : Fin n} {neg : Bool}
    (h1 : simplifyRestrict ρ ψ₁ = .lit i neg)
    (h2 : 2 ≤ (simplifyRestrict ρ (ψ₁.and ψ₂)).leafSize) :
    1 ≤ (simplifyRestrict (single i (!neg)) (simplifyRestrict ρ ψ₂)).leafSize := by
  by_contra hlt
  have h0 : (simplifyRestrict (single i (!neg)) (simplifyRestrict ρ ψ₂)).leafSize = 0 := by omega
  obtain ⟨c, hc_res⟩ := (isConstOrNoConst_simplifyRestrict (single i (!neg))
    (simplifyRestrict ρ ψ₂)).leafSize_eq_zero_iff.mp h0
  by_cases hc : ∃ b, simplifyRestrict ρ ψ₂ = .const b
  · obtain ⟨b, hb⟩ := hc
    rw [simplifyRestrict_and, h1, hb] at h2
    cases b <;> simp at h2
  · push Not at hc
    rw [simplifyRestrict_and_lit_nonconst h1 hc, hc_res] at h2
    cases c <;> simp at h2

private theorem rpCondProb_lit_inter_sizeGe_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} {Δ₀ : Finset (PartialAssignment (Fin n))} (hΔ₀ : IsFilter Δ₀)
    (i : Fin n) (neg : Bool)
    (hq2 : 2 * qParam p * Real.sqrt ((ψ₂.leafSize : ℝ) * Real.logb 2 (ψ₂.leafSize : ℝ)) ≤ 1)
    (ih : ∀ {χ : DMFormula n}, χ.NoConst → χ.leafSize ≤ ψ₂.leafSize →
      ∀ {Δ'' : Finset (PartialAssignment (Fin n))}, IsFilter Δ'' →
      2 * qParam p * Real.sqrt ((χ.leafSize : ℝ) * Real.logb 2 (χ.leafSize : ℝ)) ≤ 1 →
      rpCondProb p (sizeGe χ 2) Δ'' ≤
        (qParam p) ^ 2 * (χ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (χ.leafSize : ℝ))) :
    rpProb p ((Δ₀ ∩ isLitSet ψ₁ i neg) ∩ sizeGe (ψ₁.and ψ₂) 2) ≤
      rpProb p (Δ₀ ∩ isLitSet ψ₁ i neg) * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := by
  let χ := simplifyRestrict (single i (!neg)) ψ₂
  have hsub_ev : (Δ₀ ∩ isLitSet ψ₁ i neg) ∩ sizeGe (ψ₁.and ψ₂) 2 ⊆
      sizeGe χ 1 ∩ (Δ₀ ∩ isLitSet ψ₁ i neg) := by
    intro ρ hρ
    simp only [Finset.mem_inter, sizeGe, isLitSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hρ ⊢
    refine ⟨?_, hρ.1⟩
    rw [← simplifyRestrict_single_neg_simplifyRestrict hρ.1.2]
    exact simplifyRestrict_and_lit_nonconst_pos hρ.1.2 hρ.2
  have hprob_mono := rpProb_mono hp0.le hp1.le hsub_ev
  have hSfree : ∀ ρ ∈ Δ₀ ∩ isLitSet ψ₁ i neg, ρ i = none := fun ρ hρ =>
    eq_none_of_simplifyRestrict_eq_lit (Finset.mem_filter.mp (Finset.mem_inter.mp hρ).2).2
  have hEindep : ∀ ρ x, update ρ i x ∈ sizeGe χ 1 ↔ ρ ∈ sizeGe χ 1 := fun ρ x => by
    have hnotin : i ∉ χ.vars := not_mem_vars_simplifyRestrict_of_eq_some
      (show (single i (!neg)) i = some (!neg) by simp [single]) ψ₂
    simp only [sizeGe, Finset.mem_filter, Finset.mem_univ, true_and,
      simplifyRestrict_update_of_not_mem_vars ρ hnotin x]
  have hcond_le : rpCondProb p (sizeGe χ 1) (Δ₀ ∩ isLitSet ψ₁ i neg) ≤
      qParam p * Real.sqrt (ψ₂.leafSize : ℝ) := by
    rw [rpCondProb_eq_liftFilter hp0 hp1.le hSfree hEindep]
    rcases isConstOrNoConst_simplifyRestrict (single i (!neg)) ψ₂ with ⟨b, hb⟩ | hχnc
    · have h0 : sizeGe χ 1 = ∅ := by ext ρ; simp [sizeGe, χ, hb]
      rw [h0, rpCondProb_empty]
      exact mul_nonneg (qParam_nonneg hp0.le hp1) (Real.sqrt_nonneg _)
    · have hχ_le : χ.leafSize ≤ ψ₂.leafSize :=
        leafSize_simplifyRestrict_le (single i (!neg)) ψ₂
      have hχq := cond_threshold_mono hp0.le hp1 hχnc.one_le_leafSize hχ_le hq2
      have hlift := isFilter_isLitSet_liftFilter hΔ₀ ψ₁ i neg
      have hs1 := rpCondProb_sizeGe_one_le_mul hp0.le hp1 hχnc hlift
        (ih hχnc hχ_le hlift hχq) hχq
      exact hs1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hχ_le))
        (qParam_nonneg hp0.le hp1))
  have hmul_cond := rpCondProb_mul_rpProb p (sizeGe χ 1) (Δ₀ ∩ isLitSet ψ₁ i neg)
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

private theorem rpCondProb_cset_inter_sizeGe_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} {Δ₀ : Finset (PartialAssignment (Fin n))} (hΔ₀ : IsFilter Δ₀)
    (hq2 : 2 * qParam p * Real.sqrt ((ψ₂.leafSize : ℝ) * Real.logb 2 (ψ₂.leafSize : ℝ)) ≤ 1)
    (ih : ∀ {χ : DMFormula n}, χ.NoConst → χ.leafSize ≤ ψ₂.leafSize →
      ∀ {Δ'' : Finset (PartialAssignment (Fin n))}, IsFilter Δ'' →
      2 * qParam p * Real.sqrt ((χ.leafSize : ℝ) * Real.logb 2 (χ.leafSize : ℝ)) ≤ 1 →
      rpCondProb p (sizeGe χ 2) Δ'' ≤
        (qParam p) ^ 2 * (χ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (χ.leafSize : ℝ))) :
    rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ₀ ≤
      rpCondProb p (Cset ψ₁ Finset.univ) Δ₀ * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := by
  by_cases hΔ0 : rpProb p Δ₀ = 0
  · simp [rpCondProb, hΔ0]
  let pairs : Finset (Fin n × Bool) := Finset.univ
  have hpart_ev : (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) ∩ Δ₀ ⊆
      pairs.biUnion fun q => (Δ₀ ∩ isLitSet ψ₁ q.1 q.2) ∩ sizeGe (ψ₁.and ψ₂) 2 := by
    intro ρ hρ
    simp only [Finset.mem_inter, Cset, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    obtain ⟨i, neg, hlit⟩ := (isConstOrNoConst_simplifyRestrict ρ ψ₁).eq_lit_of_leafSize_eq_one
      hρ.1.1
    exact Finset.mem_biUnion.mpr ⟨⟨i, neg⟩, Finset.mem_univ _,
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hρ.2, by simp [isLitSet, hlit]⟩, hρ.1.2⟩⟩
  have hdisj_lit : (pairs : Set (Fin n × Bool)).PairwiseDisjoint
      fun q => Δ₀ ∩ isLitSet ψ₁ q.1 q.2 := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ρ h1 h2
    simp only [Finset.mem_inter, isLitSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have heq := h1.2.symm.trans h2.2
    exact hne (Prod.ext (by injection heq) (by injection heq))
  have hpart_cset : pairs.biUnion (fun q => Δ₀ ∩ isLitSet ψ₁ q.1 q.2) ⊆
      Cset ψ₁ Finset.univ ∩ Δ₀ := by
    intro ρ hρ
    rw [Finset.mem_biUnion] at hρ
    rcases hρ with ⟨⟨i, neg⟩, _, hmem⟩
    simp only [Finset.mem_inter, isLitSet, Cset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hmem ⊢
    exact ⟨by rw [hmem.2]; rfl, hmem.1⟩
  have hsum_bi_le : rpProb p ((Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) ∩ Δ₀) ≤
      ∑ q ∈ pairs, rpProb p ((Δ₀ ∩ isLitSet ψ₁ q.1 q.2) ∩ sizeGe (ψ₁.and ψ₂) 2) :=
    (rpProb_mono hp0.le hp1.le hpart_ev).trans (rpProb_biUnion_le hp0.le hp1.le pairs _)
  have hsum_step :
      ∑ q ∈ pairs, rpProb p ((Δ₀ ∩ isLitSet ψ₁ q.1 q.2) ∩ sizeGe (ψ₁.and ψ₂) 2) ≤
        (∑ q ∈ pairs, rpProb p (Δ₀ ∩ isLitSet ψ₁ q.1 q.2)) *
          (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun q _ =>
      rpCondProb_lit_inter_sizeGe_le hp0 hp1 hΔ₀ q.1 q.2 hq2 ih
  have hsum_cset : ∑ q ∈ pairs, rpProb p (Δ₀ ∩ isLitSet ψ₁ q.1 q.2) ≤
      rpProb p (Cset ψ₁ Finset.univ ∩ Δ₀) := by
    unfold rpProb
    rw [← Finset.sum_biUnion hdisj_lit]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpart_cset
      fun ρ _ _ => rpWeight_nonneg hp0.le hp1.le ρ
  have hprob_total := hsum_bi_le.trans (hsum_step.trans
    (mul_le_mul_of_nonneg_right hsum_cset
      (mul_nonneg (qParam_nonneg hp0.le hp1) (Real.sqrt_nonneg _))))
  unfold rpCondProb
  split_ifs
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hprob_total (rpProb_nonneg hp0.le hp1.le _)

private theorem rpCondProb_sizeGe_two_le_one_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} (hψ₁ : ψ₁.NoConst) (hL1_1 : ψ₁.leafSize = 1) (hL2_1 : ψ₂.leafSize = 1)
    {Δ' : Finset (PartialAssignment (Fin n))} (hΔ' : IsFilter Δ')
    (hsplit_lit : rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      rpCondProb p (Cset ψ₁ Finset.univ) Δ' * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ))) :
    rpCondProb p (sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
        Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
  have hsum_2 : (ψ₁.and ψ₂).leafSize = 2 := by simp [DMFormula.leafSize, hL1_1, hL2_1]
  have hsub2 : sizeGe (ψ₁.and ψ₂) 2 ⊆ Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2 := by
    intro ρ hρ
    simp only [Finset.mem_inter, sizeGe, Cset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hρ ⊢
    have hle := leafSize_simplifyRestrict_and_le ρ ψ₁ ψ₂
    have hle1 : (simplifyRestrict ρ ψ₁).leafSize ≤ 1 := by
      rw [← hL1_1]; exact leafSize_simplifyRestrict_le ρ ψ₁
    have hle2 : (simplifyRestrict ρ ψ₂).leafSize ≤ 1 := by
      rw [← hL2_1]; exact leafSize_simplifyRestrict_le ρ ψ₂
    exact ⟨by omega, hρ⟩
  have hmono := rpCondProb_mono hp0.le hp1.le hsub2 Δ'
  have hC : rpCondProb p (Cset ψ₁ Finset.univ) Δ' ≤ qParam p / 2 := by
    rw [rpCondProb_Cset_univ]
    simpa [hL1_1] using rpCondProb_leafSize_eq_one_le_half hp0.le hp1 hψ₁ hΔ'
  have hcomb : rpCondProb p (Cset ψ₁ Finset.univ) Δ' * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) ≤
      (qParam p) ^ 2 / 2 := by
    calc
      rpCondProb p (Cset ψ₁ Finset.univ) Δ' * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ))
          = rpCondProb p (Cset ψ₁ Finset.univ) Δ' * qParam p := by rw [hL2_1]; simp
      _ ≤ (qParam p / 2) * qParam p := mul_le_mul_of_nonneg_right hC (qParam_nonneg hp0.le hp1)
      _ = (qParam p) ^ 2 / 2 := by ring
  have hgoal_rhs : (qParam p) ^ 2 / 2 ≤
      (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
        Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
    rw [hsum_2]
    simp only [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, Real.sqrt_one, mul_one]
    nlinarith [sq_nonneg (qParam p)]
  exact hmono.trans (hsplit_lit.trans (hcomb.trans hgoal_rhs))

private theorem rpCondProb_Cset_le_qParam_sqrt_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {ψ₁ : DMFormula n} (hψ₁ : ψ₁.NoConst)
    {Δ' : Finset (PartialAssignment (Fin n))} (hΔ' : IsFilter Δ') :
    rpCondProb p (Cset ψ₁ Finset.univ) Δ' ≤
      qParam p * Real.sqrt ((ψ₁.leafSize : ℝ) * (1 - rpCondProb p (Bset ψ₁ Finset.univ) Δ')) := by
  have hC_kw : rpCondProb p (Cset ψ₁ Finset.univ) Δ' ≤
      qParam p * Real.sqrt ((ψ₁.leafSize : ℝ) *
        rpCondProb p (Aset ψ₁ Finset.univ) Δ' * rpCondProb p (Bset ψ₁ Finset.univ) Δ') := by
    rw [rpCondProb_Cset_univ, rpCondProb_Aset_univ, rpCondProb_Bset_univ]
    exact rpCondProb_leafSize_eq_one_le hp0 hp1 hψ₁ hΔ'
  have hb0 : 0 ≤ rpCondProb p (Bset ψ₁ Finset.univ) Δ' := rpCondProb_nonneg hp0 hp1.le _ _
  have hb1 : rpCondProb p (Bset ψ₁ Finset.univ) Δ' ≤ 1 := rpCondProb_le_one hp0 hp1.le _ _
  have ha_le : rpCondProb p (Aset ψ₁ Finset.univ) Δ' ≤
      1 - rpCondProb p (Bset ψ₁ Finset.univ) Δ' := by
    have hsumab := rpCondProb_disjoint_add_le_one hp0 hp1.le (Aset_disjoint_Bset ψ₁ Finset.univ) Δ'
    linarith
  have hab_le : rpCondProb p (Aset ψ₁ Finset.univ) Δ' * rpCondProb p (Bset ψ₁ Finset.univ) Δ' ≤
      1 - rpCondProb p (Bset ψ₁ Finset.univ) Δ' := by
    have h1 := mul_le_mul ha_le hb1 hb0 (by linarith)
    linarith
  have hsq_le : (ψ₁.leafSize : ℝ) * rpCondProb p (Aset ψ₁ Finset.univ) Δ' *
      rpCondProb p (Bset ψ₁ Finset.univ) Δ' ≤
      (ψ₁.leafSize : ℝ) * (1 - rpCondProb p (Bset ψ₁ Finset.univ) Δ') := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hab_le (Nat.cast_nonneg _)
  exact hC_kw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le) (qParam_nonneg hp0 hp1))

private theorem rpCondProb_sizeGe_two_le_and_ge_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} (hψ₁ : ψ₁.NoConst) (hψ₂ : ψ₂.NoConst)
    (h12 : ψ₁.leafSize ≤ ψ₂.leafSize) (hL2_ge2 : 2 ≤ ψ₂.leafSize)
    {Δ' : Finset (PartialAssignment (Fin n))} (hΔ' : IsFilter Δ')
    (h1_ih : rpCondProb p (sizeGe ψ₁ 2) Δ' ≤
      (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)))
    (h2_ih : rpCondProb p (sizeGe ψ₂ 2) (Bset ψ₁ Finset.univ ∩ Δ') ≤
      (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)))
    (hsplit_lit : rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      rpCondProb p (Cset ψ₁ Finset.univ) Δ' * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ))) :
    rpCondProb p (sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
        Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
  have hdecomp : sizeGe (ψ₁.and ψ₂) 2 ⊆
      sizeGe ψ₁ 2 ∪ (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2) ∪
        (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) := by
    intro ρ hρ
    simp only [Finset.mem_union, Finset.mem_inter, sizeGe, Bset, Cset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hρ ⊢
    rcases lt_trichotomy (simplifyRestrict ρ ψ₁).leafSize 1 with h0 | h1 | hgt1
    · obtain ⟨b, hb⟩ := (isConstOrNoConst_simplifyRestrict ρ ψ₁).leafSize_eq_zero_iff.mp
        (by omega)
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
  set b := rpCondProb p (Bset ψ₁ Finset.univ) Δ'
  have hb0 : 0 ≤ b := rpCondProb_nonneg hp0.le hp1.le _ _
  have hb1 : b ≤ 1 := rpCondProb_le_one hp0.le hp1.le _ _
  have h2_bound : rpCondProb p (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2) Δ' ≤
      b * ((qParam p) ^ 2 * (ψ₂.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ))) := by
    rw [Finset.inter_comm, rpCondProb_inter_eq_mul hp0.le hp1.le]
    exact mul_le_mul_of_nonneg_left h2_ih hb0
  have h3_bound : rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      (qParam p) ^ 2 * Real.sqrt ((ψ₁.leafSize : ℝ) * (ψ₂.leafSize : ℝ)) *
        Real.sqrt (1 - b) := by
    have hC := rpCondProb_Cset_le_qParam_sqrt_one_sub hp0.le hp1 hψ₁ hΔ'
    calc
      rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ'
          ≤ rpCondProb p (Cset ψ₁ Finset.univ) Δ' * (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) :=
            hsplit_lit
      _ ≤ (qParam p * Real.sqrt ((ψ₁.leafSize : ℝ) * (1 - b))) *
              (qParam p * Real.sqrt (ψ₂.leafSize : ℝ)) :=
            mul_le_mul_of_nonneg_right hC
              (mul_nonneg (qParam_nonneg hp0.le hp1) (Real.sqrt_nonneg _))
      _ = (qParam p) ^ 2 * Real.sqrt ((ψ₁.leafSize : ℝ) * (ψ₂.leafSize : ℝ)) *
              Real.sqrt (1 - b) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  have h23_quad := qParam_sqrt_quad_le (q := qParam p) (Nat.cast_nonneg ψ₁.leafSize)
    (Nat.cast_nonneg ψ₂.leafSize)
    (lt_of_lt_of_le zero_lt_one (one_le_logb_two
      (show (2 : ℝ) ≤ ψ₂.leafSize by exact_mod_cast hL2_ge2)))
    (show 0 ≤ 1 - b by linarith)
  have h23_bound : rpCondProb p (Bset ψ₁ Finset.univ ∩ sizeGe ψ₂ 2) Δ' +
      rpCondProb p (Cset ψ₁ Finset.univ ∩ sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)) +
        (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) / (4 * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ))) := by
    have hsub_eq : 1 - (1 - b) = b := by ring
    rw [hsub_eq] at h23_quad
    linarith [h2_bound, h3_bound]
  have hstep1 := sqrt_log_step_bound hψ₁.one_le_leafSize hL2_ge2 h12
  have hL1_step : (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)) +
      (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) / (4 * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ))) ≤
      (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
        Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hstep1
      (mul_nonneg (sq_nonneg (qParam p)) (Nat.cast_nonneg ψ₁.leafSize))
    rw [← show (ψ₁.and ψ₂).leafSize = ψ₁.leafSize + ψ₂.leafSize from rfl, mul_add] at hmul
    linarith [show (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
      (1 / (4 * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)))) =
      (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) / (4 * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)))
      from by ring]
  have hL2_step : (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)) ≤
      (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
        Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
    have hlog_le := Real.logb_le_logb_of_le one_lt_two
      (show (0 : ℝ) < ψ₂.leafSize by exact_mod_cast hψ₂.one_le_leafSize)
      (show (ψ₂.leafSize : ℝ) ≤ ((ψ₁.and ψ₂).leafSize : ℝ) by
        exact_mod_cast (by simp [DMFormula.leafSize] : ψ₂.leafSize ≤ (ψ₁.and ψ₂).leafSize))
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le)
      (mul_nonneg (sq_nonneg (qParam p)) (Nat.cast_nonneg _))
  have hsplit : (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
      Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) =
      (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) +
      (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
        Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
    simp [DMFormula.leafSize]; ring
  linarith [hmono, hu1, hu2, h1_ih, h23_bound, hL1_step, hL2_step, hsplit]

private theorem rpCondProb_sizeGe_two_le_and_ordered {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {N : ℕ} {ψ₁ ψ₂ : DMFormula n} (hψ₁ : ψ₁.NoConst) (hψ₂ : ψ₂.NoConst)
    (hsum : ψ₁.leafSize + ψ₂.leafSize = N) (h12 : ψ₁.leafSize ≤ ψ₂.leafSize)
    {Δ' : Finset (PartialAssignment (Fin n))} (hΔ' : IsFilter Δ')
    (hq' : 2 * qParam p * Real.sqrt (((ψ₁.and ψ₂).leafSize : ℝ) *
      Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) ≤ 1)
    (ih : ∀ m < N, ∀ {χ : DMFormula n}, χ.NoConst →
      ∀ {Δ'' : Finset (PartialAssignment (Fin n))}, IsFilter Δ'' →
      2 * qParam p * Real.sqrt ((χ.leafSize : ℝ) * Real.logb 2 (χ.leafSize : ℝ)) ≤ 1 →
      χ.leafSize = m → rpCondProb p (sizeGe χ 2) Δ'' ≤
        (qParam p) ^ 2 * (χ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (χ.leafSize : ℝ))) :
    rpCondProb p (sizeGe (ψ₁.and ψ₂) 2) Δ' ≤
      (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
        Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
  have h1p := hψ₁.one_le_leafSize
  have h2p := hψ₂.one_le_leafSize
  have hq1 := cond_threshold_mono hp0.le hp1 h1p (by simp [DMFormula.leafSize]) hq'
  have hq2 := cond_threshold_mono hp0.le hp1 h2p (by simp [DMFormula.leafSize]) hq'
  have hsplit := rpCondProb_cset_inter_sizeGe_le (ψ₁ := ψ₁) hp0 hp1 hΔ' hq2
    (fun {χ} hχnc hle {Δ''} hΔ'' hχq =>
      ih χ.leafSize (lt_of_le_of_lt hle (by omega)) hχnc hΔ'' hχq rfl)
  by_cases hL2_1 : ψ₂.leafSize = 1
  · exact rpCondProb_sizeGe_two_le_one_one hp0 hp1 hψ₁ (by omega) hL2_1 hΔ' hsplit
  · have h1_ih := ih ψ₁.leafSize (by omega) hψ₁ hΔ' hq1 rfl
    have hBfilt := isFilter_inter (isFilter_filter_simplifyRestrict_eq_const ψ₁ true) hΔ'
    have h2_ih := ih ψ₂.leafSize (by omega) hψ₂ hBfilt hq2 rfl
    exact rpCondProb_sizeGe_two_le_and_ge_two hp0 hp1 hψ₁ hψ₂ h12 (by omega) hΔ'
      h1_ih h2_ih hsplit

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
    have ih' : ∀ m < N, ∀ {χ : DMFormula n}, χ.NoConst →
        ∀ {Δ'' : Finset (PartialAssignment (Fin n))}, IsFilter Δ'' →
        2 * qParam p * Real.sqrt ((χ.leafSize : ℝ) * Real.logb 2 (χ.leafSize : ℝ)) ≤ 1 →
        χ.leafSize = m → rpCondProb p (sizeGe χ 2) Δ'' ≤
          (qParam p) ^ 2 * (χ.leafSize : ℝ) * Real.sqrt (Real.logb 2 (χ.leafSize : ℝ)) :=
      fun m hm χ hχnc Δ'' hΔ'' hχq hχm => by simpa [hχm] using ih m hm hχnc hΔ'' hχq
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
      rw [h0, rpCondProb_empty]
      simp
    | and φ₁ φ₂ =>
      rcases le_or_gt φ₁.leafSize φ₂.leafSize with h12 | h21
      · exact rpCondProb_sizeGe_two_le_and_ordered hp0 hp1 hφ.1 hφ.2 rfl h12 hΔ hq ih'
      · have hcomm : (φ₂.and φ₁).leafSize = (φ₁.and φ₂).leafSize := by
          simp [DMFormula.leafSize, Nat.add_comm]
        rw [sizeGe_and_comm, ← hcomm]
        exact rpCondProb_sizeGe_two_le_and_ordered hp0 hp1 hφ.2 hφ.1 rfl h21.le hΔ
          (by rwa [hcomm]) (fun m hm => ih' m (by rw [← hcomm]; exact hm))
    | or φ₁ φ₂ =>
      have hsz : (φ₁.dual.and φ₂.dual).leafSize = (φ₁.or φ₂).leafSize := by
        simp [DMFormula.leafSize]
      have hsg : sizeGe (φ₁.or φ₂) 2 = sizeGe (φ₁.dual.and φ₂.dual) 2 := by
        simpa [DMFormula.dual_or] using (sizeGe_dual (φ₁.or φ₂) 2).symm
      rw [hsg, ← hsz]
      have hnc₁ : φ₁.dual.NoConst := DMFormula.noConst_dual.mpr hφ.1
      have hnc₂ : φ₂.dual.NoConst := DMFormula.noConst_dual.mpr hφ.2
      have hq' : 2 * qParam p * Real.sqrt (((φ₁.dual.and φ₂.dual).leafSize : ℝ) *
          Real.logb 2 ((φ₁.dual.and φ₂.dual).leafSize : ℝ)) ≤ 1 := by
        simpa only [hsz] using hq
      rcases le_or_gt φ₁.dual.leafSize φ₂.dual.leafSize with h12 | h21
      · exact rpCondProb_sizeGe_two_le_and_ordered hp0 hp1 hnc₁ hnc₂ rfl h12 hΔ hq'
          (fun m hm => ih' m (by simpa [hsz] using hm))
      · have hcomm : (φ₂.dual.and φ₁.dual).leafSize = (φ₁.dual.and φ₂.dual).leafSize := by
          simp [DMFormula.leafSize, Nat.add_comm]
        rw [sizeGe_and_comm, ← hcomm]
        exact rpCondProb_sizeGe_two_le_and_ordered hp0 hp1 hnc₂ hnc₁ rfl h21.le hΔ
          (by rwa [hcomm]) (fun m hm => ih' m (by rw [← hsz, ← hcomm]; exact hm))

end Lemma61

section NineCaseAndBadCases

variable {n : ℕ}

/-- Case 3: `φ₁|_ρ` is a literal `x_i^d`, `L(φ₂|_ρ) = 1`, and `x_i ∉ vars(φ₂|_ρ)`. -/
private def case3 (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ =>
    ∃ i neg, simplifyRestrict ρ φ₁ = .lit i neg ∧
      (simplifyRestrict ρ φ₂).leafSize = 1 ∧ i ∉ (simplifyRestrict ρ φ₂).vars

/-- Case 4: `φ₁|_ρ` is a literal `x_i^d`, `L(φ₂|_ρ) ≥ 2`, and `x_i ∉ vars(φ₂|_ρ)`. -/
private def case4 (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ =>
    ∃ i neg, simplifyRestrict ρ φ₁ = .lit i neg ∧
      2 ≤ (simplifyRestrict ρ φ₂).leafSize ∧ i ∉ (simplifyRestrict ρ φ₂).vars

/-- Case 5: `L(φ₁|_ρ) ≥ 2`, `φ₂|_ρ` is a literal `x_j^d`, and `x_j ∉ vars(φ₁|_ρ)`. -/
private def case5 (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ =>
    2 ≤ (simplifyRestrict ρ φ₁).leafSize ∧
      ∃ j neg, simplifyRestrict ρ φ₂ = .lit j neg ∧ j ∉ (simplifyRestrict ρ φ₁).vars

/-- Case 6: `φ₁|_ρ = false` while `L(φ₂|_ρ) ≥ 2`. -/
private def case6 (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ =>
    simplifyRestrict ρ φ₁ = .const false ∧ 2 ≤ (simplifyRestrict ρ φ₂).leafSize

private theorem case5_subset_sizeGe (φ₁ φ₂ : DMFormula n) : case5 φ₁ φ₂ ⊆ sizeGe φ₁ 2 := by
  intro ρ hρ
  simp only [case5, sizeGe, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
  exact hρ.1

private theorem excessSize_and_le_add_two (φ₁ φ₂ : DMFormula n)
    (ρ : PartialAssignment (Fin n)) :
    excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + excessSize φ₂ ρ + 2 := by
  have hle := leafSize_simplifyRestrict_and_le ρ φ₁ φ₂
  unfold excessSize
  split_ifs with h12 h1 h2
  · exact_mod_cast hle.trans (by simp)
  · have : (simplifyRestrict ρ φ₂).leafSize ≤ 1 := by omega
    have h' : ((simplifyRestrict ρ (φ₁.and φ₂)).leafSize : ℝ) ≤
        ((simplifyRestrict ρ φ₁).leafSize : ℝ) + 1 :=
      by exact_mod_cast hle.trans (Nat.add_le_add_left this _)
    linarith
  · have : (simplifyRestrict ρ φ₁).leafSize ≤ 1 := by omega
    have h' : ((simplifyRestrict ρ (φ₁.and φ₂)).leafSize : ℝ) ≤
        1 + ((simplifyRestrict ρ φ₂).leafSize : ℝ) :=
      by exact_mod_cast hle.trans (Nat.add_le_add_right this _)
    linarith
  · have : (simplifyRestrict ρ φ₁).leafSize ≤ 1 := by omega
    have : (simplifyRestrict ρ φ₂).leafSize ≤ 1 := by omega
    have h' : ((simplifyRestrict ρ (φ₁.and φ₂)).leafSize : ℝ) ≤ 2 := by
      exact_mod_cast hle.trans (by omega)
    linarith
  all_goals linarith [Nat.cast_nonneg (α := ℝ) (simplifyRestrict ρ φ₁).leafSize,
    Nat.cast_nonneg (α := ℝ) (simplifyRestrict ρ φ₂).leafSize]

private theorem E2_and_le_add_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ₁ φ₂ : DMFormula n) : E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ + 2 := by
  unfold E2
  have h1 := rpExpect_mono hp0 hp1 (excessSize_and_le_add_two φ₁ φ₂)
  rw [rpExpect_add, rpExpect_add, rpExpect_const] at h1
  exact h1

private theorem excessSize_le_of_single_match_lt {φ₁ φ₂ ψ : DMFormula n}
    {ρ : PartialAssignment (Fin n)} {i : Fin n} {neg : Bool}
    (hψ_ge : 2 ≤ (simplifyRestrict ρ ψ).leafSize)
    (hψ_nc : (simplifyRestrict ρ ψ).NoConst)
    (hi : i ∈ (simplifyRestrict ρ ψ).vars)
    (wrap : DMFormula n → DMFormula n)
    (hwrap : ∀ r, (wrap r).leafSize ≤ r.leafSize + 1)
    (hand : simplifyRestrict ρ (φ₁.and φ₂) =
      match simplifyRestrict (single i (!neg)) (simplifyRestrict ρ ψ) with
      | .const false => .const false
      | .const true => .lit i neg
      | res => wrap res) :
    excessSize (φ₁.and φ₂) ρ ≤ excessSize ψ ρ := by
  have hlt := leafSize_simplifyRestrict_single_lt_of_mem_vars hψ_nc hi (!neg)
  have hle_s : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤ (simplifyRestrict ρ ψ).leafSize := by
    rw [hand]
    cases hres : simplifyRestrict (single i (!neg)) (simplifyRestrict ρ ψ) with
    | const c => cases c <;> [simp [DMFormula.leafSize]; (simp [DMFormula.leafSize]; omega)]
    | lit i' neg' =>
      have hw := hwrap (.lit i' neg')
      rw [hres] at hlt; simp only [DMFormula.leafSize] at hlt hw; dsimp only; omega
    | and a b =>
      have hw := hwrap (.and a b)
      rw [hres] at hlt; simp only [DMFormula.leafSize] at hlt hw; dsimp only; omega
    | or a b =>
      have hw := hwrap (.or a b)
      rw [hres] at hlt; simp only [DMFormula.leafSize] at hlt hw; dsimp only; omega
  have heψ : excessSize ψ ρ = ((simplifyRestrict ρ ψ).leafSize : ℝ) := by
    simp [excessSize, hψ_ge]
  rw [heψ]
  unfold excessSize
  split_ifs
  · exact_mod_cast hle_s
  · exact Nat.cast_nonneg _

private theorem excessSize_and_le_const_left {φ₁ φ₂ : DMFormula n}
    {ρ : PartialAssignment (Fin n)} {b₁ : Bool} (h1 : simplifyRestrict ρ φ₁ = .const b₁) :
    excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + excessSize φ₂ ρ -
      (if ρ ∈ case6 φ₁ φ₂ then (2 : ℝ) else 0) := by
  have hl1 : excessSize φ₁ ρ = 0 := by simp [excessSize, h1]
  cases b₁
  · have hl0 : excessSize (φ₁.and φ₂) ρ = 0 := by
      simp [excessSize, simplifyRestrict_and, h1]
    rw [hl0, hl1, zero_add]
    by_cases hs2 : 2 ≤ (simplifyRestrict ρ φ₂).leafSize
    · have h6 : ρ ∈ case6 φ₁ φ₂ := by simp [case6, h1, hs2]
      have he2 : excessSize φ₂ ρ = ((simplifyRestrict ρ φ₂).leafSize : ℝ) := by
        simp [excessSize, hs2]
      have hs2r : (2 : ℝ) ≤ (simplifyRestrict ρ φ₂).leafSize := by exact_mod_cast hs2
      simp only [h6, ↓reduceIte, he2]; linarith
    · have h6n : ρ ∉ case6 φ₁ φ₂ := by simp [case6, h1, hs2]
      have he2 : excessSize φ₂ ρ = 0 := by simp [excessSize, hs2]
      simp only [h6n, ↓reduceIte, he2, sub_zero]; linarith
  · have htr : simplifyRestrict ρ (φ₁.and φ₂) = simplifyRestrict ρ φ₂ := by
      rw [simplifyRestrict_and, h1]
    have hl12 : excessSize (φ₁.and φ₂) ρ = excessSize φ₂ ρ := by simp [excessSize, htr]
    have h6n : ρ ∉ case6 φ₁ φ₂ := by simp [case6, h1]
    simp only [hl12, hl1, zero_add, h6n, ↓reduceIte, sub_zero, le_refl]

private theorem excessSize_and_le_lit_left {φ₁ φ₂ : DMFormula n}
    {ρ : PartialAssignment (Fin n)} {i : Fin n} {neg : Bool}
    (h1 : simplifyRestrict ρ φ₁ = .lit i neg) :
    excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₂ ρ +
      (if ρ ∈ case3 φ₁ φ₂ then (2 : ℝ) else 0) +
      (if ρ ∈ case4 φ₁ φ₂ then 1 else 0) := by
  have hc2 := isConstOrNoConst_simplifyRestrict ρ φ₂
  have hle_and := leafSize_simplifyRestrict_and_le ρ φ₁ φ₂
  rcases lt_trichotomy (simplifyRestrict ρ φ₂).leafSize 1 with h2z | h2eq1 | h2ge2
  · obtain ⟨b₂, h2⟩ := hc2.leafSize_eq_zero_iff.mp (by omega)
    have hl2 : excessSize φ₂ ρ = 0 := by simp [excessSize, h2]
    cases b₂
    · have h0 : simplifyRestrict ρ (φ₁.and φ₂) = .const false :=
        simplifyRestrict_and_of_right_eq_false h2
      have hl12 : excessSize (φ₁.and φ₂) ρ = 0 := by simp [excessSize, h0]
      rw [hl12, hl2]; positivity
    · have htr : simplifyRestrict ρ (φ₁.and φ₂) = .lit i neg := by
        rw [simplifyRestrict_and_of_right_eq_true h2, h1]
      have hl12 : excessSize (φ₁.and φ₂) ρ = 0 := by simp [excessSize, htr]
      rw [hl12, hl2]; positivity
  · obtain ⟨k, neg₂, h2⟩ := hc2.eq_lit_of_leafSize_eq_one h2eq1
    have hl2 : excessSize φ₂ ρ = 0 := by simp [excessSize, h2]
    rw [hl2, zero_add]
    by_cases hi : i ∈ (simplifyRestrict ρ φ₂).vars
    · have hki : k = i := by
        rw [h2] at hi; simp only [DMFormula.vars, mem_singleton] at hi; exact hi.symm
      subst hki
      have hch := simplifyRestrict_and_lit_nonconst h1 (fun b hb => by rw [hb] at h2; cases h2)
      rw [h2, simplifyRestrict_lit] at hch
      simp only [single] at hch
      have hle1 : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤ 1 := by
        rw [hch]; cases neg <;> cases neg₂ <;> simp
      have hl12 : excessSize (φ₁.and φ₂) ρ = 0 := by
        unfold excessSize; split_ifs with h <;> first | omega | rfl
      rw [hl12]; positivity
    · have h3 : ρ ∈ case3 φ₁ φ₂ := by
        simp only [case3, mem_filter, mem_univ, true_and]; exact ⟨i, neg, h1, h2eq1, hi⟩
      have hle2 : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤ 2 := by
        have := hle_and; rw [h1, h2] at this; exact this
      have hex2 : excessSize (φ₁.and φ₂) ρ ≤ 2 := by
        unfold excessSize; split_ifs <;> first | exact_mod_cast hle2 | norm_num
      simp only [h3, ↓reduceIte]
      linarith [show (0 : ℝ) ≤ if ρ ∈ case4 φ₁ φ₂ then 1 else 0 by split_ifs <;> norm_num]
  · have hne2 : ∀ b, simplifyRestrict ρ φ₂ ≠ .const b := fun b hb => by
      rw [hb, DMFormula.leafSize] at h2ge2; omega
    by_cases hi : i ∈ (simplifyRestrict ρ φ₂).vars
    · have hnc2 := hc2.noConst_of_one_le_leafSize (by omega)
      have hle := excessSize_le_of_single_match_lt h2ge2 hnc2 hi
        (fun r => (DMFormula.lit i neg).and r)
        (fun r => by simp [DMFormula.leafSize]; omega)
        (simplifyRestrict_and_lit_nonconst h1 hne2)
      exact hle.trans (by split_ifs <;> linarith)
    · have h4 : ρ ∈ case4 φ₁ φ₂ := by
        simp only [case4, mem_filter, mem_univ, true_and]; exact ⟨i, neg, h1, h2ge2, hi⟩
      have he2 : excessSize φ₂ ρ = ((simplifyRestrict ρ φ₂).leafSize : ℝ) := by
        simp [excessSize, h2ge2]
      have hle_s : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤
          (simplifyRestrict ρ φ₂).leafSize + 1 := by
        have := hle_and; rw [h1, DMFormula.leafSize] at this; omega
      have hex_le : excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₂ ρ + 1 := by
        rw [he2]; unfold excessSize; split_ifs
        · exact_mod_cast hle_s
        · linarith [Nat.cast_nonneg (α := ℝ) (simplifyRestrict ρ φ₂).leafSize]
      simp only [h4, ↓reduceIte]
      linarith [show (0 : ℝ) ≤ if ρ ∈ case3 φ₁ φ₂ then 2 else 0 by split_ifs <;> norm_num]

private theorem excessSize_and_le_ge2_left {φ₁ φ₂ : DMFormula n}
    {ρ : PartialAssignment (Fin n)} (hs1 : 2 ≤ (simplifyRestrict ρ φ₁).leafSize) :
    excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + excessSize φ₂ ρ +
      (if ρ ∈ case5 φ₁ φ₂ then (1 : ℝ) else 0) := by
  have hc1 := isConstOrNoConst_simplifyRestrict ρ φ₁
  have hc2 := isConstOrNoConst_simplifyRestrict ρ φ₂
  have hle_and := leafSize_simplifyRestrict_and_le ρ φ₁ φ₂
  have hne1 : ∀ b, simplifyRestrict ρ φ₁ ≠ .const b := fun b hb => by
    rw [hb, DMFormula.leafSize] at hs1; omega
  have hnl1 : ∀ i neg₁, simplifyRestrict ρ φ₁ ≠ .lit i neg₁ := fun i n₁ hl => by
    rw [hl, DMFormula.leafSize] at hs1; omega
  have hnc1 := hc1.noConst_of_one_le_leafSize (by omega)
  have he1 : excessSize φ₁ ρ = ((simplifyRestrict ρ φ₁).leafSize : ℝ) := by
    simp [excessSize, hs1]
  rcases lt_trichotomy (simplifyRestrict ρ φ₂).leafSize 1 with h2z | h2eq1 | h2ge2
  · obtain ⟨b₂, h2⟩ := hc2.leafSize_eq_zero_iff.mp (by omega)
    have hl2 : excessSize φ₂ ρ = 0 := by simp [excessSize, h2]
    cases b₂
    · have hl12 : excessSize (φ₁.and φ₂) ρ = 0 := by
        simp [excessSize, simplifyRestrict_and_of_right_eq_false h2]
      rw [hl12, hl2]; linarith [excessSize_nonneg φ₁ ρ,
        show (0 : ℝ) ≤ if ρ ∈ case5 φ₁ φ₂ then 1 else 0 by split_ifs <;> norm_num]
    · have htr := simplifyRestrict_and_of_right_eq_true (φ₁ := φ₁) h2
      rw [show excessSize (φ₁.and φ₂) ρ = excessSize φ₁ ρ by simp [excessSize, htr], hl2]
      split_ifs <;> linarith
  · obtain ⟨j, neg, h2⟩ := hc2.eq_lit_of_leafSize_eq_one h2eq1
    have hl2 : excessSize φ₂ ρ = 0 := by simp [excessSize, h2]
    rw [hl2, add_zero]
    by_cases hj : j ∈ (simplifyRestrict ρ φ₁).vars
    · have hle := excessSize_le_of_single_match_lt hs1 hnc1 hj
        (fun r => r.and (DMFormula.lit j neg))
        (fun r => by simp [DMFormula.leafSize])
        (simplifyRestrict_and_nonconst_lit hne1 hnl1 h2)
      exact hle.trans (by split_ifs <;> linarith)
    · have h5 : ρ ∈ case5 φ₁ φ₂ := by
        simp only [case5, mem_filter, mem_univ, true_and]; exact ⟨hs1, j, neg, h2, hj⟩
      have hle_s : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤
          (simplifyRestrict ρ φ₁).leafSize + 1 := by
        have := hle_and; rw [h2] at this; exact this
      have hex_le : excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + 1 := by
        rw [he1]; unfold excessSize; split_ifs
        · exact_mod_cast hle_s
        · linarith [Nat.cast_nonneg (α := ℝ) (simplifyRestrict ρ φ₁).leafSize]
      simp only [h5, ↓reduceIte]; exact hex_le
  · have he2 : excessSize φ₂ ρ = ((simplifyRestrict ρ φ₂).leafSize : ℝ) := by
      simp [excessSize, h2ge2]
    have hex_le : excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + excessSize φ₂ ρ := by
      rw [he1, he2]; unfold excessSize; split_ifs
      · exact_mod_cast hle_and
      · positivity
    exact hex_le.trans (by split_ifs <;> linarith)

private theorem excessSize_and_le_nine_cases {φ₁ φ₂ : DMFormula n}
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
  rcases lt_trichotomy (simplifyRestrict ρ φ₁).leafSize 1 with h1z | h1eq1 | h1ge2
  · obtain ⟨b₁, h1⟩ := hc1.leafSize_eq_zero_iff.mp (by omega)
    linarith [excessSize_and_le_const_left (φ₂ := φ₂) h1]
  · obtain ⟨i, neg, h1⟩ := hc1.eq_lit_of_leafSize_eq_one h1eq1
    have hl1 : excessSize φ₁ ρ = 0 := by simp [excessSize, h1]
    have h6n : ρ ∉ case6 φ₁ φ₂ := by simp [case6, h1]
    have hlit := excessSize_and_le_lit_left (φ₂ := φ₂) h1
    simp only [h6n, ↓reduceIte, hl1, zero_add, sub_zero] at hlit ⊢
    linarith
  · have h6n : ρ ∉ case6 φ₁ φ₂ := by
      simp only [case6, mem_filter, mem_univ, true_and, not_and]
      intro h; rw [h, DMFormula.leafSize] at h1ge2; omega
    have hge := excessSize_and_le_ge2_left (φ₂ := φ₂) h1ge2
    simp only [h6n, ↓reduceIte, sub_zero]
    linarith

private theorem rpExpect_ite_const (p c : ℝ) (S : Finset (PartialAssignment (Fin n))) :
    rpExpect p (fun ρ => if ρ ∈ S then c else 0) = c * rpProb p S := by
  rw [← rpExpect_indicator, ← rpExpect_const_mul]
  congr 1; ext ρ; split_ifs <;> ring

private theorem E2_and_le_nine_cases {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ₁ φ₂ : DMFormula n) :
    E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ +
      2 * rpProb p (case3 φ₁ φ₂) + rpProb p (case4 φ₁ φ₂) +
      rpProb p (case5 φ₁ φ₂) - 2 * rpProb p (case6 φ₁ φ₂) := by
  unfold E2
  have h1 := rpExpect_mono hp0 hp1 (excessSize_and_le_nine_cases (φ₁ := φ₁) (φ₂ := φ₂))
  rw [rpExpect_sub, rpExpect_add, rpExpect_add, rpExpect_add, rpExpect_add,
    rpExpect_ite_const, rpExpect_indicator, rpExpect_indicator, rpExpect_ite_const] at h1
  linarith

private theorem simplifyRestrict_update_of_free_not_mem_vars {ρ : PartialAssignment (Fin n)}
    {φ : DMFormula n} {i : Fin n} (hi_free : ρ i = none)
    (hnotin : i ∉ (simplifyRestrict ρ φ).vars) (b : Bool) :
    simplifyRestrict (update ρ i (some b)) φ = simplifyRestrict ρ φ := by
  have hcomp := (compatible_single_of_eq_none (b := b) hi_free).symm
  rw [← union_single_eq_update hi_free, ← simplifyRestrict_simplifyRestrict hcomp φ]
  exact simplifyRestrict_single_of_not_mem_vars b hnotin

private theorem rpProb_lit_not_mem_vars_le_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ₁ φ₂ : DMFormula n} (hφ₁ : φ₁.NoConst)
    (Q : PartialAssignment (Fin n) → Prop) [DecidablePred Q] :
    rpProb p (Finset.univ.filter fun ρ => ∃ i neg, simplifyRestrict ρ φ₁ = .lit i neg ∧
        Q ρ ∧ i ∉ (simplifyRestrict ρ φ₂).vars) ≤
      ∑ j : φ₁.Leaf, rpProb p ((Cj φ₁ Finset.univ j).filter fun ρ =>
        Q ρ ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars) := by
  let Sj : φ₁.Leaf → Finset (PartialAssignment (Fin n)) := fun j =>
    (Cj φ₁ Finset.univ j).filter fun ρ => Q ρ ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars
  have hcov : (Finset.univ.filter fun ρ => ∃ i neg, simplifyRestrict ρ φ₁ = .lit i neg ∧
      Q ρ ∧ i ∉ (simplifyRestrict ρ φ₂).vars) ⊆ (Finset.univ : Finset φ₁.Leaf).biUnion Sj := by
    intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ
    rcases hρ with ⟨i, neg, hlit, hQ, hnotin⟩
    obtain ⟨j, hj⟩ := mem_Cset_exists_leaf hφ₁ (by simp [Cset, hlit] : ρ ∈ Cset φ₁ Finset.univ)
    have hjl : simplifyRestrict ρ φ₁ = .lit j.var j.neg := (mem_filter.mp hj).2.1
    have hji : j.var = i := (DMFormula.lit.inj (hlit.symm.trans hjl)).1.symm
    exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨hj, hQ, hji ▸ hnotin⟩⟩
  exact (rpProb_mono hp0 hp1 hcov).trans (rpProb_biUnion_le hp0 hp1 Finset.univ Sj)

private theorem sum_filter_add_sum_filter_not {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (P : ι → Prop) [DecidablePred P] :
    ∑ j : ι, f j = (∑ j ∈ Finset.univ.filter P, f j) +
      ∑ j ∈ Finset.univ.filter (fun j => ¬ P j), f j := by
  simpa using (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) P f).symm

private theorem sum_filter_le_mul_leafSize {φ : DMFormula n} (c : ℝ) (hc : 0 ≤ c)
    (P : φ.Leaf → Prop) [DecidablePred P] (f : φ.Leaf → ℝ)
    (hf : ∀ j ∈ Finset.univ.filter P, f j ≤ c) :
    ∑ j ∈ Finset.univ.filter P, f j ≤ c * (φ.leafSize : ℝ) := by
  calc
    ∑ j ∈ Finset.univ.filter P, f j ≤ ∑ _j ∈ Finset.univ.filter P, c := Finset.sum_le_sum hf
    _ = ((Finset.univ.filter P).card : ℝ) * c := by simp
    _ ≤ (φ.leafSize : ℝ) * c := by
          have hcard : (Finset.univ.filter P).card ≤ Fintype.card φ.Leaf := Finset.card_le_univ _
          rw [φ.card_leaf] at hcard
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc
    _ = c * (φ.leafSize : ℝ) := mul_comm _ _

private theorem rpProb_case4j_le_qParam_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} (j : φ₁.Leaf) :
    rpProb p ((Cj φ₁ Finset.univ j).filter fun ρ =>
        2 ≤ (simplifyRestrict ρ φ₂).leafSize ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars) ≤
      qParam p * rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) := by
  refine rpProb_le_qParam_mul_of_update hp0 hp1 j.var j.neg ?_ ?_
  · intro ρ hρ
    exact eq_none_of_simplifyRestrict_eq_lit (mem_filter.mp (mem_filter.mp hρ).1).2.1
  · intro ρ hρ
    rcases mem_filter.mp hρ with ⟨hCj, hs2, hnotin⟩
    rcases mem_filter.mp hCj with ⟨_, hlit, hL, _⟩
    have hfree : ρ j.var = none := eq_none_of_simplifyRestrict_eq_lit hlit
    have hsr1 : simplifyRestrict (update ρ j.var (some j.neg)) φ₁ = .const false := by
      rw [simplifyRestrict_of_extends (update_extends_of_eq_none hfree (some j.neg)) φ₁,
        hlit, simplifyRestrict_lit, update_self]
      cases j.neg <;> rfl
    have hsr2 := simplifyRestrict_update_of_free_not_mem_vars hfree hnotin j.neg
    exact mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hsr1⟩, hL⟩,
        by simp [case6, hsr1, hsr2, hs2]⟩

/-- **Håstad (1998) Lemma 7.4:** `Pr[Case 4] ≤ q² L₁ + Pr[Case 6]`. -/
private theorem rpProb_case4_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} (hφ₁ : φ₁.NoConst) :
    rpProb p (case4 φ₁ φ₂) ≤ (qParam p) ^ 2 * (φ₁.leafSize : ℝ) + rpProb p (case6 φ₁ φ₂) := by
  let case4j : φ₁.Leaf → Finset (PartialAssignment (Fin n)) := fun j =>
    (Cj φ₁ Finset.univ j).filter fun ρ =>
      2 ≤ (simplifyRestrict ρ φ₂).leafSize ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars
  have hsum_cov : rpProb p (case4 φ₁ φ₂) ≤ ∑ j : φ₁.Leaf, rpProb p (case4j j) := by
    simpa [case4, case4j] using rpProb_lit_not_mem_vars_le_sum hp0 hp1.le hφ₁
      (fun ρ => 2 ≤ (simplifyRestrict ρ φ₂).leafSize)
  let smallP : φ₁.Leaf → Prop := fun j => rpProb p (Bj φ₁ Finset.univ j) ≤ qParam p
  let smallJ := (Finset.univ : Finset φ₁.Leaf).filter smallP
  let largeJ := (Finset.univ : Finset φ₁.Leaf).filter (fun j => ¬ smallP j)
  have hsmall_sum : ∑ j ∈ smallJ, rpProb p (case4j j) ≤ (qParam p) ^ 2 * (φ₁.leafSize : ℝ) := by
    have hsmall_j : ∀ j ∈ smallJ, rpProb p (case4j j) ≤ (qParam p) ^ 2 := fun j hj => by
      have hb : rpProb p (Bj φ₁ Finset.univ j) ≤ qParam p := (mem_filter.mp hj).2
      calc
        rpProb p (case4j j) ≤ rpProb p (Cj φ₁ Finset.univ j) :=
              rpProb_mono hp0 hp1.le (filter_subset _ _)
        _ ≤ qParam p * rpProb p (Bj φ₁ Finset.univ j) :=
              rpProb_Cj_le_qParam_mul_Bj hp0 hp1 isFilter_univ j
        _ ≤ qParam p * qParam p := mul_le_mul_of_nonneg_left hb (qParam_nonneg hp0 hp1)
        _ = (qParam p) ^ 2 := by ring
    exact sum_filter_le_mul_leafSize ((qParam p) ^ 2) (sq_nonneg _) smallP
      (fun j => rpProb p (case4j j)) hsmall_j
  have hlarge_sum : ∑ j ∈ largeJ, rpProb p (case4j j) ≤ rpProb p (case6 φ₁ φ₂) := by
    have hlarge_j : ∀ j ∈ largeJ, rpProb p (case4j j) ≤
        rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) * rpProb p (Bj φ₁ Finset.univ j) := by
      intro j hj
      have hb : qParam p < rpProb p (Bj φ₁ Finset.univ j) := not_le.mp (mem_filter.mp hj).2
      have hnn := rpProb_nonneg hp0 hp1.le (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂)
      calc
        rpProb p (case4j j) ≤ qParam p * rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) :=
              rpProb_case4j_le_qParam_mul hp0 hp1 j
        _ ≤ rpProb p (Bj φ₁ Finset.univ j) *
              rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) := mul_le_mul_of_nonneg_right hb.le hnn
        _ = rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) *
              rpProb p (Bj φ₁ Finset.univ j) := mul_comm _ _
    have hswap := sum_rpProb_Aj_inter_mul_Bj_le hp0 hp1.le φ₁ Finset.univ (case6 φ₁ φ₂)
    calc
      ∑ j ∈ largeJ, rpProb p (case4j j)
          ≤ ∑ j ∈ largeJ,
              rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) * rpProb p (Bj φ₁ Finset.univ j) :=
            Finset.sum_le_sum hlarge_j
      _ ≤ ∑ j : φ₁.Leaf,
            rpProb p (Aj φ₁ Finset.univ j ∩ case6 φ₁ φ₂) * rpProb p (Bj φ₁ Finset.univ j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun j _ _ => mul_nonneg (rpProb_nonneg hp0 hp1.le _) (rpProb_nonneg hp0 hp1.le _)
      _ ≤ rpProb p (case6 φ₁ φ₂) * rpProb p (Bset φ₁ Finset.univ) := hswap
      _ ≤ rpProb p (case6 φ₁ φ₂) * 1 := mul_le_mul_of_nonneg_left
            (rpProb_le_one hp0 hp1.le _) (rpProb_nonneg hp0 hp1.le _)
      _ = rpProb p (case6 φ₁ φ₂) := mul_one _
  have hsplit := sum_filter_add_sum_filter_not (fun j => rpProb p (case4j j)) smallP
  linarith

private theorem orderedPairs_card {n : ℕ} (S : Finset (Fin n)) :
    2 * (((S ×ˢ S).filter fun p => p.1 < p.2).card : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
  let ltSet := (S ×ˢ S).filter fun p => p.1 < p.2
  let eqSet := (S ×ˢ S).filter fun p => p.1 = p.2
  let gtSet := (S ×ˢ S).filter fun p => p.2 < p.1
  have hgt_eq : gtSet.card = ltSet.card :=
    Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        simp only [gtSet, ltSet, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun p₁ _ p₂ _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      (fun p hp => by
        simp only [ltSet, gtSet, mem_filter, mem_product] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
  have heq_card : eqSet.card = S.card :=
    Finset.card_bij (fun p _ => p.1)
      (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
      (fun p₁ hp1 p₂ hp2 heq => by
        simp only [eqSet, mem_filter] at hp1 hp2
        exact Prod.ext heq (hp1.2.symm.trans (heq.trans hp2.2)))
      (fun x hx => ⟨(x, x), by simp [eqSet, hx], rfl⟩)
  have hunion : S ×ˢ S = ltSet ∪ eqSet ∪ gtSet := by
    ext p
    simp only [ltSet, eqSet, gtSet, mem_union, mem_filter, mem_product]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint ltSet eqSet := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [ltSet, eqSet, mem_filter] at h1 h2; exact ne_of_lt h1.2 h2.2
  have hd2 : Disjoint (ltSet ∪ eqSet) gtSet := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [ltSet, eqSet, gtSet, mem_union, mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> [exact lt_asymm h1.2 h2.2; exact ne_of_gt h2.2 h1.2]
  have hcard : S.card * S.card = 2 * ltSet.card + S.card := by
    rw [← Finset.card_product, hunion, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hgt_eq, heq_card]
    ring
  have hcr : (S.card : ℝ) * (S.card : ℝ) = 2 * (ltSet.card : ℝ) + (S.card : ℝ) := by
    exact_mod_cast hcard
  linarith

private def case3j (φ₁ φ₂ : DMFormula n) (j : φ₁.Leaf) :
    Finset (PartialAssignment (Fin n)) :=
  (Cj φ₁ Finset.univ j).filter fun ρ =>
    (simplifyRestrict ρ φ₂).leafSize = 1 ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars

private def EjSet (φ₁ φ₂ : DMFormula n) (j : φ₁.Leaf) (neg₂ : Bool) :
    Finset (PartialAssignment (Fin n)) :=
  (case3j φ₁ φ₂ j).filter fun ρ => ∃ k, simplifyRestrict ρ φ₂ = .lit k neg₂

private def UjSet (φ₁ φ₂ : DMFormula n) (j : φ₁.Leaf) (neg₂ : Bool) :
    Finset (PartialAssignment (Fin n)) :=
  (Cj φ₁ Finset.univ j).filter fun π => simplifyRestrict π φ₂ = .const (!neg₂)

private def CritSet (φ₁ φ₂ : DMFormula n) (j : φ₁.Leaf) (neg₂ : Bool)
    (π : PartialAssignment (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun k =>
    π k = some true ∧ update π k none ∈ EjSet φ₁ φ₂ j neg₂ ∧
      simplifyRestrict (update π k none) φ₂ = .lit k neg₂

private def critVars2 (φ₂ : DMFormula n) (σ : PartialAssignment (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun k =>
    σ k = none ∧ (simplifyRestrict (update σ k (some true)) φ₂).leafSize = 1

private def goodSigmas (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  (case6 φ₁ φ₂ ∪ sizeGe φ₁ 2).filter fun σ => (critVars2 φ₂ σ).card = 2

private def alphaCrit (φ₂ : DMFormula n) (σ : PartialAssignment (Fin n)) :
    PartialAssignment (Fin n) :=
  if h : (critVars2 φ₂ σ).Nonempty then update σ ((critVars2 φ₂ σ).min' h) (some true) else σ

private def makeSigma {φ₁ : DMFormula n} (j : φ₁.Leaf) (π : PartialAssignment (Fin n))
    (k₁ k₂ : Fin n) :
    PartialAssignment (Fin n) :=
  update (update (update π k₁ none) k₂ none) j.var (some j.neg)

private theorem case3j_exists_neg2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ₁ φ₂ : DMFormula n} (j : φ₁.Leaf) :
    ∃ neg₂ : Bool, rpProb p (case3j φ₁ φ₂ j) / 2 ≤ rpProb p (EjSet φ₁ φ₂ j neg₂) := by
  have hE_cov : case3j φ₁ φ₂ j ⊆ EjSet φ₁ φ₂ j false ∪ EjSet φ₁ φ₂ j true := by
    intro ρ hρ
    have hs1 : (simplifyRestrict ρ φ₂).leafSize = 1 := (mem_filter.mp hρ).2.1
    obtain ⟨k, neg₂, hlit₂⟩ := (isConstOrNoConst_simplifyRestrict ρ φ₂).eq_lit_of_leafSize_eq_one
      hs1
    cases neg₂
    · exact mem_union_left _ (mem_filter.mpr ⟨hρ, k, hlit₂⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hρ, k, hlit₂⟩)
  have hE_sum := (rpProb_mono hp0 hp1 hE_cov).trans
    (rpProb_union_le hp0 hp1 (EjSet φ₁ φ₂ j false) (EjSet φ₁ φ₂ j true))
  rcases le_or_gt (rpProb p (case3j φ₁ φ₂ j) / 2) (rpProb p (EjSet φ₁ φ₂ j false)) with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, by linarith⟩

private theorem completeTrue_update_update_eq {ρ : PartialAssignment (Fin n)}
    {jvar k : Fin n} (hk_free : ρ k = none) (hkj : k ≠ jvar) (b : Bool) :
    completeTrue (update (update ρ k (some true)) jvar (some b)) =
      completeTrue (update ρ jvar (some b)) := by
  funext r
  by_cases hrj : r = jvar
  · simp [hrj, completeTrue]
  · by_cases hrk : r = k
    · simp [hrk, completeTrue, hk_free, hkj]
    · simp [hrj, hrk, completeTrue]

private theorem case3j_to_Uj_crit {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {ρ : PartialAssignment (Fin n)} (hρ : ρ ∈ EjSet φ₁ φ₂ j neg₂) :
    ∃ k : Fin n, simplifyRestrict ρ φ₂ = .lit k neg₂ ∧
      update ρ k (some true) ∈ UjSet φ₁ φ₂ j neg₂ ∧
      k ∈ CritSet φ₁ φ₂ j neg₂ (update ρ k (some true)) := by
  rcases mem_filter.mp hρ with ⟨h3j, k, hk_lit⟩
  rcases mem_filter.mp h3j with ⟨hCj, _, hnotin⟩
  rcases mem_filter.mp hCj with ⟨_, hlit1, hL, hR⟩
  have hk_free : ρ k = none := eq_none_of_simplifyRestrict_eq_lit hk_lit
  have hj_free : ρ j.var = none := eq_none_of_simplifyRestrict_eq_lit hlit1
  have hkj : k ≠ j.var := fun h => by subst h; rw [hk_lit] at hnotin; exact hnotin (by simp)
  let π := update ρ k (some true)
  have hext_π := update_extends_of_eq_none hk_free (some true)
  have hsr1 : simplifyRestrict π φ₁ = .lit j.var j.neg := by
    rw [simplifyRestrict_of_extends hext_π φ₁, hlit1, simplifyRestrict_lit]
    rw [update_of_ne hkj.symm, hj_free]
  have hsr2 : simplifyRestrict π φ₂ = .const (!neg₂) := by
    rw [simplifyRestrict_of_extends hext_π φ₂, hk_lit, simplifyRestrict_lit]
    rw [update_self]; cases neg₂ <;> rfl
  have hπ_Cj : π ∈ Cj φ₁ Finset.univ j := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [hsr1]⟩, hsr1, ?_, ?_⟩
    · rwa [completeTrue_update_update_eq hk_free hkj]
    · rwa [completeTrue_update_update_eq hk_free hkj]
  have hπ_un : update π k none = ρ := by
    funext r; by_cases hrk : r = k <;> simp [π, hrk, hk_free]
  refine ⟨k, hk_lit, mem_filter.mpr ⟨hπ_Cj, hsr2⟩,
    mem_filter.mpr ⟨mem_univ k, by simp, ?_, ?_⟩⟩ <;> rwa [hπ_un]

private theorem rpProb_Ej_eq_sum_crit {p : ℝ} (hp1 : p < 1) {φ₁ φ₂ : DMFormula n}
    (j : φ₁.Leaf) (neg₂ : Bool) :
    rpProb p (EjSet φ₁ φ₂ j neg₂) =
      ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
        qParam p * rpWeight p π * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ) := by
  have hBij : ∀ ρ ∈ EjSet φ₁ φ₂ j neg₂, ∃ k : Fin n, simplifyRestrict ρ φ₂ = .lit k neg₂ ∧
      update ρ k (some true) ∈ UjSet φ₁ φ₂ j neg₂ ∧
      k ∈ CritSet φ₁ φ₂ j neg₂ (update ρ k (some true)) :=
    fun _ hρ => case3j_to_Uj_crit hρ
  let P := (UjSet φ₁ φ₂ j neg₂).sigma (CritSet φ₁ φ₂ j neg₂)
  have hP_card : ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
      qParam p * rpWeight p π * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ) =
      ∑ x ∈ P, qParam p * rpWeight p x.1 := by
    symm; dsimp only [P]; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]
  rw [hP_card]
  unfold rpProb
  refine Finset.sum_bij' (fun ρ hρ => ⟨update ρ (hBij ρ hρ).choose (some true),
      (hBij ρ hρ).choose⟩) (fun x _ => update x.1 x.2 none)
    (fun ρ hρ => mem_sigma.mpr ⟨(hBij ρ hρ).choose_spec.2.1, (hBij ρ hρ).choose_spec.2.2⟩)
    (fun x hx => (mem_filter.mp (mem_sigma.mp hx).2).2.2.1)
    (fun ρ hρ => by
      have hk_free := eq_none_of_simplifyRestrict_eq_lit (hBij ρ hρ).choose_spec.1
      funext r; by_cases hr : r = (hBij ρ hρ).choose <;> simp [hr, hk_free])
    (fun x hx => by
      have hmem := mem_filter.mp (mem_sigma.mp hx).2
      let ρ := update x.1 x.2 none
      have hρE : ρ ∈ EjSet φ₁ φ₂ j neg₂ := hmem.2.2.1
      have hk_eq : (hBij ρ hρE).choose = x.2 := by
        have heq := (hBij ρ hρE).choose_spec.1.symm.trans hmem.2.2.2
        injection heq
      have hx_up : update ρ x.2 (some true) = x.1 := by
        funext r; by_cases hr : r = x.2 <;> simp [ρ, hr, hmem.2.1]
      exact Sigma.ext (by rw [hk_eq]; exact hx_up) (heq_of_eq hk_eq))
    (fun ρ hρ => rpWeight_eq_qParam_mul_update hp1.ne
      (eq_none_of_simplifyRestrict_eq_lit (hBij ρ hρ).choose_spec.1) true)

private theorem sum_crit_sq_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hp0_pos : 0 < qParam p)
    {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    (hEj_eq : rpProb p (EjSet φ₁ φ₂ j neg₂) =
      ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
        qParam p * rpWeight p π * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ))
    (hc_pos : 0 < rpProb p (Cj φ₁ Finset.univ j)) :
    (rpProb p (EjSet φ₁ φ₂ j neg₂)) ^ 2 /
        ((qParam p) ^ 2 * rpProb p (Cj φ₁ Finset.univ j)) ≤
      ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
        rpWeight p π * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ) ^ 2 := by
  let Uj := UjSet φ₁ φ₂ j neg₂
  let Crit := CritSet φ₁ φ₂ j neg₂
  let X := rpProb p (EjSet φ₁ φ₂ j neg₂)
  let q := qParam p
  have hCS_raw := Finset.sum_mul_sq_le_sq_mul_sq Uj
    (fun π => Real.sqrt (rpWeight p π))
    (fun π => Real.sqrt (rpWeight p π) * ((Crit π).card : ℝ))
  have hlhs : ∑ π ∈ Uj, Real.sqrt (rpWeight p π) *
      (Real.sqrt (rpWeight p π) * ((Crit π).card : ℝ)) = X / q := by
    have hrw1 : ∀ π ∈ Uj, Real.sqrt (rpWeight p π) *
        (Real.sqrt (rpWeight p π) * ((Crit π).card : ℝ)) =
        rpWeight p π * ((Crit π).card : ℝ) := fun π _ => by
      rw [← mul_assoc, Real.mul_self_sqrt (rpWeight_nonneg hp0 hp1.le π)]
    have hrw2 : X = q * ∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) := by
      dsimp only [X, Uj, Crit]; rw [hEj_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun π _ => by ring
    rw [Finset.sum_congr rfl hrw1, hrw2, mul_div_cancel_left₀ _ hp0_pos.ne']
  have hr1 : ∑ π ∈ Uj, (Real.sqrt (rpWeight p π)) ^ 2 = rpProb p Uj :=
    Finset.sum_congr rfl fun π _ => Real.sq_sqrt (rpWeight_nonneg hp0 hp1.le π)
  have hr2 : ∑ π ∈ Uj, (Real.sqrt (rpWeight p π) * ((Crit π).card : ℝ)) ^ 2 =
      ∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun π _ => by
      rw [mul_pow, Real.sq_sqrt (rpWeight_nonneg hp0 hp1.le π)]
  rw [hlhs, hr1, hr2] at hCS_raw
  have hUj_le : rpProb p Uj ≤ rpProb p (Cj φ₁ Finset.univ j) :=
    rpProb_mono hp0 hp1.le (filter_subset _ _)
  have hsum_nn : 0 ≤ ∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2 :=
    Finset.sum_nonneg fun π _ => mul_nonneg (rpWeight_nonneg hp0 hp1.le π) (sq_nonneg _)
  have h1 : (X / q) ^ 2 ≤ rpProb p (Cj φ₁ Finset.univ j) *
      ∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2 :=
    hCS_raw.trans (mul_le_mul_of_nonneg_right hUj_le hsum_nn)
  rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hp0_pos) hc_pos)]
  calc
    X ^ 2 = q ^ 2 * (X / q) ^ 2 := by
          rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hp0_pos.ne')]
    _ ≤ q ^ 2 * (rpProb p (Cj φ₁ Finset.univ j) *
          ∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg q)
    _ = (∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2) *
          (q ^ 2 * rpProb p (Cj φ₁ Finset.univ j)) := by ring

private theorem two_mul_case3j_le_sum_pairs {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    (hmb : 20 * qParam p * rpProb p (Cj φ₁ Finset.univ j) <
      rpProb p (case3j φ₁ φ₂ j) * rpProb p (Bj φ₁ Finset.univ j))
    (hm_pos : 0 < rpProb p (case3j φ₁ φ₂ j)) (hb_pos : 0 < rpProb p (Bj φ₁ Finset.univ j))
    (hc_pos : 0 < rpProb p (Cj φ₁ Finset.univ j))
    (hX_lo : rpProb p (case3j φ₁ φ₂ j) / 2 ≤ rpProb p (EjSet φ₁ φ₂ j neg₂))
    (hEj_eq : rpProb p (EjSet φ₁ φ₂ j neg₂) =
      ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
        qParam p * rpWeight p π * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ)) :
    2 * rpProb p (case3j φ₁ φ₂ j) ≤ rpProb p (Bj φ₁ Finset.univ j) *
      ∑ π ∈ UjSet φ₁ φ₂ j neg₂, qParam p * rpWeight p π *
        (((CritSet φ₁ φ₂ j neg₂ π ×ˢ CritSet φ₁ φ₂ j neg₂ π).filter
          fun r => r.1 < r.2).card : ℝ) := by
  let Uj := UjSet φ₁ φ₂ j neg₂
  let Crit := CritSet φ₁ φ₂ j neg₂
  let q := qParam p
  let X := rpProb p (EjSet φ₁ φ₂ j neg₂)
  have hq_pos : 0 < q := by
    by_contra h
    have h0 : qParam p = 0 := le_antisymm (not_lt.mp h) (qParam_nonneg hp0 hp1)
    have hcb := rpProb_Cj_le_qParam_mul_Bj hp0 hp1 isFilter_univ j
    rw [h0, zero_mul] at hcb
    linarith
  have hsum_sq_ge := sum_crit_sq_ge hp0 hp1 hq_pos hEj_eq hc_pos
  let pairCount : PartialAssignment (Fin n) → ℝ := fun π =>
    (((Crit π ×ˢ Crit π).filter fun r => r.1 < r.2).card : ℝ)
  have hsum_pairs : ∑ π ∈ Uj, q * rpWeight p π * pairCount π =
      (q / 2) * (∑ π ∈ Uj, rpWeight p π * ((Crit π).card : ℝ) ^ 2) - X / 2 := by
    have hpc : ∀ π, 2 * pairCount π = ((Crit π).card : ℝ) ^ 2 - ((Crit π).card : ℝ) := fun π => by
      have := orderedPairs_card (Crit π); dsimp only [pairCount]; linarith
    have hx2 : X / 2 = (1 / 2) * ∑ π ∈ Uj, q * rpWeight p π * ((Crit π).card : ℝ) := by
      dsimp only [X, Uj, Crit, q]; rw [← hEj_eq]; ring
    rw [hx2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    calc
      q * rpWeight p π * pairCount π = (q * rpWeight p π / 2) * (2 * pairCount π) := by ring
      _ = (q * rpWeight p π / 2) * (((Crit π).card : ℝ) ^ 2 - ((Crit π).card : ℝ)) := by rw [hpc π]
      _ = q / 2 * (rpWeight p π * ((Crit π).card : ℝ) ^ 2) -
            1 / 2 * (q * rpWeight p π * ((Crit π).card : ℝ)) := by ring
  have hsum_pairs_lb : X ^ 2 / (2 * q * rpProb p (Cj φ₁ Finset.univ j)) - X / 2 ≤
      ∑ π ∈ Uj, q * rpWeight p π * pairCount π := by
    rw [hsum_pairs]
    have hmul := mul_le_mul_of_nonneg_left hsum_sq_ge (by positivity : 0 ≤ q / 2)
    have hl : (q / 2) * (X ^ 2 / (q ^ 2 * rpProb p (Cj φ₁ Finset.univ j))) =
        X ^ 2 / (2 * q * rpProb p (Cj φ₁ Finset.univ j)) := by field_simp [hq_pos.ne']
    linarith
  have hX_quad : (rpProb p (case3j φ₁ φ₂ j) / 2) ^ 2 ≤ X ^ 2 := by nlinarith [hX_lo, hm_pos]
  have hX_le_m : X ≤ rpProb p (case3j φ₁ φ₂ j) := rpProb_mono hp0 hp1.le (filter_subset _ _)
  have hdiv : rpProb p (case3j φ₁ φ₂ j) ^ 2 / (8 * q * rpProb p (Cj φ₁ Finset.univ j)) ≤
      X ^ 2 / (2 * q * rpProb p (Cj φ₁ Finset.univ j)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hX_quad, mul_pos hq_pos hc_pos]
  have h52_gt : (5 / 2 : ℝ) * rpProb p (case3j φ₁ φ₂ j) ≤
      rpProb p (Bj φ₁ Finset.univ j) *
        (rpProb p (case3j φ₁ φ₂ j) ^ 2 / (8 * q * rpProb p (Cj φ₁ Finset.univ j))) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [hmb, hm_pos]
  have hhalf : rpProb p (Bj φ₁ Finset.univ j) * (X / 2) ≤ rpProb p (case3j φ₁ φ₂ j) / 2 := by
    nlinarith [rpProb_le_one hp0 hp1.le (Bj φ₁ Finset.univ j), hb_pos.le, hX_le_m]
  have hmul_b := mul_le_mul_of_nonneg_left hsum_pairs_lb hb_pos.le
  have hstep2 := mul_le_mul_of_nonneg_left hdiv hb_pos.le
  linarith

private theorem makeSigma_symm {φ₁ : DMFormula n} (j : φ₁.Leaf) (π : PartialAssignment (Fin n))
    {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    makeSigma j π k₁ k₂ = makeSigma j π k₂ k₁ := by
  funext r
  by_cases hrj : r = j.var
  · subst hrj; simp [makeSigma]
  · by_cases hr1 : r = k₁
    · subst hr1; simp [makeSigma, hrj, hne]
    · by_cases hr2 : r = k₂
      · subst hr2; simp [makeSigma, hrj, hne.symm]
      · simp [makeSigma, hrj, hr1, hr2]

private theorem makeSigma_update_fst {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {π : PartialAssignment (Fin n)} {k₁ k₂ : Fin n}
    (hk₁ : π k₁ = some true)
    (hjk₁ : j.var ≠ k₁) (hjk₂ : j.var ≠ k₂) (hk_ne : k₁ ≠ k₂)
    (hj_free : π j.var = none)
    (hρ2_E : update π k₂ none ∈ EjSet φ₁ φ₂ j neg₂)
    (hρ2_lit : simplifyRestrict (update π k₂ none) φ₂ = .lit k₂ neg₂) :
    update (makeSigma j π k₁ k₂) k₁ (some true) = update (update π k₂ none) j.var (some j.neg) ∧
      simplifyRestrict (update (makeSigma j π k₁ k₂) k₁ (some true)) φ₂ = .lit k₂ neg₂ ∧
      update (makeSigma j π k₁ k₂) k₁ (some true) ∈ Aj φ₁ Finset.univ j := by
  let ρ₂ := update π k₂ none
  let σ := makeSigma j π k₁ k₂
  have hup : update σ k₁ (some true) = update ρ₂ j.var (some j.neg) := by
    funext r
    by_cases hrj : r = j.var
    · subst hrj; dsimp only [σ, makeSigma]; rw [update_of_ne hjk₁, update_self, update_self]
    · by_cases hr2 : r = k₂
      · subst hr2; dsimp only [σ, makeSigma, ρ₂]
        rw [update_of_ne hk_ne.symm, update_of_ne hrj, update_self, update_of_ne hrj, update_self]
      · by_cases hr1 : r = k₁
        · subst hr1; dsimp only [σ, makeSigma, ρ₂]
          rw [update_self, update_of_ne hrj, update_of_ne hr2, hk₁]
        · dsimp only [σ, makeSigma, ρ₂]
          rw [update_of_ne hr1, update_of_ne hrj, update_of_ne hr2,
            update_of_ne hr1, update_of_ne hrj, update_of_ne hr2]
  have hρ2_3 := mem_filter.mp (mem_filter.mp hρ2_E).1
  have hρ2_C := mem_filter.mp hρ2_3.1
  have hj_ρ2 : ρ₂ j.var = none := by simp [ρ₂, hj_free, hjk₂]
  have hsr2_up : simplifyRestrict (update σ k₁ (some true)) φ₂ = .lit k₂ neg₂ := by
    rw [hup, simplifyRestrict_update_of_free_not_mem_vars hj_ρ2 hρ2_3.2.2 j.neg, hρ2_lit]
  have hsr1_false : simplifyRestrict (update ρ₂ j.var (some j.neg)) φ₁ = .const false := by
    have hext := update_extends_of_eq_none
      (eq_none_of_simplifyRestrict_eq_lit hρ2_C.2.1) (some j.neg)
    rw [simplifyRestrict_of_extends hext φ₁, hρ2_C.2.1, simplifyRestrict_lit, update_self]
    cases j.neg <;> rfl
  refine ⟨hup, hsr2_up, ?_⟩
  rw [hup]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hsr1_false⟩, hρ2_C.2.2.1⟩

private theorem mem_vars_of_update_single_lit {φ₂ : DMFormula n}
    {σ : PartialAssignment (Fin n)} {k₁ k₂ : Fin n} {neg₂ : Bool}
    (hfree : σ k₁ = none)
    (hsr : simplifyRestrict (update σ k₁ (some true)) φ₂ = .lit k₂ neg₂) :
    k₂ ∈ (simplifyRestrict σ φ₂).vars := by
  have hcomp := compatible_single_of_eq_none (b := true) hfree
  have hs := vars_simplifyRestrict_subset (single k₁ true) (simplifyRestrict σ φ₂)
  rw [simplifyRestrict_simplifyRestrict hcomp.symm φ₂, union_single_eq_update hfree, hsr] at hs
  exact hs (by simp)

private theorem mem_vars_of_tau_branch {φ₂ : DMFormula n}
    {σ τ ρ₂ : PartialAssignment (Fin n)} {jvar r k₁ k₂ : Fin n} {jneg neg₂ : Bool}
    (hrk₁ : r ≠ k₁) (hrk₂ : r ≠ k₂) (hrj : r ≠ jvar)
    (hτ : τ = update σ r (some true)) (hσ_free : σ k₁ = none)
    (hup_k1 : update σ k₁ (some true) = update ρ₂ jvar (some jneg))
    (hsr_inner : simplifyRestrict (update ρ₂ jvar (some jneg)) φ₂ = .lit k₂ neg₂)
    (hρ2_r : ρ₂ r = none) :
    k₂ ∈ (simplifyRestrict τ φ₂).vars := by
  have hτ_free : τ k₁ = none := by simp [hτ, hrk₁.symm, hσ_free]
  have hτ_up : update τ k₁ (some true) = update (update ρ₂ jvar (some jneg)) r (some true) := by
    funext m
    by_cases hmr : m = r
    · subst hmr; rw [hτ, update_of_ne hrk₁, update_self, update_self]
    · by_cases hm1 : m = k₁
      · rw [hm1, hτ, update_of_ne hrk₁.symm, update_self,
          ← update_self (f := σ) k₁ (some true), hup_k1]
      · rw [hτ, update_of_ne hm1, update_of_ne hmr, update_of_ne hmr,
          ← update_of_ne hm1 (f := σ) (v := some true), hup_k1]
  have hr_free2 : (update ρ₂ jvar (some jneg)) r = none := by simp [update_of_ne hrj, hρ2_r]
  have hsr' : simplifyRestrict (single k₁ true) (simplifyRestrict τ φ₂) = .lit k₂ neg₂ := by
    have hcomp := compatible_single_of_eq_none (b := true) hτ_free
    rw [simplifyRestrict_simplifyRestrict hcomp.symm φ₂, union_single_eq_update hτ_free, hτ_up,
      simplifyRestrict_update_of_free_not_mem_vars hr_free2
        (by rw [hsr_inner]; simp [hrk₂]) true, hsr_inner]
  have hin := vars_simplifyRestrict_subset (single k₁ true) (simplifyRestrict τ φ₂)
  rw [hsr'] at hin
  exact hin (by simp)

private theorem two_le_leafSize_of_pair_subset_vars {φ : DMFormula n} {k₁ k₂ : Fin n}
    (hk_ne : k₁ ≠ k₂) (h1 : k₁ ∈ φ.vars) (h2 : k₂ ∈ φ.vars) : 2 ≤ φ.leafSize := by
  have hsub : {k₁, k₂} ⊆ φ.vars := by
    intro m hm; simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  exact (Finset.card_pair hk_ne ▸ Finset.card_le_card hsub).trans
    (DMFormula.card_vars_le_leafSize _)

private theorem makeSigma_critVars2_eq {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {π : PartialAssignment (Fin n)} {k₁ k₂ : Fin n}
    (hk₁ : π k₁ = some true) (hk₂ : π k₂ = some true)
    (hjk₁ : j.var ≠ k₁) (hjk₂ : j.var ≠ k₂) (hk_ne : k₁ ≠ k₂) (hj_free : π j.var = none)
    (hρ1_E : update π k₁ none ∈ EjSet φ₁ φ₂ j neg₂)
    (hρ1_lit : simplifyRestrict (update π k₁ none) φ₂ = .lit k₁ neg₂)
    (hρ2_E : update π k₂ none ∈ EjSet φ₁ φ₂ j neg₂)
    (hρ2_lit : simplifyRestrict (update π k₂ none) φ₂ = .lit k₂ neg₂) :
    critVars2 φ₂ (makeSigma j π k₁ k₂) = {k₁, k₂} := by
  let σ := makeSigma j π k₁ k₂
  change critVars2 φ₂ σ = {k₁, k₂}
  have hσ_k1 : σ k₁ = none := by
    dsimp only [σ, makeSigma]; rw [update_of_ne hjk₁.symm, update_of_ne hk_ne, update_self]
  have hσ_k2 : σ k₂ = none := by
    dsimp only [σ, makeSigma]; rw [update_of_ne hjk₂.symm, update_self]
  have hσ_j : σ j.var = some j.neg := by simp [σ, makeSigma]
  have hp1 := makeSigma_update_fst hk₁ hjk₁ hjk₂ hk_ne hj_free hρ2_E hρ2_lit
  have hp2 := makeSigma_symm j π hk_ne ▸
    makeSigma_update_fst hk₂ hjk₂ hjk₁ hk_ne.symm hj_free hρ1_E hρ1_lit
  ext r
  simp only [critVars2, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hr_free, hr_sz⟩
    by_contra hr_not
    rcases not_or.mp hr_not with ⟨hrk₁, hrk₂⟩
    have hrj : r ≠ j.var := fun h => by rw [h, hσ_j] at hr_free; cases hr_free
    have hπ_r : π r = none := by
      dsimp only [σ, makeSigma] at hr_free
      rwa [update_of_ne hrj, update_of_ne hrk₂, update_of_ne hrk₁] at hr_free
    have h1_in := mem_vars_of_tau_branch hrk₂ hrk₁ hrj rfl hσ_k2 hp2.1 (hp2.1 ▸ hp2.2.1)
      (by simp [hrk₁, hπ_r])
    have h2_in := mem_vars_of_tau_branch hrk₁ hrk₂ hrj rfl hσ_k1 hp1.1 (hp1.1 ▸ hp1.2.1)
      (by simp [hrk₂, hπ_r])
    have hle_sz := two_le_leafSize_of_pair_subset_vars hk_ne h1_in h2_in
    omega
  · rintro (rfl | rfl)
    · exact ⟨hσ_k1, by dsimp only [σ]; simp [hp1.2.1]⟩
    · exact ⟨hσ_k2, by dsimp only [σ]; simp [hp2.2.1]⟩

private theorem mem_vars_of_update_eq_const_false {φ₁ : DMFormula n}
    {σ : PartialAssignment (Fin n)} {k : Fin n} (hk_free : σ k = none)
    (hσnc : (simplifyRestrict σ φ₁).NoConst)
    (hfalse : simplifyRestrict (update σ k (some true)) φ₁ = .const false) :
    k ∈ (simplifyRestrict σ φ₁).vars := by
  by_contra hnotin
  have hcomp := compatible_single_of_eq_none (b := true) hk_free
  have hsame : simplifyRestrict (update σ k (some true)) φ₁ = simplifyRestrict σ φ₁ := by
    rw [← union_single_eq_update hk_free, ← simplifyRestrict_simplifyRestrict hcomp.symm φ₁,
      simplifyRestrict_single_of_not_mem_vars true hnotin]
  rw [hfalse] at hsame; rw [← hsame] at hσnc; exact hσnc

private theorem makeSigma_props {p : ℝ} (hp1 : p < 1) (hq_pos : 0 < qParam p)
    {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {t : Σ _ : PartialAssignment (Fin n), Fin n × Fin n}
    (ht : t ∈ (UjSet φ₁ φ₂ j neg₂).sigma
      (fun π' => (CritSet φ₁ φ₂ j neg₂ π' ×ˢ CritSet φ₁ φ₂ j neg₂ π').filter fun r => r.1 < r.2)) :
    makeSigma j t.1 t.2.1 t.2.2 ∈ goodSigmas φ₁ φ₂ ∧
      critVars2 φ₂ (makeSigma j t.1 t.2.1 t.2.2) = {t.2.1, t.2.2} ∧
      update (makeSigma j t.1 t.2.1 t.2.2) t.2.1 (some true) ∈ Aj φ₁ Finset.univ j ∧
      rpWeight p (makeSigma j t.1 t.2.1 t.2.2) = qParam p * rpWeight p t.1 := by
  rcases t with ⟨π, k₁, k₂⟩
  rcases mem_sigma.mp ht with ⟨hπU, hk12⟩
  dsimp only at hπU hk12 ⊢
  rcases mem_filter.mp hπU with ⟨hπC, _⟩
  rcases mem_product.mp (mem_filter.mp hk12).1 with ⟨hk₁, hk₂⟩
  have hk_ne : k₁ ≠ k₂ := ne_of_lt (mem_filter.mp hk12).2
  rcases mem_filter.mp hk₁ with ⟨_, hπk₁, hρ1_E, hρ1_lit⟩
  rcases mem_filter.mp hk₂ with ⟨_, hπk₂, hρ2_E, hρ2_lit⟩
  have hj_free : π j.var = none := eq_none_of_simplifyRestrict_eq_lit (mem_filter.mp hπC).2.1
  have hjk₁ : j.var ≠ k₁ := fun h => by rw [h, hπk₁] at hj_free; cases hj_free
  have hjk₂ : j.var ≠ k₂ := fun h => by rw [h, hπk₂] at hj_free; cases hj_free
  let σ := makeSigma j π k₁ k₂
  change σ ∈ goodSigmas φ₁ φ₂ ∧ critVars2 φ₂ σ = {k₁, k₂} ∧
    update σ k₁ (some true) ∈ Aj φ₁ Finset.univ j ∧ rpWeight p σ = qParam p * rpWeight p π
  have hσ_k1 : σ k₁ = none := by
    dsimp only [σ, makeSigma]; rw [update_of_ne hjk₁.symm, update_of_ne hk_ne, update_self]
  have hσ_k2 : σ k₂ = none := by
    dsimp only [σ, makeSigma]; rw [update_of_ne hjk₂.symm, update_self]
  have hp1_res := makeSigma_update_fst hπk₁ hjk₁ hjk₂ hk_ne hj_free hρ2_E hρ2_lit
  have hp2_res := makeSigma_symm j π hk_ne ▸
    makeSigma_update_fst hπk₂ hjk₂ hjk₁ hk_ne.symm hj_free hρ1_E hρ1_lit
  have hcrit_eq := makeSigma_critVars2_eq hπk₁ hπk₂ hjk₁ hjk₂ hk_ne hj_free
    hρ1_E hρ1_lit hρ2_E hρ2_lit
  have hσ_sz2 : 2 ≤ (simplifyRestrict σ φ₂).leafSize := two_le_leafSize_of_pair_subset_vars
    hk_ne (mem_vars_of_update_single_lit hσ_k2 hp2_res.2.1)
    (mem_vars_of_update_single_lit hσ_k1 hp1_res.2.1)
  have hAj_f : ∀ r, update σ r (some true) ∈ Aj φ₁ Finset.univ j →
      simplifyRestrict (update σ r (some true)) φ₁ = .const false :=
    fun _ hr => (mem_filter.mp (mem_filter.mp hr).1).2
  have hσ_case : σ ∈ case6 φ₁ φ₂ ∪ sizeGe φ₁ 2 := by
    rcases isConstOrNoConst_simplifyRestrict σ φ₁ with ⟨b, hb⟩ | hσnc
    · have hfalse' : simplifyRestrict (update σ k₁ (some true)) φ₁ = .const b := by
        rw [simplifyRestrict_of_extends (update_extends_of_eq_none hσ_k1 (some true)) φ₁, hb,
          simplifyRestrict_const]
      rw [hAj_f k₁ hp1_res.2.2] at hfalse'
      cases DMFormula.const.inj hfalse'
      exact mem_union_left _ (by simp [case6, hb, hσ_sz2])
    · have h1 := mem_vars_of_update_eq_const_false hσ_k1 hσnc (hAj_f k₁ hp1_res.2.2)
      have h2 := mem_vars_of_update_eq_const_false hσ_k2 hσnc (hAj_f k₂ hp2_res.2.2)
      exact mem_union_right _ (by
        simpa only [sizeGe, mem_filter, mem_univ, true_and] using
          two_le_leafSize_of_pair_subset_vars hk_ne h1 h2)
  have hw : rpWeight p σ = qParam p * rpWeight p π := by
    let π' := update (update π k₁ none) k₂ none
    have h1 : rpWeight p (update π k₁ none) = qParam p * rpWeight p π := by
      have h := rpWeight_eq_qParam_mul_update hp1.ne
        (show (update π k₁ none) k₁ = none by simp) true
      rwa [show update (update π k₁ none) k₁ (some true) = π from
        funext fun m => by by_cases hm : m = k₁ <;> simp [hm, hπk₁]] at h
    have h2 : rpWeight p π' = qParam p * rpWeight p (update π k₁ none) := by
      have h := rpWeight_eq_qParam_mul_update hp1.ne (show π' k₂ = none by simp [π']) true
      rwa [show update π' k₂ (some true) = update π k₁ none from
        funext fun m => by by_cases hm : m = k₂ <;> simp [π', hm, hk_ne.symm, hπk₂]] at h
    have h3 : rpWeight p π' = qParam p * rpWeight p σ :=
      rpWeight_eq_qParam_mul_update hp1.ne (by simp [π', hjk₁, hjk₂, hj_free]) j.neg
    exact mul_left_cancel₀ hq_pos.ne' (by rw [← h3, h2, h1])
  exact ⟨mem_filter.mpr ⟨hσ_case, by rw [hcrit_eq, Finset.card_pair hk_ne]⟩,
    hcrit_eq, hp1_res.2.2, hw⟩

private theorem makeSigma_injOn {p : ℝ} (hp1 : p < 1) (hq_pos : 0 < qParam p)
    {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool} :
    Set.InjOn (fun t : Σ _ : PartialAssignment (Fin n), Fin n × Fin n =>
        makeSigma j t.1 t.2.1 t.2.2)
      ↑((UjSet φ₁ φ₂ j neg₂).sigma
        (fun π => (CritSet φ₁ φ₂ j neg₂ π ×ˢ CritSet φ₁ φ₂ j neg₂ π).filter
          fun r => r.1 < r.2)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  dsimp only at heq
  have hp₁ := makeSigma_props hp1 hq_pos ht₁
  have hp₂ := makeSigma_props hp1 hq_pos ht₂
  have hcrit12 : ({t₁.2.1, t₁.2.2} : Finset (Fin n)) = {t₂.2.1, t₂.2.2} := by
    rw [← hp₁.2.1, ← hp₂.2.1, heq]
  have hlt1 : t₁.2.1 < t₁.2.2 := (mem_filter.mp (mem_sigma.mp ht₁).2).2
  have hlt2 : t₂.2.1 < t₂.2.2 := (mem_filter.mp (mem_sigma.mp ht₂).2).2
  have hk1_eq : t₁.2.1 = t₂.2.1 := by
    have hm1 : t₁.2.1 ∈ ({t₂.2.1, t₂.2.2} : Finset (Fin n)) := hcrit12 ▸ by simp
    have hm2 : t₂.2.1 ∈ ({t₁.2.1, t₁.2.2} : Finset (Fin n)) := hcrit12.symm ▸ by simp
    simp only [mem_insert, mem_singleton] at hm1 hm2
    rcases hm1 with h | h <;> rcases hm2 with h' | h' <;> omega
  have hk2_eq : t₁.2.2 = t₂.2.2 := by
    have hm1 : t₁.2.2 ∈ ({t₂.2.1, t₂.2.2} : Finset (Fin n)) := hcrit12 ▸ by simp
    simp only [mem_insert, mem_singleton] at hm1
    rcases hm1 with h | h
    · omega
    · exact h
  have hπ_eq : t₁.1 = t₂.1 := by
    rcases mem_sigma.mp ht₁ with ⟨h1U, hk12_1⟩
    rcases mem_sigma.mp ht₂ with ⟨h2U, hk12_2⟩
    have h1j := eq_none_of_simplifyRestrict_eq_lit (mem_filter.mp (mem_filter.mp h1U).1).2.1
    have h2j := eq_none_of_simplifyRestrict_eq_lit (mem_filter.mp (mem_filter.mp h2U).1).2.1
    have hk₁_t1 : t₁.1 t₁.2.1 = some true :=
      (mem_filter.mp (mem_product.mp (mem_filter.mp hk12_1).1).1).2.1
    have hk₂_t1 : t₁.1 t₁.2.2 = some true :=
      (mem_filter.mp (mem_product.mp (mem_filter.mp hk12_1).1).2).2.1
    have hk₁_t2 : t₂.1 t₂.2.1 = some true :=
      (mem_filter.mp (mem_product.mp (mem_filter.mp hk12_2).1).1).2.1
    have hk₂_t2 : t₂.1 t₂.2.2 = some true :=
      (mem_filter.mp (mem_product.mp (mem_filter.mp hk12_2).1).2).2.1
    funext r
    by_cases hrj : r = j.var
    · subst hrj; rw [h1j, h2j]
    · by_cases hr1 : r = t₁.2.1
      · subst hr1; rw [hk₁_t1, hk1_eq, hk₁_t2]
      · by_cases hr2 : r = t₁.2.2
        · subst hr2; rw [hk₂_t1, hk2_eq, hk₂_t2]
        · have hcongr := congrFun heq r
          simpa [makeSigma, hrj, hr1, hr2, ← hk1_eq, ← hk2_eq] using hcongr
  exact Sigma.ext hπ_eq (by simp [Prod.ext hk1_eq hk2_eq])

private theorem rpProb_case3j_large_exists_S {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf}
    (hmb : 20 * qParam p * rpProb p (Cj φ₁ Finset.univ j) <
      rpProb p (case3j φ₁ φ₂ j) * rpProb p (Bj φ₁ Finset.univ j)) :
    ∃ S : Finset (PartialAssignment (Fin n)), S ⊆ goodSigmas φ₁ φ₂ ∧
      (∀ σ ∈ S, alphaCrit φ₂ σ ∈ Aj φ₁ Finset.univ j) ∧
      2 * rpProb p (case3j φ₁ φ₂ j) ≤ rpProb p (Bj φ₁ Finset.univ j) * rpProb p S := by
  have hb0 : 0 ≤ rpProb p (Bj φ₁ Finset.univ j) := rpProb_nonneg hp0.le hp1.le _
  have hm0 : 0 ≤ rpProb p (case3j φ₁ φ₂ j) := rpProb_nonneg hp0.le hp1.le _
  have hq_pos : 0 < qParam p := div_pos (by linarith) (by linarith)
  have hmb_pos : 0 < rpProb p (case3j φ₁ φ₂ j) * rpProb p (Bj φ₁ Finset.univ j) :=
    lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) (qParam_nonneg hp0.le hp1))
      (rpProb_nonneg hp0.le hp1.le _)) hmb
  have hm_pos : 0 < rpProb p (case3j φ₁ φ₂ j) := by
    by_contra h
    have : rpProb p (case3j φ₁ φ₂ j) = 0 := le_antisymm (not_lt.mp h) hm0
    rw [this, zero_mul] at hmb_pos; exact lt_irrefl _ hmb_pos
  have hb_pos : 0 < rpProb p (Bj φ₁ Finset.univ j) := by
    by_contra h
    have : rpProb p (Bj φ₁ Finset.univ j) = 0 := le_antisymm (not_lt.mp h) hb0
    rw [this, mul_zero] at hmb_pos; exact lt_irrefl _ hmb_pos
  have hc_pos : 0 < rpProb p (Cj φ₁ Finset.univ j) :=
    lt_of_lt_of_le hm_pos (rpProb_mono hp0.le hp1.le (filter_subset _ _))
  obtain ⟨neg₂, hEj⟩ := case3j_exists_neg2 hp0.le hp1.le j (φ₁ := φ₁) (φ₂ := φ₂)
  have hEj_eq := rpProb_Ej_eq_sum_crit hp1 j neg₂ (φ₁ := φ₁) (φ₂ := φ₂)
  have hpairs_lb := two_mul_case3j_le_sum_pairs hp0.le hp1 hmb hm_pos hb_pos hc_pos hEj hEj_eq
  let Triples := (UjSet φ₁ φ₂ j neg₂).sigma fun π =>
    (CritSet φ₁ φ₂ j neg₂ π ×ˢ CritSet φ₁ φ₂ j neg₂ π).filter fun r => r.1 < r.2
  let S := Triples.image fun t => makeSigma j t.1 t.2.1 t.2.2
  have hS_sub : S ⊆ goodSigmas φ₁ φ₂ := fun σ hσ => by
    rcases mem_image.mp hσ with ⟨t, ht, rfl⟩; exact (makeSigma_props hp1 hq_pos ht).1
  have hS_Aj : ∀ σ ∈ S, alphaCrit φ₂ σ ∈ Aj φ₁ Finset.univ j := by
    intro σ hσ
    rcases mem_image.mp hσ with ⟨⟨π, k₁, k₂⟩, ht, rfl⟩
    have hp := makeSigma_props hp1 hq_pos ht
    have hlt : k₁ < k₂ := (mem_filter.mp (mem_sigma.mp ht).2).2
    have hne_crit : (critVars2 φ₂ (makeSigma j π k₁ k₂)).Nonempty := by
      rw [hp.2.1]; exact ⟨k₁, by simp⟩
    have hmin : (critVars2 φ₂ (makeSigma j π k₁ k₂)).min' hne_crit = k₁ := by
      refine le_antisymm (Finset.min'_le _ _ (hp.2.1 ▸ by simp))
        (Finset.le_min' _ _ _ fun y hy => ?_)
      rw [hp.2.1] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> [exact le_rfl; exact hlt.le]
    dsimp only [alphaCrit]; simp only [hne_crit, ↓reduceDIte, hmin]; exact hp.2.2.1
  have hS_prob : ∑ π ∈ UjSet φ₁ φ₂ j neg₂, qParam p * rpWeight p π *
      (((CritSet φ₁ φ₂ j neg₂ π ×ˢ CritSet φ₁ φ₂ j neg₂ π).filter
        fun r => r.1 < r.2).card : ℝ) = rpProb p S := by
    have hsum_tri : ∑ π ∈ UjSet φ₁ φ₂ j neg₂, qParam p * rpWeight p π *
        (((CritSet φ₁ φ₂ j neg₂ π ×ˢ CritSet φ₁ φ₂ j neg₂ π).filter
          fun r => r.1 < r.2).card : ℝ) = ∑ t ∈ Triples, qParam p * rpWeight p t.1 := by
      symm; dsimp only [Triples]; rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun π _ => ?_
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]
    rw [hsum_tri]; unfold rpProb S; rw [Finset.sum_image (makeSigma_injOn hp1 hq_pos)]
    exact Finset.sum_congr rfl fun t ht => (makeSigma_props hp1 hq_pos ht).2.2.2.symm
  exact ⟨S, hS_sub, hS_Aj, by rwa [← hS_prob]⟩

private theorem two_mul_sum_large_case3j_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} (hφ₁ : φ₁.NoConst)
    (hq : 2 * qParam p * Real.sqrt ((φ₁.leafSize : ℝ) * Real.logb 2 (φ₁.leafSize : ℝ)) ≤ 1)
    (largeJ : Finset φ₁.Leaf)
    (hlarge_mem : ∀ j ∈ largeJ, 20 * qParam p * rpProb p (Cj φ₁ Finset.univ j) <
      rpProb p (case3j φ₁ φ₂ j) * rpProb p (Bj φ₁ Finset.univ j)) :
    2 * ∑ j ∈ largeJ, rpProb p (case3j φ₁ φ₂ j) ≤ rpProb p (case6 φ₁ φ₂) +
      (qParam p) ^ 2 * (φ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ₁.leafSize : ℝ)) := by
  have hspec : ∀ j : φ₁.Leaf, j ∈ largeJ → ∃ S : Finset (PartialAssignment (Fin n)),
      S ⊆ goodSigmas φ₁ φ₂ ∧ (∀ σ ∈ S, alphaCrit φ₂ σ ∈ Aj φ₁ Finset.univ j) ∧
      2 * rpProb p (case3j φ₁ φ₂ j) ≤ rpProb p (Bj φ₁ Finset.univ j) * rpProb p S :=
    fun j hj => rpProb_case3j_large_exists_S hp0 hp1 (hlarge_mem j hj)
  choose S_fn hS_spec using hspec
  let S_set : φ₁.Leaf → Finset (PartialAssignment (Fin n)) := fun j =>
    if h : j ∈ largeJ then S_fn j h else ∅
  have h_each : ∀ j ∈ largeJ, 2 * rpProb p (case3j φ₁ φ₂ j) ≤ rpProb p (Bj φ₁ Finset.univ j) *
      ∑ σ ∈ goodSigmas φ₁ φ₂, (if σ ∈ S_set j then rpWeight p σ else 0) := fun j hj => by
    have heq : rpProb p (S_fn j hj) =
        ∑ σ ∈ goodSigmas φ₁ φ₂, (if σ ∈ S_set j then rpWeight p σ else 0) := by
      simp only [S_set, hj, ↓reduceDIte, rpProb, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext σ; simp [(hS_spec j hj).1]) (fun _ _ => rfl)
    have hs := (hS_spec j hj).2.2
    rwa [heq] at hs
  have hsum_large : 2 * ∑ j ∈ largeJ, rpProb p (case3j φ₁ φ₂ j) ≤
      rpProb p (goodSigmas φ₁ φ₂) := by
    calc
      2 * ∑ j ∈ largeJ, rpProb p (case3j φ₁ φ₂ j)
          = ∑ j ∈ largeJ, 2 * rpProb p (case3j φ₁ φ₂ j) := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ largeJ, rpProb p (Bj φ₁ Finset.univ j) *
            ∑ σ ∈ goodSigmas φ₁ φ₂, (if σ ∈ S_set j then rpWeight p σ else 0) :=
          Finset.sum_le_sum h_each
      _ = ∑ σ ∈ goodSigmas φ₁ φ₂, rpWeight p σ *
            ∑ j ∈ largeJ, (if σ ∈ S_set j then rpProb p (Bj φ₁ Finset.univ j) else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => by
            split_ifs <;> simp [mul_comm]
      _ ≤ ∑ σ ∈ goodSigmas φ₁ φ₂, rpWeight p σ *
            ∑ j ∈ (Finset.univ : Finset φ₁.Leaf).filter
              (fun j => alphaCrit φ₂ σ ∈ Aj φ₁ Finset.univ j), rpProb p (Bj φ₁ Finset.univ j) := by
          refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_
            (rpWeight_nonneg hp0.le hp1.le σ)
          calc
            ∑ j ∈ largeJ, (if σ ∈ S_set j then rpProb p (Bj φ₁ Finset.univ j) else 0)
                ≤ ∑ j ∈ largeJ, (if alphaCrit φ₂ σ ∈ Aj φ₁ Finset.univ j then
                    rpProb p (Bj φ₁ Finset.univ j) else 0) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hS_eq : S_set j = S_fn j hj := by simp [S_set, hj]
                  split_ifs with hs ha
                  · exact le_rfl
                  · exact absurd ((hS_spec j hj).2.1 σ (hS_eq ▸ hs)) ha
                  · exact rpProb_nonneg hp0.le hp1.le _
                  · exact le_rfl
            _ = ∑ j ∈ largeJ.filter (fun j => alphaCrit φ₂ σ ∈ Aj φ₁ Finset.univ j),
                  rpProb p (Bj φ₁ Finset.univ j) := by rw [← Finset.sum_filter]
            _ ≤ ∑ j ∈ (Finset.univ : Finset φ₁.Leaf).filter
                  (fun j => alphaCrit φ₂ σ ∈ Aj φ₁ Finset.univ j),
                  rpProb p (Bj φ₁ Finset.univ j) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (filter_subset_filter _ (subset_univ _))
                  fun j _ _ => rpProb_nonneg hp0.le hp1.le _
      _ ≤ ∑ σ ∈ goodSigmas φ₁ φ₂, rpWeight p σ * rpProb p (Bset φ₁ Finset.univ) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
            (sum_rpProb_Bj_le_Bset_of_mem hp0.le hp1.le φ₁ Finset.univ (alphaCrit φ₂ σ))
            (rpWeight_nonneg hp0.le hp1.le σ)
      _ ≤ ∑ σ ∈ goodSigmas φ₁ φ₂, rpWeight p σ * 1 :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
            (rpProb_le_one hp0.le hp1.le _) (rpWeight_nonneg hp0.le hp1.le σ)
      _ = rpProb p (goodSigmas φ₁ φ₂) := by unfold rpProb; simp
  have hgood_le : rpProb p (goodSigmas φ₁ φ₂) ≤
      rpProb p (case6 φ₁ φ₂) + rpProb p (sizeGe φ₁ 2) :=
    (rpProb_mono hp0.le hp1.le (filter_subset _ _)).trans (rpProb_union_le hp0.le hp1.le _ _)
  have h61 := rpCondProb_sizeGe_two_le hp0 hp1 hφ₁ isFilter_univ hq
  rw [rpCondProb_univ] at h61
  exact hsum_large.trans (hgood_le.trans (add_le_add le_rfl h61))

/-- **Håstad (1998) Lemma 7.3:** If `2 q √(L₁ log₂ L₁) ≤ 1`, then
`Pr[Case 3] ≤ 20 q² L₁ + (1 / 2) q² L₁ √(log₂ L₁) + (1 / 2) Pr[Case 6]`. -/
private theorem rpProb_case3_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} (hφ₁ : φ₁.NoConst)
    (hq : 2 * qParam p * Real.sqrt ((φ₁.leafSize : ℝ) * Real.logb 2 (φ₁.leafSize : ℝ)) ≤ 1) :
    rpProb p (case3 φ₁ φ₂) ≤
      20 * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) +
      (1 / 2) * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ₁.leafSize : ℝ)) +
      (1 / 2) * rpProb p (case6 φ₁ φ₂) := by
  have hsum_cov : rpProb p (case3 φ₁ φ₂) ≤ ∑ j : φ₁.Leaf, rpProb p (case3j φ₁ φ₂ j) := by
    simpa [case3, case3j] using rpProb_lit_not_mem_vars_le_sum hp0.le hp1.le hφ₁
      (fun ρ => (simplifyRestrict ρ φ₂).leafSize = 1)
  let q := qParam p
  let smallP : φ₁.Leaf → Prop := fun j =>
    rpProb p (case3j φ₁ φ₂ j) * rpProb p (Bj φ₁ Finset.univ j) ≤
      20 * q * rpProb p (Cj φ₁ Finset.univ j)
  let smallJ := (Finset.univ : Finset φ₁.Leaf).filter smallP
  let largeJ := (Finset.univ : Finset φ₁.Leaf).filter (fun j => ¬ smallP j)
  have hsmall_sum : ∑ j ∈ smallJ, rpProb p (case3j φ₁ φ₂ j) ≤ 20 * q ^ 2 * (φ₁.leafSize : ℝ) := by
    have hsmall_j : ∀ j ∈ smallJ, rpProb p (case3j φ₁ φ₂ j) ≤ 20 * q ^ 2 := fun j hj => by
      have hcb := rpProb_Cj_le_qParam_mul_Bj hp0.le hp1 isFilter_univ j
      have hmc := rpProb_mono hp0.le hp1.le
        (filter_subset _ _ : case3j φ₁ φ₂ j ⊆ Cj φ₁ Finset.univ j)
      by_cases hb0 : rpProb p (Bj φ₁ Finset.univ j) = 0
      · have hm0 : rpProb p (case3j φ₁ φ₂ j) ≤ 0 := hmc.trans (by rwa [hb0, mul_zero] at hcb)
        exact hm0.trans (mul_nonneg (by norm_num) (sq_nonneg q))
      · have hb_pos : 0 < rpProb p (Bj φ₁ Finset.univ j) :=
          lt_of_le_of_ne (rpProb_nonneg hp0.le hp1.le _) (Ne.symm hb0)
        have hmul : rpProb p (case3j φ₁ φ₂ j) * rpProb p (Bj φ₁ Finset.univ j) ≤
            20 * q ^ 2 * rpProb p (Bj φ₁ Finset.univ j) := calc
          rpProb p (case3j φ₁ φ₂ j) * rpProb p (Bj φ₁ Finset.univ j)
              ≤ 20 * q * rpProb p (Cj φ₁ Finset.univ j) := (mem_filter.mp hj).2
          _ ≤ 20 * q * (q * rpProb p (Bj φ₁ Finset.univ j)) :=
              mul_le_mul_of_nonneg_left hcb (mul_nonneg (by norm_num) (qParam_nonneg hp0.le hp1))
          _ = 20 * q ^ 2 * rpProb p (Bj φ₁ Finset.univ j) := by ring
        exact le_of_mul_le_mul_right hmul hb_pos
    exact sum_filter_le_mul_leafSize (20 * q ^ 2) (by positivity) smallP
      (fun j => rpProb p (case3j φ₁ φ₂ j)) hsmall_j
  have hlarge_sum := two_mul_sum_large_case3j_le hp0 hp1 hφ₁ hq largeJ
    (fun j hj => not_le.mp (mem_filter.mp hj).2)
  have hsplit := sum_filter_add_sum_filter_not (fun j => rpProb p (case3j φ₁ φ₂ j)) smallP
  linarith

end NineCaseAndBadCases

section MainShrinkage

variable {n : ℕ}

private theorem sixty_cube_diff_ge {u v : ℝ} (hu0 : 0 ≤ u) (hv1 : 1 ≤ v)
    (huv : u ^ 2 + 1 ≤ v ^ 2) (hcase : u = 0 ∨ 1 ≤ u) :
    41 + 2 * u ≤ 60 * (v ^ 3 - u ^ 3) := by
  rcases hcase with rfl | hu1
  · nlinarith [hv1]
  · have h1 : (v + u) * (25 + u) ≤ 30 * (v ^ 2 + v * u + u ^ 2) := by nlinarith [hu1, hv1]
    have huv_le : u ≤ v := by nlinarith [hu0, hv1, huv]
    have hvu_pos : 0 ≤ v - u := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (v - u) by linarith)
    have h3 : 2 * (v ^ 2 - u ^ 2) * (25 + u) ≤ 60 * (v ^ 3 - u ^ 3) := by linarith
    have h4 : 41 + 2 * u ≤ 2 * (v ^ 2 - u ^ 2) * (25 + u) := by nlinarith [huv, hu1]
    exact h4.trans h3

private theorem E2_and_le_small_q_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} (hφ₁ : φ₁.NoConst)
    (hq1 : 2 * qParam p * Real.sqrt ((φ₁.leafSize : ℝ) * Real.logb 2 (φ₁.leafSize : ℝ)) ≤ 1) :
    E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ +
      41 * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) +
      2 * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ₁.leafSize : ℝ)) := by
  have h9 := E2_and_le_nine_cases hp0.le hp1.le φ₁ φ₂
  have h3 := rpProb_case3_le hp0 hp1 (φ₂ := φ₂) hφ₁ hq1
  have h4 := rpProb_case4_le hp0.le hp1 (φ₂ := φ₂) hφ₁
  have h5 := rpProb_mono hp0.le hp1.le (case5_subset_sizeGe φ₁ φ₂)
  have h61 := rpCondProb_sizeGe_two_le hp0 hp1 hφ₁ isFilter_univ hq1
  rw [rpCondProb_univ] at h61
  linarith

private theorem E2_and_le_log_three_halves {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} (hψ₁ : ψ₁.NoConst) (hψ₂ : ψ₂.NoConst)
    (h12 : ψ₁.leafSize ≤ ψ₂.leafSize)
    (hq1 : 2 * qParam p * Real.sqrt ((ψ₁.leafSize : ℝ) * Real.logb 2 (ψ₁.leafSize : ℝ)) ≤ 1)
    (ih1 : E2 p ψ₁ ≤ 60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
      Real.logb 2 (ψ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)))
    (ih2 : E2 p ψ₂ ≤ 60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
      Real.logb 2 (ψ₂.leafSize : ℝ) * Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ))) :
    E2 p (ψ₁.and ψ₂) ≤ 60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
      Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) *
      Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
  have hcomb := E2_and_le_small_q_left hp0 hp1 (φ₂ := ψ₂) hψ₁ hq1
  have hL_eq : ((ψ₁.and ψ₂).leafSize : ℝ) = (ψ₁.leafSize : ℝ) + (ψ₂.leafSize : ℝ) := by
    simp [DMFormula.leafSize]
  have hL1_pos : (0 : ℝ) < (ψ₁.leafSize : ℝ) := by exact_mod_cast hψ₁.one_le_leafSize
  have hL2_pos : (0 : ℝ) < (ψ₂.leafSize : ℝ) := by exact_mod_cast hψ₂.one_le_leafSize
  have h2L1 : 2 * (ψ₁.leafSize : ℝ) ≤ ((ψ₁.and ψ₂).leafSize : ℝ) := by
    rw [hL_eq]; exact_mod_cast (by omega : 2 * ψ₁.leafSize ≤ ψ₁.leafSize + ψ₂.leafSize)
  have hL_ge2 : 2 ≤ (ψ₁.and ψ₂).leafSize := by
    have := hψ₁.one_le_leafSize; have := hψ₂.one_le_leafSize; simp [DMFormula.leafSize]; omega
  set u := Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ))
  set v := Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ))
  have hlog1_0 : 0 ≤ Real.logb 2 (ψ₁.leafSize : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hψ₁.one_le_leafSize)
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
    rcases eq_or_lt_of_le hψ₁.one_le_leafSize with h1 | hgt1
    · left; simp [u, ← h1]
    · right; simpa [u] using Real.sqrt_le_sqrt (one_le_logb_two (by exact_mod_cast hgt1))
  have hcube := sixty_cube_diff_ge (Real.sqrt_nonneg _) hv1 huv hcase
  have hL1_term : 60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * Real.logb 2 (ψ₁.leafSize : ℝ) * u +
      41 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) + 2 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * u ≤
      60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
        Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v := by
    have hsq_u : Real.logb 2 (ψ₁.leafSize : ℝ) * u = u ^ 3 := by
      rw [← Real.sq_sqrt hlog1_0]; ring
    have hsq_v : Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v = v ^ 3 := by
      rw [← Real.sq_sqrt (by linarith : 0 ≤ Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ))]; ring
    have hmul := mul_le_mul_of_nonneg_left hcube (mul_nonneg (sq_nonneg (qParam p)) hL1_pos.le)
    rw [← hsq_u, ← hsq_v] at hmul; linarith
  have hL2_term : 60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) * Real.logb 2 (ψ₂.leafSize : ℝ) *
      Real.sqrt (Real.logb 2 (ψ₂.leafSize : ℝ)) ≤
      60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
        Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v := by
    have hlog_le := Real.logb_le_logb_of_le one_lt_two hL2_pos
      (show (ψ₂.leafSize : ℝ) ≤ ((ψ₁.and ψ₂).leafSize : ℝ) by rw [hL_eq]; linarith)
    have hmul_l := mul_le_mul hlog_le (Real.sqrt_le_sqrt hlog_le) (Real.sqrt_nonneg _)
      (by linarith [Real.logb_nonneg one_lt_two (by exact_mod_cast hψ₂.one_le_leafSize :
        (1 : ℝ) ≤ ψ₂.leafSize)])
    have hmul := mul_le_mul_of_nonneg_left hmul_l
      (by positivity : 0 ≤ 60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ))
    rw [← mul_assoc, ← mul_assoc] at hmul; exact hmul
  have hsplit : 60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
      Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v =
      60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v +
      60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) * Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) * v := by
    rw [hL_eq]; ring
  linarith [hcomb, ih1, ih2, hL1_term, hL2_term, hsplit]

private theorem E2_le_small_q {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ : DMFormula n} (hφ : φ.NoConst)
    (hq : 2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) ≤ 1) :
    E2 p φ ≤ 60 * (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ) *
      Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)) := by
  induction hN : φ.leafSize using Nat.strong_induction_on generalizing φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const _ => exact hφ.elim
    | lit i neg => rw [E2_lit]; simp [DMFormula.leafSize]
    | and φ₁ φ₂ =>
      have hq1 := cond_threshold_mono hp0.le hp1 hφ.1.one_le_leafSize
        (by simp [DMFormula.leafSize]) hq
      have hq2 := cond_threshold_mono hp0.le hp1 hφ.2.one_le_leafSize
        (by simp [DMFormula.leafSize]) hq
      have ih1 := ih φ₁.leafSize (by have := hφ.2.one_le_leafSize; simp [DMFormula.leafSize]; omega)
        hφ.1 hq1 rfl
      have ih2 := ih φ₂.leafSize (by have := hφ.1.one_le_leafSize; simp [DMFormula.leafSize]; omega)
        hφ.2 hq2 rfl
      rcases le_or_gt φ₁.leafSize φ₂.leafSize with h12 | h21
      · exact E2_and_le_log_three_halves hp0 hp1 hφ.1 hφ.2 h12 hq1 ih1 ih2
      · rw [E2_and_comm, show (φ₁.and φ₂).leafSize = (φ₂.and φ₁).leafSize by
          simp [DMFormula.leafSize, Nat.add_comm]]
        exact E2_and_le_log_three_halves hp0 hp1 hφ.2 hφ.1 h21.le hq2 ih2 ih1
    | or φ₁ φ₂ =>
      have hsz : (φ₁.dual.and φ₂.dual).leafSize = (φ₁.or φ₂).leafSize := by
        simp [DMFormula.leafSize]
      have hed : E2 p (φ₁.or φ₂) = E2 p (φ₁.dual.and φ₂.dual) := by
        simpa [DMFormula.dual_or] using (E2_dual p (φ₁.or φ₂)).symm
      rw [hed, ← hsz]
      have hnc₁ := DMFormula.noConst_dual.mpr hφ.1
      have hnc₂ := DMFormula.noConst_dual.mpr hφ.2
      have hq' : 2 * qParam p * Real.sqrt (((φ₁.dual.and φ₂.dual).leafSize : ℝ) *
          Real.logb 2 ((φ₁.dual.and φ₂.dual).leafSize : ℝ)) ≤ 1 := by
        simpa only [DMFormula.leafSize, DMFormula.leafSize_dual] using hq
      have hq1 := cond_threshold_mono hp0.le hp1 hnc₁.one_le_leafSize
        (by simp [DMFormula.leafSize]) hq'
      have hq2 := cond_threshold_mono hp0.le hp1 hnc₂.one_le_leafSize
        (by simp [DMFormula.leafSize]) hq'
      have h1_lt : φ₁.dual.leafSize < (φ₁.or φ₂).leafSize := by
        have := hnc₂.one_le_leafSize
        simp only [DMFormula.leafSize_dual] at this ⊢; simp only [DMFormula.leafSize]; omega
      have h2_lt : φ₂.dual.leafSize < (φ₁.or φ₂).leafSize := by
        have := hnc₁.one_le_leafSize
        simp only [DMFormula.leafSize_dual] at this ⊢; simp only [DMFormula.leafSize]; omega
      have ih1 := ih φ₁.dual.leafSize h1_lt hnc₁ hq1 rfl
      have ih2 := ih φ₂.dual.leafSize h2_lt hnc₂ hq2 rfl
      rcases le_or_gt φ₁.dual.leafSize φ₂.dual.leafSize with h12 | h21
      · exact E2_and_le_log_three_halves hp0 hp1 hnc₁ hnc₂ h12 hq1 ih1 ih2
      · rw [E2_and_comm, show (φ₁.dual.and φ₂.dual).leafSize =
          (φ₂.dual.and φ₁.dual).leafSize by simp [DMFormula.leafSize, Nat.add_comm]]
        exact E2_and_le_log_three_halves hp0 hp1 hnc₂ hnc₁ h21.le hq2 ih2 ih1

private theorem two_le_one_div_qParam {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5) :
    2 ≤ 1 / qParam p := by
  have hq_pos : 0 < qParam p := div_pos (by linarith) (by linarith)
  rw [le_div_iff₀ hq_pos]
  unfold qParam
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  linarith

private theorem logb_two_le_two_mul_logb_inv_q {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {K : ℕ} (hK : 1 ≤ K)
    (hKq : 2 * qParam p * Real.sqrt ((K : ℝ) * Real.logb 2 (K : ℝ)) ≤ 1) :
    Real.logb 2 (K : ℝ) ≤ 2 * Real.logb 2 (1 / qParam p) := by
  have hq_pos : 0 < qParam p := div_pos (by linarith) (by linarith)
  have hinv_ge2 : 2 ≤ 1 / qParam p := two_le_one_div_qParam hp0 hp15
  have hM1 : 1 ≤ Real.logb 2 (1 / qParam p) := one_le_logb_two hinv_ge2
  rcases eq_or_lt_of_le hK with rfl | hKgt1
  · simp only [Nat.cast_one, Real.logb_one]; linarith
  · have hlog1 : 1 ≤ Real.logb 2 (K : ℝ) := one_le_logb_two (by exact_mod_cast hKgt1)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have h4q : 4 * (qParam p) ^ 2 * ((K : ℝ) * Real.logb 2 (K : ℝ)) ≤ 1 := by
      have hsq : (2 * qParam p * Real.sqrt ((K : ℝ) * Real.logb 2 (K : ℝ))) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (mul_nonneg zero_le_two hq_pos.le)
          (Real.sqrt_nonneg ((K : ℝ) * Real.logb 2 (K : ℝ))), hKq]
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hK_pos.le (by linarith))] at hsq
      linarith
    have hK_le : (K : ℝ) ≤ (1 / qParam p) ^ 2 := by
      have h1 : 4 * (qParam p) ^ 2 * (K : ℝ) ≤ 1 := by nlinarith [sq_nonneg (qParam p), hlog1, h4q]
      rw [div_pow, one_pow, le_div_iff₀ (sq_pos_of_pos hq_pos)]
      nlinarith [sq_nonneg (qParam p)]
    calc
      Real.logb 2 (K : ℝ) ≤ Real.logb 2 ((1 / qParam p) ^ 2) :=
            Real.logb_le_logb_of_le one_lt_two hK_pos hK_le
      _ = 2 * Real.logb 2 (1 / qParam p) := by
            rw [pow_two, Real.logb_mul (one_div_ne_zero hq_pos.ne') (one_div_ne_zero hq_pos.ne')]
            ring

private theorem E2_and_le_large_q_both_small {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {ψ₁ ψ₂ : DMFormula n} (hψ₁ : ψ₁.NoConst) (hψ₂ : ψ₂.NoConst)
    (h12 : ψ₁.leafSize ≤ ψ₂.leafSize)
    (hq' : 1 < 2 * qParam p * Real.sqrt (((ψ₁.and ψ₂).leafSize : ℝ) *
      Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)))
    (hq2 : 2 * qParam p * Real.sqrt ((ψ₂.leafSize : ℝ) * Real.logb 2 (ψ₂.leafSize : ℝ)) ≤ 1) :
    E2 p (ψ₁.and ψ₂) ≤ 600 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
      Real.logb 2 (1 / qParam p) * Real.sqrt (Real.logb 2 (1 / qParam p)) - 2 := by
  have hp1 : p < 1 := by linarith
  have hq_pos : 0 < qParam p := div_pos (by linarith) (by linarith)
  have hinv_ge2 : 2 ≤ 1 / qParam p := two_le_one_div_qParam hp0 hp15
  let M := Real.logb 2 (1 / qParam p)
  have hM1 : 1 ≤ M := one_le_logb_two hinv_ge2
  have hsM1 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
  have hq1 := cond_threshold_mono hp0.le hp1 hψ₁.one_le_leafSize h12 hq2
  have hE_sum_log := E2_and_le_log_three_halves hp0 hp1 hψ₁ hψ₂ h12 hq1
    (E2_le_small_q hp0 hp1 hψ₁ hq1) (E2_le_small_q hp0 hp1 hψ₂ hq2)
  have hL_eq : ((ψ₁.and ψ₂).leafSize : ℝ) = (ψ₁.leafSize : ℝ) + (ψ₂.leafSize : ℝ) := by
    simp [DMFormula.leafSize]
  have hlog_sum_le : Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) ≤ 4 * M := by
    have hlog2_2M := logb_two_le_two_mul_logb_inv_q hp0 hp15 hψ₂.one_le_leafSize hq2
    have h2L2 : ((ψ₁.and ψ₂).leafSize : ℝ) ≤ 2 * (ψ₂.leafSize : ℝ) := by
      rw [hL_eq]; exact_mod_cast (by omega : ψ₁.leafSize + ψ₂.leafSize ≤ 2 * ψ₂.leafSize)
    have hL2_pos : (0 : ℝ) < (ψ₂.leafSize : ℝ) := by exact_mod_cast hψ₂.one_le_leafSize
    calc
      Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)
          ≤ Real.logb 2 (2 * (ψ₂.leafSize : ℝ)) :=
            Real.logb_le_logb_of_le one_lt_two (by linarith) h2L2
      _ = 1 + Real.logb 2 (ψ₂.leafSize : ℝ) := by
            rw [Real.logb_mul two_ne_zero hL2_pos.ne', Real.logb_self_eq_one one_lt_two]
      _ ≤ 2 * M + 2 * M := by nlinarith [hM1, hlog2_2M]
      _ = 4 * M := by ring
  have hv_le_2 : Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) ≤ 2 * Real.sqrt M := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg M], ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
  have h2_bound_M : (2 : ℝ) ≤ 32 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M *
      Real.sqrt M := by
    have hq_sq : 1 < 4 * (qParam p) ^ 2 * (((ψ₁.and ψ₂).leafSize : ℝ) *
        Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
      have hL_ge1_nat : 1 ≤ (ψ₁.and ψ₂).leafSize := by
        have := hψ₁.one_le_leafSize; have := hψ₂.one_le_leafSize; simp [DMFormula.leafSize]; omega
      have hL_ge1 : (1 : ℝ) ≤ ((ψ₁.and ψ₂).leafSize : ℝ) := by exact_mod_cast hL_ge1_nat
      have hm := mul_lt_mul' (le_refl (1 : ℝ)) hq' zero_le_one (by linarith)
      have hsq_eq : (2 * qParam p * Real.sqrt (((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ))) ^ 2 =
          4 * (qParam p) ^ 2 * (((ψ₁.and ψ₂).leafSize : ℝ) *
            Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) := by
        rw [mul_pow, mul_pow,
          Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg one_lt_two hL_ge1))]
        ring
      nlinarith
    have h16 : 1 < 16 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M := by
      have hm := mul_le_mul_of_nonneg_left hlog_sum_le
        (by positivity : 0 ≤ 4 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ))
      linarith
    have h16s := mul_le_mul_of_nonneg_left hsM1
      (by linarith : 0 ≤ 16 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M)
    linarith
  have h60_bound : 60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
      Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) *
      Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) ≤
      480 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M * Real.sqrt M := by
    have hmul_lv := mul_le_mul hlog_sum_le hv_le_2 (Real.sqrt_nonneg _) (by linarith)
    have hm := mul_le_mul_of_nonneg_left hmul_lv
      (by positivity : 0 ≤ 60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ))
    rw [← mul_assoc] at hm; linarith
  linarith [hE_sum_log, h60_bound, h2_bound_M]

private theorem E2_and_le_large_q_one_small {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {ψ₁ ψ₂ : DMFormula n} (hψ₁ : ψ₁.NoConst)
    (hq1 : 2 * qParam p * Real.sqrt ((ψ₁.leafSize : ℝ) * Real.logb 2 (ψ₁.leafSize : ℝ)) ≤ 1)
    (ih2 : E2 p ψ₂ ≤ 600 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
      Real.logb 2 (1 / qParam p) * Real.sqrt (Real.logb 2 (1 / qParam p)) - 2) :
    E2 p (ψ₁.and ψ₂) ≤ 600 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
      Real.logb 2 (1 / qParam p) * Real.sqrt (Real.logb 2 (1 / qParam p)) - 2 := by
  have hp1 : p < 1 := by linarith
  have hq_pos : 0 < qParam p := div_pos (by linarith) (by linarith)
  have hinv_ge2 : 2 ≤ 1 / qParam p := two_le_one_div_qParam hp0 hp15
  let M := Real.logb 2 (1 / qParam p)
  have hM1 : 1 ≤ M := one_le_logb_two hinv_ge2
  have hsM1 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
  have h1_bound := E2_le_small_q hp0 hp1 hψ₁ hq1
  have hcomb := E2_and_le_small_q_left hp0 hp1 (φ₂ := ψ₂) hψ₁ hq1
  have hlog1_2M := logb_two_le_two_mul_logb_inv_q hp0 hp15 hψ₁.one_le_leafSize hq1
  have hsqrt1_le : Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)) ≤ (3 / 2 : ℝ) * Real.sqrt M := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg M], ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith [hlog1_2M, hM1]
  have hL1_0 : (0 : ℝ) ≤ (ψ₁.leafSize : ℝ) := Nat.cast_nonneg _
  have h60_le : 60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * Real.logb 2 (ψ₁.leafSize : ℝ) *
      Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)) ≤
      180 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * M * Real.sqrt M := by
    have hm := mul_le_mul hlog1_2M hsqrt1_le (Real.sqrt_nonneg _) (by linarith)
    have hm2 := mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ 60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ))
    rw [← mul_assoc] at hm2; linarith
  have h1_le_MM : 1 ≤ M * Real.sqrt M := by
    simpa using mul_le_mul hM1 hsM1 zero_le_one (by linarith)
  have h41_le : 41 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) ≤
      41 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * M * Real.sqrt M := by
    have := mul_le_mul_of_nonneg_left h1_le_MM (mul_nonneg (sq_nonneg (qParam p)) hL1_0); linarith
  have h2_le : 2 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) *
      Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)) ≤
      3 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * M * Real.sqrt M := by
    have hs_m : Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)) ≤ (3 / 2 : ℝ) * (M * Real.sqrt M) := by
      have := mul_le_mul_of_nonneg_right hM1 (Real.sqrt_nonneg M); linarith
    have := mul_le_mul_of_nonneg_left hs_m (mul_nonneg (sq_nonneg (qParam p)) hL1_0); linarith
  have hL_eq : ((ψ₁.and ψ₂).leafSize : ℝ) = (ψ₁.leafSize : ℝ) + (ψ₂.leafSize : ℝ) := by
    simp [DMFormula.leafSize]
  have hqL1_nn : 0 ≤ (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * M * Real.sqrt M :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hL1_0) (by linarith)) (Real.sqrt_nonneg _)
  rw [hL_eq]
  linarith [hcomb, h1_bound, ih2, h60_le, h41_le, h2_le, hqL1_nn]

private theorem E2_le_large_q {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {φ : DMFormula n} (hφ : φ.NoConst)
    (hq : 1 < 2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ))) :
    E2 p φ ≤ 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.logb 2 (1 / qParam p) *
      Real.sqrt (Real.logb 2 (1 / qParam p)) - 2 := by
  have hp1 : p < 1 := by linarith
  induction hN : φ.leafSize using Nat.strong_induction_on generalizing φ with
  | _ N ih =>
    have hand : ∀ {ψ₁ ψ₂ : DMFormula n}, ψ₁.NoConst → ψ₂.NoConst →
        ψ₁.leafSize + ψ₂.leafSize = N → ψ₁.leafSize ≤ ψ₂.leafSize →
        1 < 2 * qParam p * Real.sqrt (((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ)) →
        E2 p (ψ₁.and ψ₂) ≤ 600 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
          Real.logb 2 (1 / qParam p) * Real.sqrt (Real.logb 2 (1 / qParam p)) - 2 := by
      intro ψ₁ ψ₂ hψ₁ hψ₂ hsum h12 hq'
      have hlt1 : ψ₁.leafSize < N := by have := hψ₂.one_le_leafSize; omega
      have hlt2 : ψ₂.leafSize < N := by have := hψ₁.one_le_leafSize; omega
      by_cases hq2 : 2 * qParam p * Real.sqrt ((ψ₂.leafSize : ℝ) *
          Real.logb 2 (ψ₂.leafSize : ℝ)) ≤ 1
      · exact E2_and_le_large_q_both_small hp0 hp15 hψ₁ hψ₂ h12 hq' hq2
      · push Not at hq2
        have ih2 := ih ψ₂.leafSize hlt2 hψ₂ hq2 rfl
        by_cases hq1 : 2 * qParam p * Real.sqrt ((ψ₁.leafSize : ℝ) *
            Real.logb 2 (ψ₁.leafSize : ℝ)) ≤ 1
        · exact E2_and_le_large_q_one_small hp0 hp15 hψ₁ hq1 ih2
        · push Not at hq1
          have ih1 := ih ψ₁.leafSize hlt1 hψ₁ hq1 rfl
          have htriv := E2_and_le_add_two hp0.le hp1.le ψ₁ ψ₂
          rw [show ((ψ₁.and ψ₂).leafSize : ℝ) = (ψ₁.leafSize : ℝ) + (ψ₂.leafSize : ℝ) by
            simp [DMFormula.leafSize]]
          linarith
    subst hN
    cases φ with
    | const _ => exact hφ.elim
    | lit i neg => exfalso; simp [DMFormula.leafSize] at hq; linarith
    | and φ₁ φ₂ =>
      rcases le_or_gt φ₁.leafSize φ₂.leafSize with h12 | h21
      · exact hand hφ.1 hφ.2 rfl h12 hq
      · have hcomm : (φ₂.and φ₁).leafSize = (φ₁.and φ₂).leafSize := by
          simp [DMFormula.leafSize, Nat.add_comm]
        rw [E2_and_comm, ← hcomm]
        exact hand hφ.2 hφ.1 (by rw [← hcomm]; rfl) h21.le (by rwa [hcomm])
    | or φ₁ φ₂ =>
      have hsz : (φ₁.dual.and φ₂.dual).leafSize = (φ₁.or φ₂).leafSize := by
        simp [DMFormula.leafSize]
      have hed : E2 p (φ₁.or φ₂) = E2 p (φ₁.dual.and φ₂.dual) := by
        simpa [DMFormula.dual_or] using (E2_dual p (φ₁.or φ₂)).symm
      rw [hed, ← hsz]
      have hnc₁ := DMFormula.noConst_dual.mpr hφ.1
      have hnc₂ := DMFormula.noConst_dual.mpr hφ.2
      have hq' : 1 < 2 * qParam p * Real.sqrt (((φ₁.dual.and φ₂.dual).leafSize : ℝ) *
          Real.logb 2 ((φ₁.dual.and φ₂.dual).leafSize : ℝ)) := by simpa only [hsz] using hq
      rcases le_or_gt φ₁.dual.leafSize φ₂.dual.leafSize with h12 | h21
      · exact hand hnc₁ hnc₂ (by simp [DMFormula.leafSize]) h12 hq'
      · have hcomm : (φ₂.dual.and φ₁.dual).leafSize = (φ₁.dual.and φ₂.dual).leafSize := by
          simp [DMFormula.leafSize, Nat.add_comm]
        rw [E2_and_comm, ← hcomm]
        exact hand hnc₂ hnc₁ (by simp [DMFormula.leafSize, Nat.add_comm]) h21.le (by rwa [hcomm])

private theorem E2_le_of_le_one_fifth {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {φ : DMFormula n} (hφ : φ.NoConst) :
    E2 p φ ≤ 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.logb 2 (1 / qParam p) *
      Real.sqrt (Real.logb 2 (1 / qParam p)) := by
  have hp1 : p < 1 := by linarith
  have hinv_ge2 : 2 ≤ 1 / qParam p := two_le_one_div_qParam hp0 hp15
  have hM1 : 1 ≤ Real.logb 2 (1 / qParam p) := one_le_logb_two hinv_ge2
  by_cases hq : 2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) ≤ 1
  · have hA := E2_le_small_q hp0 hp1 hφ hq
    have hlog_le_2M := logb_two_le_two_mul_logb_inv_q hp0 hp15 hφ.one_le_leafSize hq
    have hsqrt_le : Real.sqrt (Real.logb 2 (φ.leafSize : ℝ)) ≤
        2 * Real.sqrt (Real.logb 2 (1 / qParam p)) := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg (Real.logb 2 (1 / qParam p))], ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
    have hm := mul_le_mul hlog_le_2M hsqrt_le (Real.sqrt_nonneg _) (by linarith)
    have hL_0 : (0 : ℝ) ≤ (φ.leafSize : ℝ) := Nat.cast_nonneg _
    have hm2 := mul_le_mul_of_nonneg_left hm
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 60) (sq_nonneg (qParam p))) hL_0)
    have hm_nn : 0 ≤ (qParam p) ^ 2 * (φ.leafSize : ℝ) * Real.logb 2 (1 / qParam p) *
        Real.sqrt (Real.logb 2 (1 / qParam p)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hL_0) (by linarith)) (Real.sqrt_nonneg _)
    linarith [hA, hm2, hm_nn]
  · exact le_trans (E2_le_large_q hp0 hp15 hφ (not_le.mp hq)) (by linarith)

private theorem E2_le_general_small_L {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {φ : DMFormula n} (hφ : φ.NoConst) {L : ℕ} (hφL : φ.leafSize ≤ L) (hL_le : (L : ℝ) ≤ 1 / p) :
    E2 p φ ≤ 12000 * p ^ 2 * (L : ℝ) * Real.logb 2 (max 2 (min (1 / p) (L : ℝ))) *
      Real.sqrt (Real.logb 2 (max 2 (min (1 / p) (L : ℝ)))) := by
  have hp1lt : p < 1 := by linarith
  have hq_le : qParam p ≤ (5 / 2 : ℝ) * p := by
    unfold qParam; rw [div_le_iff₀ (by linarith)]; nlinarith [hp0, hp15]
  have hq_pos : 0 < qParam p := div_pos (by linarith) (by linarith)
  let M_gen := Real.logb 2 (max 2 (min (1 / p) (L : ℝ)))
  have hM_ge1 : 1 ≤ M_gen := one_le_logb_two (le_max_left 2 _)
  have hsM_ge1 : 1 ≤ Real.sqrt M_gen := by simpa using Real.sqrt_le_sqrt hM_ge1
  have hmax_eq : max 2 (min (1 / p) (L : ℝ)) = max 2 (L : ℝ) := by rw [min_eq_right hL_le]
  have hL_le_r : (φ.leafSize : ℝ) ≤ (L : ℝ) := by exact_mod_cast hφL
  have hq_sq_le : (qParam p) ^ 2 ≤ (25 / 4 : ℝ) * p ^ 2 := by nlinarith [hq_le, hq_pos, hp0]
  have hlog_le_M : Real.logb 2 (φ.leafSize : ℝ) ≤ M_gen := by
    refine Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hφ.one_le_leafSize) ?_
    rw [hmax_eq]; exact hL_le_r.trans (le_max_right _ _)
  by_cases hsm : 2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) ≤ 1
  · have hA := E2_le_small_q hp0 hp1lt hφ hsm
    have hm1 : 60 * (qParam p) ^ 2 * (φ.leafSize : ℝ) ≤ 375 * p ^ 2 * (L : ℝ) := by
      have := mul_le_mul hq_sq_le hL_le_r (Nat.cast_nonneg _) (by positivity); linarith
    have hm2 := mul_le_mul hlog_le_M (Real.sqrt_le_sqrt hlog_le_M) (Real.sqrt_nonneg _)
      (by linarith only [hM_ge1])
    have hm := mul_le_mul hm1 hm2
      (mul_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast hφ.one_le_leafSize))
        (Real.sqrt_nonneg _))
      (by positivity)
    rw [← mul_assoc] at hm
    have hmm : 0 ≤ p ^ 2 * (L : ℝ) * M_gen * Real.sqrt M_gen := by positivity
    linarith [hA, hm, hmm]
  · have hB := E2_le_large_q hp0 hp15 hφ (not_le.mp hsm)
    have hphi_pos : (0 : ℝ) < (φ.leafSize : ℝ) := by exact_mod_cast hφ.one_le_leafSize
    have hlog_self : Real.logb 2 (φ.leafSize : ℝ) ≤ (φ.leafSize : ℝ) := by
      rw [Real.logb_le_iff_le_rpow one_lt_two hphi_pos]
      simpa using (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self :
        (φ.leafSize : ℝ) ≤ (2 : ℝ) ^ φ.leafSize)
    have hq_sq : 1 < 4 * (qParam p) ^ 2 * ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) := by
      have hm := mul_lt_mul' (le_refl (1 : ℝ)) (not_le.mp hsm) zero_le_one (by linarith)
      have hsq_eq : (2 * qParam p * Real.sqrt ((φ.leafSize : ℝ) *
          Real.logb 2 (φ.leafSize : ℝ))) ^ 2 =
          4 * (qParam p) ^ 2 * ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hphi_pos.le
          (Real.logb_nonneg one_lt_two (by exact_mod_cast hφ.one_le_leafSize)))]
        ring
      nlinarith
    have hinvq_sq : (1 / qParam p) ^ 2 < 4 * (φ.leafSize : ℝ) ^ 2 := by
      rw [div_pow, one_pow, div_lt_iff₀ (sq_pos_of_pos hq_pos)]
      have h1 : (φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ) ≤ (φ.leafSize : ℝ) ^ 2 := by
        nlinarith [hphi_pos, hlog_self]
      nlinarith [sq_nonneg (qParam p), hq_sq, h1]
    have hinvq_lt : 1 / qParam p < 2 * (φ.leafSize : ℝ) := by nlinarith [hq_pos, hphi_pos, hinvq_sq]
    have hlogq_le_2M : Real.logb 2 (1 / qParam p) ≤ 2 * M_gen := by
      calc
        Real.logb 2 (1 / qParam p) ≤ Real.logb 2 (2 * (φ.leafSize : ℝ)) :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) hinvq_lt.le
        _ = 1 + Real.logb 2 (φ.leafSize : ℝ) := by
              rw [Real.logb_mul two_ne_zero hphi_pos.ne', Real.logb_self_eq_one one_lt_two]
        _ ≤ 2 * M_gen := by linarith [hM_ge1, hlog_le_M]
    have hsqrtq_le : Real.sqrt (Real.logb 2 (1 / qParam p)) ≤ (3 / 2 : ℝ) * Real.sqrt M_gen := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith [hsM_ge1], ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith [hlogq_le_2M, hM_ge1]
    have hm1 : 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) ≤ 3750 * p ^ 2 * (L : ℝ) := by
      have := mul_le_mul hq_sq_le hL_le_r (Nat.cast_nonneg _) (by positivity); linarith
    have hinv_ge2 : 2 ≤ 1 / qParam p := two_le_one_div_qParam hp0 hp15
    have hm2 := mul_le_mul hlogq_le_2M hsqrtq_le (Real.sqrt_nonneg _) (by linarith)
    have hm := mul_le_mul hm1 (by linarith : Real.logb 2 (1 / qParam p) *
        Real.sqrt (Real.logb 2 (1 / qParam p)) ≤ 3 * M_gen * Real.sqrt M_gen)
      (mul_nonneg (Real.logb_nonneg one_lt_two (by linarith)) (Real.sqrt_nonneg _)) (by positivity)
    rw [← mul_assoc] at hm
    have hmm : 0 ≤ p ^ 2 * (L : ℝ) * M_gen * Real.sqrt M_gen := by positivity
    linarith [hB, hm, hmm]

private theorem expected_formulaSize_restrict_le_small_p {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    (f : Formula signature n) :
    rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ)) ≤
      12000 * p ^ 2 * (f.leafSize : ℝ) *
        Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) *
        Real.sqrt (Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ)))) +
      2 * p * Real.sqrt (f.leafSize : ℝ) := by
  have hp1 : p ≤ 1 := by linarith
  let M_gen := Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ)))
  have hM_ge1 : 1 ≤ M_gen := one_le_logb_two (le_max_left 2 _)
  let φ := DMFormula.ofFormula f
  have hφ_le := DMFormula.leafSize_ofFormula_le f
  have hdet : ∀ ρ : PartialAssignment (Fin n),
      (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ) ≤
        ((simplifyRestrict ρ φ).leafSize : ℝ) := fun ρ => by
    exact_mod_cast formulaSize_comp_fill_le_simplifyRestrict (DMFormula.eval_ofFormula f) ρ
  have hexp_le : rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ)) ≤
      E2 p φ + rpProb p (Cset φ Finset.univ) := by
    rw [← rpExpect_leafSize_eq_E2_add_Cset]; exact rpExpect_mono hp0.le hp1 hdet
  rcases DMFormula.isConstOrNoConst_ofFormula f with ⟨b, hb⟩ | hnc
  · have hc0 : ∀ ρ, simplifyRestrict ρ φ = .const b := fun ρ => by
      dsimp only [φ]; rw [hb, simplifyRestrict_const]
    have hE2_0 : E2 p φ = 0 := by unfold E2 rpExpect; simp [excessSize, hc0]
    have hC_0 : rpProb p (Cset φ Finset.univ) = 0 := by
      have hce : Cset φ Finset.univ = ∅ := by ext ρ; simp [Cset, hc0]
      simp [hce, rpProb]
    have hrhs_nn : 0 ≤ 12000 * p ^ 2 * (f.leafSize : ℝ) * M_gen * Real.sqrt M_gen +
        2 * p * Real.sqrt (f.leafSize : ℝ) := by positivity
    linarith
  · have hq_le : qParam p ≤ (5 / 2 : ℝ) * p := by
      unfold qParam; rw [div_le_iff₀ (by linarith)]; nlinarith [hp0, hp15]
    have hL_le_r : (φ.leafSize : ℝ) ≤ (f.leafSize : ℝ) := by exact_mod_cast hφ_le
    have hC : rpProb p (Cset φ Finset.univ) ≤ 2 * p * Real.sqrt (f.leafSize : ℝ) := by
      have h1 := rpCondProb_leafSize_eq_one_le_half hp0.le (by linarith) hnc isFilter_univ
      rw [rpCondProb_univ] at h1
      have hm := mul_le_mul hq_le (Real.sqrt_le_sqrt hL_le_r)
        (Real.sqrt_nonneg _) (by positivity)
      linarith [h1, hm, mul_nonneg hp0.le (Real.sqrt_nonneg (f.leafSize : ℝ))]
    by_cases hLf : (f.leafSize : ℝ) ≤ 1 / p
    · linarith [E2_le_general_small_L hp0 hp15 hnc hφ_le hLf]
    · have hLf_gt : 1 / p < (f.leafSize : ℝ) := lt_of_not_ge hLf
      have h1p_ge5 : 5 ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
      have hmax_eq : max 2 (min (1 / p) (f.leafSize : ℝ)) = 1 / p := by
        rw [min_eq_left hLf_gt.le, max_eq_right (by linarith)]
      have hq_pos : 0 < qParam p := div_pos (by linarith) (by linarith)
      have hlog_le : Real.logb 2 (1 / qParam p) ≤ M_gen := by
        dsimp only [M_gen]; rw [hmax_eq]
        exact Real.logb_le_logb_of_le one_lt_two (by positivity)
          (one_div_le_one_div_of_le hp0
            (by unfold qParam; rw [le_div_iff₀ (by linarith)]; nlinarith))
      have hinv_q2 : 2 ≤ 1 / qParam p := two_le_one_div_qParam hp0 hp15
      have hq_sq_le : (qParam p) ^ 2 ≤ (25 / 4 : ℝ) * p ^ 2 := by nlinarith [hq_le, hq_pos, hp0]
      have hm1 : 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) ≤ 3750 * p ^ 2 * (f.leafSize : ℝ) := by
        have := mul_le_mul hq_sq_le hL_le_r (Nat.cast_nonneg _) (by positivity)
        linarith
      have hm2 := mul_le_mul hlog_le (Real.sqrt_le_sqrt hlog_le) (Real.sqrt_nonneg _)
        (Real.logb_nonneg one_lt_two (by linarith))
      have hm := mul_le_mul hm1 hm2
        (mul_nonneg (Real.logb_nonneg one_lt_two (by linarith)) (Real.sqrt_nonneg _))
        (by positivity)
      have hmm : 0 ≤ p ^ 2 * (f.leafSize : ℝ) * M_gen * Real.sqrt M_gen := by positivity
      linarith [E2_le_of_le_one_fifth hp0 hp15 hnc, hm, hmm]

private theorem expected_formulaSize_restrict_le_large_p {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hp_gt : 1 / 5 < p) (f : Formula signature n) :
    rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ)) ≤
      12000 * p ^ 2 * (f.leafSize : ℝ) *
        Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) *
        Real.sqrt (Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ)))) +
      2 * p * Real.sqrt (f.leafSize : ℝ) := by
  let M_gen := Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ)))
  have hM_ge1 : 1 ≤ M_gen := one_le_logb_two (le_max_left 2 _)
  have hsM_ge1 : 1 ≤ Real.sqrt M_gen := by simpa using Real.sqrt_le_sqrt hM_ge1
  have hdet_triv : ∀ ρ : PartialAssignment (Fin n),
      (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ) ≤ (f.leafSize : ℝ) := fun ρ => by
    have h1 := formulaSize_comp_fill_le_simplifyRestrict (DMFormula.eval_ofFormula f) ρ
    have h2 := (leafSize_simplifyRestrict_le ρ (DMFormula.ofFormula f)).trans
      (DMFormula.leafSize_ofFormula_le f)
    exact_mod_cast h1.trans h2
  have hexp_le : rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ)) ≤
      (f.leafSize : ℝ) := calc
    rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ))
        ≤ rpExpect p (fun _ => (f.leafSize : ℝ)) := rpExpect_mono hp0.le hp1 hdet_triv
    _ = (f.leafSize : ℝ) := rpExpect_const p _
  have hp2 : (1 / 25 : ℝ) ≤ p ^ 2 := by nlinarith [hp_gt]
  have hL0 : 0 ≤ (f.leafSize : ℝ) := Nat.cast_nonneg _
  have hMM : 1 ≤ M_gen * Real.sqrt M_gen := by nlinarith [hM_ge1, hsM_ge1]
  have hbig : (f.leafSize : ℝ) ≤ 12000 * p ^ 2 * (f.leafSize : ℝ) * M_gen * Real.sqrt M_gen := by
    nlinarith [mul_nonneg (sq_nonneg p) hL0, hL0, hp2, hMM]
  linarith [hexp_le, hbig, mul_nonneg (by positivity : 0 ≤ 2 * p)
    (Real.sqrt_nonneg (f.leafSize : ℝ))]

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
  by_cases hp15 : p ≤ 1 / 5
  · exact expected_formulaSize_restrict_le_small_p hp0 hp15 f
  · exact expected_formulaSize_restrict_le_large_p hp0 hp1 (not_le.mp hp15) f

end MainShrinkage

end Cslib.Circuits.Formula.Hastad
