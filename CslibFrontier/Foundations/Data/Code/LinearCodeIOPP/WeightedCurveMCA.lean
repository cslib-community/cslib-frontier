/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Mutual Correlated Agreement and Universal Relaxed Ceiling for Curves

Establishes the positive curve proximity-gap theorems for general linear codes over arbitrary
fields using the discrete-Jensen Lagrange collinearity engine from
`CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine`:

1. `weighted_mca_curve_linear` (Theorem 1): weighted Mutual Correlated Agreement for degree-`r`
   curves up to `(A_thr / (B * n))^(r + 2) > 1 - d / n` with exception count at most
   `curveMcaBound n d r B A_thr`.
2. `unweighted_mca_line_beyond_unique` (Corollary 2): affine-line (`r = 1`) specialization up to
   `(1 - e / n)^3 > 1 - d / n`, strictly beating `δ / 3` for all `δ ∈ (0, 1)` and strictly
   exceeding the unique-decoding radius `δ / 2` whenever `δ > 3 - √5`.
3. `relaxed_correlatedAgreement_curve_universal` (Theorem 7): universal relaxed correlated
   agreement ceiling above `θ_{r + 2}(δ)` holding for every linear code without any minimum
   distance assumption.

## Main results

* `Cslib.Code.LinearCodeIOPP.weighted_mca_curve_linear`: weighted Mutual Correlated Agreement for
  degree-`r` curves in arbitrary linear codes.
* `Cslib.Code.LinearCodeIOPP.unweighted_mca_line_beyond_unique`: unweighted affine-line MCA up to
  `1 - (1 - δ)^(1/3)`.
* `Cslib.Code.LinearCodeIOPP.relaxed_correlatedAgreement_curve_universal`: universal relaxed
  correlated-agreement ceiling approaching `1 - (1 - θ)^(r + 1)`.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- **Theorem 1 (Weighted Mutual Correlated Agreement for Degree-`r` Curves in General Linear
Codes).** For every linear code `C` with `d ≤ minDist C` over any field `F`, any degree `r ≥ 1`,
any `B`-bounded integer weight function `w : ι → {0, …, B}`, and any weighted agreement threshold
`A_thr ≤ B * n` satisfying `(A_thr / (B * n))^(r + 2) > 1 - d / n`, every finite set `S ⊆ F` of
Mutual Correlated Agreement exceptions on the degree-`r` curve `∑ β^j u_j` has cardinality at most
`curveMcaBound n d r B A_thr`. -/
theorem weighted_mca_curve_linear
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d r B A_thr : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (hr : 1 ≤ r) (hB : 0 < B) (hA : A_thr ≤ B * Fintype.card ι)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (hη : 0 < ((A_thr : ℝ) / (B * Fintype.card ι)) ^ (r + 2) - (1 - (d : ℝ) / Fintype.card ι))
    (u : Fin (r + 1) → ι → F) (S : Finset F)
    (hS : ∀ β ∈ S, ∃ c ∈ C, A_thr ≤ wtAgree w (curveEval u β) c ∧
      ∀ v : Fin (r + 1) → ι → F, IsCorrAgreeWt C w A_thr u v → c ≠ curveEval v β) :
    (S.card : ℝ) ≤ curveMcaBound (Fintype.card ι) d r B A_thr := by
  classical
  by_contra hgt
  push Not at hgt
  set n := Fintype.card ι
  set M := S.card
  set α : ℝ := (A_thr : ℝ) / ((B : ℝ) * n)
  set δ : ℝ := (d : ℝ) / n
  set η : ℝ := α ^ (r + 2) - (1 - δ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hδ_pos : 0 < δ := div_pos hd_pos hn_pos
  have hδ_le1 : δ ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hdn)
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le1 : α ≤ 1 := by
    rw [div_le_one (mul_pos hB_pos hn_pos)]
    exact_mod_cast hA
  have hη_pos : 0 < η := by simpa only [α, δ, η, n] using hη
  have hη_le_α : η ≤ α := by
    have h1 : α ^ (r + 2) ≤ α := by
      have : α ^ (r + 2) = α * α ^ (r + 1) := by rw [pow_succ']
      rw [this]
      exact mul_le_of_le_one_right hα_nonneg (pow_le_one₀ hα_nonneg hα_le1)
    linarith
  have hMgt : ((r + 1 : ℕ) : ℝ) +
      (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) + 2 * (r + 1 : ℝ) * (r + 2 : ℝ)) / η <
      (M : ℝ) := by
    simpa only [curveMcaBound, α, δ, η, n, M, Nat.cast_add, Nat.cast_one] using hgt
  have hMsub_pos : (0 : ℝ) < (M : ℝ) - (r + 1 : ℝ) := by
    have hnum_pos : 0 < 2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) +
        2 * (r + 1 : ℝ) * (r + 2 : ℝ) := by positivity
    have hdiv_pos : 0 < (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) +
        2 * (r + 1 : ℝ) * (r + 2 : ℝ)) / η := div_pos hnum_pos hη_pos
    have hrc : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    linarith
  have hM_ge_r2 : r + 2 ≤ M := by
    have h1 : ((r + 1 : ℕ) : ℝ) < (M : ℝ) := by push_cast; linarith
    have h2 : r + 1 < M := Nat.cast_lt.mp h1
    omega
  choose c_wit hc_mem hc_agree hc_unexp using hS
  let c : F → ι → F := fun β => if h : β ∈ S then c_wit β h else 0
  have hc_mem' : ∀ β ∈ S, c β ∈ C := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]; exact hc_mem β hβ
  have hc_agree' : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β) := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]; exact hc_agree β hβ
  have hc_unexp' : ∀ β ∈ S, ∀ v : Fin (r + 1) → ι → F,
      IsCorrAgreeWt C w A_thr u v → c β ≠ curveEval v β := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]; exact hc_unexp β hβ
  let g : ι → ℕ := fun i => (S.filter (fun β => curveEval u β i = c β i)).card
  have hsum_g : (M : ℝ) * α ≤ (∑ i : ι, (g i : ℝ)) / (n : ℝ) := by
    have hnat_sum : M * A_thr ≤ B * ∑ i : ι, g i := by
      calc M * A_thr
          = ∑ _β ∈ S, A_thr := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ β ∈ S, wtAgree w (curveEval u β) (c β) := Finset.sum_le_sum hc_agree'
        _ ≤ ∑ β ∈ S, B * (Finset.univ.filter (fun i => curveEval u β i = c β i)).card := by
            refine Finset.sum_le_sum (fun β _ => ?_)
            unfold wtAgree
            calc ∑ i ∈ Finset.univ.filter (fun i => curveEval u β i = c β i), w i
                ≤ ∑ _i ∈ Finset.univ.filter (fun i => curveEval u β i = c β i), B :=
                  Finset.sum_le_sum (fun i _ => hw i)
              _ = B * (Finset.univ.filter (fun i => curveEval u β i = c β i)).card := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = B * ∑ β ∈ S, (Finset.univ.filter (fun i => curveEval u β i = c β i)).card := by
            rw [Finset.mul_sum]
        _ = B * ∑ i : ι, g i := by
            congr 1
            simp only [g, Finset.card_filter]
            exact Finset.sum_comm
    have hreal : (M : ℝ) * (A_thr : ℝ) ≤ (B : ℝ) * ∑ i : ι, (g i : ℝ) := by
      exact_mod_cast hnat_sum
    rw [le_div_iff₀ hn_pos]
    have : (M : ℝ) * α * n = ((M : ℝ) * (A_thr : ℝ)) / (B : ℝ) := by
      simp only [α]
      field_simp [hB_pos.ne', hn_pos.ne']
    rw [this, div_le_iff₀ hB_pos]
    linarith
  have hjensen := jensen_choose_sum hn (r + 2) g ((M : ℝ) * α) hsum_g
  set x : ℝ := (r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ))
  have hx0 : 0 ≤ x := by positivity
  have hrx_le : ((r + 2 : ℕ) : ℝ) * x ≤ η / 2 := by
    have hM2 : 2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η < (M : ℝ) - (r + 1 : ℝ) := by
      have hnonneg : 0 ≤ 2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) / η := by positivity
      have hsplit : (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) +
          2 * (r + 1 : ℝ) * (r + 2 : ℝ)) / η =
          2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) / η +
          2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η := add_div _ _ _
      have hrc : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      linarith
    have hmul : 2 * (r + 1 : ℝ) * (r + 2 : ℝ) < η * ((M : ℝ) - (r + 1 : ℝ)) := by
      have := (div_lt_iff₀ hη_pos).mp hM2
      linarith
    rw [show ((r + 2 : ℕ) : ℝ) * x = ((r + 2 : ℝ) * (r + 1 : ℝ)) / ((M : ℝ) - (r + 1 : ℝ)) by
      simp only [x]; push_cast; ring]
    rw [div_le_iff₀ hMsub_pos]
    linarith
  have hx_le_α : x ≤ α := by
    have h1 : (r + 2 : ℝ) * x ≤ η / 2 := by exact_mod_cast hrx_le
    have h2 : x ≤ (r + 2 : ℝ) * x := le_mul_of_one_le_left hx0 (by linarith)
    linarith
  have hfall_ratio :
      (α ^ (r + 2) - η / 2) * (((Nat.factorial (r + 2) : ℕ) : ℝ) * ((Nat.choose M (r + 2) : ℕ) : ℝ))
        ≤ fallingMax (r + 2) ((M : ℝ) * α) := by
    rw [← fallingMax_natCast (r + 2) M]
    have hprod_M : fallingMax (r + 2) (M : ℝ) =
        ∏ j ∈ Finset.range (r + 2), ((M : ℝ) - (j : ℝ)) :=
      fallingMax_natCast_eq_prod hM_ge_r2
    have hterm_ge : ∀ j ∈ Finset.range (r + 2),
        (α - x) * ((M : ℝ) - (j : ℝ)) ≤ max (0 : ℝ) ((M : ℝ) * α - (j : ℝ)) := by
      intro j hj
      have hj_le : (j : ℝ) ≤ (r + 1 : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hle : (α - x) * ((M : ℝ) - (j : ℝ)) ≤ (M : ℝ) * α - (j : ℝ) := by
        have hstep1 : x * ((M : ℝ) - (j : ℝ)) ≥ (r + 1 : ℝ) := by
          have : (M : ℝ) - (r + 1 : ℝ) ≤ (M : ℝ) - (j : ℝ) := by linarith
          calc (r + 1 : ℝ) = x * ((M : ℝ) - (r + 1 : ℝ)) := by
                simp only [x]; field_simp [hMsub_pos.ne']
            _ ≤ x * ((M : ℝ) - (j : ℝ)) := mul_le_mul_of_nonneg_left this hx0
        have hstep2 : (j : ℝ) * (1 - α) ≤ (r + 1 : ℝ) := by
          calc (j : ℝ) * (1 - α) ≤ (j : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j)
            _ = (j : ℝ) := mul_one _
            _ ≤ (r + 1 : ℝ) := hj_le
        nlinarith
      exact le_trans hle (le_max_right _ _)
    have hprod_le : (α - x) ^ (r + 2) * fallingMax (r + 2) (M : ℝ) ≤
        fallingMax (r + 2) ((M : ℝ) * α) := by
      rw [hprod_M, show (α - x) ^ (r + 2) = ∏ _j ∈ Finset.range (r + 2), (α - x) by
        rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
      unfold fallingMax
      refine prod_le_prod_nonneg (fun j hj => ?_) hterm_ge
      have hjM : (j : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_trans (le_of_lt (Finset.mem_range.mp hj)) hM_ge_r2
      exact mul_nonneg (by linarith) (by linarith)
    have hbern := pow_sub_ge_sub_mul hx0 hx_le_α hα_le1 (r + 2)
    have hcoeff : α ^ (r + 2) - η / 2 ≤ (α - x) ^ (r + 2) := by linarith
    exact le_trans (mul_le_mul_of_nonneg_right hcoeff (fallingMax_nonneg _ _)) hprod_le
  let PT := S.powersetCard (r + 2)
  let sharedAgree : Finset F → ℕ :=
    fun T => (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card
  have hdouble_PT : ∑ T ∈ PT, sharedAgree T = ∑ i : ι, Nat.choose (g i) (r + 2) :=
    sum_sharedAgree_powersetCard u c S
  let GoodT := PT.filter (fun T => n - d < sharedAgree T)
  have hPT_card : PT.card = Nat.choose M (r + 2) := by
    simp only [PT, M, Finset.card_powersetCard]
  have hsum_shared_lb : (n : ℝ) * (α ^ (r + 2) - η / 2) * (PT.card : ℝ) ≤
      ∑ T ∈ PT, (sharedAgree T : ℝ) := by
    have hfact_pos : (0 : ℝ) < ((Nat.factorial (r + 2) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hcomb : ((Nat.factorial (r + 2) : ℕ) : ℝ) *
        ((n : ℝ) * (α ^ (r + 2) - η / 2) * (PT.card : ℝ)) ≤
        ((Nat.factorial (r + 2) : ℕ) : ℝ) * (∑ T ∈ PT, (sharedAgree T : ℝ)) := by
      have hcast_double : (∑ T ∈ PT, (sharedAgree T : ℝ)) =
          ∑ i : ι, ((Nat.choose (g i) (r + 2) : ℕ) : ℝ) := by
        exact_mod_cast hdouble_PT
      rw [hcast_double]
      calc ((Nat.factorial (r + 2) : ℕ) : ℝ) *
              ((n : ℝ) * (α ^ (r + 2) - η / 2) * (PT.card : ℝ))
          = (n : ℝ) * ((α ^ (r + 2) - η / 2) *
              (((Nat.factorial (r + 2) : ℕ) : ℝ) * ((Nat.choose M (r + 2) : ℕ) : ℝ))) := by
            rw [hPT_card]; ring
        _ ≤ (n : ℝ) * fallingMax (r + 2) ((M : ℝ) * α) :=
            mul_le_mul_of_nonneg_left hfall_ratio hn_pos.le
        _ ≤ ((Nat.factorial (r + 2) : ℕ) : ℝ) *
              (∑ i : ι, ((Nat.choose (g i) (r + 2) : ℕ) : ℝ)) := hjensen
    exact le_of_mul_le_mul_left hcomb hfact_pos
  have hsum_shared_ub : ∑ T ∈ PT, (sharedAgree T : ℝ) ≤
      (GoodT.card : ℝ) * (n : ℝ) + ((PT.card : ℝ) - (GoodT.card : ℝ)) * ((n - d : ℕ) : ℝ) := by
    have hsplit : ∑ T ∈ PT, (sharedAgree T : ℝ) =
        ∑ T ∈ GoodT, (sharedAgree T : ℝ) + ∑ T ∈ PT \ GoodT, (sharedAgree T : ℝ) := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
    rw [hsplit]
    have h1 : ∑ T ∈ GoodT, (sharedAgree T : ℝ) ≤ (GoodT.card : ℝ) * (n : ℝ) := by
      calc ∑ T ∈ GoodT, (sharedAgree T : ℝ)
          ≤ ∑ _T ∈ GoodT, (n : ℝ) := by
            refine Finset.sum_le_sum (fun _ _ => ?_)
            exact_mod_cast Finset.card_filter_le Finset.univ _
        _ = (GoodT.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ T ∈ PT \ GoodT, (sharedAgree T : ℝ) ≤
        ((PT.card : ℝ) - (GoodT.card : ℝ)) * ((n - d : ℕ) : ℝ) := by
      have hcard_sdiff : ((PT \ GoodT).card : ℝ) = (PT.card : ℝ) - (GoodT.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        have hle : GoodT.card ≤ PT.card := Finset.card_le_card (Finset.filter_subset _ _)
        exact Nat.cast_sub hle
      calc ∑ T ∈ PT \ GoodT, (sharedAgree T : ℝ)
          ≤ ∑ _T ∈ PT \ GoodT, ((n - d : ℕ) : ℝ) := by
            refine Finset.sum_le_sum (fun T hT => ?_)
            have hnot : ¬ (n - d < sharedAgree T) := by
              intro h
              exact (Finset.mem_sdiff.mp hT).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hT).1, h⟩)
            exact_mod_cast Nat.le_of_not_lt hnot
        _ = ((PT \ GoodT).card : ℝ) * ((n - d : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((PT.card : ℝ) - (GoodT.card : ℝ)) * ((n - d : ℕ) : ℝ) := by rw [hcard_sdiff]
    linarith
  have hGoodT_lb : (η / (2 * δ)) * (PT.card : ℝ) ≤ (GoodT.card : ℝ) := by
    have hnd : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub hdn
    rw [hnd] at hsum_shared_ub
    have h1 : (n : ℝ) * (α ^ (r + 2) - η / 2) * (PT.card : ℝ) ≤
        (GoodT.card : ℝ) * (d : ℝ) + (PT.card : ℝ) * ((n : ℝ) - (d : ℝ)) := by
      linarith
    have h2 : (n : ℝ) * (η / 2) * (PT.card : ℝ) ≤ (GoodT.card : ℝ) * (d : ℝ) := by
      have hηdef : α ^ (r + 2) = 1 - (d : ℝ) / (n : ℝ) + η := by simp only [η, δ]; ring
      have h3 : (n : ℝ) * (α ^ (r + 2) - η / 2) - ((n : ℝ) - (d : ℝ)) = (n : ℝ) * (η / 2) := by
        rw [hηdef]
        field_simp [hn_pos.ne']
        ring
      nlinarith
    have h3 : (η / (2 * δ)) * (PT.card : ℝ) = ((n : ℝ) * (η / 2) * (PT.card : ℝ)) / (d : ℝ) := by
      simp only [δ]
      field_simp [hn_pos.ne', hd_pos.ne']
    rw [h3, div_le_iff₀ hd_pos]
    exact h2
  let PR := S.powersetCard (r + 1)
  have hPR_card : PR.card = Nat.choose M (r + 1) := by
    simp only [PR, M, Finset.card_powersetCard]
  have hPR_pos : 0 < PR.card := by
    rw [hPR_card]
    exact Nat.choose_pos (by omega)
  let extCount : Finset F → ℕ :=
    fun R => (S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card
  have hdouble_ext : ∑ R ∈ PR, extCount R = (r + 2) * GoodT.card := by
    have hL : ∑ R ∈ PR, extCount R =
        (PR.sigma (fun R => S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT))).card := by
      simp only [extCount, Finset.card_sigma]
    have hR : (r + 2) * GoodT.card = (GoodT.sigma (fun T => T)).card := by
      rw [Finset.card_sigma]
      have : ∑ T ∈ GoodT, T.card = ∑ _T ∈ GoodT, (r + 2) := by
        refine Finset.sum_congr rfl (fun T hT => ?_)
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hL, hR]
    refine Finset.card_bij (fun p _ => ⟨insert p.snd p.fst, p.snd⟩) ?_ ?_ ?_
    · rintro ⟨R, β⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
      exact ⟨hp.2.2.2, Finset.mem_insert_self β R⟩
    · rintro ⟨R₁, β₁⟩ hp₁ ⟨R₂, β₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨hins, hβeq⟩
      have hβeq' : β₁ = β₂ := eq_of_heq hβeq
      subst hβeq'
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
      have hR1 : R₁ = (insert β₁ R₁).erase β₁ := (Finset.erase_insert hp₁.2.2.1).symm
      have hR2 : R₂ = (insert β₁ R₂).erase β₁ := (Finset.erase_insert hp₂.2.2.1).symm
      ext
      · rw [hR1, hR2, hins]
      · rfl
    · rintro ⟨T, β⟩ hTβ
      simp only [Finset.mem_sigma] at hTβ
      refine ⟨⟨T.erase β, β⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, PR, Finset.mem_powersetCard, Finset.mem_filter]
        have hTPT := (Finset.mem_filter.mp hTβ.1).1
        have hTS := (Finset.mem_powersetCard.mp hTPT).1
        have hTcard := (Finset.mem_powersetCard.mp hTPT).2
        refine ⟨⟨Finset.Subset.trans (Finset.erase_subset β T) hTS, ?_⟩,
          hTS hTβ.2, Finset.notMem_erase β T, ?_⟩
        · rw [Finset.card_erase_of_mem hTβ.2, hTcard]; omega
        · rw [Finset.insert_erase hTβ.2]; exact hTβ.1
      · simp only [Finset.insert_erase hTβ.2]
  have hexists_R : ∃ R ∈ PR,
      (η / (2 * δ)) * ((M : ℝ) - (r + 1 : ℝ)) ≤ (extCount R : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_lt : (∑ R ∈ PR, (extCount R : ℝ)) <
        (PR.card : ℝ) * ((η / (2 * δ)) * ((M : ℝ) - (r + 1 : ℝ))) := by
      calc ∑ R ∈ PR, (extCount R : ℝ)
          < ∑ _R ∈ PR, (η / (2 * δ)) * ((M : ℝ) - (r + 1 : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hPR_pos) hall
        _ = (PR.card : ℝ) * ((η / (2 * δ)) * ((M : ℝ) - (r + 1 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hchoose_id : (r + 2) * Nat.choose M (r + 2) = (M - (r + 1)) * Nat.choose M (r + 1) := by
      have h1 := Nat.choose_succ_right_eq M (r + 1)
      linarith
    have hchoose_real : ((r + 2 : ℕ) : ℝ) * (PT.card : ℝ) =
        ((M : ℝ) - (r + 1 : ℝ)) * (PR.card : ℝ) := by
      rw [hPT_card, hPR_card]
      have hsub : ((M - (r + 1) : ℕ) : ℝ) = (M : ℝ) - (r + 1 : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← hsub]
      exact_mod_cast hchoose_id
    have hsum_ge : (PR.card : ℝ) * ((η / (2 * δ)) * ((M : ℝ) - (r + 1 : ℝ))) ≤
        ∑ R ∈ PR, (extCount R : ℝ) := by
      have hcast : ∑ R ∈ PR, (extCount R : ℝ) = ((r + 2 : ℕ) : ℝ) * (GoodT.card : ℝ) := by
        exact_mod_cast hdouble_ext
      rw [hcast]
      calc (PR.card : ℝ) * ((η / (2 * δ)) * ((M : ℝ) - (r + 1 : ℝ)))
          = (η / (2 * δ)) * (((M : ℝ) - (r + 1 : ℝ)) * (PR.card : ℝ)) := by ring
        _ = (η / (2 * δ)) * (((r + 2 : ℕ) : ℝ) * (PT.card : ℝ)) := by rw [hchoose_real]
        _ = ((r + 2 : ℕ) : ℝ) * ((η / (2 * δ)) * (PT.card : ℝ)) := by ring
        _ ≤ ((r + 2 : ℕ) : ℝ) * (GoodT.card : ℝ) :=
            mul_le_mul_of_nonneg_left hGoodT_lb (Nat.cast_nonneg _)
    linarith
  rcases hexists_R with ⟨R, hRPR, hRext⟩
  have hRS : R ⊆ S := (Finset.mem_powersetCard.mp hRPR).1
  have hRcard : R.card = r + 1 := (Finset.mem_powersetCard.mp hRPR).2
  let v := lagrangeCodeTuple (r := r) R c
  have hv_mem : ∀ j, v j ∈ C := fun j =>
    lagrangeCodeTuple_mem R c (fun β hβ => hc_mem' β (hRS hβ)) j
  let ExtR := S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)
  let A' := R ∪ ExtR
  have hdisj : Disjoint R ExtR := by
    rw [Finset.disjoint_left]
    intro β hβR hβE
    exact (Finset.mem_filter.mp hβE).2.1 hβR
  have hA'sub : A' ⊆ S := Finset.union_subset hRS (Finset.filter_subset _ _)
  have hA'card : A'.card = r + 1 + extCount R := by
    rw [Finset.card_union_of_disjoint hdisj, hRcard]
  have hA'collinear : ∀ β ∈ A', c β = curveEval v β := by
    intro β hβ
    rcases Finset.mem_union.mp hβ with hβR | hβE
    · exact (curveEval_lagrangeCodeTuple_at_node hRcard c hβR).symm
    · have hE := Finset.mem_filter.mp hβE
      have hTgood : insert β R ∈ GoodT := hE.2.2
      have hTPT := (Finset.mem_filter.mp hTgood).1
      have hTS := (Finset.mem_powersetCard.mp hTPT).1
      have hTcard := (Finset.mem_powersetCard.mp hTPT).2
      have hTagree := (Finset.mem_filter.mp hTgood).2
      exact collinear_of_shared_agree_gt hmin u c (insert β R) hTcard
        (fun γ hγ => hc_mem' γ (hTS hγ)) hTagree
        R (Finset.subset_insert β R) hRcard β (Finset.mem_insert_self β R)
  have hKgt : r * (B * n - A_thr + 1) < A'.card := by
    have hM1 : (2 * δ / η) * (r * ((B * n - A_thr + 1 : ℕ) : ℝ)) < (M : ℝ) - (r + 1 : ℝ) := by
      have hpos2 : 0 < 2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η := by positivity
      have hsplit : (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) +
          2 * (r + 1 : ℝ) * (r + 2 : ℝ)) / η =
          (2 * δ / η) * (r * ((B * n - A_thr + 1 : ℕ) : ℝ)) +
          2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η := by ring
      have hrc : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      linarith
    have hmul : (r : ℝ) * ((B * n - A_thr + 1 : ℕ) : ℝ) <
        (η / (2 * δ)) * ((M : ℝ) - (r + 1 : ℝ)) := by
      have h2δ : 0 < 2 * δ := by positivity
      have := mul_lt_mul_of_pos_left hM1 (div_pos hη_pos h2δ)
      have hcancel : (η / (2 * δ)) * ((2 * δ / η) * ((r : ℝ) * ((B * n - A_thr + 1 : ℕ) : ℝ))) =
          (r : ℝ) * ((B * n - A_thr + 1 : ℕ) : ℝ) := by
        field_simp [hη_pos.ne', hδ_pos.ne']
      linarith
    have hA'real : ((r * (B * n - A_thr + 1) : ℕ) : ℝ) < (A'.card : ℝ) := by
      rw [hA'card]
      have hcast_lhs : ((r * (B * n - A_thr + 1) : ℕ) : ℝ) =
          (r : ℝ) * ((B * n - A_thr + 1 : ℕ) : ℝ) := by rw [Nat.cast_mul]
      have hcast_rhs : ((r + 1 + extCount R : ℕ) : ℝ) =
          (r : ℝ) + 1 + (extCount R : ℝ) := by push_cast; ring
      rw [hcast_lhs, hcast_rhs]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
      linarith
    exact_mod_cast hA'real
  have hcorr : IsCorrAgreeWt C w A_thr u v := by
    refine corrAgreeWt_of_collinear_subset w hw u v hv_mem A' hKgt (fun β hβ => ?_)
    rw [← hA'collinear β hβ]
    exact hc_agree' β (hA'sub hβ)
  have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
  rcases hA'ne with ⟨β₀, hβ₀⟩
  exact hc_unexp' β₀ (hA'sub hβ₀) v hcorr (hA'collinear β₀ hβ₀)

/-- **Corollary 2 (Affine-Line MCA Beyond `δ/3` and Past the Unique-Decoding Radius `δ/2`).**
Instantiating Theorem 1 at `r = 1`, `B = 1`, `w ≡ 1` yields full unweighted Mutual Correlated
Agreement for affine lines in every linear code up to `(1 - e/n)^3 > 1 - d/n`, strictly beating
`δ/3` for all `δ ∈ (0, 1)` and strictly exceeding `δ/2` for all `δ > 3 - √5`. -/
theorem unweighted_mca_line_beyond_unique
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u : Fin 2 → ι → F) (S : Finset F)
    (hS : ∀ β ∈ S, ∃ c ∈ C, hammingDist (curveEval u β) c ≤ e ∧
      ∀ v : Fin 2 → ι → F, IsCorrAgree C e u v → c ≠ curveEval v β) :
    (S.card : ℝ) ≤ curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn
  have hη' : 0 < (((Fintype.card ι - e : ℕ) : ℝ) / ((1 : ℕ) * Fintype.card ι)) ^ (1 + 2) -
      (1 - (d : ℝ) / Fintype.card ι) := by
    have hsub : ((Fintype.card ι - e : ℕ) : ℝ) / ((1 : ℕ) * Fintype.card ι) =
        1 - (e : ℝ) / Fintype.card ι := by
      rw [Nat.cast_sub he, Nat.cast_one, one_mul]
      field_simp [hn_pos.ne']
    rw [hsub]
    exact hη
  refine weighted_mca_curve_linear hn hd hdn le_rfl one_pos (by omega) hmin
    (fun _ => 1) (fun _ => le_rfl) hη' u S (fun β hβ => ?_)
  rcases hS β hβ with ⟨c, hcC, hdist, hunexp⟩
  refine ⟨c, hcC, ?_, fun v hv => hunexp v (isCorrAgree_of_wt_one he hv)⟩
  have hcompl := wtAgree_one_add_hammingDist (curveEval u β) c
  omega

/-- **Theorem 7 (Universal Relaxed Correlated-Agreement Ceiling Above `θ_{r+2}(δ)`).**
For any linear code `C` (without any minimum-distance assumption) and any `M ≥ r + 1` points
`S ⊆ F` where `curveEval u β` lies within distance `e` of `C`, there exists a codeword tuple
`v : Fin (r + 1) → ι → F` in `C` whose correlated disagreement fraction is at most
`1 - (∏_{j=0}^r max 0 (M * (1 - e/n) - j)) / (∏_{j=0}^r (M - j))`. -/
theorem relaxed_correlatedAgreement_curve_universal
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {r e : ℕ}
    (hn : 0 < Fintype.card ι) (he : e ≤ Fintype.card ι)
    (u : Fin (r + 1) → ι → F) (S : Finset F) (hM : r + 1 ≤ S.card)
    (hS : ∀ β ∈ S, ∃ c ∈ C, hammingDist (curveEval u β) c ≤ e) :
    ∃ v : Fin (r + 1) → ι → F, (∀ j, v j ∈ C) ∧
      ((Finset.univ.filter (fun i => ∃ j, u j i ≠ v j i)).card : ℝ) / (Fintype.card ι : ℝ) ≤
        1 - (∏ j ∈ Finset.range (r + 1),
              max (0 : ℝ) ((S.card : ℝ) * (1 - (e : ℝ) / Fintype.card ι) - (j : ℝ))) /
            (∏ j ∈ Finset.range (r + 1), ((S.card : ℝ) - (j : ℝ))) := by
  classical
  set n := Fintype.card ι
  set M := S.card
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  choose c_wit hc_mem hc_dist using hS
  let c : F → ι → F := fun β => if h : β ∈ S then c_wit β h else 0
  have hc_mem' : ∀ β ∈ S, c β ∈ C := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]; exact hc_mem β hβ
  have hc_dist' : ∀ β ∈ S, hammingDist (curveEval u β) (c β) ≤ e := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]; exact hc_dist β hβ
  let g : ι → ℕ := fun i => (S.filter (fun β => curveEval u β i = c β i)).card
  have hsum_g : (M : ℝ) * (1 - (e : ℝ) / n) ≤ (∑ i : ι, (g i : ℝ)) / n := by
    have hnat : M * (n - e) ≤ ∑ i : ι, g i := by
      calc M * (n - e)
          = ∑ _β ∈ S, (n - e) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ β ∈ S, (Finset.univ.filter (fun i : ι => curveEval u β i = c β i)).card := by
            refine Finset.sum_le_sum (fun β hβ => ?_)
            have hcompl := card_filter_eq_add_hammingDist (curveEval u β) (c β)
            have := hc_dist' β hβ
            omega
        _ = ∑ i : ι, g i := by
            simp only [g, Finset.card_filter]
            exact Finset.sum_comm
    have hreal : (M : ℝ) * ((n - e : ℕ) : ℝ) ≤ ∑ i : ι, (g i : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub he] at hreal
    rw [le_div_iff₀ hn_pos]
    have : (M : ℝ) * (1 - (e : ℝ) / n) * n = (M : ℝ) * ((n : ℝ) - (e : ℝ)) := by
      field_simp [hn_pos.ne']
    linarith
  have hjensen := jensen_choose_sum hn (r + 1) g ((M : ℝ) * (1 - (e : ℝ) / n)) hsum_g
  let PR := S.powersetCard (r + 1)
  let sharedAgree : Finset F → ℕ :=
    fun R => (Finset.univ.filter (fun i : ι => ∀ β ∈ R, curveEval u β i = c β i)).card
  have hdouble_PR : ∑ R ∈ PR, sharedAgree R = ∑ i : ι, Nat.choose (g i) (r + 1) :=
    sum_sharedAgree_powersetCard u c S
  have hPR_card : PR.card = Nat.choose M (r + 1) := by
    simp only [PR, M, Finset.card_powersetCard]
  have hPR_pos : 0 < PR.card := by
    rw [hPR_card]
    exact Nat.choose_pos hM
  have hprod_M : (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ))) =
      ((Nat.factorial (r + 1) : ℕ) : ℝ) * (PR.card : ℝ) := by
    rw [hPR_card, ← fallingMax_natCast (r + 1) M, fallingMax_natCast_eq_prod hM]
  have hexists_R : ∃ R ∈ PR,
      (n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
          (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ))) ≤ (sharedAgree R : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_lt : (∑ R ∈ PR, (sharedAgree R : ℝ)) <
        (PR.card : ℝ) * ((n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
          (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ)))) := by
      calc ∑ R ∈ PR, (sharedAgree R : ℝ)
          < ∑ _R ∈ PR, (n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
              (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hPR_pos) hall
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hfact_pos : (0 : ℝ) < ((Nat.factorial (r + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hsimp : (PR.card : ℝ) * ((n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
        (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ)))) =
        (n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
          ((Nat.factorial (r + 1) : ℕ) : ℝ) := by
      rw [hprod_M]
      have hPR_ne : (PR.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hPR_pos).ne'
      field_simp [hfact_pos.ne', hPR_ne]
    rw [hsimp] at hsum_lt
    have hcast : ∑ R ∈ PR, (sharedAgree R : ℝ) =
        ∑ i : ι, ((Nat.choose (g i) (r + 1) : ℕ) : ℝ) := by exact_mod_cast hdouble_PR
    rw [hcast] at hsum_lt
    have hge := (div_le_iff₀' hfact_pos).mpr hjensen
    linarith
  rcases hexists_R with ⟨R, hRPR, hRagr⟩
  have hRS : R ⊆ S := (Finset.mem_powersetCard.mp hRPR).1
  have hRcard : R.card = r + 1 := (Finset.mem_powersetCard.mp hRPR).2
  let v := lagrangeCodeTuple (r := r) R c
  refine ⟨v, fun j => lagrangeCodeTuple_mem R c (fun β hβ => hc_mem' β (hRS hβ)) j, ?_⟩
  have hsub_agr : Finset.univ.filter (fun i : ι => ∀ β ∈ R, curveEval u β i = c β i) ⊆
      Finset.univ.filter (fun i : ι => ∀ j : Fin (r + 1), u j i = v j i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hinterp : Lagrange.interpolate R id (fun β => c β i) =
        Lagrange.interpolate R id (fun β => curveEval u β i) := by
      rw [Lagrange.interpolate_apply, Lagrange.interpolate_apply]
      refine Finset.sum_congr rfl (fun β hβ => ?_)
      rw [hi β hβ]
    rw [lagrange_interpolate_curveEval hRcard u i] at hinterp
    intro j
    have := congr_arg (fun q : Polynomial F => q.coeff (j : ℕ)) hinterp
    simp only [poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
    rw [Finset.sum_eq_single j] at this
    · simpa only [v, lagrangeCodeTuple, ↓reduceIte, mul_one] using this.symm
    · intro j' _ hj'
      have hne : (j : ℕ) ≠ (j' : ℕ) := fun h => hj' (Fin.ext h.symm)
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcompl : (Finset.univ.filter (fun i : ι => ∀ j : Fin (r + 1), u j i = v j i)).card +
      (Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card = n := by
    simpa only [n, not_forall, Finset.card_univ] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (p := fun i : ι => ∀ j : Fin (r + 1), u j i = v j i)
  have hcard_agr : sharedAgree R ≤
      (Finset.univ.filter (fun i : ι => ∀ j : Fin (r + 1), u j i = v j i)).card :=
    Finset.card_le_card hsub_agr
  have hdis_real :
      ((Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card : ℝ) ≤
      (n : ℝ) - (sharedAgree R : ℝ) := by
    have : (Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card +
        sharedAgree R ≤ n := by omega
    have hcast :
        ((Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card : ℝ) +
        (sharedAgree R : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  rw [div_le_iff₀ hn_pos]
  have hRHS_eq : (1 - fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
      (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ)))) * (n : ℝ) =
      (n : ℝ) - (n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
        (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ))) := by ring
  have hbound :
      ((Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card : ℝ) ≤
      (1 - fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
        (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ)))) * (n : ℝ) := by
    rw [hRHS_eq]
    linarith
  simpa only [fallingMax, M, n] using hbound

end Cslib.Code.LinearCodeIOPP
