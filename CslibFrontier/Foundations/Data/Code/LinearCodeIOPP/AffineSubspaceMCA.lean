/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.AffineSubspaceHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.WeightedCurveMCA
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-Independent Affine-Subspace Proximity Gap and Zero-Exception MCA

Proves Theorem 5 (`affineSubspace_mca_dimIndependent`): for any linear code `C` of minimum distance
at least `d` over a finite field `F` of size `q > e`, any subspace dimension `m ≥ 1`, and any
radius `e` satisfying `2 * e < d` and `(1 - e/n)^3 > 1 - d/n`, either `(u₀, u)` admits affine
correlated agreement within `e` (with zero MCA exceptions across all `x ∈ F^m`), or the fraction of
`x ∈ F^m` within Hamming distance `e` of `C` is at most `(curveMcaBound n d 1 1 (n - e) + 2) / q`,
completely independent of `m`.

## Main results

* `Cslib.Code.LinearCodeIOPP.affineSubspace_mca_dimIndependent`: dimension-independent
  affine-subspace proximity gap and zero-exception Mutual Correlated Agreement below
  `min (δ/2, θ₃(δ))`.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

private lemma eq_of_hammingDist_le_of_le_minDist {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e : ℕ}
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) (h2e : 2 * e < d)
    {w c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h₁ : hammingDist w c₁ ≤ e) (h₂ : hammingDist w c₂ ≤ e) : c₁ = c₂ :=
  eq_of_hammingDist_le_of_two_mul_lt_minDist
    (lt_of_lt_of_le (by exact_mod_cast h2e) hmin)
    hc₁ hc₂ (by rwa [hammingDist_comm]) (by rwa [hammingDist_comm])

/-- **Theorem 5 (Dimension-Independent Affine-Subspace Proximity Gap and Zero-Exception MCA).**
Over any finite field `F` with `e < |F|`, for every linear code `C` with `d ≤ minDist C`, every
subspace dimension `m ≥ 1`, and every `e` with `2 * e < d` and `(1 - e/n)^3 > 1 - d/n`, either
`(u₀, u)` has affine correlated agreement within `e` (forcing zero MCA exceptions across all
`x ∈ F^m`), or the fraction of `x ∈ F^m` within distance `e` of `C` is at most
`(curveMcaBound n d 1 1 (n - e) + 2) / |F|`, completely independent of `m`. -/
theorem affineSubspace_mca_dimIndependent
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e m : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (hm : 1 ≤ m) (h2e : 2 * e < d) (hq : e < Fintype.card F)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u₀ : ι → F) (u : Fin m → ι → F)
    (S : Finset (Fin m → F))
    (hS : ∀ x ∈ S, ∃ c ∈ C, hammingDist (affineEval u₀ u x) c ≤ e) :
    (∃ v₀ v, IsAffineCorrAgree C e u₀ u v₀ v ∧
      ∀ (x : Fin m → F) (c : ι → F), c ∈ C → hammingDist (affineEval u₀ u x) c ≤ e →
        c = affineEval v₀ v x) ∨
    ((S.card : ℝ) / (Fintype.card F : ℝ) ^ m ≤
      (curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) + 2) /
        (Fintype.card F : ℝ)) := by
  classical
  by_cases hcorr : ∃ v₀ v, IsAffineCorrAgree C e u₀ u v₀ v
  · left
    rcases hcorr with ⟨v₀, v, hv, hdis⟩
    refine ⟨v₀, v, ⟨hv, hdis⟩, fun x c hcC hdist => ?_⟩
    have hvx_mem : affineEval v₀ v x ∈ C := by
      have : affineEval v₀ v x = v₀ + ∑ j : Fin m, (x j) • v j := by
        ext i
        simp only [affineEval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [this]
      exact C.add_mem hv (C.sum_mem (fun j _ => C.smul_mem _ (hdis.1 j)))
    have hvx_dist : hammingDist (affineEval u₀ u x) (affineEval v₀ v x) ≤ e := by
      have hsub : Finset.univ.filter (fun i : ι => affineEval u₀ u x i ≠ affineEval v₀ v x i) ⊆
          Finset.univ.filter (fun i : ι => u₀ i ≠ v₀ i ∨ ∃ j, u j i ≠ v j i) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hall
        push Not at hall
        apply hi
        simp only [affineEval, hall.1]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => by rw [hall.2 j])
      exact le_trans (Finset.card_le_card hsub) hdis.2
    exact eq_of_hammingDist_le_of_le_minDist hmin h2e hcC hvx_mem hdist hvx_dist
  · right
    set q := Fintype.card F
    set n := Fintype.card ι
    set M_line := curveMcaBound n d 1 1 (n - e)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
    have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq_pos m
    have he_le : e ≤ n := by omega
    let G_all : Finset (Fin m → F) :=
      Finset.univ.filter (fun x => ∃ c ∈ C, hammingDist (affineEval u₀ u x) c ≤ e)
    have hS_sub : S ⊆ G_all := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS x hx⟩
    suffices hG_le : (G_all.card : ℝ) / (q : ℝ) ^ m ≤ (M_line + 2) / (q : ℝ) by
      exact le_trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hS_sub)) hqm_pos.le) hG_le
    by_contra hgt
    push Not at hgt
    have hM_nonneg : 0 ≤ M_line := curveMcaBound_line_nonneg hn he_le hη
    have hG_ne : G_all.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at hgt
      have : 0 < (M_line + 2) / (q : ℝ) := div_pos (by linarith) hq_pos
      linarith
    have hG_wit : ∀ x ∈ G_all, ∃ c ∈ C, hammingDist (affineEval u₀ u x) c ≤ e :=
      fun x hx => (Finset.mem_filter.mp hx).2
    choose c_wit hc_mem hc_dist using hG_wit
    let distOf : (Fin m → F) → ℕ :=
      fun x => if h : x ∈ G_all then hammingDist (affineEval u₀ u x) (c_wit x h) else 0
    obtain ⟨xstar, hxstar_mem, hxstar_max⟩ := G_all.exists_max_image distOf hG_ne
    set vstar := c_wit xstar hxstar_mem
    have hvstar_mem : vstar ∈ C := hc_mem xstar hxstar_mem
    have hvstar_dist : hammingDist (affineEval u₀ u xstar) vstar ≤ e := hc_dist xstar hxstar_mem
    let Estar : Finset ι := Finset.univ.filter (fun i => affineEval u₀ u xstar i ≠ vstar i)
    have hEstar_card : Estar.card = hammingDist (affineEval u₀ u xstar) vstar := rfl
    let W : Submodule F (Fin m → F) :=
      { carrier := {y | ∃ w ∈ C, ∀ i, i ∉ Estar → affineEval 0 u y i = w i}
        zero_mem' := ⟨0, C.zero_mem, fun _ _ => by
          simp only [affineEval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]⟩
        add_mem' := by
          rintro y₁ y₂ ⟨w₁, hw₁, heq₁⟩ ⟨w₂, hw₂, heq₂⟩
          refine ⟨w₁ + w₂, C.add_mem hw₁ hw₂, fun i hi => ?_⟩
          simp only [affineEval, Pi.add_apply, Pi.zero_apply, zero_add, add_mul,
            Finset.sum_add_distrib]
          have h1 := heq₁ i hi
          have h2 := heq₂ i hi
          simp only [affineEval, Pi.zero_apply, zero_add] at h1 h2
          rw [h1, h2]
        smul_mem' := by
          rintro a y ⟨w, hw, heq⟩
          refine ⟨a • w, C.smul_mem a hw, fun i hi => ?_⟩
          simp only [affineEval, Pi.smul_apply, smul_eq_mul, zero_add, Pi.zero_apply]
          have h1 := heq i hi
          simp only [affineEval, Pi.zero_apply, zero_add] at h1
          rw [← h1, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring) }
    let L_set : (Fin m → F) → Finset F :=
      fun y => Finset.univ.filter (fun t : F => xstar + t • y ∈ G_all)
    let Y_good : Finset (Fin m → F) :=
      Finset.univ.filter (fun y => M_line < ((L_set y).card : ℝ))
    have hY_sub_W : ∀ y ∈ Y_good, y ∈ W := by
      intro y hy
      have hLy_gt : M_line < ((L_set y).card : ℝ) := (Finset.mem_filter.mp hy).2
      let g : Fin 2 → ι → F :=
        fun j => if j = 0 then affineEval u₀ u xstar else affineEval 0 u y
      have hg_eval : ∀ t : F, curveEval g t = affineEval u₀ u (xstar + t • y) := by
        intro t; ext i
        rw [curveEval, Fin.sum_univ_two]
        simp only [g, Fin.val_zero, pow_zero, one_mul, ↓reduceIte,
          Fin.val_one, pow_one, one_ne_zero, affineEval, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply, zero_add]
        rw [Finset.mul_sum, add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      have hex_corr : ∃ v_line : Fin 2 → ι → F, IsCorrAgree C e g v_line := by
        by_contra hno_line
        push Not at hno_line
        have hle := unweighted_mca_line_beyond_unique hn hd hdn he_le hmin hη g (L_set y)
          (fun t ht => by
            have htG : xstar + t • y ∈ G_all := (Finset.mem_filter.mp ht).2
            refine ⟨c_wit _ htG, hc_mem _ htG, ?_, fun v hv => absurd hv (hno_line v)⟩
            rw [hg_eval t]; exact hc_dist _ htG)
        linarith
      rcases hex_corr with ⟨v_line, hv_mem, hv_dis⟩
      let Ey : Finset ι := Finset.univ.filter (fun i : ι => ∃ j : Fin 2, g j i ≠ v_line j i)
      have hEy_le : Ey.card ≤ e := by
        convert hv_dis using 2
        ext i; simp only [Ey, Finset.mem_filter, Finset.mem_univ, true_and]
      have hv0_dist : hammingDist (affineEval u₀ u xstar) (v_line 0) ≤ e := by
        have hsub :
            Finset.univ.filter (fun i : ι => affineEval u₀ u xstar i ≠ v_line 0 i) ⊆ Ey := by
          intro i hi
          simp only [Ey, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨0, by simpa only [g, ↓reduceIte] using hi⟩
        exact le_trans (Finset.card_le_card hsub) hEy_le
      have hv0_eq : v_line 0 = vstar :=
        eq_of_hammingDist_le_of_le_minDist hmin h2e (hv_mem 0) hvstar_mem hv0_dist hvstar_dist
      have hEstar_sub : Estar ⊆ Ey := by
        intro i hi
        simp only [Estar, Ey, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨0, by simpa only [g, ↓reduceIte, hv0_eq] using hi⟩
      have hEy_eq : Ey = Estar := by
        by_contra hne_set
        have hlt_card : Estar.card < Ey.card :=
          Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hEstar_sub, fun h => hne_set h.symm⟩)
        let BadT : Finset F := Ey.biUnion (fun i =>
          Finset.univ.filter (fun t : F => curveEval g t i = curveEval v_line t i))
        have hBadT_le : BadT.card ≤ e := by
          calc BadT.card
              ≤ ∑ i ∈ Ey, (Finset.univ.filter
                  (fun t : F => curveEval g t i = curveEval v_line t i)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ Ey, 1 := by
                refine Finset.sum_le_sum (fun i hi => ?_)
                have hne_i : ∃ j : Fin 2, g j i ≠ v_line j i := (Finset.mem_filter.mp hi).2
                have hne_ab : g 0 i - v_line 0 i ≠ 0 ∨ g 1 i - v_line 1 i ≠ 0 := by
                  rcases hne_i with ⟨j, hj⟩
                  fin_cases j
                  · exact Or.inl (sub_ne_zero.mpr hj)
                  · exact Or.inr (sub_ne_zero.mpr hj)
                have hfeq : Finset.univ.filter
                      (fun t : F => curveEval g t i = curveEval v_line t i) =
                    Finset.univ.filter (fun t : F =>
                      (g 0 i - v_line 0 i) + t * (g 1 i - v_line 1 i) = 0) := by
                  ext t
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have hcg : curveEval g t i = g 0 i + t * g 1 i := by
                    rw [curveEval, Fin.sum_univ_two]
                    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
                  have hcv : curveEval v_line t i = v_line 0 i + t * v_line 1 i := by
                    rw [curveEval, Fin.sum_univ_two]
                    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
                  rw [hcg, hcv]
                  exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
                rw [hfeq]
                exact card_affine_roots_le_one hne_ab
            _ = Ey.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ e := hEy_le
        have hex_t1 : ∃ t₁ : F, t₁ ∉ BadT := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset F) ⊆ BadT := fun t _ => hall t
          have : Fintype.card F ≤ BadT.card := by
            simpa only [Finset.card_univ] using Finset.card_le_card hsub
          omega
        rcases hex_t1 with ⟨t₁, ht₁⟩
        have hvline_mem : curveEval v_line t₁ ∈ C := by
          have : curveEval v_line t₁ = ∑ j : Fin 2, (t₁ ^ (j : ℕ)) • v_line j := by
            ext i
            simp only [curveEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [this]
          exact C.sum_mem (fun j _ => C.smul_mem _ (hv_mem j))
        have hdis_eq : Finset.univ.filter (fun i : ι =>
            affineEval u₀ u (xstar + t₁ • y) i ≠ curveEval v_line t₁ i) = Ey := by
          ext i
          rw [← hg_eval t₁]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hne_i
            simp only [Ey, Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hall
            push Not at hall
            apply hne_i
            simp only [curveEval]
            refine Finset.sum_congr rfl (fun j _ => by rw [hall j])
          · intro hiEy heq_i
            apply ht₁
            exact Finset.mem_biUnion.mpr ⟨i, hiEy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_i⟩⟩
        have hdist_x1 :
            hammingDist (affineEval u₀ u (xstar + t₁ • y)) (curveEval v_line t₁) = Ey.card := by
          rw [hammingDist, hdis_eq]
        have hx1_mem : xstar + t₁ • y ∈ G_all :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, curveEval v_line t₁, hvline_mem, hdist_x1 ▸ hEy_le⟩
        have hcwit_eq : c_wit (xstar + t₁ • y) hx1_mem = curveEval v_line t₁ :=
          eq_of_hammingDist_le_of_le_minDist hmin h2e (hc_mem _ hx1_mem) hvline_mem
            (hc_dist _ hx1_mem) (hdist_x1 ▸ hEy_le)
        have hmax_le := hxstar_max (xstar + t₁ • y) hx1_mem
        simp only [distOf, hx1_mem, hxstar_mem, ↓reduceDIte, hcwit_eq, hdist_x1] at hmax_le
        rw [← hEstar_card] at hmax_le
        omega
      refine ⟨v_line 1, hv_mem 1, fun i hi => ?_⟩
      by_contra hne_i
      have hiEy : i ∈ Ey := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, 1, by simpa only [g, one_ne_zero, ↓reduceIte] using hne_i⟩
      exact hi (hEy_eq ▸ hiEy)
    have hsum_L_ge : (q - 1) * G_all.card ≤ ∑ y : Fin m → F, (L_set y).card := by
      have hswap : ∑ y : Fin m → F, (L_set y).card =
          ∑ t : F, (Finset.univ.filter (fun y : Fin m → F => xstar + t • y ∈ G_all)).card := by
        simp only [L_set, Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hnonzero : ∀ t : F, t ≠ 0 →
          (Finset.univ.filter (fun y : Fin m → F => xstar + t • y ∈ G_all)).card = G_all.card := by
        intro t ht
        refine Finset.card_bij (fun y _ => xstar + t • y) ?_ ?_ ?_
        · intro _ hy; exact (Finset.mem_filter.mp hy).2
        · intro _ _ _ _ heq
          exact smul_right_injective (Fin m → F) ht (add_left_cancel heq)
        · intro z hz
          refine ⟨t⁻¹ • (z - xstar), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]; exact hz
          · rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
      calc (q - 1) * G_all.card
          = ((Finset.univ.erase (0 : F)).card) * G_all.card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        _ = ∑ t ∈ Finset.univ.erase (0 : F),
              (Finset.univ.filter (fun y : Fin m → F => xstar + t • y ∈ G_all)).card := by
            rw [Finset.sum_congr rfl (fun t ht => hnonzero t (Finset.ne_of_mem_erase ht)),
              Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ t : F, (Finset.univ.filter (fun y : Fin m → F => xstar + t • y ∈ G_all)).card :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hsum_L_ub : (∑ y : Fin m → F, ((L_set y).card : ℝ)) ≤
        (Y_good.card : ℝ) * (q : ℝ) + (q : ℝ) ^ m * M_line := by
      have hsplit : ∑ y : Fin m → F, ((L_set y).card : ℝ) =
          ∑ y ∈ Y_good, ((L_set y).card : ℝ) +
          ∑ y ∈ Finset.univ \ Y_good, ((L_set y).card : ℝ) := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ Y_good)]
      rw [hsplit]
      have h1 : ∑ y ∈ Y_good, ((L_set y).card : ℝ) ≤ (Y_good.card : ℝ) * (q : ℝ) := by
        calc ∑ y ∈ Y_good, ((L_set y).card : ℝ)
            ≤ ∑ _y ∈ Y_good, (q : ℝ) :=
              Finset.sum_le_sum (fun _ _ => Nat.cast_le.mpr (Finset.card_le_univ _))
          _ = (Y_good.card : ℝ) * (q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ y ∈ Finset.univ \ Y_good, ((L_set y).card : ℝ) ≤ (q : ℝ) ^ m * M_line := by
        calc ∑ y ∈ Finset.univ \ Y_good, ((L_set y).card : ℝ)
            ≤ ∑ _y ∈ Finset.univ \ Y_good, M_line := by
              refine Finset.sum_le_sum (fun y hy => ?_)
              have hnot : ¬ (M_line < ((L_set y).card : ℝ)) := by
                intro hlt
                exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
              exact le_of_not_gt hnot
          _ = ((Finset.univ \ Y_good).card : ℝ) * M_line := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (q : ℝ) ^ m * M_line := by
              refine mul_le_mul_of_nonneg_right ?_ hM_nonneg
              have hle : (Finset.univ \ Y_good).card ≤ Fintype.card (Fin m → F) :=
                Finset.card_le_univ _
              rw [Fintype.card_fun, Fintype.card_fin] at hle
              exact_mod_cast hle
      linarith
    have hY_gt : (q : ℝ) ^ (m - 1) < (Y_good.card : ℝ) := by
      have hge_real : ((q : ℝ) - 1) * (G_all.card : ℝ) ≤
          ∑ y : Fin m → F, ((L_set y).card : ℝ) := by
        have h1 : (((q - 1) * G_all.card : ℕ) : ℝ) ≤ ∑ y : Fin m → F, ((L_set y).card : ℝ) := by
          exact_mod_cast hsum_L_ge
        have hq1 : 1 ≤ q := Fintype.card_pos
        rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one] at h1
        exact h1
      have hcomb : ((q : ℝ) - 1) * (G_all.card : ℝ) ≤
          (Y_good.card : ℝ) * (q : ℝ) + (q : ℝ) ^ m * M_line := le_trans hge_real hsum_L_ub
      have hG_le_qm : (G_all.card : ℝ) ≤ (q : ℝ) ^ m := by
        have := Finset.card_le_univ G_all
        rw [Fintype.card_fun, Fintype.card_fin] at this
        exact_mod_cast this
      have hG_gt_mul : (M_line + 2) * (q : ℝ) ^ m < (G_all.card : ℝ) * (q : ℝ) := by
        have h1 := (div_lt_div_iff₀ hq_pos hqm_pos).mp hgt
        linarith
      have hpow_m : (q : ℝ) ^ m = (q : ℝ) ^ (m - 1) * (q : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      have hYmul : (q : ℝ) ^ m < (Y_good.card : ℝ) * (q : ℝ) := by nlinarith
      rw [hpow_m] at hYmul
      exact lt_of_mul_lt_mul_right hYmul hq_pos.le
    have hW_top : W = ⊤ := by
      by_contra hWne
      have hle := card_proper_submodule_le hm W hWne Y_good hY_sub_W
      have hle_real : (Y_good.card : ℝ) ≤ (q : ℝ) ^ (m - 1) := by exact_mod_cast hle
      linarith
    have hbasis : ∀ j : Fin m, ∃ w ∈ C, ∀ i, i ∉ Estar → u j i = w i := by
      intro j
      have hmem : (Pi.single j (1 : F) : Fin m → F) ∈ W := by rw [hW_top]; trivial
      rcases hmem with ⟨w, hwC, hweq⟩
      refine ⟨w, hwC, fun i hi => ?_⟩
      have := hweq i hi
      simpa only [affineEval, Pi.zero_apply, zero_add, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using this
    choose v hvC hveq using hbasis
    have hxstar_W : xstar ∈ W := by rw [hW_top]; trivial
    rcases hxstar_W with ⟨wx, hwxC, hwxeq⟩
    let v₀ : ι → F := vstar - wx
    have hv₀C : v₀ ∈ C := C.sub_mem hvstar_mem hwxC
    apply hcorr
    refine ⟨v₀, v, hv₀C, hvC, ?_⟩
    have hsub : Finset.univ.filter (fun i : ι => u₀ i ≠ v₀ i ∨ ∃ j, u j i ≠ v j i) ⊆ Estar := by
      intro i hi
      by_contra hiE
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with hu₀ | ⟨j, huj⟩
      · apply hu₀
        have h1 : affineEval u₀ u xstar i = vstar i := by
          by_contra hne
          exact hiE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have h2 := hwxeq i hiE
        simp only [affineEval, Pi.zero_apply, zero_add] at h1 h2
        simp only [v₀, Pi.sub_apply]
        linear_combination h1 - h2
      · exact huj (hveq j i hiE)
    exact le_trans (Finset.card_le_card hsub) hvstar_dist

end Cslib.Code.LinearCodeIOPP
