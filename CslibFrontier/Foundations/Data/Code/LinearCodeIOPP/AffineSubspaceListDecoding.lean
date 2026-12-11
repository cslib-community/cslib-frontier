/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.AffineSubspaceHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ConstrainedMCA
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.WeightedCurveMCA
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# List-Decoding-Regime Affine-Subspace MCA Past `δ/2` via Puncturing Invariance

Proves Theorem 6 (`affineSubspace_mca_listDecoding`): across the entire cubic regime
`(1 - e/n)^3 > 1 - d/n`—including strictly past the unique-decoding radius `δ/2` whenever
`δ > 3 - √5`—for every `m ≥ 1`, every linear code `C` with `d ≤ minDist C` over a finite field `F`
satisfies `m`-dimensional affine-subspace Mutual Correlated Agreement with exception fraction at
most `(∑_{t < m} L^t) * (curveMcaBound n d 1 1 (n - e) + 1) / |F|`, where
`L = max 1 ⌊johnsonListBound n d e⌋₊`.

The proof proceeds by induction on `m`, combining Markov averaging across 1D slices, the
alphabet-independent interleaved Johnson list bound (`interleaved_johnson_list_bound`), and
puncturing invariance (`Cslib.Code.punctureLinear` + `puncturing_params_mono`).

## Main results

* `Cslib.Code.LinearCodeIOPP.affineSubspace_mca_listDecoding`: list-decoding-regime
  affine-subspace Mutual Correlated Agreement across all `(1 - e/n)^3 > 1 - d/n`.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- **Theorem 6 (List-Decoding-Regime Affine-Subspace MCA Past `δ/2` via Puncturing Invariance).**
Over any finite field `F`, for every linear code `C` with `d ≤ minDist C`, every dimension `m ≥ 1`,
and every `e ≤ n` across the full regime `(1 - e/n)^3 > 1 - d/n` (including `e ≥ d/2` whenever
`d/n > 3 - √5`), the fraction of `x ∈ F^m` admitting an unexplained close codeword satisfies
`|S| / |F|^m ≤ (∑_{t < m} L^t) * (curveMcaBound n d 1 1 (n - e) + 1) / |F|`, where
`L = max 1 ⌊johnsonListBound n d e⌋₊`. -/
theorem affineSubspace_mca_listDecoding
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e m : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (hm : 1 ≤ m) (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u₀ : ι → F) (u : Fin m → ι → F)
    (S : Finset (Fin m → F))
    (hS : ∀ x ∈ S, ∃ c ∈ C, hammingDist (affineEval u₀ u x) c ≤ e ∧
      ∀ v₀ v, IsAffineCorrAgree C e u₀ u v₀ v → c ≠ affineEval v₀ v x) :
    (S.card : ℝ) / (Fintype.card F : ℝ) ^ m ≤
      (∑ t ∈ Finset.range m,
        ((max 1 (Nat.floor (johnsonListBound (Fintype.card ι) d e)) : ℕ) : ℝ) ^ t) *
        (curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) + 1) /
        (Fintype.card F : ℝ) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k generalizing ι C d e with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one]
    have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    refine div_le_div_of_nonneg_right ?_ hq_pos.le
    let S₁ : Finset F := S.image (fun x : Fin 1 → F => x 0)
    have hS₁_card : S₁.card = S.card := by
      refine Finset.card_image_of_injective S (fun x y hxy => ?_)
      ext j; fin_cases j; exact hxy
    let u_line : Fin 2 → ι → F := fun j => if j = 0 then u₀ else u 0
    have hline_le := unweighted_mca_line_beyond_unique hn hd hdn he hmin hη u_line S₁
      (fun β hβ => by
        rcases Finset.mem_image.mp hβ with ⟨x, hxS, rfl⟩
        rcases hS x hxS with ⟨c, hcC, hdist, hunexp⟩
        have hev_eq : curveEval u_line (x 0) = affineEval u₀ u x := by
          ext i
          rw [curveEval, Fin.sum_univ_two, affineEval, Fin.sum_univ_one]
          simp only [u_line, Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.val_one, pow_one,
            one_ne_zero]
        refine ⟨c, hcC, hev_eq.symm ▸ hdist, fun v hv => ?_⟩
        have haff : IsAffineCorrAgree C e u₀ u (v 0) (fun _ => v 1) := by
          refine ⟨hv.1 0, fun _ => hv.1 1, ?_⟩
          refine le_trans (Finset.card_le_card (fun i hi => ?_)) hv.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases hi with h0 | ⟨j, hj⟩
          · exact ⟨0, by simpa only [u_line, ↓reduceIte] using h0⟩
          · fin_cases j
            change u 0 i ≠ v 1 i at hj
            exact ⟨1, by simpa only [u_line, one_ne_zero, ↓reduceIte] using hj⟩
        have hveq : curveEval v (x 0) = affineEval (v 0) (fun _ => v 1) x := by
          ext i
          rw [curveEval, Fin.sum_univ_two, affineEval, Fin.sum_univ_one]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
        rw [hveq]
        exact hunexp (v 0) (fun _ => v 1) haff)
    rw [← hS₁_card]
    linarith
  | succ k ih =>
    set n := Fintype.card ι
    set q := Fintype.card F
    set M_line := curveMcaBound n d 1 1 (n - e)
    set L_nat : ℕ := max 1 (Nat.floor (johnsonListBound n d e))
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
    have hM_nonneg : 0 ≤ M_line := curveMcaBound_line_nonneg hn he hη
    set G_sum : ℝ := ∑ t ∈ Finset.range (k + 1), (L_nat : ℝ) ^ t
    have hG_sum_rec :
        (∑ t ∈ Finset.range (k + 2), (L_nat : ℝ) ^ t) = 1 + (L_nat : ℝ) * G_sum := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]
      congr 1
      simp only [G_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => by rw [pow_succ'])
    rw [hG_sum_rec]
    let u_pre : Fin (k + 1) → ι → F := fun j => u j.castSucc
    let u_last : ι → F := u (Fin.last (k + 1))
    choose c_wit hc_mem hc_dist hc_unexp using hS
    let slice : (Fin (k + 1) → F) → Finset F :=
      fun xbar => Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)
    let Heavy : Finset (Fin (k + 1) → F) :=
      Finset.univ.filter (fun xbar => M_line < ((slice xbar).card : ℝ))
    have hS_eq_sum : S.card = ∑ xbar : Fin (k + 1) → F, (slice xbar).card := by
      have hbij : S.card =
          ((Finset.univ : Finset (Fin (k + 1) → F)).sigma slice).card := by
        refine Finset.card_bij (fun x _ => ⟨Fin.init x, x (Fin.last (k + 1))⟩) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, slice, Finset.mem_filter,
            Fin.snoc_init_self]
          exact hx
        · intro x₁ _ x₂ _ heq
          have h1 : Fin.init x₁ = Fin.init x₂ := congr_arg Sigma.fst heq
          have h2 : x₁ (Fin.last (k + 1)) = x₂ (Fin.last (k + 1)) :=
            eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, h1, h2]
        · rintro ⟨xbar, α⟩ h
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, slice, Finset.mem_filter] at h
          refine ⟨Fin.snoc xbar α, h, ?_⟩
          simp only [Fin.init_snoc, Fin.snoc_last]
      rw [hbij, Finset.card_sigma]
    have hmarkov : (S.card : ℝ) / (q : ℝ) ^ (k + 2) ≤
        M_line / (q : ℝ) + (Heavy.card : ℝ) / (q : ℝ) ^ (k + 1) := by
      have hsum_ub : (S.card : ℝ) ≤
          (Heavy.card : ℝ) * (q : ℝ) + (q : ℝ) ^ (k + 1) * M_line := by
        have hS_real : (S.card : ℝ) = ∑ xbar : Fin (k + 1) → F, ((slice xbar).card : ℝ) := by
          exact_mod_cast hS_eq_sum
        rw [hS_real]
        have hsplit : ∑ xbar : Fin (k + 1) → F, ((slice xbar).card : ℝ) =
            ∑ xbar ∈ Heavy, ((slice xbar).card : ℝ) +
            ∑ xbar ∈ Finset.univ \ Heavy, ((slice xbar).card : ℝ) :=
          ((add_comm _ _).trans (Finset.sum_sdiff (Finset.subset_univ Heavy))).symm
        rw [hsplit]
        have h1 : ∑ xbar ∈ Heavy, ((slice xbar).card : ℝ) ≤ (Heavy.card : ℝ) * (q : ℝ) := by
          calc ∑ xbar ∈ Heavy, ((slice xbar).card : ℝ)
              ≤ ∑ _xbar ∈ Heavy, (q : ℝ) :=
                Finset.sum_le_sum (fun _ _ => Nat.cast_le.mpr (Finset.card_le_univ _))
            _ = (Heavy.card : ℝ) * (q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ xbar ∈ Finset.univ \ Heavy, ((slice xbar).card : ℝ) ≤
            (q : ℝ) ^ (k + 1) * M_line := by
          calc ∑ xbar ∈ Finset.univ \ Heavy, ((slice xbar).card : ℝ)
              ≤ ∑ _xbar ∈ Finset.univ \ Heavy, M_line := by
                refine Finset.sum_le_sum (fun xbar hx => ?_)
                have hnot : ¬ (M_line < ((slice xbar).card : ℝ)) := by
                  intro hlt
                  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                exact le_of_not_gt hnot
            _ = ((Finset.univ \ Heavy).card : ℝ) * M_line := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (q : ℝ) ^ (k + 1) * M_line := by
                refine mul_le_mul_of_nonneg_right ?_ hM_nonneg
                have := Finset.card_le_univ (Finset.univ \ Heavy)
                rw [Fintype.card_fun, Fintype.card_fin] at this
                exact_mod_cast this
        linarith
      rw [div_le_iff₀ (pow_pos hq_pos (k + 2))]
      have hpow : (q : ℝ) ^ (k + 2) = (q : ℝ) ^ (k + 1) * (q : ℝ) := pow_succ _ _
      have hRHS : (M_line / (q : ℝ) + (Heavy.card : ℝ) / (q : ℝ) ^ (k + 1)) * (q : ℝ) ^ (k + 2) =
          (q : ℝ) ^ (k + 1) * M_line + (Heavy.card : ℝ) * (q : ℝ) := by
        rw [hpow]
        field_simp [hq_pos.ne', (pow_pos hq_pos (k + 1)).ne']
      linarith
    have hHeavy_wit : ∀ xbar ∈ Heavy, ∃ (v_bar w_bar : ι → F) (α : F) (hα : Fin.snoc xbar α ∈ S),
        v_bar ∈ C ∧ w_bar ∈ C ∧
        (Finset.univ.filter
          (fun i : ι => affineEval u₀ u_pre xbar i ≠ v_bar i ∨ u_last i ≠ w_bar i)).card ≤ e ∧
        c_wit (Fin.snoc xbar α) hα = fun i => v_bar i + α * w_bar i := by
      intro xbar hxbar
      have hgt_sl : M_line < ((slice xbar).card : ℝ) := (Finset.mem_filter.mp hxbar).2
      let g : Fin 2 → ι → F := fun j => if j = 0 then affineEval u₀ u_pre xbar else u_last
      have hg_eval : ∀ α : F, curveEval g α = affineEval u₀ u (Fin.snoc xbar α) := by
        intro α; ext i
        rw [curveEval, Fin.sum_univ_two]
        simp only [g, Fin.val_zero, pow_zero, one_mul, ↓reduceIte,
          Fin.val_one, pow_one, one_ne_zero, affineEval]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        simp only [u_pre, u_last, Fin.snoc_castSucc, Fin.snoc_last]
        ring
      by_contra hno
      push Not at hno
      have hle := unweighted_mca_line_beyond_unique hn hd hdn he hmin hη g (slice xbar)
        (fun α hα => by
          have hαS : Fin.snoc xbar α ∈ S := (Finset.mem_filter.mp hα).2
          refine ⟨c_wit _ hαS, hc_mem _ hαS, (hg_eval α).symm ▸ hc_dist _ hαS, fun v hv => ?_⟩
          have hdis : (Finset.univ.filter (fun i : ι =>
              affineEval u₀ u_pre xbar i ≠ v 0 i ∨ u_last i ≠ v 1 i)).card ≤ e := by
            refine le_trans (Finset.card_le_card (fun i hi => ?_)) hv.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rcases hi with h0 | h1
            · exact ⟨0, by simpa only [g, ↓reduceIte] using h0⟩
            · exact ⟨1, by simpa only [g, one_ne_zero, ↓reduceIte] using h1⟩
          have hveq : curveEval v α = fun i => v 0 i + α * v 1 i := by
            ext i
            rw [curveEval, Fin.sum_univ_two]
            simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
          rw [hveq]
          exact hno (v 0) (v 1) α hαS (hv.1 0) (hv.1 1) hdis)
      linarith
    choose v_bar w_bar α_wit hαS hv_bar_mem hw_bar_mem hbar_dis hc_eq using hHeavy_wit
    let W_list : Finset (ι → F) := Heavy.attach.image (fun p => w_bar p.val p.property)
    have hη₂ : 0 < (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) := sq_gap_of_cubic_gap hn hη
    have hW_card_le : W_list.card ≤ L_nat := by
      let T₁ : Finset (Fin 1 → ι → F) := W_list.image (fun w _ => w)
      have hT₁_card : T₁.card = W_list.card :=
        Finset.card_image_of_injective _ (fun _ _ hab => congr_fun hab 0)
      have hT₁_corr : ∀ v ∈ T₁, IsCorrAgree C e (fun _ : Fin 1 => u_last) v := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨w, hwW, rfl⟩
        rcases Finset.mem_image.mp hwW with ⟨⟨xbar, hxbar⟩, _, rfl⟩
        refine ⟨fun _ => hw_bar_mem xbar hxbar, ?_⟩
        refine le_trans (Finset.card_le_card (fun i hi => ?_)) (hbar_dis xbar hxbar)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with ⟨_, hj⟩
        exact Or.inr hj
      have hJ := interleaved_johnson_list_bound hn hd hdn he hmin hη₂
        (fun _ : Fin 1 => u_last) T₁ hT₁_corr
      rw [hT₁_card] at hJ
      exact le_trans (Nat.le_floor hJ) (le_max_right 1 _)
    have hfiber_bound : ∀ wstar ∈ W_list,
        ((Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = wstar)).card : ℝ) /
          (q : ℝ) ^ (k + 1) ≤ G_sum * (M_line + 1) / (q : ℝ) := by
      intro wstar hwstar
      rcases Finset.mem_image.mp hwstar with ⟨⟨x₀, hx₀⟩, _, rfl⟩
      set w0 := w_bar x₀ hx₀
      have hw0C : w0 ∈ C := hw_bar_mem x₀ hx₀
      let E0 : Finset ι := Finset.univ.filter (fun i => u_last i ≠ w0 i)
      have hE0_le : E0.card ≤ e := by
        refine le_trans (Finset.card_le_card (fun i hi => ?_)) (hbar_dis x₀ hx₀)
        simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact Or.inr hi
      set Hw := Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = w0)
      have hed : e < d := lt_of_cubic_gap hn he hη
      let ι' := {i : ι // i ∉ E0}
      have hn'_eq : Fintype.card ι' = n - E0.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have hE0_lt_n : E0.card < n := by omega
      let res : (ι → F) →ₗ[F] (ι' → F) := LinearMap.funLeft F F Subtype.val
      let C' : Submodule F (ι' → F) := punctureLinear C Subtype.val
      have hres_inj : ∀ c₁ ∈ C, ∀ c₂ ∈ C, res c₁ = res c₂ → c₁ = c₂ := by
        intro c₁ hc₁ c₂ hc₂ heq
        by_contra hne
        have hdiff_mem : c₁ - c₂ ∈ C := C.sub_mem hc₁ hc₂
        have hd_le := le_hammingDist_zero_of_le_minDist hmin hdiff_mem (sub_ne_zero.mpr hne)
        have hsub : Finset.univ.filter (fun i : ι => (c₁ - c₂) i ≠ 0) ⊆ E0 := by
          intro i hi
          by_contra hiE
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, sub_ne_zero] at hi
          exact hi (congr_fun heq ⟨i, hiE⟩)
        have : hammingDist (c₁ - c₂) 0 ≤ E0.card := Finset.card_le_card hsub
        omega
      have hHw_unexp : ∀ xbar ∈ Hw, ∃ c' ∈ C',
          hammingDist (affineEval (res u₀) (fun j => res (u_pre j)) xbar) c' ≤ e - E0.card ∧
          ∀ v₀' v', IsAffineCorrAgree C' (e - E0.card) (res u₀) (fun j => res (u_pre j)) v₀' v' →
            c' ≠ affineEval v₀' v' xbar := by
        intro xbar hxbar
        have hxH : xbar ∈ Heavy := (Finset.mem_filter.mp hxbar).1
        rcases (Finset.mem_filter.mp hxbar).2 with ⟨_, hw_eq⟩
        refine ⟨res (v_bar xbar hxH),
          mem_punctureLinear.mpr ⟨v_bar xbar hxH, hv_bar_mem xbar hxH, rfl⟩, ?_, ?_⟩
        · have hdisj : Disjoint E0 (Finset.univ.filter (fun i : ι =>
              i ∉ E0 ∧ affineEval u₀ u_pre xbar i ≠ v_bar xbar hxH i)) := by
            rw [Finset.disjoint_left]
            intro i hiE hi2
            exact (Finset.mem_filter.mp hi2).2.1 hiE
          have hsub_u : E0 ∪ (Finset.univ.filter (fun i : ι =>
              i ∉ E0 ∧ affineEval u₀ u_pre xbar i ≠ v_bar xbar hxH i)) ⊆
              Finset.univ.filter (fun i : ι =>
                affineEval u₀ u_pre xbar i ≠ v_bar xbar hxH i ∨ u_last i ≠ w_bar xbar hxH i) := by
            intro i hi
            rcases Finset.mem_union.mp hi with hiE | hi2
            · simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hiE ⊢
              exact Or.inr (hw_eq.symm ▸ hiE)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi2 ⊢
              exact Or.inl hi2.2
          have hcard_eq : hammingDist (affineEval (res u₀) (fun j => res (u_pre j)) xbar)
              (res (v_bar xbar hxH)) =
              (Finset.univ.filter (fun i : ι =>
                i ∉ E0 ∧ affineEval u₀ u_pre xbar i ≠ v_bar xbar hxH i)).card := by
            rw [hammingDist]
            refine Finset.card_bij (fun (i : ι') _ => i.val) ?_ ?_ ?_
            · intro i hi
              have hi' : affineEval u₀ u_pre xbar i.val ≠ v_bar xbar hxH i.val :=
                (Finset.mem_filter.mp hi).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i.property, hi'⟩⟩
            · intro _ _ _ _ hab; exact Subtype.ext hab
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
          have hle_tot := Finset.card_le_card hsub_u
          rw [Finset.card_union_of_disjoint hdisj] at hle_tot
          have hbar := hbar_dis xbar hxH
          omega
        · intro v₀' v' hv' hceq'
          rcases mem_punctureLinear.mp hv'.1 with ⟨v₀_lift, hv₀C, hv₀_eq⟩
          have hv₀_res : res v₀_lift = v₀' := hv₀_eq
          subst hv₀_res
          have hv_lift_ex : ∀ j : Fin (k + 1), ∃ w ∈ C, res w = v' j :=
            fun j => mem_punctureLinear.mp (hv'.2.1 j)
          choose v_pre_lift hv_preC hv_pre_eq using hv_lift_ex
          let v_full : Fin (k + 2) → ι → F := Fin.snoc v_pre_lift w0
          have hv_full_mem : ∀ j, v_full j ∈ C := by
            intro j
            refine Fin.lastCases ?_ ?_ j
            · simp only [v_full, Fin.snoc_last]; exact hw0C
            · intro j'; simp only [v_full, Fin.snoc_castSucc]; exact hv_preC j'
          have hcorr_full : IsAffineCorrAgree C e u₀ u v₀_lift v_full := by
            refine ⟨hv₀C, hv_full_mem, ?_⟩
            let D' := Finset.univ.filter (fun i : ι' =>
              res u₀ i ≠ res v₀_lift i ∨ ∃ j : Fin (k + 1), res (u_pre j) i ≠ v' j i)
            have hsub :
                Finset.univ.filter (fun i : ι => u₀ i ≠ v₀_lift i ∨ ∃ j, u j i ≠ v_full j i) ⊆
                E0 ∪ D'.image Subtype.val := by
              intro i hi
              by_cases hiE : i ∈ E0
              · exact Finset.mem_union_left _ hiE
              · apply Finset.mem_union_right
                refine Finset.mem_image.mpr ⟨⟨i, hiE⟩, ?_, rfl⟩
                simp only [D', Finset.mem_filter, Finset.mem_univ, true_and]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                rcases hi with h0 | ⟨j, hj⟩
                · exact Or.inl h0
                · refine Fin.lastCases ?_ ?_ j hj
                  · intro hlast
                    exfalso
                    apply hiE
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    simpa only [v_full, u_last, Fin.snoc_last] using hlast
                  · intro j' hj'
                    refine Or.inr ⟨j', ?_⟩
                    simpa only [res, u_pre, v_full, ← hv_pre_eq j', LinearMap.funLeft_apply,
                      Function.comp_apply, Fin.snoc_castSucc] using hj'
            calc (Finset.univ.filter
                    (fun i : ι => u₀ i ≠ v₀_lift i ∨ ∃ j, u j i ≠ v_full j i)).card
                ≤ (E0 ∪ D'.image Subtype.val).card := Finset.card_le_card hsub
              _ ≤ E0.card + (D'.image Subtype.val).card := Finset.card_union_le _ _
              _ ≤ E0.card + D'.card := Nat.add_le_add_left Finset.card_image_le _
              _ ≤ E0.card + (e - E0.card) := Nat.add_le_add_left hv'.2.2 _
              _ = e := Nat.add_sub_of_le hE0_le
          have hvbar_eq : v_bar xbar hxH = affineEval v₀_lift v_pre_lift xbar := by
            have haff_mem : affineEval v₀_lift v_pre_lift xbar ∈ C := by
              have : affineEval v₀_lift v_pre_lift xbar =
                  v₀_lift + ∑ j : Fin (k + 1), (xbar j) • v_pre_lift j := by
                ext i
                simp only [affineEval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [this]
              exact C.add_mem hv₀C (C.sum_mem (fun j _ => C.smul_mem _ (hv_preC j)))
            refine hres_inj _ (hv_bar_mem xbar hxH) _ haff_mem ?_
            rw [hceq']
            ext i'
            simp only [res, affineEval, LinearMap.funLeft_apply]
            congr 1
            refine Finset.sum_congr rfl (fun j _ => by rw [← hv_pre_eq j]; rfl)
          have hcontr : c_wit (Fin.snoc xbar (α_wit xbar hxH)) (hαS xbar hxH) =
              affineEval v₀_lift v_full (Fin.snoc xbar (α_wit xbar hxH)) := by
            rw [hc_eq xbar hxH, hvbar_eq, hw_eq]
            ext i
            simp only [affineEval, v_full, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
            ring
          exact hc_unexp _ (hαS xbar hxH) v₀_lift v_full hcorr_full hcontr
      by_cases hE0_eq : E0.card = e
      · by_cases hHw_emp : Hw = ∅
        · rw [hHw_emp, Finset.card_empty, Nat.cast_zero, zero_div]
          have hGsum_nn : 0 ≤ G_sum := Finset.sum_nonneg (fun _ _ => by positivity)
          positivity
        · obtain ⟨xb0, hxb0⟩ := Finset.ne_empty_iff_nonempty.mp hHw_emp
          rcases hHw_unexp xb0 hxb0 with ⟨c0', hc0'C, hc0'dist, _⟩
          rw [hE0_eq, Nat.sub_self, Nat.le_zero, hammingDist_eq_zero] at hc0'dist
          let W₀ : Submodule F (Fin (k + 1) → F) :=
            { carrier := {y | affineEval 0 (fun j => res (u_pre j)) y ∈ C'}
              zero_mem' := by
                change affineEval 0 (fun j => res (u_pre j)) 0 ∈ C'
                have : affineEval 0 (fun j => res (u_pre j)) 0 = 0 := by
                  ext i
                  simp only [affineEval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
                rw [this]; exact C'.zero_mem
              add_mem' := by
                intro y₁ y₂ hy₁ hy₂
                change affineEval 0 (fun j => res (u_pre j)) (y₁ + y₂) ∈ C'
                have : affineEval 0 (fun j => res (u_pre j)) (y₁ + y₂) =
                    affineEval 0 (fun j => res (u_pre j)) y₁ +
                    affineEval 0 (fun j => res (u_pre j)) y₂ := by
                  ext i
                  simp only [affineEval, Pi.zero_apply, zero_add, Pi.add_apply, add_mul,
                    Finset.sum_add_distrib]
                rw [this]; exact C'.add_mem hy₁ hy₂
              smul_mem' := by
                intro a y hy
                change affineEval 0 (fun j => res (u_pre j)) (a • y) ∈ C'
                have : affineEval 0 (fun j => res (u_pre j)) (a • y) =
                    a • affineEval 0 (fun j => res (u_pre j)) y := by
                  ext i
                  simp only [affineEval, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
                    Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun _ _ => by ring)
                rw [this]; exact C'.smul_mem a hy }
          have hW0_ne_top : W₀ ≠ ⊤ := by
            intro htop
            have hmem_j : ∀ j : Fin (k + 1), res (u_pre j) ∈ C' := by
              intro j
              have hjW : (Pi.single j (1 : F) : Fin (k + 1) → F) ∈ W₀ := by rw [htop]; trivial
              have heq : affineEval 0 (fun j' => res (u_pre j')) (Pi.single j (1 : F)) =
                  res (u_pre j) := by
                ext i
                simp only [affineEval, Pi.zero_apply, zero_add, Pi.single_apply, ite_mul, one_mul,
                  zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              change affineEval 0 (fun j' => res (u_pre j')) (Pi.single j (1 : F)) ∈ C' at hjW
              rwa [heq] at hjW
            have hmem_u0 : res u₀ ∈ C' := by
              have hxbW : xb0 ∈ W₀ := by rw [htop]; trivial
              have hdiff : res u₀ = affineEval (res u₀) (fun j => res (u_pre j)) xb0 -
                  affineEval 0 (fun j => res (u_pre j)) xb0 := by
                ext i
                simp only [affineEval, Pi.zero_apply, zero_add, Pi.sub_apply, add_sub_cancel_right]
              rw [hdiff, hc0'dist]
              exact C'.sub_mem hc0'C hxbW
            rcases hHw_unexp xb0 hxb0 with ⟨c', hc'C, hc'd, hc'unexp⟩
            rw [hE0_eq, Nat.sub_self, Nat.le_zero, hammingDist_eq_zero] at hc'd
            have hcorr0 : IsAffineCorrAgree C' (e - E0.card) (res u₀) (fun j => res (u_pre j))
                (res u₀) (fun j => res (u_pre j)) := by
              refine ⟨hmem_u0, hmem_j, ?_⟩
              simp only [ne_eq, not_true_eq_false, exists_false, or_self, Finset.filter_false,
                Finset.card_empty, Nat.zero_le]
            exact hc'unexp (res u₀) (fun j => res (u_pre j)) hcorr0 hc'd.symm
          let Hw_shift := Hw.image (fun x => x - xb0)
          have hshift_card : Hw_shift.card = Hw.card :=
            Finset.card_image_of_injective _ (fun _ _ hab => sub_left_inj.mp hab)
          have hshift_sub : ∀ y ∈ Hw_shift, y ∈ W₀ := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hxHw, rfl⟩
            rcases hHw_unexp x hxHw with ⟨cx', hcx'C, hcx'd, _⟩
            rw [hE0_eq, Nat.sub_self, Nat.le_zero, hammingDist_eq_zero] at hcx'd
            have hdiff : affineEval 0 (fun j => res (u_pre j)) (x - xb0) =
                affineEval (res u₀) (fun j => res (u_pre j)) x -
                affineEval (res u₀) (fun j => res (u_pre j)) xb0 := by
              ext i
              simp only [affineEval, Pi.zero_apply, zero_add, Pi.sub_apply, sub_mul,
                Finset.sum_sub_distrib]
              ring
            change affineEval 0 (fun j => res (u_pre j)) (x - xb0) ∈ C'
            rw [hdiff, hcx'd, hc0'dist]
            exact C'.sub_mem hcx'C hc0'C
          have hcard_le :=
            card_proper_submodule_le (Nat.succ_pos k) W₀ hW0_ne_top Hw_shift hshift_sub
          rw [hshift_card] at hcard_le
          have hcard_le' : Hw.card ≤ q ^ k := by simpa only [q, Nat.succ_sub_one] using hcard_le
          have hGsum_ge1 : (1 : ℝ) ≤ G_sum := by
            have : (1 : ℝ) = (L_nat : ℝ) ^ 0 := (pow_zero _).symm
            rw [this]
            exact Finset.single_le_sum (f := fun t => (L_nat : ℝ) ^ t)
              (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos k))
          calc (Hw.card : ℝ) / (q : ℝ) ^ (k + 1)
              ≤ (q : ℝ) ^ k / (q : ℝ) ^ (k + 1) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hcard_le') (pow_pos hq_pos _).le
            _ = 1 / (q : ℝ) := by
                rw [pow_succ]; field_simp [hq_pos.ne', (pow_pos hq_pos k).ne']
            _ ≤ G_sum * (M_line + 1) / (q : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ hq_pos.le
                nlinarith
      · have hpm := puncturing_params_mono hn hd hdn he hE0_le hE0_lt_n hη
        rcases hpm with ⟨hn'_pos, hd'_pos, hdn', hen', hη_mono, hM_mono, hJ_mono⟩
        have hmin' : ((d - E0.card : ℕ) : ℕ∞) ≤ minDist (C' : Set (ι' → F)) := by
          refine (le_minDist_iff_hammingNorm C').2 (fun c' hc' hne' => ?_)
          rcases mem_punctureLinear.mp hc' with ⟨c, hcC, hc_eq⟩
          have hc_res : res c = c' := hc_eq
          subst hc_res
          have hc_ne : c ≠ 0 := fun h0 => hne' (by simp only [h0, map_zero])
          have hd_c := le_hammingDist_zero_of_le_minDist hmin hcC hc_ne
          have hsub : Finset.univ.filter (fun i : ι => c i ≠ 0) ⊆
              E0 ∪ (Finset.univ.filter (fun i : ι' => res c i ≠ 0)).image Subtype.val := by
            intro i hi
            by_cases hiE : i ∈ E0
            · exact Finset.mem_union_left _ hiE
            · apply Finset.mem_union_right
              exact Finset.mem_image.mpr ⟨⟨i, hiE⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩
          have hcard_c : hammingDist c 0 ≤ E0.card + hammingDist (res c) 0 := by
            calc hammingDist c 0
                ≤ (E0 ∪ (Finset.univ.filter
                    (fun i : ι' => res c i ≠ 0)).image Subtype.val).card :=
                  Finset.card_le_card hsub
              _ ≤ E0.card + ((Finset.univ.filter
                    (fun i : ι' => res c i ≠ 0)).image Subtype.val).card :=
                  Finset.card_union_le _ _
              _ ≤ E0.card + hammingDist (res c) 0 := Nat.add_le_add_left Finset.card_image_le _
          rw [← hammingDist_zero_right]
          exact Nat.cast_le.2 (by omega)
        have hIH := ih (ι := ι') (C := C') (d := d - E0.card) (e := e - E0.card)
          (by rw [hn'_eq]; exact hn'_pos) hd'_pos (by rw [hn'_eq]; exact hdn')
          (by rw [hn'_eq]; exact hen') hmin'
          (by rw [hn'_eq]; exact lt_of_lt_of_le hη hη_mono)
          (res u₀) (fun j => res (u_pre j)) Hw hHw_unexp
        rw [hn'_eq] at hIH
        have hL_le :
            (max 1 (Nat.floor (johnsonListBound (n - E0.card) (d - E0.card) (e - E0.card))) : ℕ) ≤
              L_nat :=
          max_le_max_left 1 (Nat.floor_mono hJ_mono)
        have hsum_le : (∑ t ∈ Finset.range (k + 1),
            ((max 1 (Nat.floor
              (johnsonListBound (n - E0.card) (d - E0.card) (e - E0.card))) : ℕ) : ℝ) ^ t) ≤
            G_sum := by
          refine Finset.sum_le_sum (fun t _ => ?_)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hL_le) t
        have hGsum_nn : 0 ≤ G_sum := Finset.sum_nonneg (fun _ _ => by positivity)
        have hM'_nn : 0 ≤
            curveMcaBound (n - E0.card) (d - E0.card) 1 1 (n - E0.card - (e - E0.card)) + 1 := by
          have hbase := curveMcaBound_line_nonneg hn'_pos hen' (lt_of_lt_of_le hη hη_mono)
          linarith
        have hprod_le : (∑ t ∈ Finset.range (k + 1),
              ((max 1 (Nat.floor
                (johnsonListBound (n - E0.card) (d - E0.card) (e - E0.card))) : ℕ) : ℝ) ^ t) *
              (curveMcaBound (n - E0.card) (d - E0.card) 1 1 (n - E0.card - (e - E0.card)) + 1) ≤
            G_sum * (M_line + 1) :=
          mul_le_mul hsum_le (by linarith [hM_mono]) hM'_nn hGsum_nn
        exact le_trans hIH (div_le_div_of_nonneg_right hprod_le hq_pos.le)
    have hHeavy_le : (Heavy.card : ℝ) / (q : ℝ) ^ (k + 1) ≤
        (L_nat : ℝ) * (G_sum * (M_line + 1) / (q : ℝ)) := by
      have hsub : Heavy ⊆ W_list.biUnion (fun wstar =>
          Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = wstar)) := by
        intro xbar hxbar
        refine Finset.mem_biUnion.mpr ⟨w_bar xbar hxbar, ?_,
          Finset.mem_filter.mpr ⟨hxbar, hxbar, rfl⟩⟩
        exact Finset.mem_image.mpr ⟨⟨xbar, hxbar⟩, Finset.mem_attach _ _, rfl⟩
      have hcard_le : (Heavy.card : ℝ) ≤
          ∑ wstar ∈ W_list,
            ((Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = wstar)).card : ℝ) := by
        have hnat : Heavy.card ≤ ∑ wstar ∈ W_list,
            (Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = wstar)).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        exact_mod_cast hnat
      calc (Heavy.card : ℝ) / (q : ℝ) ^ (k + 1)
          ≤ (∑ wstar ∈ W_list,
              ((Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = wstar)).card : ℝ)) /
              (q : ℝ) ^ (k + 1) :=
            div_le_div_of_nonneg_right hcard_le (pow_pos hq_pos _).le
        _ = ∑ wstar ∈ W_list,
              ((Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = wstar)).card : ℝ) /
                (q : ℝ) ^ (k + 1) := Finset.sum_div _ _ _
        _ ≤ ∑ _wstar ∈ W_list, (G_sum * (M_line + 1) / (q : ℝ)) :=
            Finset.sum_le_sum hfiber_bound
        _ = (W_list.card : ℝ) * (G_sum * (M_line + 1) / (q : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L_nat : ℝ) * (G_sum * (M_line + 1) / (q : ℝ)) := by
            have hGsum_nn : 0 ≤ G_sum := Finset.sum_nonneg (fun _ _ => by positivity)
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hW_card_le) (by positivity)
    have hfinal : M_line / (q : ℝ) + (L_nat : ℝ) * (G_sum * (M_line + 1) / (q : ℝ)) ≤
        (1 + (L_nat : ℝ) * G_sum) * (M_line + 1) / (q : ℝ) := by
      have hdiff : (1 + (L_nat : ℝ) * G_sum) * (M_line + 1) / (q : ℝ) -
          (M_line / (q : ℝ) + (L_nat : ℝ) * (G_sum * (M_line + 1) / (q : ℝ))) = 1 / (q : ℝ) := by
        ring
      have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
      linarith
    linarith

end Cslib.Code.LinearCodeIOPP
