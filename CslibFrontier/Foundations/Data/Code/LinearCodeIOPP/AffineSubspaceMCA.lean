/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.AffineSubspaceHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.WeightedCurveMCA
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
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

/-- Affine correlated agreement of `(u₀, u)` with `(v₀, v)` implies every point on the affine
subspace is within Hamming distance `e` of the corresponding codeword `affineEval v₀ v x`. -/
private lemma hammingDist_affineEval_le_of_isAffineCorrAgree {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {C : Submodule F (ι → F)} {e m : ℕ}
    {u₀ : ι → F} {u : Fin m → ι → F} {v₀ : ι → F} {v : Fin m → ι → F}
    (haff : IsAffineCorrAgree C e u₀ u v₀ v) (x : Fin m → F) :
    hammingDist (affineEval u₀ u x) (affineEval v₀ v x) ≤ e := by
  have hsub : Finset.univ.filter (fun i : ι => affineEval u₀ u x i ≠ affineEval v₀ v x i) ⊆
      Finset.univ.filter (fun i : ι => u₀ i ≠ v₀ i ∨ ∃ j, u j i ≠ v j i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hall
    push Not at hall
    apply hi
    simp only [affineEval, hall.1]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [hall.2 j])
  exact le_trans (Finset.card_le_card hsub) haff.2.2

/-- Radial-line double-counting lower bound over a finite field `F`: for any subset `G ⊆ F^m` and
basepoint `xstar`, the sum of radial-line intersection counts through `xstar` is at least
`(|F| - 1) * |G|`. -/
private lemma card_radial_lines_lower_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (xstar : Fin m → F) (G : Finset (Fin m → F)) :
    (Fintype.card F - 1) * G.card ≤
      ∑ y : Fin m → F, (Finset.univ.filter (fun t : F => xstar + t • y ∈ G)).card := by
  have hswap : ∑ y : Fin m → F, (Finset.univ.filter (fun t : F => xstar + t • y ∈ G)).card =
      ∑ t : F, (Finset.univ.filter (fun y : Fin m → F => xstar + t • y ∈ G)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hnonzero : ∀ t : F, t ≠ 0 →
      (Finset.univ.filter (fun y : Fin m → F => xstar + t • y ∈ G)).card = G.card := by
    intro t ht
    refine Finset.card_bij (fun y _ => xstar + t • y)
      (fun _ hy => (Finset.mem_filter.mp hy).2)
      (fun _ _ _ _ heq => smul_right_injective (Fin m → F) ht (add_left_cancel heq)) ?_
    intro z hz
    refine ⟨t⁻¹ • (z - xstar), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
      exact hz
    · rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
  calc (Fintype.card F - 1) * G.card
      = (Finset.univ.erase (0 : F)).card * G.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    _ = ∑ t ∈ Finset.univ.erase (0 : F),
          (Finset.univ.filter (fun y : Fin m → F => xstar + t • y ∈ G)).card := by
        rw [Finset.sum_congr rfl (fun t ht => hnonzero t (Finset.ne_of_mem_erase ht)),
          Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ t : F, (Finset.univ.filter (fun y : Fin m → F => xstar + t • y ∈ G)).card :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Evaluating the affine-line curve through `affineEval u₀ u xstar` with direction
`affineEval 0 u y` at parameter `t` equals `affineEval u₀ u (xstar + t • y)`. -/
private lemma curveEval_radialLine {F ι : Type*} [Field F] {m : ℕ}
    (u₀ : ι → F) (u : Fin m → ι → F) (xstar y : Fin m → F) (t : F) :
    curveEval (fun j : Fin 2 => if j = 0 then affineEval u₀ u xstar else affineEval 0 u y) t =
      affineEval u₀ u (xstar + t • y) := by
  ext i
  rw [curveEval, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.val_one, pow_one, one_ne_zero,
    affineEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add]
  rw [Finset.mul_sum, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private lemma eq_of_hammingDist_le_of_le_minDist {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e : ℕ}
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) (h2e : 2 * e < d)
    {w c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h₁ : hammingDist w c₁ ≤ e) (h₂ : hammingDist w c₂ ≤ e) : c₁ = c₂ :=
  eq_of_hammingDist_le_of_two_mul_lt_minDist
    (lt_of_lt_of_le (by exact_mod_cast h2e) hmin)
    hc₁ hc₂ (by rwa [hammingDist_comm]) (by rwa [hammingDist_comm])

/-- If `xstar` maximizes distance to `C` among points within `e` of `C` on the affine subspace
`(u₀, u)` (with unique codeword `vstar` and error support `Estar`), and the radial line through
`xstar` in direction `y` has correlated agreement within `e` (under `2 * e < d` and `e < |F|`),
then the line's joint error support coincides with `Estar`. -/
private lemma radialLine_support_eq_of_max_dist
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e m : ℕ}
    (h2e : 2 * e < d) (hq : e < Fintype.card F)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (u₀ : ι → F) (u : Fin m → ι → F) (xstar y : Fin m → F) (vstar : ι → F)
    (hvstar_mem : vstar ∈ C) (hvstar_dist : hammingDist (affineEval u₀ u xstar) vstar ≤ e)
    (hmax : ∀ (x : Fin m → F) (c : ι → F), c ∈ C → hammingDist (affineEval u₀ u x) c ≤ e →
      hammingDist (affineEval u₀ u x) c ≤ hammingDist (affineEval u₀ u xstar) vstar)
    (v_line : Fin 2 → ι → F)
    (hv_corr : IsCorrAgree C e (fun j => if j = 0 then affineEval u₀ u xstar else affineEval 0 u y)
      v_line) :
    Finset.univ.filter (fun i : ι =>
        ∃ j : Fin 2, (if j = 0 then affineEval u₀ u xstar else affineEval 0 u y) i ≠ v_line j i) =
      Finset.univ.filter (fun i : ι => affineEval u₀ u xstar i ≠ vstar i) := by
  classical
  let g : Fin 2 → ι → F := fun j => if j = 0 then affineEval u₀ u xstar else affineEval 0 u y
  let Estar : Finset ι := Finset.univ.filter (fun i => affineEval u₀ u xstar i ≠ vstar i)
  let Ey : Finset ι := Finset.univ.filter (fun i : ι => ∃ j : Fin 2, g j i ≠ v_line j i)
  have hg_eval : ∀ t : F, curveEval g t = affineEval u₀ u (xstar + t • y) :=
    curveEval_radialLine u₀ u xstar y
  have hv0_dist : hammingDist (affineEval u₀ u xstar) (v_line 0) ≤ e :=
    (Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨0, by simpa only [g, ↓reduceIte] using hi⟩)).trans hv_corr.2
  have hv0_eq : v_line 0 = vstar :=
    eq_of_hammingDist_le_of_le_minDist hmin h2e (hv_corr.1 0) hvstar_mem hv0_dist hvstar_dist
  have hEstar_sub : Estar ⊆ Ey := fun i hi => by
    simp only [Estar, Ey, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨0, by simpa only [g, ↓reduceIte, hv0_eq] using hi⟩
  have hEy_le : Ey.card ≤ e := by
    convert hv_corr.2
  by_contra hne_set
  have hlt_card : Estar.card < Ey.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hEstar_sub, fun h => hne_set h.symm⟩)
  let BadT : Finset F := Ey.biUnion (fun i =>
    Finset.univ.filter (fun t : F => curveEval g t i = curveEval v_line t i))
  have hBadT_le : BadT.card ≤ e := by
    calc BadT.card
        ≤ ∑ i ∈ Ey, (Finset.univ.filter
            (fun t : F => curveEval g t i = curveEval v_line t i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Ey, 1 := Finset.sum_le_sum (fun i hi => by
          have hne_ab : g 0 i - v_line 0 i ≠ 0 ∨ g 1 i - v_line 1 i ≠ 0 := by
            rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj⟩
            fin_cases j
            · exact Or.inl (sub_ne_zero.mpr hj)
            · exact Or.inr (sub_ne_zero.mpr hj)
          have hfeq : Finset.univ.filter (fun t : F => curveEval g t i = curveEval v_line t i) =
              Finset.univ.filter (fun t : F =>
                (g 0 i - v_line 0 i) + t * (g 1 i - v_line 1 i) = 0) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [curveEval, curveEval, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
            exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
          rw [hfeq]
          exact card_affine_roots_le_one hne_ab)
      _ = Ey.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ e := hEy_le
  have hex_t1 : ∃ t₁ : F, t₁ ∉ BadT := by
    by_contra hall
    push Not at hall
    have : Fintype.card F ≤ BadT.card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (fun t _ => hall t)
    omega
  rcases hex_t1 with ⟨t₁, ht₁⟩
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
      exact Finset.sum_congr rfl (fun j _ => by rw [hall j])
    · intro hiEy heq_i
      exact ht₁ (Finset.mem_biUnion.mpr ⟨i, hiEy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_i⟩⟩)
  have hdist_x1 : hammingDist (affineEval u₀ u (xstar + t₁ • y)) (curveEval v_line t₁) = Ey.card :=
    by rw [hammingDist, hdis_eq]
  have hmax_le := hmax (xstar + t₁ • y) (curveEval v_line t₁)
    (curveEval_mem_of_mem hv_corr.1 t₁) (hdist_x1 ▸ hEy_le)
  rw [hdist_x1] at hmax_le
  have hEstar_card : Estar.card = hammingDist (affineEval u₀ u xstar) vstar := rfl
  omega

/-- Any direction `y` whose radial line through a max-distance close point `xstar` hits strictly
more than `curveMcaBound n d 1 1 (n - e)` close points lies in `affineEvalSubmodule C u Estar`. -/
private lemma heavy_dir_mem_evalSubspace
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e m : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (h2e : 2 * e < d) (hq : e < Fintype.card F)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u₀ : ι → F) (u : Fin m → ι → F) (xstar y : Fin m → F) (vstar : ι → F)
    (hvstar_mem : vstar ∈ C) (hvstar_dist : hammingDist (affineEval u₀ u xstar) vstar ≤ e)
    (hmax : ∀ (x : Fin m → F) (c : ι → F), c ∈ C → hammingDist (affineEval u₀ u x) c ≤ e →
      hammingDist (affineEval u₀ u x) c ≤ hammingDist (affineEval u₀ u xstar) vstar)
    (L : Finset F)
    (hL : ∀ t ∈ L, ∃ c ∈ C, hammingDist (affineEval u₀ u (xstar + t • y)) c ≤ e)
    (hL_gt : curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) < (L.card : ℝ)) :
    y ∈ affineEvalSubmodule C u
      (Finset.univ.filter (fun i : ι => affineEval u₀ u xstar i ≠ vstar i)) := by
  classical
  let g : Fin 2 → ι → F := fun j => if j = 0 then affineEval u₀ u xstar else affineEval 0 u y
  have hg_eval : ∀ t : F, curveEval g t = affineEval u₀ u (xstar + t • y) :=
    curveEval_radialLine u₀ u xstar y
  have hex_corr : ∃ v_line : Fin 2 → ι → F, IsCorrAgree C e g v_line := by
    by_contra hno_line
    push Not at hno_line
    have hle := unweighted_mca_line_beyond_unique hn hd hdn (by omega) hmin hη g L (fun t ht => by
      rcases hL t ht with ⟨c, hcC, hdist⟩
      exact ⟨c, hcC, (hg_eval t).symm ▸ hdist, fun v hv => absurd hv (hno_line v)⟩)
    linarith
  rcases hex_corr with ⟨v_line, hv_corr⟩
  have hEy_eq := radialLine_support_eq_of_max_dist h2e hq hmin u₀ u xstar y vstar
    hvstar_mem hvstar_dist hmax v_line hv_corr
  refine mem_affineEvalSubmodule.mpr ⟨v_line 1, hv_corr.1 1, fun i hi => ?_⟩
  by_contra hne_i
  have hiEy : i ∈ Finset.univ.filter (fun i : ι => ∃ j : Fin 2, g j i ≠ v_line j i) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, 1, by simpa only [g, one_ne_zero, ↓reduceIte] using hne_i⟩
  exact hi (hEy_eq ▸ hiEy)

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
    rcases hcorr with ⟨v₀, v, haff⟩
    exact ⟨v₀, v, haff, fun x c hcC hdist =>
      eq_of_hammingDist_le_of_le_minDist hmin h2e hcC
        (affineEval_mem_of_mem haff.1 haff.2.1 x) hdist
        (hammingDist_affineEval_le_of_isAffineCorrAgree haff x)⟩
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
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hS_sub))
        hqm_pos.le).trans hG_le
    by_contra hgt
    push Not at hgt
    have hM_nonneg : 0 ≤ M_line := curveMcaBound_line_nonneg hn he_le hη
    have hG_ne : G_all.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp => by
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at hgt
      have : 0 < (M_line + 2) / (q : ℝ) := div_pos (by linarith) hq_pos
      linarith
    choose c_wit hc_mem hc_dist using fun x (hx : x ∈ G_all) => (Finset.mem_filter.mp hx).2
    let distOf : (Fin m → F) → ℕ :=
      fun x => if h : x ∈ G_all then hammingDist (affineEval u₀ u x) (c_wit x h) else 0
    obtain ⟨xstar, hxstar_mem, hxstar_max⟩ := G_all.exists_max_image distOf hG_ne
    set vstar := c_wit xstar hxstar_mem
    have hvstar_mem : vstar ∈ C := hc_mem xstar hxstar_mem
    have hvstar_dist : hammingDist (affineEval u₀ u xstar) vstar ≤ e := hc_dist xstar hxstar_mem
    have hmax : ∀ (x : Fin m → F) (c : ι → F), c ∈ C → hammingDist (affineEval u₀ u x) c ≤ e →
        hammingDist (affineEval u₀ u x) c ≤ hammingDist (affineEval u₀ u xstar) vstar := by
      intro x c hcC hdist
      have hxG : x ∈ G_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hcC, hdist⟩
      have hcwit : c_wit x hxG = c :=
        eq_of_hammingDist_le_of_le_minDist hmin h2e (hc_mem x hxG) hcC (hc_dist x hxG) hdist
      have hle := hxstar_max x hxG
      simpa only [distOf, hxG, hxstar_mem, ↓reduceDIte, hcwit] using hle
    let Estar : Finset ι := Finset.univ.filter (fun i => affineEval u₀ u xstar i ≠ vstar i)
    let W := affineEvalSubmodule C u Estar
    let L_set : (Fin m → F) → Finset F :=
      fun y => Finset.univ.filter (fun t : F => xstar + t • y ∈ G_all)
    let Y_good : Finset (Fin m → F) :=
      Finset.univ.filter (fun y => M_line < ((L_set y).card : ℝ))
    have hY_sub_W : ∀ y ∈ Y_good, y ∈ W := fun y hy =>
      heavy_dir_mem_evalSubspace hn hd hdn h2e hq hmin hη u₀ u xstar y vstar
        hvstar_mem hvstar_dist hmax (L_set y)
        (fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).2)
        (Finset.mem_filter.mp hy).2
    have hsum_L_ge : ((q : ℝ) - 1) * (G_all.card : ℝ) ≤
        ∑ y : Fin m → F, ((L_set y).card : ℝ) := by
      have hnat : (((q - 1) * G_all.card : ℕ) : ℝ) ≤ ∑ y : Fin m → F, ((L_set y).card : ℝ) := by
        exact_mod_cast card_radial_lines_lower_bound xstar G_all
      rwa [Nat.cast_mul, Nat.cast_sub (Fintype.card_pos : 1 ≤ q), Nat.cast_one] at hnat
    have hsum_L_ub : ∑ y : Fin m → F, ((L_set y).card : ℝ) ≤
        (Y_good.card : ℝ) * (q : ℝ) + (q : ℝ) ^ m * M_line := by
      have h := sum_filter_split_le_card_mul (Finset.univ : Finset (Fin m → F))
        (fun y => ((L_set y).card : ℝ)) (q : ℝ) M_line
        (fun _ _ => Nat.cast_le.mpr (Finset.card_le_univ _)) hM_nonneg
      simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h
    have hY_gt : (q : ℝ) ^ (m - 1) < (Y_good.card : ℝ) := by
      have hG_le_qm : (G_all.card : ℝ) ≤ (q : ℝ) ^ m := by
        simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
          (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ G_all)
      have hG_gt_mul : (M_line + 2) * (q : ℝ) ^ m < (G_all.card : ℝ) * (q : ℝ) := by
        linarith [(div_lt_div_iff₀ hq_pos hqm_pos).mp hgt]
      have hpow_m : (q : ℝ) ^ m = (q : ℝ) ^ (m - 1) * (q : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      have hYmul : (q : ℝ) ^ m < (Y_good.card : ℝ) * (q : ℝ) := by nlinarith
      rw [hpow_m] at hYmul
      exact lt_of_mul_lt_mul_right hYmul hq_pos.le
    have hW_top : W = ⊤ := by_contra fun hWne => by
      have hle : (Y_good.card : ℝ) ≤ (q : ℝ) ^ (m - 1) := by
        exact_mod_cast card_proper_submodule_le hm W hWne Y_good hY_sub_W
      linarith
    obtain ⟨v₀, v, haff, _⟩ := isAffineCorrAgree_of_evalSubspace_top hvstar_mem
      (fun i hi => by_contra fun hne => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) hW_top
    exact hcorr ⟨v₀, v, haff.1, haff.2.1, haff.2.2.trans hvstar_dist⟩

end Cslib.Code.LinearCodeIOPP
