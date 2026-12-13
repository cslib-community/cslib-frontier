/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.SetFamily.RaoEncodingStep
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Robust Sunflower / Spread Lemma over `ℝ`

Proves the spread lemma at threshold `1 / 2` (`lemma0_spread_half`) and for arbitrary failure
probability `ε > 0` (`lemma0_spread_eps`) under the product Bernoulli measure `Ber(p)^U`
[AlweissLovettWuZhang2021], [Rao2020], [BellChueluechaWarnke2021].

The threshold-`1 / 2` bound (`lemma0_spread_half`) bridges directly from the pure-`ℚ`, `C = 4`
Rao coding-fragmentation bound `Cslib.SetFamily.rao_ratBernProb_ge_of_isRatFracSpread` via a
rational spread parameter `r₀ ∈ (4 (⌊log₂ ℓ⌋ + 1) / p, 6 (⌊log₂ ℓ⌋ + 1) / p)` and density
monotonicity (`bernProb_le_of_le`). The arbitrary-error bound (`lemma0_spread_eps`)
applies `lemma0_spread_half` to the `t`-fold product (`tensorFamily`) of `H` with `t = ⌈1 / ε⌉`,
yielding the additive logarithmic threshold `6 * (⌊log₂(⌈1 / ε⌉ * ℓ)⌋ + 1) / p ≤ r`.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.lemma0_spread_half`: if `H ⊆ 2^U` is nonempty and `r`-spread
  of width `≤ ℓ`, `p ∈ (0, 1]`, and `r ≥ 6 * (⌊log₂ ℓ⌋ + 1) / p`, then
  `Pr_{Y ~ Ber(p)^U}[∃ A ∈ H, A ⊆ Y] > 1 / 2`.
* `Cslib.Circuits.Monotone.RealWPluck.lemma0_spread_eps`: if `H ⊆ 2^U` is nonempty and `r`-spread
  of width `≤ ℓ`, `p ∈ (0, 1]`, `ε > 0`, and `r ≥ 6 * (⌊log₂(⌈1 / ε⌉ * ℓ)⌋ + 1) / p`, then
  `Pr_{Y ~ Ber(p)^U}[∃ A ∈ H, A ⊆ Y] > 1 - ε`.

## References

* [R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [T. Bell, S. Chueluecha, and L. Warnke, *Note on sunflowers*][BellChueluechaWarnke2021]
* [A. Rao, *Coding for sunflowers*][Rao2020]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open Cslib.Combinatorics.BernoulliSubset
open scoped BigOperators

/-! ### Spread lemma at threshold `1 / 2` (bridged from `RaoEncodingStep`) -/

/-- **Robust Sunflower / Spread Lemma at Threshold `1 / 2`**
([AlweissLovettWuZhang2021], [Rao2020], [CavalarKumarRossman2022]): for any finite universe `U`,
`ℓ : ℕ`, `p ∈ (0, 1]`, and nonempty `r`-spread family `H ⊆ 2^U` of width `≤ ℓ`, if
`r ≥ 6 (⌊log₂ ℓ⌋ + 1) / p`, then `Pr_{Y ~ Ber(p)^U}[∃ A ∈ H, A ⊆ Y] > 1 / 2`. -/
theorem lemma0_spread_half {U : Type*} [Fintype U] [DecidableEq U]
    {ℓ : ℕ} {p r : ℝ} {H : Finset (Finset U)}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hH : IsSpread r ℓ H)
    (hr : 6 * ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) / p ≤ r) :
    (1 : ℝ) / 2 < bernProb Finset.univ p (fun Y => ∃ A ∈ H, A ⊆ Y) := by
  classical
  rcases hH with ⟨hH_ne, hH_width, hH_spread⟩
  set K : ℕ := Nat.log 2 ℓ + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hlt_bounds : 4 * (K : ℝ) / p < 6 * (K : ℝ) / p :=
    div_lt_div_of_pos_right (by linarith) hp0
  obtain ⟨r₀, hr₀_lo, hr₀_hi⟩ := exists_rat_btwn hlt_bounds
  have hr₀_pos_R : (0 : ℝ) < (r₀ : ℝ) := lt_trans (by positivity) hr₀_lo
  have hr₀_pos : (0 : ℚ) < r₀ := by exact_mod_cast hr₀_pos_R
  have hr₀_le_r : (r₀ : ℝ) ≤ r := le_trans hr₀_hi.le hr
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos_R hr₀_le_r
  have hrat_sp : Cslib.SetFamily.IsRatSpread r₀ H := by
    intro T
    have hspT := hH_spread T
    have hpow_pos : 0 < r ^ T.card := pow_pos hr_pos T.card
    have hmul : r ^ T.card * ((H.filter (T ⊆ ·)).card : ℝ) ≤ (H.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hspT hpow_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at h1
    have hpow_le : (r₀ : ℝ) ^ T.card ≤ r ^ T.card :=
      pow_le_pow_left₀ hr₀_pos_R.le hr₀_le_r T.card
    have hreal : (r₀ : ℝ) ^ T.card * ((H.filter (T ⊆ ·)).card : ℝ) ≤ (H.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)) hmul
    exact_mod_cast hreal
  have hfrac := Cslib.SetFamily.isRatFracSpread_of_isRatSpread hH_ne hr₀_pos hrat_sp
  have hrao := Cslib.SetFamily.rao_ratBernProb_ge_of_isRatFracSpread hH_width
    (inv_nonneg.2 hr₀_pos.le) hfrac
  set q₀ : ℚ := min 1 (4 * (K : ℚ) * r₀⁻¹)
  have hq₀0 : (0 : ℚ) ≤ q₀ := le_min zero_le_one (by positivity)
  have hq₀_le_p : (q₀ : ℝ) ≤ p := by
    have h2 : 4 * (K : ℝ) < (r₀ : ℝ) * p := (div_lt_iff₀ hp0).mp hr₀_lo
    have h3 : 4 * (K : ℝ) * (r₀ : ℝ)⁻¹ < p := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hr₀_pos_R]
      linarith
    cast_linarith [show q₀ ≤ 4 * (K : ℚ) * r₀⁻¹ from min_le_right _ _]
  have hbridge : (Cslib.SetFamily.ratBernProb q₀ (Cslib.SetFamily.upperClosure H) : ℝ) =
      bernProb Finset.univ (q₀ : ℝ) (fun Y => ∃ A ∈ H, A ⊆ Y) := by
    rw [Cslib.SetFamily.ratBernProb, Cslib.SetFamily.upperClosure, Finset.sum_filter,
      Rat.cast_sum, bernProb_eq_sum, Finset.sum_filter, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hY : ∃ A ∈ H, A ⊆ Y
    · simp only [hY, ↓reduceIte, bernWeight, Finset.card_univ]
      push_cast
      rfl
    · simp only [hY, ↓reduceIte, Rat.cast_zero]
  have hrao_R : (4 / 5 : ℝ) ≤ bernProb Finset.univ (q₀ : ℝ) (fun Y => ∃ A ∈ H, A ⊆ Y) := by
    rw [← hbridge]
    cast_linarith [hrao]
  have hmono := bernProb_le_of_le Finset.univ (E := fun Y => ∃ A ∈ H, A ⊆ Y)
    (by exact_mod_cast hq₀0) hq₀_le_p hp1
    (fun _ _ _ _ hAB ⟨C, hCH, hCA⟩ => ⟨C, hCH, Finset.Subset.trans hCA hAB⟩)
  linarith

/-! ### Tensor amplification for arbitrary error `ε > 0` -/

private def sliceEquiv {U : Type*} [Fintype U] [DecidableEq U] (t : ℕ) :
    Finset (U × Fin t) ≃ (Fin t → Finset U) where
  toFun Y i := Finset.univ.filter (fun u : U => (u, i) ∈ Y)
  invFun f := Finset.univ.filter (fun x : U × Fin t => x.fst ∈ f x.snd)
  left_inv Y := by
    ext ⟨u, i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  right_inv f := by
    ext i u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_sliceEquiv_iff {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (Y : Finset (U × Fin t)) (i : Fin t) (u : U) :
    u ∈ sliceEquiv t Y i ↔ (u, i) ∈ Y := by
  simp only [sliceEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_sliceEquiv_symm_iff {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (f : Fin t → Finset U) (x : U × Fin t) :
    x ∈ (sliceEquiv t).symm f ↔ x.fst ∈ f x.snd := by
  simp only [sliceEquiv, Equiv.coe_fn_symm_mk, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_eq_sum_slice {U : Type*} [Fintype U] [DecidableEq U] (t : ℕ)
    (Y : Finset (U × Fin t)) :
    Y.card = ∑ i : Fin t, (sliceEquiv t Y i).card := by
  have h : Y = Finset.univ.biUnion (fun i : Fin t =>
      (sliceEquiv t Y i).image (fun u => (u, i))) := by
    ext ⟨u, i⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, mem_sliceEquiv_iff]
    constructor
    · intro hY
      exact ⟨i, u, hY, rfl⟩
    · rintro ⟨j, v, hv, hEq⟩
      cases hEq
      exact hv
  conv_lhs => rw [h]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.card_image_of_injective _ (fun _ _ hEq => congrArg Prod.fst hEq)
  · intro i _ j _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, hEq⟩
    exact hne (congrArg Prod.snd hEq).symm

private lemma bernWeight_eq_prod_slices {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (p : ℝ) (Y : Finset (U × Fin t)) :
    bernWeight Finset.univ p Y = ∏ i : Fin t, bernWeight Finset.univ p (sliceEquiv t Y i) := by
  simp only [bernWeight, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]
  rw [← card_eq_sum_slice]
  have hsub : ∑ i : Fin t, (Fintype.card U - (sliceEquiv t Y i).card) =
      Fintype.card U * t - Y.card := by
    have hadd : (∑ i : Fin t, (Fintype.card U - (sliceEquiv t Y i).card)) + Y.card =
        Fintype.card U * t := by
      rw [card_eq_sum_slice, ← Finset.sum_add_distrib]
      simp only [Nat.sub_add_cancel (Finset.card_le_univ _), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    omega
  rw [hsub]

private lemma bernProb_forall_slices {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (p : ℝ) (E : Finset U → Prop) :
    bernProb Finset.univ p (fun Y : Finset (U × Fin t) => ∀ i : Fin t, E (sliceEquiv t Y i)) =
    (bernProb Finset.univ p E) ^ t := by
  classical
  rw [bernProb_eq_sum, bernProb_eq_sum, Finset.sum_filter, Finset.sum_filter,
    Finset.powerset_univ, Finset.powerset_univ, ← Equiv.sum_comp (sliceEquiv t).symm]
  trans (∑ f : Fin t → Finset U, ∏ i : Fin t,
      (if E (f i) then bernWeight Finset.univ p (f i) else 0))
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [bernWeight_eq_prod_slices]
    simp_rw [Equiv.apply_symm_apply]
    split_ifs with h
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [h i, ↓reduceIte]
    · rw [not_forall] at h
      rcases h with ⟨i₀, hi₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])
  · rw [← Fintype.prod_sum
        (fun (_ : Fin t) (Y : Finset U) => if E Y then bernWeight Finset.univ p Y else 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def tensorFamily {U : Type*} [Fintype U] [DecidableEq U]
    (H : Finset (Finset U)) (t : ℕ) : Finset (Finset (U × Fin t)) :=
  (Fintype.piFinset (fun _ : Fin t => H)).image (sliceEquiv t).symm

private lemma tensorFamily_card {U : Type*} [Fintype U] [DecidableEq U]
    (H : Finset (Finset U)) (t : ℕ) :
    (tensorFamily H t).card = H.card ^ t := by
  unfold tensorFamily
  rw [Finset.card_image_of_injective _ (sliceEquiv t).symm.injective,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma sliceEquiv_symm_subset_iff {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (f : Fin t → Finset U) (Y : Finset (U × Fin t)) :
    (sliceEquiv t).symm f ⊆ Y ↔ ∀ i : Fin t, f i ⊆ sliceEquiv t Y i := by
  simp only [Finset.subset_iff, Prod.forall, mem_sliceEquiv_symm_iff, mem_sliceEquiv_iff]
  exact ⟨fun h i u hu => h u i hu, fun h u i hu => h i hu⟩

private lemma subset_sliceEquiv_symm_iff {U : Type*} [Fintype U] [DecidableEq U]
    (t : ℕ) (S : Finset (U × Fin t)) (f : Fin t → Finset U) :
    S ⊆ (sliceEquiv t).symm f ↔ ∀ i : Fin t, sliceEquiv t S i ⊆ f i := by
  simp only [Finset.subset_iff, Prod.forall, mem_sliceEquiv_symm_iff, mem_sliceEquiv_iff]
  exact ⟨fun h i u hu => h u i hu, fun h u i hu => h i hu⟩

private lemma tensorFamily_hit_iff {U : Type*} [Fintype U] [DecidableEq U]
    (H : Finset (Finset U)) (t : ℕ) (Y : Finset (U × Fin t)) :
    (∃ A ∈ tensorFamily H t, A ⊆ Y) ↔
      ∀ i : Fin t, ∃ A ∈ H, A ⊆ sliceEquiv t Y i := by
  constructor
  · rintro ⟨A, hA, hAY⟩ i
    rcases Finset.mem_image.mp hA with ⟨f, hf, rfl⟩
    have hfH : ∀ j, f j ∈ H := Fintype.mem_piFinset.mp hf
    have hsub := (sliceEquiv_symm_subset_iff t f Y).mp hAY
    exact ⟨f i, hfH i, hsub i⟩
  · intro h
    let f : Fin t → Finset U := fun i => Classical.choose (h i)
    have hf_spec : ∀ i, f i ∈ H ∧ f i ⊆ sliceEquiv t Y i := fun i => Classical.choose_spec (h i)
    refine ⟨(sliceEquiv t).symm f, ?_, ?_⟩
    · refine Finset.mem_image.mpr
        ⟨f, Fintype.mem_piFinset.mpr fun i => (hf_spec i).left, rfl⟩
    · exact (sliceEquiv_symm_subset_iff t f Y).mpr fun i => (hf_spec i).right

private lemma tensorFamily_isSpread {U : Type*} [Fintype U] [DecidableEq U]
    {r : ℝ} {ℓ : ℕ} {H : Finset (Finset U)} (t : ℕ)
    (hH : IsSpread r ℓ H) :
    IsSpread r (t * ℓ) (tensorFamily H t) := by
  rcases hH with ⟨⟨A₀, hA₀⟩, hH_width, hH_spread⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(sliceEquiv t).symm (fun _ => A₀), ?_⟩
    exact Finset.mem_image.mpr ⟨fun _ => A₀, Fintype.mem_piFinset.mpr fun _ => hA₀, rfl⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨f, hf, rfl⟩
    have hfH : ∀ i, f i ∈ H := Fintype.mem_piFinset.mp hf
    rw [card_eq_sum_slice]
    simp_rw [Equiv.apply_symm_apply]
    calc
      (∑ i : Fin t, (f i).card) ≤ ∑ _ : Fin t, ℓ :=
          Finset.sum_le_sum fun i _ => hH_width (f i) (hfH i)
      _ = t * ℓ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro S
    have hfilt : (tensorFamily H t).filter (fun A => S ⊆ A) =
        (Fintype.piFinset (fun i : Fin t => H.filter (fun A => sliceEquiv t S i ⊆ A))).image
          (sliceEquiv t).symm := by
      ext A
      simp only [Finset.mem_filter, tensorFamily, Finset.mem_image, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨f, hfH, rfl⟩, hSA⟩
        refine ⟨f, fun i => ⟨hfH i, ?_⟩, rfl⟩
        exact (subset_sliceEquiv_symm_iff t S f).mp hSA i
      · rintro ⟨f, hf, rfl⟩
        refine ⟨⟨f, fun i => (hf i).left, rfl⟩, ?_⟩
        exact (subset_sliceEquiv_symm_iff t S f).mpr fun i => (hf i).right
    rw [hfilt, Finset.card_image_of_injective _ (sliceEquiv t).symm.injective,
      Fintype.card_piFinset, Nat.cast_prod]
    calc
      (∏ i : Fin t, ((H.filter (fun A => sliceEquiv t S i ⊆ A)).card : ℝ))
        ≤ ∏ i : Fin t, ((r ^ (sliceEquiv t S i).card)⁻¹ * (H.card : ℝ)) :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ =>
              hH_spread (sliceEquiv t S i)
      _ = (∏ i : Fin t, (r ^ (sliceEquiv t S i).card)⁻¹) * (∏ _ : Fin t, (H.card : ℝ)) :=
            Finset.prod_mul_distrib
      _ = (∏ i : Fin t, r ^ (sliceEquiv t S i).card)⁻¹ * ((H.card : ℝ) ^ t) := by
            rw [Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (r ^ (∑ i : Fin t, (sliceEquiv t S i).card))⁻¹ * ((tensorFamily H t).card : ℝ) := by
            rw [Finset.prod_pow_eq_pow_sum, tensorFamily_card, Nat.cast_pow]
      _ = (r ^ S.card)⁻¹ * ((tensorFamily H t).card : ℝ) := by
            rw [← card_eq_sum_slice]

/-- **Self-Contained Robust Sunflower / Spread Lemma for Arbitrary Error `ε`**
([AlweissLovettWuZhang2021], [CavalarKumarRossman2022]): for any finite universe `U`, `ℓ : ℕ`,
`p ∈ (0, 1]`, `ε > 0`, and nonempty `r`-spread family `H ⊆ 2^U` of width `≤ ℓ`, if
`r ≥ 6 (⌊log_2(⌈1/ε⌉ ℓ)⌋ + 1) / p`, then `Pr_{Y ~ Ber(p)^U}[∃ A ∈ H, A ⊆ Y] > 1 - ε`. -/
theorem lemma0_spread_eps {U : Type*} [Fintype U] [DecidableEq U]
    {ℓ : ℕ} {p ε r : ℝ} {H : Finset (Finset U)}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε)
    (hH : IsSpread r ℓ H)
    (hr : 6 * ((Nat.log 2 (Nat.ceil (1 / ε) * ℓ) + 1 : ℕ) : ℝ) / p ≤ r) :
    1 - ε < bernProb Finset.univ p (fun Y => ∃ A ∈ H, A ⊆ Y) := by
  let t : ℕ := Nat.ceil (1 / ε)
  have h1_le_tε : (1 : ℝ) ≤ (t : ℝ) * ε := by
    have hceil : 1 / ε ≤ (t : ℝ) := Nat.le_ceil (1 / ε)
    have hmul : (1 / ε) * ε ≤ (t : ℝ) * ε := mul_le_mul_of_nonneg_right hceil (le_of_lt hε0)
    have hcancel : (1 / ε) * ε = 1 := one_div_mul_cancel (ne_of_gt hε0)
    linarith
  have hHt : IsSpread r (t * ℓ) (tensorFamily H t) := tensorFamily_isSpread t hH
  have hhalf := lemma0_spread_half hp0 hp1 hHt hr
  have hprob_eq :
      bernProb Finset.univ p (fun Y : Finset (U × Fin t) => ∃ A ∈ tensorFamily H t, A ⊆ Y) =
      (bernProb Finset.univ p (fun Y : Finset U => ∃ A ∈ H, A ⊆ Y)) ^ t := by
    have hEvent :
        (fun Y : Finset (U × Fin t) => ∃ A ∈ tensorFamily H t, A ⊆ Y) =
        (fun Y : Finset (U × Fin t) => ∀ i : Fin t, ∃ A ∈ H, A ⊆ sliceEquiv t Y i) := by
      funext Y
      exact propext (tensorFamily_hit_iff H t Y)
    rw [hEvent]
    exact bernProb_forall_slices t p (fun Y => ∃ A ∈ H, A ⊆ Y)
  rw [hprob_eq] at hhalf
  set P : ℝ := bernProb Finset.univ p (fun Y : Finset U => ∃ A ∈ H, A ⊆ Y)
  have hP0 : 0 ≤ P := bernProb_nonneg Finset.univ (le_of_lt hp0) hp1 _
  by_contra hnot
  have hle : P ≤ 1 - ε := not_lt.mp hnot
  have h1pε_pos : 0 < 1 + ε := by linarith
  have hP_inv : P ≤ (1 + ε)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1pε_pos]
    nlinarith [sq_nonneg ε]
  have hbern : (2 : ℝ) ≤ (1 + ε) ^ t := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε) t
    linarith
  have hPt_le : P ^ t ≤ (1 : ℝ) / 2 := by
    calc
      P ^ t ≤ ((1 + ε)⁻¹) ^ t := pow_le_pow_left₀ hP0 hP_inv t
      _ = ((1 + ε) ^ t)⁻¹ := inv_pow (1 + ε) t
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hbern
      _ = (1 : ℝ) / 2 := by norm_num
  linarith

end Cslib.Circuits.Monotone.RealWPluck
