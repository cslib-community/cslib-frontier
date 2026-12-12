/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Basic
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformImage
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# LT Codes: Random Code Ensemble, Subset Splitting, and Release-Time Law

This module defines the random LT code ensemble (`ltSymbolPMF`, `ltGraphPMF`) [Luby2002],
establishes exact one-step Bernoulli splitting identities for uniform subsets
(`uniformPowersetCard_split`, `uniformPowersetCard_one_eq_map_singleton`), and defines the
canonical release-step distribution (`releaseStep`, `releaseTimePMF`) with exact marginal formulas
matching `μ(1)` (`releaseTimePMF_zero_toReal`) and `ltReleaseProb` (`releaseTimePMF_succ_toReal`).

## Main definitions

* `ltSymbolPMF`, `ltGraphPMF`: single coded-symbol and `N`-symbol i.i.d. LT code ensemble.
* `natRatioI`: clamped unit-interval ratio `a / b : unitInterval` for `a ≤ b`.
* `releaseStep`, `releaseTimePMF`: canonical release-step map and induced marginal distribution.

## Main results

* `one_sub_natRatioI`: exact complement `1 - (a : ℝ) / b = (b - a : ℕ) / b`.
* `uniformPowersetCard_split`, `uniformPowersetCard_one_eq_map_singleton`: uniform `c`-subset
  Bernoulli splitting and singleton-map identification for degree-`1` subsets.
* `releaseStep_eq_iff`: exact element-and-singleton-tail characterization of `releaseStep hK A = t`.
* `releaseTimePMF_zero_toReal`, `releaseTimePMF_succ_toReal`: exact marginals of `releaseTimePMF`
  matching `μ(1)` at step `0` and `ltReleaseProb` at steps `1 ≤ t`.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators ENNReal unitInterval
open Cslib.Probability.PMF (coin coin_apply uniformOfFinset uniformOfFinset_apply
  mem_support_uniformOfFinset_iff)

/-! ### Random LT Code Ensemble -/

/-- Single random LT coded symbol neighbor subset: draw degree `d ← μ` on `1..K`, then draw
a uniform `d`-element subset of `Fin K`. -/
@[expose] noncomputable def ltSymbolPMF {K : ℕ}
    (μ : PMF (Finset.Icc 1 K)) : PMF (Finset (Fin K)) :=
  μ.bind fun d =>
    uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val)
      (Finset.powersetCard_nonempty.mpr (by
        simpa [Finset.card_univ, Fintype.card_fin] using (Finset.mem_Icc.mp d.property).2))

/-- Random LT bipartite code graph drawing `N` i.i.d. coded symbols from `ltSymbolPMF μ`. -/
@[expose] noncomputable def ltGraphPMF {K : ℕ} (N : ℕ)
    (μ : PMF (Finset.Icc 1 K)) : PMF (Fin N → Finset (Fin K)) :=
  Cslib.Probability.PMF.pi fun _ : Fin N => ltSymbolPMF μ

/-- Helper unit-interval fraction `a / b` for `a ≤ b`. -/
@[expose] noncomputable def natRatioI (a b : ℕ) (hab : a ≤ b) : I :=
  ⟨(a : ℝ) / (b : ℝ), by positivity, by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast hab)⟩

/-- Exact complement of `natRatioI a b` when `0 < b`: `1 - a / b = (b - a) / b`. -/
theorem one_sub_natRatioI {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    (1 : ℝ) - (natRatioI a b hab : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  change (1 : ℝ) - (a : ℝ) / (b : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ)
  rw [Nat.cast_sub hab]
  field_simp [hb0]

/-! ### Uniform Subset Splitting Identities -/

/-- Pointwise mass of `(uniformOfFinset ((U.erase x).powersetCard (c - 1))).map (insert x)`. -/
private theorem uniform_insert_apply {α : Type*} [DecidableEq α] (U : Finset α) {x : α}
    (hx : x ∈ U) {c : ℕ} (hc1 : 1 ≤ c) (hcU : c ≤ U.card) (S : Finset α) :
    ((uniformOfFinset ((U.erase x).powersetCard (c - 1))
      (Finset.powersetCard_nonempty.mpr (by
        rw [Finset.card_erase_of_mem hx]
        omega))).map
      (insert x)) S =
      if S ∈ U.powersetCard c ∧ x ∈ S then
        (((U.erase x).powersetCard (c - 1)).card : ℝ≥0∞)⁻¹
      else 0 := by
  rw [PMF.map_apply]
  split_ifs with hS
  · rcases hS with ⟨hSm, hxS⟩
    have hSc := Finset.mem_powersetCard.mp hSm
    rw [tsum_eq_single (S.erase x)]
    · have hmem : S.erase x ∈ (U.erase x).powersetCard (c - 1) := Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase x hSc.1, by rw [Finset.card_erase_of_mem hxS, hSc.2]⟩
      simp [Finset.insert_erase hxS, uniformOfFinset_apply, hmem]
    · intro T hT
      split_ifs with hST
      · by_cases hxT : x ∈ T
        · have hnm : T ∉ (U.erase x).powersetCard (c - 1) := fun hm =>
            Finset.notMem_erase x U ((Finset.mem_powersetCard.mp hm).1 hxT)
          simp [uniformOfFinset_apply, hnm]
        · exact absurd (by rw [hST, Finset.erase_insert hxT]) hT
      · rfl
  · refine (tsum_congr fun T => ?_).trans tsum_zero
    split_ifs with hST
    · by_cases hTm : T ∈ (U.erase x).powersetCard (c - 1)
      · exfalso
        have hT' := Finset.mem_powersetCard.mp hTm
        have hxT : x ∉ T := fun hm => Finset.notMem_erase x U (hT'.1 hm)
        apply hS
        refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hST ▸ Finset.mem_insert_self x T⟩
        · rw [hST]
          exact Finset.insert_subset_iff.mpr ⟨hx, hT'.1.trans (Finset.erase_subset x U)⟩
        · rw [hST, Finset.card_insert_of_notMem hxT, hT'.2]
          omega
      · simp [uniformOfFinset_apply, hTm]
    · rfl

/-- Binomial `ℝ≥0∞` cancellation for the `x ∈ S` branch of `uniformPowersetCard_split`. -/
private theorem ennreal_choose_split_true {u c : ℕ} (hc1 : 1 ≤ c) (hcu : c ≤ u) :
    ENNReal.ofReal ((c : ℝ) / (u : ℝ)) * (((u - 1).choose (c - 1) : ℕ) : ℝ≥0∞)⁻¹ =
      ((u.choose c : ℕ) : ℝ≥0∞)⁻¹ := by
  have hu0 : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch : c * u.choose c = u * (u - 1).choose (c - 1) := by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq u' k).symm
  have hchR : (c : ℝ) / (u : ℝ) * (((u - 1).choose (c - 1) : ℕ) : ℝ)⁻¹ =
      ((u.choose c : ℕ) : ℝ)⁻¹ := by
    have hc1' : ((u - 1).choose (c - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hc2' : (u.choose c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hcu).ne'
    have hch' : (c : ℝ) * (u.choose c : ℝ) = (u : ℝ) * ((u - 1).choose (c - 1) : ℝ) := by
      exact_mod_cast hch
    field_simp [hu0, hc1', hc2']
    linarith
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))),
    ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.choose_pos hcu)),
    ← ENNReal.ofReal_mul (by positivity), hchR]

/-- Binomial `ℝ≥0∞` cancellation for the `x ∉ S` branch of `uniformPowersetCard_split`. -/
private theorem ennreal_choose_split_false {u c : ℕ} (hcu : c ≤ u - 1) (hu1 : 1 ≤ u) :
    ENNReal.ofReal (((u - c : ℕ) : ℝ) / (u : ℝ)) * (((u - 1).choose c : ℕ) : ℝ≥0∞)⁻¹ =
      ((u.choose c : ℕ) : ℝ≥0∞)⁻¹ := by
  have hu0 : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch : (u - 1).choose c * u = u.choose c * (u - c) := by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact Nat.choose_mul_succ_eq u' c
  have hchR : ((u - c : ℕ) : ℝ) / (u : ℝ) * (((u - 1).choose c : ℕ) : ℝ)⁻¹ =
      ((u.choose c : ℕ) : ℝ)⁻¹ := by
    have hc1' : ((u - 1).choose c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hcu).ne'
    have hc2' : (u.choose c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hch' : ((u - 1).choose c : ℝ) * (u : ℝ) =
        (u.choose c : ℝ) * ((u - c : ℕ) : ℝ) := by exact_mod_cast hch
    field_simp [hu0, hc1', hc2']
    linarith
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.choose_pos hcu)),
    ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))),
    ← ENNReal.ofReal_mul (by positivity), hchR]

/-- **Uniform Subset Splitting Identity**: drawing a uniform `c`-subset `S ⊆ U` (`x ∈ U`,
`1 ≤ c ≤ |U|`) is identical to flipping `coin (c / |U|)` for whether `x ∈ S` and drawing the
remainder uniformly from `U.erase x`. -/
theorem uniformPowersetCard_split {α : Type*} [DecidableEq α] (U : Finset α) {x : α} (hx : x ∈ U)
    {c : ℕ} (hc1 : 1 ≤ c) (hcU : c ≤ U.card) :
    uniformOfFinset (U.powersetCard c) (Finset.powersetCard_nonempty.mpr hcU) =
      (coin (natRatioI c U.card hcU)).bind fun b =>
        if b then
          (uniformOfFinset ((U.erase x).powersetCard (c - 1))
            (Finset.powersetCard_nonempty.mpr (by
              rw [Finset.card_erase_of_mem hx]
              omega))).map (insert x)
        else if h : c ≤ (U.erase x).card then
          uniformOfFinset ((U.erase x).powersetCard c) (Finset.powersetCard_nonempty.mpr h)
        else
          PMF.pure ∅ := by
  have hUpos : 0 < U.card := by omega
  have hcard_er : (U.erase x).card = U.card - 1 := Finset.card_erase_of_mem hx
  ext S
  rw [PMF.bind_apply, tsum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, coin_apply, uniform_insert_apply U hx hc1 hcU S]
  rw [one_sub_natRatioI hcU hUpos,
    show (natRatioI c U.card hcU : ℝ) = (c : ℝ) / (U.card : ℝ) from rfl]
  by_cases hS : S ∈ U.powersetCard c
  · have hSc := Finset.mem_powersetCard.mp hS
    rw [uniformOfFinset_apply, Finset.card_powersetCard]
    simp only [hS, ↓reduceIte]
    by_cases hxS : x ∈ S
    · have hf0 : (if h : c ≤ (U.erase x).card then
          uniformOfFinset ((U.erase x).powersetCard c)
            (Finset.powersetCard_nonempty.mpr h) else PMF.pure ∅) S = 0 := by
        split_ifs with hle
        · have hnm : S ∉ (U.erase x).powersetCard c := fun hm =>
            Finset.notMem_erase x U ((Finset.mem_powersetCard.mp hm).1 hxS)
          simp [uniformOfFinset_apply, hnm]
        · simp [PMF.pure_apply, show S ≠ ∅ from fun he => by simp [he] at hxS]
      rw [hf0]
      simp only [mul_zero, zero_add, hxS, true_and, ↓reduceIte, Finset.card_powersetCard,
        hcard_er]
      exact (ennreal_choose_split_true hc1 hcU).symm
    · have hSub : S ⊆ U.erase x := Finset.subset_erase.mpr ⟨hSc.1, hxS⟩
      have hle : c ≤ (U.erase x).card := hSc.2 ▸ Finset.card_le_card hSub
      have hmem : S ∈ (U.erase x).powersetCard c := Finset.mem_powersetCard.mpr ⟨hSub, hSc.2⟩
      simp only [hxS, and_false, ↓reduceIte, mul_zero, add_zero]
      split_ifs
      rw [uniformOfFinset_apply]
      simp only [hmem, ↓reduceIte, Finset.card_powersetCard, hcard_er]
      exact (ennreal_choose_split_false (by omega) hUpos).symm
  · rw [uniformOfFinset_apply]
    simp only [hS, false_and, ↓reduceIte, mul_zero, add_zero]
    symm
    apply mul_eq_zero.mpr
    split_ifs with hle
    · right
      have hnm : S ∉ (U.erase x).powersetCard c := fun hm =>
        hS (Finset.mem_powersetCard.mpr
          ⟨(Finset.mem_powersetCard.mp hm).1.trans (Finset.erase_subset x U),
           (Finset.mem_powersetCard.mp hm).2⟩)
      simp [uniformOfFinset_apply, hnm]
    · left
      rw [show U.card - c = 0 by omega]
      simp

/-- Uniform `1`-subset `{y}` of `U` equals `(uniformOfFinset U hU).map singleton`. -/
theorem uniformPowersetCard_one_eq_map_singleton {α : Type*}
    (U : Finset α) (hU : U.Nonempty) :
    uniformOfFinset (U.powersetCard 1) (Finset.powersetCard_nonempty.mpr hU.card_pos) =
      (uniformOfFinset U hU).map fun y => ({y} : Finset α) := by
  classical
  rw [Cslib.Probability.PMF.map_uniformOfFinset_of_injOn U hU
    (fun _ _ _ _ h => Finset.singleton_injective h)]
  congr 1
  ext S
  simp only [Finset.mem_powersetCard, Finset.card_eq_one, Finset.mem_image]
  constructor
  · rintro ⟨hS, a, ha⟩
    exact ⟨a, hS (ha ▸ Finset.mem_singleton_self a), ha.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Finset.singleton_subset_iff.mpr ha, a, rfl⟩

/-! ### Release Step and Exact Marginal Distribution -/

/-- Canonical release step of a subset `A ⊆ Fin K` along `0, 1, ..., K - 1`:
`0` if `|A| ≤ 1`, and `secondMax(A) + 1` if `|A| ≥ 2`. -/
@[expose] def releaseStep {K : ℕ} (hK : 1 ≤ K) (A : Finset (Fin K)) : Fin K :=
  if h : 2 ≤ A.card then
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let b := A.max' hne
    have hne' : (A.erase b).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.max'_mem A hne)]
      omega)
    let a := (A.erase b).max' hne'
    have hab : a < b := lt_of_le_of_ne
      (Finset.le_max' A a (Finset.mem_of_mem_erase (Finset.max'_mem _ hne')))
      (Finset.ne_of_mem_erase (Finset.max'_mem _ hne'))
    ⟨a.val + 1, by omega⟩
  else ⟨0, hK⟩

/-- Marginal release-step PMF induced by `ltSymbolPMF μ`. -/
@[expose] noncomputable def releaseTimePMF {K : ℕ} (hK : 1 ≤ K)
    (μ : PMF (Finset.Icc 1 K)) : PMF (Fin K) :=
  (ltSymbolPMF μ).map (releaseStep hK)

/-- Forward characterization of `releaseStep hK A = t` for `1 ≤ t.val`. -/
private theorem releaseStep_eq_mp {K : ℕ} (hK : 1 ≤ K) (A : Finset (Fin K)) {t : Fin K}
    (ht : 1 ≤ t.val) (h : releaseStep hK A = t) :
    ⟨t.val - 1, by omega⟩ ∈ A ∧ (A.filter fun s : Fin K => t.val ≤ s.val).card = 1 := by
  unfold releaseStep at h
  by_cases h2 : 2 ≤ A.card
  · simp only [h2, ↓reduceDIte] at h
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    set b := A.max' hne
    have hne' : (A.erase b).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.max'_mem A hne)]
      omega)
    set a := (A.erase b).max' hne'
    have ha1 : a.val + 1 = t.val := by simpa [a, b] using congrArg Fin.val h
    have ha_eq : a = ⟨t.val - 1, by
        have := t.isLt
        omega⟩ :=
      Fin.ext (by
        dsimp
        omega)
    have haA : a ∈ A := Finset.mem_of_mem_erase (Finset.max'_mem _ hne')
    have hab : a < b := lt_of_le_of_ne (Finset.le_max' A a haA)
      (Finset.ne_of_mem_erase (Finset.max'_mem _ hne'))
    refine ⟨ha_eq ▸ haA, ?_⟩
    have hfilt : A.filter (fun s : Fin K => t.val ≤ s.val) = {b} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hsA, hst⟩
        by_contra hsb
        have hle : s ≤ a := Finset.le_max' _ s (Finset.mem_erase.mpr ⟨hsb, hsA⟩)
        exact absurd hle (not_le.mpr (show a < s from by
          change a.val < s.val
          omega))
      · rintro rfl
        exact ⟨Finset.max'_mem A hne, by
          have hab' : a.val < b.val := hab
          omega⟩
    rw [hfilt, Finset.card_singleton]
  · simp only [h2, ↓reduceDIte] at h
    have h0 : (0 : ℕ) = t.val := congrArg Fin.val h
    omega

/-- Characterization of `releaseStep hK A = t` for `1 ≤ t.val`: `⟨t.val - 1, _⟩ ∈ A` and `A` has
exactly one element with value `≥ t.val`. -/
theorem releaseStep_eq_iff {K : ℕ} (hK : 1 ≤ K) (A : Finset (Fin K)) {t : Fin K}
    (ht : 1 ≤ t.val) :
    releaseStep hK A = t ↔
      ⟨t.val - 1, by omega⟩ ∈ A ∧ (A.filter fun s : Fin K => t.val ≤ s.val).card = 1 := by
  refine ⟨releaseStep_eq_mp hK A ht, fun ⟨htA, hcard1⟩ => ?_⟩
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard1
  have hbF : b ∈ A.filter (fun s : Fin K => t.val ≤ s.val) :=
    hb.symm ▸ Finset.mem_singleton_self b
  have hbA : b ∈ A := (Finset.mem_filter.mp hbF).1
  have hbt : t.val ≤ b.val := (Finset.mem_filter.mp hbF).2
  have hne_ab : (⟨t.val - 1, by omega⟩ : Fin K) ≠ b := fun he => by
    have := congrArg Fin.val he
    dsimp at this
    omega
  have h2 : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨⟨t.val - 1, by omega⟩, htA, b, hbA, hne_ab⟩
  unfold releaseStep
  simp only [h2, ↓reduceDIte]
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hmax : A.max' hne = b := le_antisymm
    (Finset.max'_le A hne b fun s hs => by
      by_cases hst : t.val ≤ s.val
      · exact le_of_eq (Finset.mem_singleton.mp (hb ▸ Finset.mem_filter.mpr ⟨hs, hst⟩))
      · exact le_of_lt (Fin.lt_def.mpr (by omega)))
    (Finset.le_max' A b hbA)
  have hne' : (A.erase (A.max' hne)).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.max'_mem A hne)]
    omega)
  have hmax' : (A.erase (A.max' hne)).max' hne' = ⟨t.val - 1, by omega⟩ := by
    refine le_antisymm (Finset.max'_le _ hne' _ fun s hs => ?_)
      (Finset.le_max' _ _ (Finset.mem_erase.mpr ⟨hmax.symm ▸ hne_ab, htA⟩))
    have hlt : s.val < t.val := by
      by_contra hge
      push Not at hge
      exact (hmax ▸ Finset.ne_of_mem_erase hs)
        (Finset.mem_singleton.mp (hb ▸ Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hs, hge⟩))
    exact Fin.le_def.mpr (by
      dsimp
      omega)
  apply Fin.ext
  change ((A.erase (A.max' hne)).max' hne').val + 1 = t.val
  rw [hmax']
  dsimp
  omega

/-- Forward map and partition identity of `releaseStep = t` (`2 ≤ d`, `1 ≤ t.val`). -/
private theorem releaseStep_decomp_mem {K d : ℕ} (hK : 1 ≤ K) {t : Fin K} (ht : 1 ≤ t.val)
    {A : Finset (Fin K)} (hAd : A.card = d) (hrel : releaseStep hK A = t) :
    have hrc := (releaseStep_eq_iff hK A ht).mp hrel
    let b := (A.filter fun s : Fin K => t.val ≤ s.val).min' (Finset.card_pos.mp (by omega))
    let H := A.filter fun s : Fin K => s.val < t.val - 1
    (b, H) ∈ (Finset.univ.filter fun s : Fin K => t.val ≤ s.val) ×ˢ
        (Finset.univ.filter fun s : Fin K => s.val < t.val - 1).powersetCard (d - 2) ∧
      insert b (insert (⟨t.val - 1, by omega⟩ : Fin K) H) = A := by
  have hrc := (releaseStep_eq_iff hK A ht).mp hrel
  have hbne : (A.filter fun s : Fin K => t.val ≤ s.val).Nonempty := Finset.card_pos.mp (by omega)
  set b := (A.filter fun s : Fin K => t.val ≤ s.val).min' hbne
  set p : Fin K := ⟨t.val - 1, by omega⟩
  have hb_mem : b ∈ A.filter fun s : Fin K => t.val ≤ s.val := Finset.min'_mem _ hbne
  have hfilt_eq : A.filter (fun s : Fin K => t.val ≤ s.val) = {b} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrc.2
    have hbz : b = z := Finset.mem_singleton.mp (hz ▸ hb_mem)
    rw [hz, hbz]
  have hpart : A = insert b (insert p (A.filter fun s : Fin K => s.val < t.val - 1)) := by
    ext s
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hsA
      by_cases h1 : t.val ≤ s.val
      · exact Or.inl (Finset.mem_singleton.mp (hfilt_eq ▸ Finset.mem_filter.mpr ⟨hsA, h1⟩))
      · by_cases h2 : s.val = t.val - 1
        · exact Or.inr (Or.inl (Fin.ext h2))
        · exact Or.inr (Or.inr ⟨hsA, by omega⟩)
    · rintro (rfl | rfl | ⟨hsA, _⟩)
      · exact (Finset.mem_filter.mp hb_mem).1
      · exact hrc.1
      · exact hsA
  have hbt : t.val ≤ b.val := (Finset.mem_filter.mp hb_mem).2
  have hp_nm : p ∉ A.filter fun s : Fin K => s.val < t.val - 1 := by simp [p]
  have hb_nm : b ∉ insert p (A.filter fun s : Fin K => s.val < t.val - 1) := by
    simp only [Finset.mem_insert, Finset.mem_filter, p]
    rintro (hbp | ⟨_, hlt⟩)
    · have := congrArg Fin.val hbp
      dsimp at this
      omega
    · omega
  have hcf : (A.filter fun s : Fin K => s.val < t.val - 1).card = d - 2 := by
    have hcard_part := congrArg Finset.card hpart
    finset_card [hcard_part, hb_nm, hp_nm, hAd]
  exact ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt⟩,
    Finset.mem_powersetCard.mpr ⟨fun s hs =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, hcf⟩⟩,
    hpart.symm⟩

/-- Inverse construction for the `releaseStep = t` bijection (`2 ≤ d`, `1 ≤ t.val`). -/
private theorem releaseStep_recomp_mem {K d : ℕ} (hK : 1 ≤ K) {t : Fin K} (ht : 1 ≤ t.val)
    (hd : 2 ≤ d) {b : Fin K} {H : Finset (Fin K)}
    (hmem : (b, H) ∈ (Finset.univ.filter fun s : Fin K => t.val ≤ s.val) ×ˢ
      (Finset.univ.filter fun s : Fin K => s.val < t.val - 1).powersetCard (d - 2)) :
    let A := insert b (insert (⟨t.val - 1, by omega⟩ : Fin K) H)
    A ∈ ((Finset.univ : Finset (Fin K)).powersetCard d).filter (fun A => releaseStep hK A = t) ∧
      A.filter (fun s : Fin K => t.val ≤ s.val) = {b} ∧
      A.filter (fun s : Fin K => s.val < t.val - 1) = H := by
  intro A
  set p : Fin K := ⟨t.val - 1, by omega⟩
  rcases Finset.mem_product.mp hmem with ⟨hbT, hH⟩
  have hbt : t.val ≤ b.val := (Finset.mem_filter.mp hbT).2
  have hH' := Finset.mem_powersetCard.mp hH
  have hpH : p ∉ H := fun hm => by
    have := (Finset.mem_filter.mp (hH'.1 hm)).2
    simp [p] at this
  have hbH : b ∉ insert p H := by
    simp only [Finset.mem_insert]
    rintro (rfl | hbH')
    · simp [p] at hbt
      omega
    · have := (Finset.mem_filter.mp (hH'.1 hbH')).2
      omega
  have hA_filt : A.filter (fun s : Fin K => t.val ≤ s.val) = {b} := by
    ext s
    simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | hsH, hst⟩
      · rfl
      · dsimp at hst
        omega
      · have := (Finset.mem_filter.mp (hH'.1 hsH)).2
        omega
    · rintro rfl
      exact ⟨Or.inl rfl, hbt⟩
  have hA_head : A.filter (fun s : Fin K => s.val < t.val - 1) = H := by
    ext s
    simp only [A, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | rfl | hsH, hlt⟩
      · omega
      · dsimp at hlt
        omega
      · exact hsH
    · intro hsH
      exact ⟨Or.inr (Or.inr hsH), (Finset.mem_filter.mp (hH'.1 hsH)).2⟩
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, by
    rw [Finset.card_insert_of_notMem hbH, Finset.card_insert_of_notMem hpH, hH'.2]
    omega⟩,
    (releaseStep_eq_iff hK A ht).mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self p H),
      by rw [hA_filt, Finset.card_singleton]⟩⟩, hA_filt, hA_head⟩

/-- Exact count of `d`-subsets with `releaseStep = t` (`1 ≤ t.val`). -/
private theorem card_powersetCard_releaseStep {K d : ℕ} (hK : 1 ≤ K) {t : Fin K} (ht : 1 ≤ t.val) :
    (((Finset.univ : Finset (Fin K)).powersetCard d).filter
      fun A => releaseStep hK A = t).card =
      if 2 ≤ d then (K - t.val) * (t.val - 1).choose (d - 2) else 0 := by
  by_cases hd : 2 ≤ d
  · simp only [hd, ↓reduceIte]
    let decomp : Finset (Fin K) → Fin K × Finset (Fin K) := fun A =>
      let tail := A.filter fun s : Fin K => t.val ≤ s.val
      (if hne : tail.Nonempty then tail.min' hne else ⟨0, hK⟩,
        A.filter fun s : Fin K => s.val < t.val - 1)
    let recomp : Fin K × Finset (Fin K) → Finset (Fin K) := fun ⟨b, H⟩ =>
      insert b (insert ⟨t.val - 1, by omega⟩ H)
    have hne_of : ∀ {A : Finset (Fin K)}, releaseStep hK A = t →
        (A.filter fun s : Fin K => t.val ≤ s.val).Nonempty := fun hA =>
      Finset.card_pos.mp (((releaseStep_eq_iff hK _ ht).mp hA).2.symm ▸ Nat.one_pos)
    have hbij : (((Finset.univ : Finset (Fin K)).powersetCard d).filter
        fun A => releaseStep hK A = t).card =
        ((Finset.univ.filter fun s : Fin K => t.val ≤ s.val) ×ˢ
          (Finset.univ.filter fun s : Fin K => s.val < t.val - 1).powersetCard (d - 2)).card := by
      refine Finset.card_nbij' decomp recomp ?_ ?_ ?_ ?_
      · intro A hA
        have hA' := Finset.mem_filter.mp hA
        have hdm := releaseStep_decomp_mem hK ht (Finset.mem_powersetCard.mp hA'.1).2 hA'.2
        simp only [decomp, hne_of hA'.2, ↓reduceDIte]
        exact hdm.1
      · intro ⟨b, H⟩ hmem
        exact (releaseStep_recomp_mem hK ht hd hmem).1
      · intro A hA
        have hA' := Finset.mem_filter.mp hA
        have hdm := releaseStep_decomp_mem hK ht (Finset.mem_powersetCard.mp hA'.1).2 hA'.2
        simp only [decomp, recomp, hne_of hA'.2, ↓reduceDIte]
        exact hdm.2
      · rintro ⟨b, H⟩ hmem
        obtain ⟨_, hAf, hAh⟩ := releaseStep_recomp_mem hK ht hd hmem
        have hne : ((recomp (b, H)).filter fun s : Fin K => t.val ≤ s.val).Nonempty := by
          rw [show recomp (b, H) = insert b (insert ⟨t.val - 1, by omega⟩ H) from rfl, hAf]
          exact Finset.singleton_nonempty b
        have hmin : ((recomp (b, H)).filter fun s : Fin K => t.val ≤ s.val).min' hne = b :=
          Finset.mem_singleton.mp (hAf ▸ Finset.min'_mem _ hne)
        simp only [decomp, hne, ↓reduceDIte, hmin]
        exact Prod.ext rfl hAh
    rw [hbij, Finset.card_product, Finset.card_powersetCard,
      Cslib.ForMathlib.Fin.card_filter_le_val, Fin.card_filter_val_lt_of_le (by omega)]
  · simp only [hd, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA hrel
    have hAd := (Finset.mem_powersetCard.mp hA).2
    have hr := (releaseStep_eq_iff hK A ht).mp hrel
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hr.2
    have hbF : b ∈ A.filter (fun s : Fin K => t.val ≤ s.val) :=
      hb.symm ▸ Finset.mem_singleton_self b
    have hne : (⟨t.val - 1, by omega⟩ : Fin K) ≠ b := fun he => by
      have h1 := congrArg Fin.val he
      have h2 := (Finset.mem_filter.mp hbF).2
      dsimp at h1
      omega
    have h2 : 2 ≤ A.card := Finset.one_lt_card.mpr
      ⟨⟨t.val - 1, by omega⟩, hr.1, b, (Finset.mem_filter.mp hbF).1, hne⟩
    omega

/-- `releaseTimePMF` rewritten as a bind over degree `d ← μ` followed by mapping `releaseStep`. -/
private theorem releaseTimePMF_eq_bind {K : ℕ} (hK : 1 ≤ K) (μ : PMF (Finset.Icc 1 K)) :
    releaseTimePMF hK μ = μ.bind fun d =>
      (uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val)
        (Finset.powersetCard_nonempty.mpr (by
          simpa [Finset.card_univ, Fintype.card_fin] using (Finset.mem_Icc.mp d.property).2))).map
        (releaseStep hK) := by
  rw [releaseTimePMF, ltSymbolPMF, PMF.map_bind]

/-- Exact release probability at step `0`: equals `μ(1)`. -/
theorem releaseTimePMF_zero_toReal {K : ℕ} (hK : 1 ≤ K) (μ : PMF (Finset.Icc 1 K)) :
    (releaseTimePMF hK μ ⟨0, hK⟩).toReal =
      (μ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩).toReal := by
  have hne (d : Finset.Icc 1 K) :
      ((Finset.univ : Finset (Fin K)).powersetCard d.val).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by
      simpa [Finset.card_univ, Fintype.card_fin] using (Finset.mem_Icc.mp d.property).2)
  rw [releaseTimePMF_eq_bind, Cslib.Probability.PMF.bind_apply_toReal,
    Finset.sum_eq_single ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩]
  · have hconst : (uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard 1)
        (hne ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩)).map (releaseStep hK) = PMF.pure ⟨0, hK⟩ := by
      trans (uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard 1)
        (hne ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩)).map (Function.const _ (⟨0, hK⟩ : Fin K))
      · apply Cslib.Probability.PMF.map_congr_on_support
        intro A hA
        have hc : A.card = 1 :=
          (Finset.mem_powersetCard.mp ((mem_support_uniformOfFinset_iff _ _).mp hA)).2
        simp [releaseStep, show ¬ (2 ≤ A.card) by omega]
      · simp
    rw [hconst, PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
  · intro d _ hdne
    have hd2 : 2 ≤ d.val := by
      have := (Finset.mem_Icc.mp d.property).1
      have : d.val ≠ 1 := fun h => hdne (Subtype.ext h)
      omega
    have h0 : ((uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val) (hne d)).map
        (releaseStep hK) ⟨0, hK⟩) = 0 := by
      rw [PMF.map_apply]
      refine (tsum_congr fun A => ?_).trans tsum_zero
      by_cases hA : A ∈ (Finset.univ : Finset (Fin K)).powersetCard d.val
      · have hc : 2 ≤ A.card := (Finset.mem_powersetCard.mp hA).2.symm ▸ hd2
        have hne0 : (⟨0, hK⟩ : Fin K) ≠ releaseStep hK A := fun heq => by
          have hv := congrArg Fin.val heq
          simp [releaseStep, hc] at hv
        simp [hne0]
      · simp [uniformOfFinset_apply, hA]
    simp [h0]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Exact release probability at step `t` (`1 ≤ t.val`): equals `ltReleaseProb K w (K - t.val)`. -/
theorem releaseTimePMF_succ_toReal {K : ℕ} (hK : 1 ≤ K) (μ : PMF (Finset.Icc 1 K))
    {t : Fin K} (ht : 1 ≤ t.val) :
    (releaseTimePMF hK μ t).toReal =
      ltReleaseProb K (fun d => if h : d ∈ Finset.Icc 1 K then (μ ⟨d, h⟩).toReal else 0)
        (K - t.val) := by
  have hne (d : Finset.Icc 1 K) :
      ((Finset.univ : Finset (Fin K)).powersetCard d.val).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by
      simpa [Finset.card_univ, Fintype.card_fin] using (Finset.mem_Icc.mp d.property).2)
  rw [releaseTimePMF_eq_bind, Cslib.Probability.PMF.bind_apply_toReal]
  have hinner (d : Finset.Icc 1 K) :
      ((uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val) (hne d)).map
        (releaseStep hK) t).toReal =
        if 2 ≤ d.val then
          (((K - t.val : ℕ) : ℝ) * ((t.val - 1).choose (d.val - 2) : ℝ)) / (K.choose d.val : ℝ)
        else 0 := by
    have hset : ((uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val) (hne d)).map
        (releaseStep hK) t).toReal =
        ((uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val)
          (hne d)).toOuterMeasure {A | releaseStep hK A = t}).toReal := by
      rw [Cslib.Probability.PMF.map_apply_eq_toOuterMeasure]
    rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    change ((((Finset.univ : Finset (Fin K)).powersetCard d.val).filter
      fun A => releaseStep hK A = t).card : ℝ) / (K.choose d.val : ℝ) = _
    rw [card_powersetCard_releaseStep hK ht]
    split_ifs <;> push_cast <;> simp
  simp_rw [hinner]
  have hsum_cast : (∑ d : Finset.Icc 1 K, (μ d).toReal * (if 2 ≤ d.val then
      (((K - t.val : ℕ) : ℝ) * ((t.val - 1).choose (d.val - 2) : ℝ)) /
        (K.choose d.val : ℝ) else 0)) =
      ∑ d ∈ Finset.Icc 1 K, (if h : d ∈ Finset.Icc 1 K then (μ ⟨d, h⟩).toReal * (if 2 ≤ d then
        (((K - t.val : ℕ) : ℝ) * ((t.val - 1).choose (d - 2) : ℝ)) /
          (K.choose d : ℝ) else 0)
        else 0) := by
    rw [← Finset.sum_coe_sort (Finset.Icc 1 K)]
    exact Finset.sum_congr rfl fun d _ => by simp [d.property]
  rw [hsum_cast]
  unfold ltReleaseProb
  have hsub : Finset.Icc 2 (K - (K - t.val) + 1) ⊆ Finset.Icc 1 K := fun d hd => by
    have := Finset.mem_Icc.mp hd
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := Finset.mem_Icc.mp hd
    simp only [hsub hd, ↓reduceDIte, hd'.1, ↓reduceIte,
      show K - (K - t.val) - 1 = t.val - 1 by omega]
  · intro d hd hnot
    simp only [hd, ↓reduceDIte]
    by_cases hd2 : 2 ≤ d
    · have hgt : t.val - 1 < d - 2 := by
        simp only [Finset.mem_Icc] at hnot
        omega
      simp [hd2, Nat.choose_eq_zero_of_lt hgt]
    · simp [hd2]

end Cslib.Code.LTCodes
