/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SetFamily.SpreadLemmaAndSunflowerBound
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import CslibFrontier.Foundations.Combinatorics.Sunflower.Pluck
public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base-`5` `(α, β)`-Robust Sunflower Lemma and Core-Erasure `< 5 r` Sunflower Bounds

Strictly zero-`Real`, zero-`Complex`, computable formalization over `ℚ` (`assert_not_exists Real`,
`assert_not_exists Complex`) built directly atop the unified inhomogeneous/homogeneous `C = 4`
coding-fragmentation engine (`CslibFrontier.Foundations.Combinatorics.SetFamily.RaoEncodingStep`)
and shared link/ground-set helpers
(`CslibFrontier.Foundations.Combinatorics.SetFamily.SpreadLemmaAndSunflowerBound`):

1. **Base-`5` `(α, β)`-Spread Lemma (`raoSpread_base5_hit_gt`):**
   Combining `RaoEncodingStep`'s single-pass `4 / 5` hitting
   (`rao_ratBernProb_ge_of_isRatFracSpread`) and `t`-fold independent union boosting
   (`rao_spread_miss_prob_le`, effective slope `4 / log₂ 5 < 2`) gives the base-`5` two-parameter
   spread bound.
2. **Weak-Inequality Antichain & Uniform Robust Sunflowers:**
   Weak-inequality (`≤`) antichain link extraction (`exists_antichain_isRatSpread_link`,
   `exists_isRobustSunflower_of_antichain_pow_le`, `exists_isRobustSunflower_of_uniform_pow_le`)
   removes the `- 1` slack on antichains and `w`-uniform families.
3. **Core-Erasure `< 5 r` Pairwise-Disjoint, Sunflower, and Plucking Bounds:**
   Integer core-erasure link extraction removes the `(w + 1)` factor on arbitrary `w`-bounded
   families (`raoSunflowerBase r w ≤ (5 * r - 1) * (⌊log₂ w⌋ + 1)`,
   `exists_pairwiseDisjoint_of_isRatSpread_raoSunflowerBase`,
   `containsSunflower_of_antichain_raoSunflowerBase_pow_le`,
   `containsSunflower_of_forall_card_le_raoSunflowerBase`,
   `card_pluckNormalForm_le_raoSunflowerBase`).

## Main definitions

* `Cslib.SetFamily.raoSunflowerBase`: sharpened integer sunflower base
  `4 * ((5 * (r - 1)) / 4 + 1) * (Nat.log 2 w + 1)`.

## Main results

* `Cslib.SetFamily.raoSpread_base5_hit_gt`: base-`5` two-parameter `(α, β)`-spread lemma.
* `Cslib.SetFamily.exists_antichain_isRatSpread_link`: weak-inequality (`≤`) antichain spread-link
  extraction over `ℚ`.
* `Cslib.SetFamily.exists_isRobustSunflower_of_antichain_pow_le`,
  `Cslib.SetFamily.exists_isRobustSunflower_of_uniform_pow_le`: full Rao `(α, β)`-robust sunflower
  existence under weak cardinality threshold `((4 (⌊log₅ ⌊β⁻¹⌋⌋ + 1) (⌊log₂ w⌋ + 1)) / α) ^ w`.
* `Cslib.SetFamily.raoSunflowerBase_le_five_mul_sub_one`,
  `Cslib.SetFamily.raoSunflowerBase_lt_ratSunflowerBase`: `≤ (5 r - 1) (⌊log₂ w⌋ + 1)` bound and
  strict domination over `ratSunflowerBase`.
* `Cslib.SetFamily.exists_pairwiseDisjoint_of_isRatSpread_raoSunflowerBase`: `r` pairwise disjoint
  sets in any nonempty `IsRatSpread (raoSunflowerBase r w)` family of nonempty `≤ w`-sets on any
  ground type `α`.
* `Cslib.containsSunflower_of_antichain_raoSunflowerBase_pow_le`,
  `Cslib.containsSunflower_of_forall_card_le_raoSunflowerBase`,
  `Cslib.card_pluckNormalForm_le_raoSunflowerBase`: weak-inequality antichain and `(w + 1)`-free
  non-uniform sunflower and plucking bounds.

## References

* [R. Alweiss, S. Lovett, K. Wu, J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [T. Bell, S. Chueluecha, L. Warnke, *Note on sunflowers*][BellChueluechaWarnke2021]
* [P. Erdős, R. Rado, *Intersection theorems for systems of sets*][ErdosRado1960]
* [K. Frankston, J. Kahn, B. Narayanan, J. Park, *Thresholds versus fractional
  expectation-thresholds*][FrankstonKahnNarayananPark2021]
* [J. Kahn, G. Kalai, *Thresholds and expectation thresholds*][KahnKalai2007]
* [J. Park, H. T. Pham, *A proof of the Kahn–Kalai conjecture*][ParkPham2024]
* [A. Rao, *Coding for Sunflowers*][Rao2020]
* [M. Talagrand, *Are many small sets explicitly small?*][Talagrand2010Small]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.SetFamily

open Finset

/-! ### 1. Base-`5` Two-Parameter `(α, β)`-Spread Lemma -/

/-- **Two-Parameter `(α, β)`-Spread Lemma with Base-`5` Decay (`C_eff = 4 / log₂ 5 < 2`):**
for any `0 < β`, setting `t = ⌊log₅ ⌊β⁻¹⌋₊⌋ + 1` ensures `(1 / 5) ^ t < β` strictly, so
`4 * (⌊log₅ ⌊β⁻¹⌋₊⌋ + 1) * (⌊log₂ w⌋ + 1) ≤ α * κ` gives
`1 - β < ratBernProb α (upperClosure F)`. -/
theorem raoSpread_base5_hit_gt {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hne : F.Nonempty) (hw : ∀ S ∈ F, S.card ≤ w)
    {α β κ : ℚ} (hα1 : α ≤ 1) (hβ0 : 0 < β) (hκ : 0 < κ) (hsp : IsRatSpread κ F)
    (hthresh : ((4 * (Nat.log 5 ⌊β⁻¹⌋₊ + 1) * (Nat.log 2 w + 1) : ℕ) : ℚ) ≤ α * κ) :
    1 - β < ratBernProb α (upperClosure F) := by
  set t : ℕ := Nat.log 5 ⌊β⁻¹⌋₊ + 1
  have hmiss := rao_spread_miss_prob_le hne hw hα1 hκ hsp hthresh
  have hpow_gt : ⌊β⁻¹⌋₊ + 1 ≤ 5 ^ t := Nat.lt_pow_succ_log_self (by decide : 1 < 5) ⌊β⁻¹⌋₊
  have hinv_lt : β⁻¹ < (5 : ℚ) ^ t :=
    (Nat.lt_floor_add_one β⁻¹).trans_le (by exact_mod_cast hpow_gt)
  have h5pos : (0 : ℚ) < (5 : ℚ) ^ t := by positivity
  have h5t_lt : (1 / 5 : ℚ) ^ t < β := by
    rw [one_div, inv_pow]
    calc
      ((5 : ℚ) ^ t)⁻¹ < (β⁻¹)⁻¹ := (inv_lt_inv₀ h5pos (inv_pos.2 hβ0)).2 hinv_lt
      _ = β := inv_inv β
  linarith

/-! ### 2. Weak-Inequality Antichain & `(w + 1)`-Free Core-Erasure Sunflower Theorems -/

private theorem isRatSpread_antichain_link {X : Type*} [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hw : ∀ A ∈ F, A.card ≤ w) {K : Finset X}
    {κ : ℚ} (hκ : 1 < κ)
    (hScard_ge : κ ^ (w - K.card) ≤ ((F.filter (K ⊆ ·)).card : ℚ))
    (hKmax : ∀ L ∈ F.biUnion Finset.ssubsets,
      κ ^ L.card * ((F.filter (L ⊆ ·)).card : ℚ) ≤
        κ ^ K.card * ((F.filter (K ⊆ ·)).card : ℚ)) :
    IsRatSpread κ ((F.filter (K ⊆ ·)).image (· \ K)) := by
  set S := F.filter (K ⊆ ·)
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hinj : Set.InjOn (· \ K) S := fun A hA B hB heq => by
    dsimp only at heq
    rw [← sdiff_union_of_subset (mem_filter.1 hA).right,
      ← sdiff_union_of_subset (mem_filter.1 hB).right, heq]
  intro T
  rw [card_image_of_injOn hinj]
  by_cases hT0 : T = ∅
  · subst hT0
    have hflt : (S.image (· \ K)).filter (∅ ⊆ ·) = S.image (· \ K) :=
      filter_true_of_mem fun _ _ => empty_subset _
    rw [hflt, card_image_of_injOn hinj, card_empty, pow_zero, one_mul]
  · by_cases hdisj : Disjoint T K
    · rw [card_filter_link_image_sdiff F hdisj (fun A hA => (mem_filter.1 hA).right)
        (fun A hKTA => by
          rw [mem_filter]
          exact and_iff_left (subset_union_left.trans hKTA))]
      by_cases hex : ∃ A ∈ F, K ∪ T ⊂ A
      · obtain ⟨A, hAF, hKTA⟩ := hex
        have hmax := hKmax (K ∪ T) (mem_biUnion.2 ⟨A, hAF, mem_ssubsets.2 hKTA⟩)
        have hmul : κ ^ K.card * (κ ^ T.card * ((F.filter (K ∪ T ⊆ ·)).card : ℚ)) ≤
            κ ^ K.card * (S.card : ℚ) := by
          calc
            κ ^ K.card * (κ ^ T.card * ((F.filter (K ∪ T ⊆ ·)).card : ℚ))
              = κ ^ (K ∪ T).card * ((F.filter (K ∪ T ⊆ ·)).card : ℚ) := by
                rw [card_union_of_disjoint hdisj.symm, pow_add]; ring
            _ ≤ κ ^ K.card * (S.card : ℚ) := hmax
        exact le_of_mul_le_mul_left hmul (pow_pos hκ0 K.card)
      · by_cases hneF : (F.filter (K ∪ T ⊆ ·)).Nonempty
        · obtain ⟨A, hA⟩ := hneF
          have hAK : K ∪ T = A := eq_of_subset_of_not_ssubset (mem_filter.1 hA).right
            fun hs => hex ⟨A, (mem_filter.1 hA).left, hs⟩
          have hle1 : (F.filter (K ∪ T ⊆ ·)).card ≤ 1 := card_le_one.2 fun B₁ h₁ B₂ h₂ =>
            (eq_of_subset_of_not_ssubset (mem_filter.1 h₁).right
              fun hs => hex ⟨B₁, (mem_filter.1 h₁).left, hs⟩).symm.trans
            (eq_of_subset_of_not_ssubset (mem_filter.1 h₂).right
              fun hs => hex ⟨B₂, (mem_filter.1 h₂).left, hs⟩)
          have hTle : T.card ≤ w - K.card := by
            have hc := hw A (mem_filter.1 hA).left
            rw [← hAK, card_union_of_disjoint hdisj.symm] at hc; omega
          calc
            κ ^ T.card * ((F.filter (K ∪ T ⊆ ·)).card : ℚ)
              ≤ κ ^ T.card * 1 :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hle1) (pow_nonneg hκ0.le _)
            _ ≤ κ ^ (w - K.card) := by rw [mul_one]; exact pow_le_pow_right₀ hκ.le hTle
            _ ≤ (S.card : ℚ) := hScard_ge
        · rw [not_nonempty_iff_eq_empty.1 hneF, card_empty, Nat.cast_zero, mul_zero]
          exact Nat.cast_nonneg _
    · rw [filter_link_image_sdiff_eq_empty hdisj, card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _

/-- **Weak-Inequality Antichain Spread-Link Extraction:** every antichain `F` of nonempty
`≤ w`-sets satisfying `κ ^ w ≤ #F` (`1 < κ`) admits a maximal-weight core `K` whose link
`S = F.filter (K ⊆ ·)` is nonempty, has exact intersection `K`, avoids `K`, and has `κ`-spread
petals `S.image (· \ K)`. -/
theorem exists_antichain_isRatSpread_link {X : Type*} [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hant : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B)
    (hpos : ∀ A ∈ F, A.Nonempty) (hw : ∀ A ∈ F, A.card ≤ w)
    {κ : ℚ} (hκ : 1 < κ) (hlarge : κ ^ w ≤ (F.card : ℚ)) :
    ∃ K : Finset X, let S := F.filter (K ⊆ ·)
      S.Nonempty ∧ (∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A) ∧ K ∉ S ∧
        (∀ B ∈ S.image (· \ K), B.card ≤ w) ∧ IsRatSpread κ (S.image (· \ K)) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  obtain ⟨A₀, hA₀⟩ : F.Nonempty :=
    card_pos.1 (Nat.cast_pos.1 ((pow_pos hκ0 w).trans_le hlarge))
  set P : Finset (Finset X) := F.biUnion Finset.ssubsets
  have hempP : (∅ : Finset X) ∈ P := mem_biUnion.2
    ⟨A₀, hA₀, mem_ssubsets.2
      (Finset.ssubset_iff_subset_ne.2 ⟨empty_subset _, (hpos A₀ hA₀).ne_empty.symm⟩)⟩
  let Φ : Finset X → ℚ := fun K => κ ^ K.card * ((F.filter (K ⊆ ·)).card : ℚ)
  obtain ⟨K, hKP, hKmax⟩ := exists_max_image P Φ ⟨∅, hempP⟩
  obtain ⟨A₁, hA₁F, hKA₁s⟩ := mem_biUnion.1 hKP
  have hKA₁ : K ⊂ A₁ := mem_ssubsets.1 hKA₁s
  have hKlt : K.card < w := (card_lt_card hKA₁).trans_le (hw A₁ hA₁F)
  set S := F.filter (K ⊆ ·)
  have hSne : S.Nonempty := ⟨A₁, mem_filter.2 ⟨hA₁F, hKA₁.subset⟩⟩
  have hΦ_ge : κ ^ w ≤ Φ K := by
    have h0 : Φ ∅ = (F.card : ℚ) := by
      simp only [Φ, card_empty, pow_zero, one_mul,
        show F.filter (∅ ⊆ ·) = F by ext A; simp only [mem_filter, empty_subset, and_true]]
    exact hlarge.trans (h0 ▸ hKmax ∅ hempP)
  have hScard_ge : κ ^ (w - K.card) ≤ (S.card : ℚ) := by
    have hpow : κ ^ K.card * κ ^ (w - K.card) = κ ^ w := by
      rw [← pow_add, Nat.add_sub_of_le hKlt.le]
    exact le_of_mul_le_mul_left (hpow.trans_le hΦ_ge) (pow_pos hκ0 K.card)
  have hScard1 : 1 < S.card := by
    have hgt1 : (1 : ℚ) < (S.card : ℚ) :=
      (one_lt_pow₀ hκ (by omega : w - K.card ≠ 0)).trans_le hScard_ge
    exact_mod_cast hgt1
  have hKnot : K ∉ S := fun hK => hKA₁.ne (hant K (mem_filter.1 hK).left A₁ hA₁F hKA₁.subset)
  have hKiff : ∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A := fun x => by
    refine ⟨fun hx A hA => (mem_filter.1 hA).right hx, fun hall => ?_⟩
    by_contra hxK
    obtain ⟨B₁, B₂, hB₁, hB₂, hne⟩ := one_lt_card_iff.1 hScard1
    have hs1 : insert x K ⊆ B₁ := insert_subset (hall B₁ hB₁) (mem_filter.1 hB₁).right
    have hs2 : insert x K ⊆ B₂ := insert_subset (hall B₂ hB₂) (mem_filter.1 hB₂).right
    obtain ⟨B, hBS, hKB⟩ : ∃ A ∈ S, insert x K ⊂ A := by
      by_cases heq1 : insert x K = B₁
      · exact ⟨B₂, hB₂, Finset.ssubset_iff_subset_ne.2 ⟨hs2, heq1 ▸ hne⟩⟩
      · exact ⟨B₁, hB₁, Finset.ssubset_iff_subset_ne.2 ⟨hs1, heq1⟩⟩
    have hinsP : insert x K ∈ P := mem_biUnion.2 ⟨B, (mem_filter.1 hBS).left, mem_ssubsets.2 hKB⟩
    have hflt : F.filter (insert x K ⊆ ·) = S := by
      ext A; simp only [S, mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (subset_insert x K).trans h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, insert_subset (hall A (mem_filter.2 ⟨h1, h2⟩)) h2⟩⟩
    have hΦ_ins : Φ (insert x K) = κ * Φ K := by
      simp only [Φ, hflt, S, card_insert_of_notMem hxK, pow_succ']; ring
    nlinarith [hKmax (insert x K) hinsP, (pow_pos hκ0 w).trans_le hΦ_ge]
  refine ⟨K, hSne, hKiff, hKnot, fun B hB => ?_,
    isRatSpread_antichain_link hw hκ hScard_ge hKmax⟩
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
  exact (card_le_card sdiff_subset).trans (hw A (mem_filter.1 hA).left)

/-- **Full Rao `(α, β)`-Robust Sunflower Theorem for Antichains (`C = 4`, Base-`5`, Weak `≤`):**
every antichain `F` of nonempty `≤ w`-sets satisfying the weak cardinality threshold
`(((4 * (⌊log₅ ⌊β⁻¹⌋₊⌋ + 1) * (⌊log₂ w⌋ + 1) : ℕ) : ℚ) / α) ^ w ≤ #F` contains an `(α, β)`-robust
sunflower. -/
theorem exists_isRobustSunflower_of_antichain_pow_le {X : Type*} [Fintype X] [DecidableEq X]
    {w : ℕ} {F : Finset (Finset X)} (hant : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B)
    (hpos : ∀ A ∈ F, A.Nonempty) (hw : ∀ A ∈ F, A.card ≤ w)
    {α β : ℚ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hlarge : (((4 * (Nat.log 5 ⌊β⁻¹⌋₊ + 1) * (Nat.log 2 w + 1) : ℕ) : ℚ) / α) ^ w ≤
      (F.card : ℚ)) :
    ∃ S ⊆ F, ∃ K : Finset X, IsRobustSunflower α β S K := by
  set M : ℕ := 4 * (Nat.log 5 ⌊β⁻¹⌋₊ + 1) * (Nat.log 2 w + 1)
  have hM4 : 4 ≤ M := by
    have h1 : 1 ≤ Nat.log 5 ⌊β⁻¹⌋₊ + 1 := Nat.succ_pos _
    have h2 : 1 ≤ Nat.log 2 w + 1 := Nat.succ_pos _
    dsimp only [M]; nlinarith
  set κ : ℚ := (M : ℚ) / α
  have hκ1 : 1 < κ := (one_lt_div hα0).2 (hα1.trans_lt (by exact_mod_cast (show 1 < M by omega)))
  obtain ⟨K, hSne, hKiff, hKnot, hbw, hsp⟩ :=
    exists_antichain_isRatSpread_link hant hpos hw hκ1 hlarge
  refine ⟨F.filter (K ⊆ ·), filter_subset _ F, K, hSne, hKiff, hKnot, ?_⟩
  have hthresh : (M : ℚ) ≤ α * κ := by simp only [κ]; rw [mul_div_cancel₀ _ hα0.ne']
  exact raoSpread_base5_hit_gt (hSne.image (· \ K)) hbw hα1 hβ0 (zero_lt_one.trans hκ1) hsp hthresh

/-- **Full Rao `(α, β)`-Robust Sunflower Theorem for `w`-Uniform Families (`1 ≤ w`, Weak `≤`).** -/
theorem exists_isRobustSunflower_of_uniform_pow_le {X : Type*} [Fintype X] [DecidableEq X]
    {w : ℕ} (hw1 : 1 ≤ w) {F : Finset (Finset X)} (hunif : ∀ A ∈ F, A.card = w)
    {α β : ℚ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hlarge : (((4 * (Nat.log 5 ⌊β⁻¹⌋₊ + 1) * (Nat.log 2 w + 1) : ℕ) : ℚ) / α) ^ w ≤
      (F.card : ℚ)) :
    ∃ S ⊆ F, ∃ K : Finset X, IsRobustSunflower α β S K :=
  exists_isRobustSunflower_of_antichain_pow_le
    (fun A hA B hB hAB => eq_of_subset_of_card_le hAB (by rw [hunif A hA, hunif B hB]))
    (fun A hA => card_pos.1 (by rw [hunif A hA]; exact hw1))
    (fun A hA => (hunif A hA).le) hα0 hα1 hβ0 hlarge

private theorem isRatSpread_coreErase_link {X : Type*} [DecidableEq X] {M w : ℕ}
    {F₀ : Finset (Finset X)} (hw0 : ∀ A ∈ F₀, A.card ≤ w) {K : Finset X}
    (hKge : M ^ (w - K.card) ≤ (F₀.filter (K ⊂ ·)).card)
    (hmax : ∀ L : Finset X, L.card < w → M ^ (w - L.card) ≤ (F₀.filter (L ⊂ ·)).card →
      L.card ≤ K.card) :
    IsRatSpread (M : ℚ) (((F₀.filter (K ⊂ ·))).image (· \ K)) := by
  set S := F₀.filter (K ⊂ ·)
  have hinj : Set.InjOn (· \ K) S := fun A hA B hB heq => by
    dsimp only at heq
    rw [← sdiff_union_of_subset (mem_filter.1 hA).right.subset,
      ← sdiff_union_of_subset (mem_filter.1 hB).right.subset, heq]
  intro T
  rw [card_image_of_injOn hinj]
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp [card_image_of_injOn hinj]
  · by_cases hdisj : Disjoint T K
    · have hTpos : 1 ≤ T.card := card_pos.2 hTne
      rw [card_filter_link_image_sdiff F₀ hdisj (fun A hA => (mem_filter.1 hA).right.subset)
        (fun A hKTA => by
          have hKA : K ⊂ A := Finset.ssubset_iff_subset_ne.2
            ⟨subset_union_left.trans hKTA, fun heq => by
              subst heq; obtain ⟨y, hy⟩ := hTne
              exact disjoint_left.1 hdisj hy (hKTA (mem_union_right _ hy))⟩
          rw [mem_filter]
          exact and_iff_left hKA)]
      have hKTcard : (K ∪ T).card = K.card + T.card := card_union_of_disjoint hdisj.symm
      suffices hnat : M ^ T.card * (F₀.filter (K ∪ T ⊆ ·)).card ≤ S.card by exact_mod_cast hnat
      rcases lt_trichotomy (K ∪ T).card w with hltw | heqw | hgtw
      · have hstrict_lt : (F₀.filter (K ∪ T ⊂ ·)).card < M ^ (w - (K ∪ T).card) := by
          by_contra hge
          have := hmax (K ∪ T) hltw (Nat.le_of_not_lt hge)
          omega
        have hsub_ins : F₀.filter (K ∪ T ⊆ ·) ⊆ insert (K ∪ T) (F₀.filter (K ∪ T ⊂ ·)) :=
          fun A hA => by
            by_cases heq : K ∪ T = A
            · exact heq ▸ mem_insert_self _ _
            · exact mem_insert_of_mem (mem_filter.2 ⟨(mem_filter.1 hA).left,
                Finset.ssubset_iff_subset_ne.2 ⟨(mem_filter.1 hA).right, heq⟩⟩)
        have hle_pow : (F₀.filter (K ∪ T ⊆ ·)).card ≤ M ^ (w - (K ∪ T).card) := by
          have := (card_le_card hsub_ins).trans (card_insert_le _ _)
          omega
        calc M ^ T.card * (F₀.filter (K ∪ T ⊆ ·)).card
            ≤ M ^ T.card * M ^ (w - (K ∪ T).card) := Nat.mul_le_mul_left _ hle_pow
          _ = M ^ (w - K.card) := by
                rw [← pow_add, show T.card + (w - (K ∪ T).card) = w - K.card by omega]
          _ ≤ S.card := hKge
      · have hle1 : (F₀.filter (K ∪ T ⊆ ·)).card ≤ 1 := card_le_one.2 fun A₁ h₁ A₂ h₂ => by
          have c1 := hw0 A₁ (mem_filter.1 h₁).left
          have c2 := hw0 A₂ (mem_filter.1 h₂).left
          exact (eq_of_subset_of_card_le (mem_filter.1 h₁).right (by omega)).symm.trans
            (eq_of_subset_of_card_le (mem_filter.1 h₂).right (by omega))
        calc M ^ T.card * (F₀.filter (K ∪ T ⊆ ·)).card
            ≤ M ^ (w - K.card) * 1 := by
              rw [show T.card = w - K.card by omega]
              exact Nat.mul_le_mul_left _ hle1
          _ ≤ S.card := by simpa only [mul_one] using hKge
      · have hemp : F₀.filter (K ∪ T ⊆ ·) = ∅ := filter_eq_empty_iff.2 fun A hAF hsub => by
          have := (card_le_card hsub).trans (hw0 A hAF)
          omega
        simp only [hemp, card_empty, mul_zero, Nat.zero_le]
    · simp only [filter_link_image_sdiff_eq_empty hdisj, card_empty, Nat.cast_zero, mul_zero,
        Nat.cast_nonneg]

private theorem exists_coreErase_spread_link {X : Type*} [Finite X] [DecidableEq X] {M w : ℕ}
    (hM : 2 ≤ M) (hw1 : 1 ≤ w) {F : Finset (Finset X)} (hw : ∀ A ∈ F, A.card ≤ w)
    (hlarge : M ^ w ≤ (F.erase ∅).card) :
    ∃ K : Finset X, let S := (F.erase ∅).filter (K ⊂ ·)
      S.Nonempty ∧ (∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A) ∧ K ∉ S ∧
        (∀ B ∈ S.image (· \ K), B.card ≤ w) ∧ IsRatSpread (M : ℚ) (S.image (· \ K)) := by
  let _ : Fintype X := Fintype.ofFinite X
  set F₀ := F.erase ∅
  have hw0 : ∀ A ∈ F₀, A.card ≤ w := fun A hA => hw A (mem_erase.1 hA).right
  set Q := (Finset.univ : Finset (Finset X)).filter fun K =>
    K.card < w ∧ M ^ (w - K.card) ≤ (F₀.filter (K ⊂ ·)).card
  have hempQ : (∅ : Finset X) ∈ Q := by
    refine mem_filter.2 ⟨mem_univ _, hw1, ?_⟩
    have hflt : F₀.filter (∅ ⊂ ·) = F₀ := by
      ext A
      simp only [F₀, mem_filter, mem_erase, Finset.ssubset_iff_subset_ne, empty_subset, true_and]
      exact ⟨And.left, fun ⟨hne, hAF⟩ => ⟨⟨hne, hAF⟩, hne.symm⟩⟩
    simpa only [card_empty, Nat.sub_zero, hflt] using hlarge
  obtain ⟨K, hKQ, hKmax⟩ := exists_max_image Q Finset.card ⟨∅, hempQ⟩
  obtain ⟨hKlt, hKge⟩ := (mem_filter.1 hKQ).right
  set S := F₀.filter (K ⊂ ·)
  have hScard2 : 2 ≤ S.card :=
    (hM.trans (Nat.le_self_pow (by omega : w - K.card ≠ 0) M)).trans hKge
  have hSne : S.Nonempty := card_pos.1 (by omega)
  have hKnot : K ∉ S := fun hK => (mem_filter.1 hK).right.ne rfl
  have hKiff : ∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A := fun x => by
    refine ⟨fun hx A hA => (mem_filter.1 hA).right.subset hx, fun hall => ?_⟩
    by_contra hxK
    set K' := insert x K
    have hK'card : K'.card = K.card + 1 := card_insert_of_notMem hxK
    have hK'lt : K'.card < w := by
      by_contra hge
      have hSle1 : S.card ≤ 1 := card_le_one.2 fun A₁ h₁ A₂ h₂ => by
        have hs1 : K' ⊆ A₁ := insert_subset (hall A₁ h₁) (mem_filter.1 h₁).right.subset
        have hs2 : K' ⊆ A₂ := insert_subset (hall A₂ h₂) (mem_filter.1 h₂).right.subset
        have hc1 := hw0 A₁ (mem_filter.1 h₁).left
        have hc2 := hw0 A₂ (mem_filter.1 h₂).left
        exact (eq_of_subset_of_card_le hs1 (by omega)).symm.trans
          (eq_of_subset_of_card_le hs2 (by omega))
      omega
    have hsub_erase : S.erase K' ⊆ F₀.filter (K' ⊂ ·) := fun A hA => by
      obtain ⟨hne, hAS⟩ := mem_erase.1 hA
      exact mem_filter.2 ⟨(mem_filter.1 hAS).left, Finset.ssubset_iff_subset_ne.2
        ⟨insert_subset (hall A hAS) (mem_filter.1 hAS).right.subset, hne.symm⟩⟩
    have hcard_ge : M ^ (w - K'.card) ≤ (F₀.filter (K' ⊂ ·)).card := by
      have herase : S.card - 1 ≤ (S.erase K').card := by
        by_cases hm : K' ∈ S
        · rw [card_erase_of_mem hm]
        · rw [erase_eq_of_notMem hm]; omega
      have hpow_step : M ^ (w - K'.card) + 1 ≤ M ^ (w - K.card) := by
        have hd : w - K.card = (w - K'.card) + 1 := by omega
        have h1 : 1 ≤ M ^ (w - K'.card) := Nat.one_le_pow _ _ (by omega)
        rw [hd, pow_succ']; nlinarith
      exact (by omega : M ^ (w - K'.card) ≤ S.card - 1).trans
        (herase.trans (card_le_card hsub_erase))
    have := hKmax K' (mem_filter.2 ⟨mem_univ _, hK'lt, hcard_ge⟩)
    omega
  refine ⟨K, hSne, hKiff, hKnot, fun B hB => ?_,
    isRatSpread_coreErase_link hw0 hKge fun L hLw hLg =>
      hKmax L (mem_filter.2 ⟨mem_univ _, hLw, hLg⟩)⟩
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
  exact (card_le_card sdiff_subset).trans (hw0 A (mem_filter.1 hA).left)

/-- Sharpened `C = 4` integer sunflower base
`4 * ((5 * (r - 1)) / 4 + 1) * (Nat.log 2 w + 1)`. -/
@[expose] def raoSunflowerBase (r w : ℕ) : ℕ :=
  4 * ((5 * (r - 1)) / 4 + 1) * (Nat.log 2 w + 1)

private theorem four_le_raoSunflowerBase (r w : ℕ) : 4 ≤ raoSunflowerBase r w := by
  unfold raoSunflowerBase
  have h1 : 1 ≤ (5 * (r - 1)) / 4 + 1 := Nat.succ_pos _
  have h2 : 1 ≤ Nat.log 2 w + 1 := Nat.succ_pos _
  nlinarith

/-- For all `2 ≤ r`, `raoSunflowerBase r w ≤ (5 * r - 1) * (Nat.log 2 w + 1)` and
`raoSunflowerBase r w ≤ 8 * (r - 1) * (Nat.log 2 w + 1)`. -/
theorem raoSunflowerBase_le_five_mul_sub_one {r : ℕ} (hr : 2 ≤ r) (w : ℕ) :
    raoSunflowerBase r w ≤ (5 * r - 1) * (Nat.log 2 w + 1) ∧
      raoSunflowerBase r w ≤ 8 * (r - 1) * (Nat.log 2 w + 1) := by
  unfold raoSunflowerBase
  exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

/-- Strict pointwise domination `raoSunflowerBase r w < ratSunflowerBase r w` for all `r, w`. -/
theorem raoSunflowerBase_lt_ratSunflowerBase (r w : ℕ) :
    raoSunflowerBase r w < ratSunflowerBase r w := by
  unfold raoSunflowerBase ratSunflowerBase
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos _)

private theorem exists_sunflower_of_spread_link {X : Type*} [Finite X] [DecidableEq X]
    {r w : ℕ} {S : Finset (Finset X)} {K : Finset X}
    (hSne : S.Nonempty) (hKiff : ∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A) (hKnot : K ∉ S)
    (hbw : ∀ B ∈ S.image (· \ K), B.card ≤ w)
    (hsp : IsRatSpread (raoSunflowerBase r w : ℚ) (S.image (· \ K))) :
    ∃ T ⊆ S, T.card = r ∧ Cslib.IsSunflower T K := by
  let _ : Fintype X := Fintype.ofFinite X
  set m : ℕ := (5 * (r - 1)) / 4 + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have hm_strict : 5 * (r - 1) < 4 * m := by omega
  set κ : ℚ := (raoSunflowerBase r w : ℚ)
  have hκ0 : 0 < κ := Nat.cast_pos.2 (Nat.lt_of_lt_of_le (by decide : 0 < 4)
    (four_le_raoSunflowerBase r w))
  have hhit := rao_ratBernProb_ge_of_isRatFracSpread hbw (inv_nonneg.2 hκ0.le)
    (isRatFracSpread_of_isRatSpread (hSne.image (· \ K)) hκ0 hsp)
  have hmin_eq : min (1 : ℚ) (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹) = (m : ℚ)⁻¹ := by
    have hlogpos : (0 : ℚ) < ((Nat.log 2 w + 1 : ℕ) : ℚ) := Nat.cast_pos.2 (Nat.succ_pos _)
    have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 hm
    have hκeq : κ = 4 * (m : ℚ) * ((Nat.log 2 w + 1 : ℕ) : ℚ) := by
      simp only [κ, raoSunflowerBase, m]; push_cast; ring
    have hval : 4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹ = (m : ℚ)⁻¹ := by
      rw [hκeq]; field_simp [hlogpos.ne', hmpos.ne']
    rw [hval]
    exact min_eq_right (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  rw [hmin_eq] at hhit
  set β : ℚ := 1 - ((r - 1 : ℕ) : ℚ) / (m : ℚ)
  have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 hm
  have hrm : ((r - 1 : ℕ) : ℚ) ≤ (m : ℚ) * (1 - β) := by
    simp only [β, sub_sub_cancel]; rw [mul_div_cancel₀ _ hmpos.ne']
  have h1sub : 1 - β < (4 / 5 : ℚ) := by
    simp only [β, sub_sub_cancel]
    rw [div_lt_div_iff₀ hmpos (by norm_num)]
    cast_linarith
  have hrob : IsRobustSunflower (m : ℚ)⁻¹ β S K :=
    ⟨hSne, hKiff, hKnot, lt_of_lt_of_le h1sub hhit⟩
  exact IsRobustSunflower.exists_isSunflower hm hrob hrm

private theorem card_mem_image_toBiUnionSub_le {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {w : ℕ} (hw : ∀ A ∈ F, A.card ≤ w) :
    ∀ B ∈ F.image (toBiUnionSub F), B.card ≤ w := fun B hB => by
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
  rw [card_toBiUnionSub hA]
  exact hw A hA

private theorem isRatSpread_restrict_biUnion {α : Type*} [DecidableEq α] {κ : ℚ}
    {F : Finset (Finset α)} (hsp : IsRatSpread κ F) :
    IsRatSpread κ (F.image (toBiUnionSub F)) := by
  set H := F.image (toBiUnionSub F)
  intro T
  have hflt : (H.filter (T ⊆ ·)).card = (F.filter (T.image Subtype.val ⊆ ·)).card := by
    refine card_bij (fun B _ => B.image Subtype.val) ?_
      (fun _ _ _ _ h => image_val_injective h) ?_
    · intro B hB
      obtain ⟨hBH, hTB⟩ := mem_filter.1 hB
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hBH
      rw [image_val_toBiUnionSub hA]
      exact mem_filter.2 ⟨hA, (image_subset_image hTB).trans_eq (image_val_toBiUnionSub hA)⟩
    · intro A hA
      obtain ⟨hAF, hTA⟩ := mem_filter.1 hA
      refine ⟨toBiUnionSub F A, mem_filter.2 ⟨mem_image.2 ⟨A, hAF, rfl⟩, fun y hy => ?_⟩,
        image_val_toBiUnionSub hAF⟩
      exact mem_filter.2 ⟨mem_univ _, hTA (mem_image.2 ⟨y, hy, rfl⟩)⟩
  rw [hflt, card_image_of_injOn (toBiUnionSub_injOn F),
    ← card_image_of_injective T Subtype.val_injective]
  exact hsp (T.image Subtype.val)

/-- **Sharpened `< 5 r` Pure-`ℚ` Pairwise-Disjoint Extraction:** every nonempty
`IsRatSpread (raoSunflowerBase r w : ℚ)` family of nonempty finite sets of size at most `w` on any
ground type `α` contains `r` pairwise disjoint sets. -/
theorem exists_pairwiseDisjoint_of_isRatSpread_raoSunflowerBase {α : Type*} [DecidableEq α]
    {r w : ℕ} {F : Finset (Finset α)} (hFne : F.Nonempty) (hFpos : ∀ S ∈ F, S.Nonempty)
    (hFw : ∀ S ∈ F, S.card ≤ w) (hsp : IsRatSpread (raoSunflowerBase r w : ℚ) F) :
    ∃ D ⊆ F, D.card = r ∧ (D : Set (Finset α)).Pairwise Disjoint := by
  rcases r with _ | r'
  · exact ⟨∅, empty_subset _, card_empty, fun _ h => absurd (mem_coe.mp h) (notMem_empty _)⟩
  · set H := F.image (toBiUnionSub F)
    have hHsp : IsRatSpread (raoSunflowerBase (r' + 1) w : ℚ) H := isRatSpread_restrict_biUnion hsp
    have hκ1 : (1 : ℚ) < (raoSunflowerBase (r' + 1) w : ℚ) := by
      exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 4) (four_le_raoSunflowerBase (r' + 1) w)
    have hHne : H.Nonempty := hFne.image (toBiUnionSub F)
    have hKiff : ∀ x, x ∈ (∅ : Finset {x // x ∈ F.biUnion id}) ↔ ∀ B ∈ H, x ∈ B := fun x => by
      simp only [notMem_empty, false_iff]
      intro hall
      have h1 := hHsp {x}
      have hflt : H.filter ({x} ⊆ ·) = H := by
        ext B
        simp only [mem_filter, singleton_subset_iff, and_iff_left_iff_imp]
        exact hall B
      rw [card_singleton, pow_one, hflt] at h1
      have hHposQ : (0 : ℚ) < (H.card : ℚ) := Nat.cast_pos.2 hHne.card_pos
      nlinarith
    have him : H.image (· \ ∅) = H := by
      ext B
      simp only [sdiff_empty, image_id']
    have hHw : ∀ B ∈ H, B.card ≤ w := card_mem_image_toBiUnionSub_le hFw
    have h0not : (∅ : Finset {x // x ∈ F.biUnion id}) ∉ H := fun h0 => by
      obtain ⟨A, hA, heq⟩ := mem_image.1 h0
      obtain ⟨x, hx⟩ := hFpos A hA
      have hx' : (⟨x, mem_biUnion.2 ⟨A, hA, hx⟩⟩ : {x // x ∈ F.biUnion id}) ∈ toBiUnionSub F A :=
        mem_filter.2 ⟨mem_univ _, hx⟩
      rw [heq] at hx'
      exact notMem_empty _ hx'
    obtain ⟨D, hDH, hDcard, hDsun⟩ := exists_sunflower_of_spread_link hHne hKiff h0not
      (him.symm ▸ hHw) (him.symm ▸ hHsp)
    refine ⟨D.image (·.image Subtype.val), ?_,
      by rw [card_image_of_injective _ image_val_injective, hDcard], ?_⟩
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      obtain ⟨A₀, hA₀, rfl⟩ := mem_image.1 (hDH hB)
      rwa [image_val_toBiUnionSub hA₀]
    · intro A₁ h₁ A₂ h₂ hne
      obtain ⟨B₁, hB₁, rfl⟩ := mem_image.1 (mem_coe.1 h₁)
      obtain ⟨B₂, hB₂, rfl⟩ := mem_image.1 (mem_coe.1 h₂)
      rw [disjoint_iff_inter_eq_empty, ← image_inter B₁ B₂ Subtype.val_injective,
        hDsun.right hB₁ hB₂ (fun h => hne (by rw [h])), image_empty]

end Cslib.SetFamily

namespace Cslib

open Finset Cslib.SetFamily

/-- **Weak-Inequality Antichain Rao Sunflower Theorem (`≤ (5 r - 1) (⌊log₂ w⌋ + 1)` base):**
every antichain `F` of nonempty sets of size at most `w` on any ground type `α` satisfying
`(raoSunflowerBase r w) ^ w ≤ #F` contains an `r`-sunflower. -/
theorem containsSunflower_of_antichain_raoSunflowerBase_pow_le {α : Type*} [DecidableEq α]
    {r w : ℕ} {F : Finset (Finset α)} (hant : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B)
    (hpos : ∀ A ∈ F, A.Nonempty) (hw : ∀ A ∈ F, A.card ≤ w)
    (hlarge : (raoSunflowerBase r w) ^ w ≤ F.card) :
    ContainsSunflower r F := by
  refine containsSunflower_of_image_toBiUnionSub ?_
  set F' := F.image (toBiUnionSub F)
  have hκ1 : (1 : ℚ) < (raoSunflowerBase r w : ℚ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 4) (four_le_raoSunflowerBase r w)
  have hlarge' : ((raoSunflowerBase r w : ℚ)) ^ w ≤ (F'.card : ℚ) := by
    rw [card_image_of_injOn (toBiUnionSub_injOn F)]; exact_mod_cast hlarge
  obtain ⟨K, hSne, hKiff, hKnot, hbw, hsp⟩ := exists_antichain_isRatSpread_link
    (fun B₁ h₁ B₂ h₂ h12 => by
      obtain ⟨A₁, hA₁, rfl⟩ := mem_image.1 h₁; obtain ⟨A₂, hA₂, rfl⟩ := mem_image.1 h₂
      congr 1; exact hant A₁ hA₁ A₂ hA₂ (by
        rw [← image_val_toBiUnionSub hA₁, ← image_val_toBiUnionSub hA₂]
        exact image_subset_image h12))
    (fun B hB => by
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hB; obtain ⟨x, hx⟩ := hpos A hA
      exact ⟨⟨x, mem_biUnion.2 ⟨A, hA, hx⟩⟩, mem_filter.2 ⟨mem_univ _, hx⟩⟩)
    (card_mem_image_toBiUnionSub_le hw)
    hκ1 hlarge'
  obtain ⟨T, hTS, hTcard, hTsun⟩ := exists_sunflower_of_spread_link hSne hKiff hKnot hbw hsp
  exact ⟨T, hTS.trans (filter_subset _ F'), hTcard, K, hTsun⟩

/-- **`(w + 1)`-Free Non-Uniform Rao Sunflower Theorem:**
every family `F` of finite sets of size at most `w` on any ground type `α` with
`(raoSunflowerBase r w) ^ w < #F` contains an `r`-sunflower, eliminating the `(w + 1)` factor of
size-pigeonhole reductions. -/
theorem containsSunflower_of_forall_card_le_raoSunflowerBase {α : Type*} [DecidableEq α]
    {r w : ℕ} {F : Finset (Finset α)} (hw : ∀ A ∈ F, A.card ≤ w)
    (hlarge : (raoSunflowerBase r w) ^ w < F.card) :
    ContainsSunflower r F := by
  rcases r with _ | r'
  · exact ⟨∅, empty_subset _, card_empty, ∅, fun _ h => absurd h (notMem_empty _),
      fun _ h => absurd h (notMem_empty _)⟩
  · rcases r' with _ | r''
    · obtain ⟨A₀, hA₀⟩ := card_pos.1 (Nat.zero_lt_of_lt hlarge)
      exact ⟨{A₀}, singleton_subset_iff.2 hA₀, card_singleton A₀, A₀,
        fun A hA => (mem_singleton.1 hA).symm ▸ Subset.rfl,
        fun A₁ h₁ A₂ h₂ hne => absurd ((mem_singleton.1 h₁).trans (mem_singleton.1 h₂).symm) hne⟩
    · rcases w with _ | w'
      · exfalso
        have hsub : F ⊆ {∅} := fun A hA =>
          mem_singleton.2 (card_eq_zero.1 (Nat.le_zero.1 (hw A hA)))
        have hle1 : F.card ≤ 1 := (card_le_card hsub).trans_eq (card_singleton _)
        simp only [pow_zero] at hlarge; omega
      · refine containsSunflower_of_image_toBiUnionSub ?_
        set F' := F.image (toBiUnionSub F)
        set M : ℕ := raoSunflowerBase (r'' + 1 + 1) (w' + 1)
        have hM2 : 2 ≤ M := (by decide : 2 ≤ 4).trans (four_le_raoSunflowerBase _ _)
        have herase_ge : M ^ (w' + 1) ≤ (F'.erase ∅).card := by
          have hFc : F'.card = F.card := card_image_of_injOn (toBiUnionSub_injOn F)
          have hlt : M ^ (w' + 1) < F'.card := hFc.symm ▸ hlarge
          by_cases hm : ∅ ∈ F'
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
        obtain ⟨K, hSne, hKiff, hKnot, hbw, hsp⟩ :=
          exists_coreErase_spread_link hM2 (Nat.succ_pos w')
            (card_mem_image_toBiUnionSub_le hw) herase_ge
        obtain ⟨T, hTS, hTcard, hTsun⟩ := exists_sunflower_of_spread_link hSne hKiff hKnot hbw hsp
        exact ⟨T, hTS.trans ((filter_subset _ _).trans (erase_subset _ _)), hTcard, K, hTsun⟩

/-- **`(w + 1)`-Free Pluck Normal-Form Bound (`≤ (raoSunflowerBase p w) ^ w`):**
for `2 ≤ p`, plucking all `p`-petalled sunflowers from any `w`-bounded family leaves at most
`(raoSunflowerBase p w) ^ w` sets. -/
theorem card_pluckNormalForm_le_raoSunflowerBase {α : Type*} [DecidableEq α] {p w : ℕ}
    (hp : 2 ≤ p) {F : Finset (Finset α)} (hF : ∀ s ∈ F, s.card ≤ w) :
    (pluckNormalForm p F).card ≤ (raoSunflowerBase p w) ^ w :=
  not_lt.1 fun h => not_containsSunflower_pluckNormalForm hp F
    (containsSunflower_of_forall_card_le_raoSunflowerBase (forall_card_le_pluckNormalForm hF) h)

end Cslib

assert_not_exists Real
assert_not_exists Complex
