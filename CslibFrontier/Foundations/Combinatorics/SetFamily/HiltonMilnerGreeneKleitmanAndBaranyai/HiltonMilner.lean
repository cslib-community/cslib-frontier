/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.LeftShifting
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.ErdosKoRado
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Hilton–Milner (1967), Cross-Intersecting Bounds, and Erdős–Ko–Rado Star Rigidity

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) proofs of the Frankl–Tokushige /
Hilton–Milner cross-intersecting sum bound, the sharp Hilton–Milner theorem for non-trivial
`1`-intersecting `k`-uniform families, and Erdős–Ko–Rado star rigidity for `2 * k + 1 ≤ n`
contrasted with non-star extremal families at `n = 2 * k`.

## Main definitions

* `Cslib.Combinatorics.ExtremalSetFamily.hiltonMilnerFamily`: canonical non-trivial
  `1`-intersecting `k`-uniform family on `Fin n` attaining the Hilton–Milner bound.

## Main results

* `Cslib.Combinatorics.ExtremalSetFamily.cross_intersecting_hilton_milner`: sharp sum bound
  `ℰ₀.card + ℰ₁.card ≤ n.choose k - (n - k).choose k + 1` for nonempty cross-intersecting
  `k`-uniform families (`1 ≤ k`, `2 * k ≤ n`).
* `Cslib.Combinatorics.ExtremalSetFamily.hilton_milner_card_le_and_attained`: sharp Hilton–Milner
  bound `(n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1`, its strict gap below the
  Erdős–Ko–Rado bound, and attainment by `hiltonMilnerFamily n k`.
* `Cslib.Combinatorics.ExtremalSetFamily.erdos_ko_rado_eq_iff_isStar_and_two_mul_counterexample`:
  star rigidity for `2 * k + 1 ≤ n` and a sharp non-star extremal family at `n = 2 * k`.

## Implementation notes

The Hilton–Milner upper bound proceeds by outer induction on `n + k` and inner induction on the
left-shifting weight `famWeight ℱ`. When a single shift collapses `ℱ` into a star (`Case A`),
removing the two shift coordinates reduces directly to `cross_intersecting_hilton_milner` on
`Fin (n - 2)` (`hiltonMilner_trivial_shift_bound`). When `ℱ` is fully left-shifted (`Case B`),
`k = 2` is handled directly (`hiltonMilner_shifted_k2_bound`) and `k ≥ 3` splits at `Fin.last m`.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.ExtremalSetFamily

open Finset
open LeftShifting
open Splitting
open scoped BigOperators

/-- The canonical Hilton–Milner non-trivial `1`-intersecting `k`-uniform family on `Fin n`. -/
@[expose] def hiltonMilnerFamily (n k : ℕ) : Finset (Finset (Fin n)) :=
  let B₀ : Finset (Fin n) := univ.filter (fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ k)
  insert B₀ ((univ.powersetCard k).filter fun A =>
    (A.filter fun x : Fin n => x.val = 0).Nonempty ∧ (A ∩ B₀).Nonempty)

section CrossIntersecting

/-- Counting `r`-subsets of `U` intersecting a fixed subset `S ⊆ U`. -/
private lemma card_powersetCard_inter_nonempty {α : Type*} [DecidableEq α]
    {U S : Finset α} {r : ℕ} (hSU : S ⊆ U) :
    ((U.powersetCard r).filter fun A => (A ∩ S).Nonempty).card =
      U.card.choose r - (U.card - S.card).choose r := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := U.powersetCard r) (p := fun A => (A ∩ S).Nonempty)
  have hdisj_eq : (U.powersetCard r).filter (fun A => ¬ (A ∩ S).Nonempty) =
      (U \ S).powersetCard r := by
    ext A
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard,
      Finset.not_nonempty_iff_eq_empty, Finset.subset_sdiff, Finset.disjoint_iff_inter_eq_empty]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  rw [hdisj_eq, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset hSU] at hpart
  omega

/-- Counting `k`-subsets of `Fin n` containing `x` gives `(n - 1).choose (k - 1)`. -/
private lemma card_starUniformFamily {n k : ℕ} (hk : 1 ≤ k) (x : Fin n) :
    (starUniformFamily n k x).card = (n - 1).choose (k - 1) := by
  have hbij : (starUniformFamily n k x).card = ((univ.erase x).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun A _ => A.erase x) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAp, hxA⟩ := Finset.mem_filter.mp hA
      have hAk : A.card = k := (Finset.mem_powersetCard.mp hAp).right
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x (Finset.subset_univ A), ?_⟩
      rw [Finset.card_erase_of_mem hxA, hAk]
    · intro A₁ h₁ A₂ h₂ heq
      have hx₁ : x ∈ A₁ := (Finset.mem_filter.mp h₁).right
      have hx₂ : x ∈ A₂ := (Finset.mem_filter.mp h₂).right
      rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, heq]
    · intro B hB
      obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
      have hnx : x ∉ B := fun hx => (Finset.mem_erase.mp (hBsub hx)).left rfl
      refine ⟨insert x B, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self x B⟩,
        Finset.erase_insert hnx⟩
      rw [Finset.card_insert_of_notMem hnx, hBcard]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, Fintype.card_fin]

/-- Inductive upper bound for the Frankl–Tokushige / Hilton–Milner cross-intersecting sum
theorem. -/
private lemma cross_intersecting_hilton_milner_bound :
    ∀ s : ℕ, ∀ n k : ℕ, n + k ≤ s → 1 ≤ k → 2 * k ≤ n →
      ∀ {ℰ₀ ℰ₁ : Finset (Finset (Fin n))},
        ℰ₀ ⊆ univ.powersetCard k → ℰ₁ ⊆ univ.powersetCard k →
        ℰ₀.Nonempty → ℰ₁.Nonempty →
        (∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty) →
        ℰ₀.card + ℰ₁.card ≤ n.choose k - (n - k).choose k + 1 := by
  intro s
  induction s with
  | zero =>
    intro n k hs hk'
    omega
  | succ s ih =>
    intro n k hs hk' hn' ℰ₀ ℰ₁ hu0 hu1 hne0 hne1 hcross
    -- Base `k = 1`: cross-intersecting singletons force `ℰ₀ = ℰ₁ = {{x}}`.
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨A, hA⟩ := hne0
      have hA1 : A.card = 1 := (Finset.mem_powersetCard.mp (hu0 hA)).right
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
      have h1_sub : ℰ₁ ⊆ {{x}} := fun B hB => by
        have hB1 : B.card = 1 := (Finset.mem_powersetCard.mp (hu1 hB)).right
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hB1
        obtain ⟨z, hz⟩ := hcross {x} hA {y} hB
        have hz' := Finset.mem_inter.mp hz
        rw [Finset.mem_singleton.mp hz'.left] at hz'
        rw [Finset.mem_singleton, Finset.mem_singleton.mp hz'.right]
      obtain ⟨B, hB⟩ := hne1
      have hBx : B = {x} := Finset.mem_singleton.mp (h1_sub hB)
      have h0_sub : ℰ₀ ⊆ {{x}} := fun A' hA' => by
        have hA1' : A'.card = 1 := (Finset.mem_powersetCard.mp (hu0 hA')).right
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hA1'
        obtain ⟨z, hz⟩ := hcross {y} hA' B hB
        rw [hBx] at hz
        have hz' := Finset.mem_inter.mp hz
        rw [Finset.mem_singleton.mp hz'.right] at hz'
        rw [Finset.mem_singleton, Finset.mem_singleton.mp hz'.left]
      have hc0 : ℰ₀.card ≤ 1 := by finset_card
      have hc1 : ℰ₁.card ≤ 1 := by finset_card
      rw [Nat.choose_one_right, Nat.choose_one_right]
      omega
    · -- Base `n = 2 * k`: complement pairing gives `ℰ₀.card + ℰ₁.card ≤ (2 * k).choose k`.
      by_cases hn2k : n = 2 * k
      · subst hn2k
        let complImg := ℰ₁.image fun B : Finset (Fin (2 * k)) => univ \ B
        have hdisj : Disjoint ℰ₀ complImg := by
          refine Finset.disjoint_left.mpr fun A hA hAc => ?_
          obtain ⟨B, hB, hEq⟩ := Finset.mem_image.mp hAc
          obtain ⟨x, hx⟩ := hcross A hA B hB
          have hx' := Finset.mem_inter.mp hx
          rw [← hEq] at hx'
          exact (Finset.mem_sdiff.mp hx'.left).right hx'.right
        have hsub : ℰ₀ ∪ complImg ⊆ univ.powersetCard k := by
          refine Finset.union_subset hu0 fun A hA => ?_
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
          have hBk : B.card = k := (Finset.mem_powersetCard.mp (hu1 hB)).right
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hBk]
          omega
        have hcompl_card : complImg.card = ℰ₁.card :=
          Finset.card_image_of_injective _ fun B₁ B₂ h => by
            ext x
            have hx := Finset.ext_iff.mp h x
            simpa [not_iff_not] using hx
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hcompl_card, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin] at hle
        have hsubk : 2 * k - k = k := by omega
        rw [hsubk, Nat.choose_self]
        have hpos : 1 ≤ (2 * k).choose k := Nat.choose_pos (by omega)
        omega
      · -- Inductive step: `k ≥ 2` and `n = m + 1` with `2 * k ≤ m`.
        have hk2 : 2 ≤ k := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm2k : 2 * k ≤ m := by omega
        -- Shift `(ℰ₀, ℰ₁)` simultaneously until both families are fully left-shifted.
        obtain ⟨𝒢₀, 𝒢₁, hc0, hc1, gu0, gu1, gcross, gsh0, gsh1⟩ :=
          exists_shifted_pair hu0 hu1 hcross
        rw [← hc0, ← hc1]
        have gne0 : 𝒢₀.Nonempty := Finset.card_pos.mp (hc0.symm ▸ Finset.card_pos.mpr hne0)
        have gne1 : 𝒢₁.Nonempty := Finset.card_pos.mp (hc1.symm ▸ Finset.card_pos.mpr hne1)
        let I₀ : Finset (Fin (m + 1)) := univ.filter fun x => x.val < k
        have hI₀_0 : I₀ ∈ 𝒢₀ := by
          obtain ⟨A, hA⟩ := gne0
          exact initInterval_mem_of_shifted (by omega) gsh0 hA
            (Finset.mem_powersetCard.mp (gu0 hA)).right
        have hI₀_1 : I₀ ∈ 𝒢₁ := by
          obtain ⟨B, hB⟩ := gne1
          exact initInterval_mem_of_shifted (by omega) gsh1 hB
            (Finset.mem_powersetCard.mp (gu1 hB)).right
        have hlast_not : Fin.last m ∉ I₀ := by
          simp only [I₀, Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and]
          omega
        let ℰ0_0 := splitZero 𝒢₀
        let ℰ1_0 := splitZero 𝒢₁
        let ℰ0_1 := splitOne 𝒢₀
        let ℰ1_1 := splitOne 𝒢₁
        have hne00 : ℰ0_0.Nonempty :=
          ⟨_, Finset.mem_image.mpr ⟨I₀, Finset.mem_filter.mpr ⟨hI₀_0, hlast_not⟩, rfl⟩⟩
        have hne10 : ℰ1_0.Nonempty :=
          ⟨_, Finset.mem_image.mpr ⟨I₀, Finset.mem_filter.mpr ⟨hI₀_1, hlast_not⟩, rfl⟩⟩
        have hcross0 : ∀ E ∈ ℰ0_0, ∀ F ∈ ℰ1_0, (E ∩ F).Nonempty := fun E hE F hF => by
          obtain ⟨x, hx⟩ := gcross _ (mem_splitZero_iff.mp hE) _ (mem_splitZero_iff.mp hF)
          have hx' := Finset.mem_inter.mp hx
          refine Fin.lastCases (fun h => by simp [Fin.castSucc_ne_last] at h)
            (fun i h => ⟨i, Finset.mem_inter.mpr ⟨by simpa using h.left, by simpa using h.right⟩⟩)
            x hx'
        have hIH0 : ℰ0_0.card + ℰ1_0.card ≤ m.choose k - (m - k).choose k + 1 :=
          ih m k (by omega) hk' hm2k (splitZero_subset_powersetCard gu0)
            (splitZero_subset_powersetCard gu1) hne00 hne10 hcross0
        have hcross1 : ∀ E ∈ ℰ0_1, ∀ F ∈ ℰ1_1, (E ∩ F).Nonempty :=
          splitOne_cross_of_shifted hk2 (by omega) gu0 gu1 gcross gsh0
        -- Bound the upper sections
        -- `ℰ0_1.card + ℰ1_1.card ≤ m.choose (k - 1) - (m - k).choose (k - 1)`.
        have hIH1 : ℰ0_1.card + ℰ1_1.card ≤ m.choose (k - 1) - (m - k).choose (k - 1) := by
          let I₀' : Finset (Fin m) := univ.filter fun x => x.val < k
          have hI₀'_card : I₀'.card = k := by
            simpa only [Nat.zero_le, true_and, Nat.sub_zero] using
              card_filter_fin_val_Ico (n := m) (a := 0) (b := k) (by omega)
          have hsingle_bound : ∀ {𝒢 : Finset (Finset (Fin (m + 1)))},
              𝒢 ⊆ univ.powersetCard k → (∀ A ∈ 𝒢, (A ∩ I₀).Nonempty) →
              (splitOne 𝒢).card ≤ m.choose (k - 1) - (m - k).choose (k - 1) := by
            intro 𝒢 hGu hG_hit
            have hsub : splitOne 𝒢 ⊆
                (univ.powersetCard (k - 1)).filter fun E => (E ∩ I₀').Nonempty := by
              intro E hE
              refine Finset.mem_filter.mpr ⟨splitOne_subset_powersetCard hk' hGu hE, ?_⟩
              obtain ⟨x, hx⟩ := hG_hit _ (mem_splitOne_iff.mp hE)
              have hx' := Finset.mem_inter.mp hx
              refine Fin.lastCases (fun h => absurd h.right hlast_not) (fun i h => ?_) x hx'
              have hiE : i ∈ E := by simpa [Fin.castSucc_ne_last] using h.left
              have hiI : i ∈ I₀' := Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, (Finset.mem_filter.mp h.right).right⟩
              exact ⟨i, Finset.mem_inter.mpr ⟨hiE, hiI⟩⟩
            have hc := (Finset.card_le_card hsub).trans_eq
              (card_powersetCard_inter_nonempty (Finset.subset_univ I₀'))
            rwa [Finset.card_univ, Fintype.card_fin, hI₀'_card] at hc
          by_cases h1e : ℰ1_1 = ∅
          · rw [h1e, Finset.card_empty, add_zero]
            exact hsingle_bound gu0 fun A hA => gcross A hA I₀ hI₀_1
          · by_cases h0e : ℰ0_1 = ∅
            · rw [h0e, Finset.card_empty, zero_add]
              exact hsingle_bound gu1 fun B hB => by
                rw [Finset.inter_comm]
                exact gcross I₀ hI₀_0 B hB
            · have hIH1' := ih m (k - 1) (by omega) (by omega) (by omega)
                (splitOne_subset_powersetCard hk' gu0) (splitOne_subset_powersetCard hk' gu1)
                (Finset.ne_empty_iff_nonempty.mp h0e) (Finset.ne_empty_iff_nonempty.mp h1e)
                hcross1
              have hpascal : (m - (k - 1)).choose (k - 1) =
                  (m - k).choose (k - 2) + (m - k).choose (k - 1) := by
                simpa only [show m - (k - 1) - 1 = m - k by omega,
                  show k - 1 - 1 = k - 2 by omega] using
                  choose_pascal_pred (a := m - (k - 1)) (b := k - 1) (by omega) (by omega)
              have hpos : 1 ≤ (m - k).choose (k - 2) := Nat.choose_pos (by omega)
              have hle_m : (m - k).choose (k - 1) + (m - k).choose (k - 2) ≤ m.choose (k - 1) :=
                (Nat.add_comm _ _).trans hpascal.symm ▸ Nat.choose_le_choose _ (by omega)
              rw [hpascal] at hIH1'
              dsimp only [ℰ0_1, ℰ1_1]
              omega
        have htot : 𝒢₀.card + 𝒢₁.card = (ℰ0_0.card + ℰ1_0.card) + (ℰ0_1.card + ℰ1_1.card) := by
          have h0 := card_splitZero_add_splitOne 𝒢₀
          have h1 := card_splitZero_add_splitOne 𝒢₁
          dsimp only [ℰ0_0, ℰ1_0, ℰ0_1, ℰ1_1]
          omega
        have hP1 : (m + 1).choose k = m.choose (k - 1) + m.choose k := by
          simpa only [Nat.add_sub_cancel] using
            choose_pascal_pred (a := m + 1) (b := k) (by omega) (by omega)
        have hP2 : (m + 1 - k).choose k = (m - k).choose (k - 1) + (m - k).choose k := by
          simpa only [show m + 1 - k - 1 = m - k by omega] using
            choose_pascal_pred (a := m + 1 - k) (b := k) (by omega) (by omega)
        have hleA : (m - k).choose k ≤ m.choose k := Nat.choose_le_choose _ (by omega)
        have hleB : (m - k).choose (k - 1) ≤ m.choose (k - 1) := Nat.choose_le_choose _ (by omega)
        omega

/-- **Frankl–Tokushige / Hilton–Milner Cross-Intersecting Sum Bound:** for `1 ≤ k` and `2 * k ≤ n`,
any two nonempty cross-intersecting `k`-uniform families on `Fin n` satisfy
`ℰ₀.card + ℰ₁.card ≤ n.choose k - (n - k).choose k + 1`, and this bound is attained. -/
theorem cross_intersecting_hilton_milner {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (∀ {ℰ₀ ℰ₁ : Finset (Finset (Fin n))},
      ℰ₀ ⊆ univ.powersetCard k → ℰ₁ ⊆ univ.powersetCard k →
      ℰ₀.Nonempty → ℰ₁.Nonempty →
      (∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty) →
      ℰ₀.card + ℰ₁.card ≤ n.choose k - (n - k).choose k + 1) ∧
    (∃ ℰ₀ ℰ₁ : Finset (Finset (Fin n)),
      ℰ₀ ⊆ univ.powersetCard k ∧ ℰ₁ ⊆ univ.powersetCard k ∧
      ℰ₀.Nonempty ∧ ℰ₁.Nonempty ∧
      (∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty) ∧
      ℰ₀.card + ℰ₁.card = n.choose k - (n - k).choose k + 1) := by
  refine ⟨fun hu0 hu1 hne0 hne1 hcross =>
    cross_intersecting_hilton_milner_bound (n + k) n k le_rfl hk hn hu0 hu1 hne0 hne1 hcross, ?_⟩
  -- Attainment witness: `ℰ₀ = {I₀}`, `ℰ₁ = {B ∈ powersetCard k | (B ∩ I₀).Nonempty}`.
  let I₀ : Finset (Fin n) := univ.filter fun x => x.val < k
  have hI₀_card : I₀.card = k := by
    simpa only [Nat.zero_le, true_and, Nat.sub_zero] using
      card_filter_fin_val_Ico (n := n) (a := 0) (b := k) (by omega)
  let ℰ₀ : Finset (Finset (Fin n)) := {I₀}
  let ℰ₁ : Finset (Finset (Fin n)) := (univ.powersetCard k).filter fun B => (B ∩ I₀).Nonempty
  refine ⟨ℰ₀, ℰ₁, ?_, Finset.filter_subset _ _, Finset.singleton_nonempty I₀, ?_, ?_, ?_⟩
  · intro A hA
    rw [Finset.mem_singleton.mp hA]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀_card⟩
  · refine ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀_card⟩,
      ?_⟩⟩
    rw [Finset.inter_self]
    exact Finset.card_pos.mp (by omega)
  · intro A hA B hB
    rw [Finset.mem_singleton.mp hA, Finset.inter_comm]
    exact (Finset.mem_filter.mp hB).right
  · rw [Finset.card_singleton, card_powersetCard_inter_nonempty (Finset.subset_univ I₀),
      Finset.card_univ, Fintype.card_fin, hI₀_card, add_comm]

end CrossIntersecting

section HiltonMilnerHelpers

private lemma exists_mem_zero_inter_B₀_avoiding {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {x : Fin n} (hx1 : 1 ≤ x.val) (hxk : x.val ≤ k) :
    ∃ A : Finset (Fin n), A.card = k ∧ (⟨0, by omega⟩ : Fin n) ∈ A ∧
      (∃ y ∈ A, 1 ≤ y.val ∧ y.val ≤ k) ∧ x ∉ A := by
  let z0 : Fin n := ⟨0, by omega⟩
  let y : Fin n := if x.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  let tail : Finset (Fin n) := univ.filter fun z => k + 1 ≤ z.val ∧ z.val ≤ 2 * k - 2
  have htail_card : tail.card = k - 2 := by
    simpa only [Nat.lt_succ_iff, show 2 * k - 2 + 1 - (k + 1) = k - 2 by omega] using
      card_filter_fin_val_Ico (n := n) (a := k + 1) (b := 2 * k - 2 + 1) (by omega)
  have hy_val : 1 ≤ y.val ∧ y.val ≤ k := by
    dsimp only [y]
    split_ifs <;> dsimp <;> omega
  have hy_ne_x : y ≠ x := by
    dsimp only [y]
    split_ifs <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega
  have h0_ne_y : z0 ≠ y := fun h => by
    have hv := congrArg Fin.val h
    dsimp [z0] at hv
    omega
  have h0_not_t : z0 ∉ tail := by
    simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, z0]
    omega
  have hy_not_t : y ∉ tail := by
    simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  refine ⟨insert z0 (insert y tail), ?_, Finset.mem_insert_self z0 _,
    ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self y _), hy_val⟩, ?_⟩
  · finset_card [htail_card]
  · simp only [Finset.mem_insert, not_or, tail, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, hy_ne_x.symm, by omega⟩
    have hv := congrArg Fin.val h
    dsimp [z0] at hv
    omega

/-- Fully left-shifted non-trivial `2`-uniform `1`-intersecting families have size at most `3`. -/
private lemma hiltonMilner_shifted_k2_bound {n : ℕ} (hn : 5 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hu : ℱ ⊆ univ.powersetCard 2) (hi : IsTIntersecting 1 ℱ)
    (hsh : ∀ i j : Fin n, i < j → ∀ A ∈ ℱ, shiftSet i j A ∈ ℱ)
    (hB₀_mem : (univ.filter fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ 2) ∈ ℱ) :
    ℱ.card ≤ (n - 1).choose 1 - (n - 2 - 1).choose 1 + 1 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  have hB₀_eq : (univ.filter fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ 2) = {z1, z2} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, Fin.ext_iff, z1, z2]
    omega
  rw [hB₀_eq] at hB₀_mem
  have hall_le2 : ∀ A ∈ ℱ, ∀ x ∈ A, x.val ≤ 2 := by
    intro A hA x hx
    by_contra hgt
    have hA2 : A.card = 2 := (Finset.mem_powersetCard.mp (hu hA)).right
    have hpos : 0 < (A ∩ {z1, z2}).card :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (hi A hA {z1, z2} hB₀_mem)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    obtain ⟨hyA, hy12⟩ := Finset.mem_inter.mp hy
    have hy12' : y.val = 1 ∨ y.val = 2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z1, z2] using hy12
    have hy_ne_x : y ≠ x := fun h => by
      subst h
      omega
    have hA_eq : A = {y, x} := (Finset.eq_of_subset_of_card_le
      (fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hyA
        · rw [Finset.mem_singleton.mp ht']
          exact hx)
      (by rw [Finset.card_pair hy_ne_x, hA2])).symm
    have h0_notA : z0 ∉ A := by
      rw [hA_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z0, not_or]
      omega
    have hz0_lt : z0 < y := by
      simp only [Fin.lt_def, z0]
      omega
    have hshift_mem : shiftSet z0 y A ∈ ℱ := hsh z0 y hz0_lt A hA
    have hshift_eq : shiftSet z0 y A = {z0, x} := by
      dsimp only [shiftSet]
      rw [ite_eq_left ⟨hyA, h0_notA⟩, hA_eq,
        Finset.erase_insert (Finset.notMem_singleton.mpr hy_ne_x)]
    rw [hshift_eq] at hshift_mem
    have hinter0 := hi {z0, x} hshift_mem {z1, z2} hB₀_mem
    have hdisj : ({z0, x} : Finset (Fin n)) ∩ {z1, z2} = ∅ := by
      ext t
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.notMem_empty, iff_false, not_and, not_or, Fin.ext_iff, z0, z1, z2]
      omega
    rw [hdisj, Finset.card_empty] at hinter0
    omega
  have hsub3 : ℱ ⊆ ({z0, z1, z2} : Finset (Fin n)).powersetCard 2 := fun A hA =>
    Finset.mem_powersetCard.mpr ⟨fun x hx => by
      have hle := hall_le2 A hA x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z0, z1, z2]
      omega,
      (Finset.mem_powersetCard.mp (hu hA)).right⟩
  have hc3 : ℱ.card ≤ 3 := (Finset.card_le_card hsub3).trans <| by
    rw [Finset.card_powersetCard]
    exact (Nat.choose_le_choose 2 Finset.card_le_three).trans_eq (by decide)
  rw [Nat.choose_one_right, Nat.choose_one_right]
  omega

/-- Hilton–Milner Case A: when shifting `(i, j)` turns a non-trivial `1`-intersecting family into a
star, every member meets `{i, j}` and deleting `{i, j}` reduces to
`cross_intersecting_hilton_milner` on `Fin (n - 2)`. -/
private lemma hiltonMilner_trivial_shift_bound {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {i j : Fin n} (hij : i < j) {ℱ : Finset (Finset (Fin n))}
    (hu : ℱ ⊆ univ.powersetCard k) (hi : IsTIntersecting 1 ℱ)
    (hnt : ∀ x : Fin n, ∃ A ∈ ℱ, x ∉ A)
    {z : Fin n} (hz : ∀ A ∈ shiftFam i j ℱ, z ∈ A) :
    ℱ.card ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  -- Phase 1: Deduce `z = i` and every `A ∈ ℱ` contains `i` or `j`.
  have hzi : z = i := by
    by_contra hne_zi
    obtain ⟨A, hA, hzA⟩ := hnt z
    have hmem : (if shiftSet i j A ∈ ℱ then A else shiftSet i j A) ∈ shiftFam i j ℱ :=
      Finset.mem_image.mpr ⟨A, hA, rfl⟩
    have hz_in := hz _ hmem
    split_ifs at hz_in with hs
    · exact hzA hz_in
    · dsimp only [shiftSet] at hz_in
      split_ifs at hz_in with hc
      · rcases Finset.mem_insert.mp hz_in with rfl | hz'
        · exact hne_zi rfl
        · exact hzA (Finset.mem_of_mem_erase hz')
      · exact hzA hz_in
  subst z
  have hij_cover : ∀ A ∈ ℱ, i ∈ A ∨ j ∈ A := by
    intro A hA
    have hmem : (if shiftSet i j A ∈ ℱ then A else shiftSet i j A) ∈ shiftFam i j ℱ :=
      Finset.mem_image.mpr ⟨A, hA, rfl⟩
    have hi_in := hz _ hmem
    split_ifs at hi_in with hs
    · exact Or.inl hi_in
    · by_cases hiA : i ∈ A
      · exact Or.inl hiA
      · by_cases hjA : j ∈ A
        · exact Or.inr hjA
        · simp [shiftSet, hjA, hiA] at hi_in
  -- Phase 2: Partition `ℱ` by membership of `{i, j}` and pack onto `Fin (n - 2)`.
  let ℱ_ij := ℱ.filter fun A => i ∈ A ∧ j ∈ A
  let ℱ_i := ℱ.filter fun A => i ∈ A ∧ j ∉ A
  let ℱ_j := ℱ.filter fun A => j ∈ A ∧ i ∉ A
  have hpart_card : ℱ.card = ℱ_ij.card + ℱ_i.card + ℱ_j.card := by
    have h1 := (Finset.card_filter_add_card_filter_not (s := ℱ) (p := fun A => i ∈ A)).symm
    have h2 := (Finset.card_filter_add_card_filter_not
      (s := ℱ.filter fun A => i ∈ A) (p := fun A => j ∈ A)).symm
    have heq_ij : (ℱ.filter fun A => i ∈ A).filter (fun A => j ∈ A) = ℱ_ij := by
      ext A
      simp only [ℱ_ij, Finset.mem_filter, and_assoc]
    have heq_i : (ℱ.filter fun A => i ∈ A).filter (fun A => j ∉ A) = ℱ_i := by
      ext A
      simp only [ℱ_i, Finset.mem_filter, and_assoc]
    have heq_j : ℱ.filter (fun A => i ∉ A) = ℱ_j := by
      ext A
      simp only [ℱ_j, Finset.mem_filter]
      exact ⟨fun ⟨hA, hni⟩ => ⟨hA, (hij_cover A hA).resolve_left hni, hni⟩,
        fun ⟨hA, _, hni⟩ => ⟨hA, hni⟩⟩
    rw [h1, h2, heq_ij, heq_i, heq_j]
  let R := (univ.erase i).erase j
  have hR_card : R.card = n - 2 := by
    have hne : i ≠ j := ne_of_lt hij
    dsimp only [R]
    finset_card
  let eR : {x : Fin n // x ∈ R} ≃ Fin (n - 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])
  let pack (S : Finset (Fin n)) : Finset (Fin (n - 2)) :=
    (S.subtype (· ∈ R)).map eR.toEmbedding
  have hpack_card : ∀ S : Finset (Fin n), S ⊆ R → (pack S).card = S.card := fun S hS => by
    rw [Finset.card_map, Finset.card_subtype, Finset.filter_eq_self.mpr hS]
  have hpack_inj : ∀ S₁ S₂ : Finset (Fin n), S₁ ⊆ R → S₂ ⊆ R →
      pack S₁ = pack S₂ → S₁ = S₂ := fun S₁ S₂ h1 h2 heq => by
    have heq' := Finset.map_injective eR.toEmbedding heq
    ext x
    by_cases hxR : x ∈ R
    · simpa only [Finset.mem_subtype, hxR] using Finset.ext_iff.mp heq' ⟨x, hxR⟩
    · simp only [show x ∉ S₁ from fun h => hxR (h1 h), show x ∉ S₂ from fun h => hxR (h2 h)]
  have hpack_erase : ∀ (p q : Fin n), (p = i ∧ q = j ∨ p = j ∧ q = i) →
      ((ℱ.filter fun A => p ∈ A ∧ q ∉ A).image fun A => pack (A.erase p)).card =
        (ℱ.filter fun A => p ∈ A ∧ q ∉ A).card ∧
      ((ℱ.filter fun A => p ∈ A ∧ q ∉ A).image fun A => pack (A.erase p)) ⊆
        univ.powersetCard (k - 1) ∧
      ((ℱ.filter fun A => p ∈ A ∧ q ∉ A).image fun A => pack (A.erase p)).Nonempty := by
    intro p q hpq
    set 𝒢 := ℱ.filter fun A => p ∈ A ∧ q ∉ A
    have hsub_R : ∀ A ∈ 𝒢, A.erase p ⊆ R := fun A hA x hx => by
      have hqA : q ∉ A := (Finset.mem_filter.mp hA).right.right
      have hxp : x ≠ p := Finset.ne_of_mem_erase hx
      have hxq : x ≠ q := fun h => hqA (h ▸ Finset.mem_of_mem_erase hx)
      have hne : x ≠ i ∧ x ≠ j := by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩
      exact Finset.mem_erase.mpr
        ⟨hne.right, Finset.mem_erase.mpr ⟨hne.left, Finset.mem_univ _⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.card_image_of_injOn fun A₁ h1 A₂ h2 heq => ?_
      have hE := hpack_inj _ _ (hsub_R A₁ h1) (hsub_R A₂ h2) heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp h1).right.left,
        ← Finset.insert_erase (Finset.mem_filter.mp h2).right.left, hE]
    · intro E hE
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨hAℱ, hpA, _⟩ := Finset.mem_filter.mp hA
      have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hAℱ)).right
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [hpack_card _ (hsub_R A hA), Finset.card_erase_of_mem hpA, hAk]
    · obtain ⟨A, hA, hqA⟩ := hnt q
      have hpA : p ∈ A := by
        rcases hij_cover A hA with hiA | hjA <;>
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | exact hiA | exact hjA | exact absurd hiA hqA | exact absurd hjA hqA
      exact ⟨pack (A.erase p), Finset.mem_image.mpr
        ⟨A, Finset.mem_filter.mpr ⟨hA, hpA, hqA⟩, rfl⟩⟩
  -- Phase 3: Bound `ℱ_i.card + ℱ_j.card` by cross-intersecting Hilton–Milner and combine via
  -- Pascal.
  let ℰ₀ := ℱ_i.image fun A => pack (A.erase i)
  let ℰ₁ := ℱ_j.image fun A => pack (A.erase j)
  obtain ⟨hℰ₀_card, hℰ₀_unif, hℰ₀_ne⟩ := hpack_erase i j (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hℰ₁_card, hℰ₁_unif, hℰ₁_ne⟩ := hpack_erase j i (Or.inr ⟨rfl, rfl⟩)
  have hℰ_cross : ∀ E ∈ ℰ₀, ∀ F ∈ ℰ₁, (E ∩ F).Nonempty := by
    intro E hE F hF
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (A ∩ B).card by
      have h := hi A (Finset.mem_filter.mp hA).left B (Finset.mem_filter.mp hB).left
      omega)
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    have hxi : x ≠ i := fun h => (Finset.mem_filter.mp hB).right.right (h ▸ hxB)
    have hxj : x ≠ j := fun h => (Finset.mem_filter.mp hA).right.right (h ▸ hxA)
    have hxR : x ∈ R := Finset.mem_erase.mpr
      ⟨hxj, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
    refine ⟨eR ⟨x, hxR⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_map.mpr
        ⟨⟨x, hxR⟩, Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hxi, hxA⟩), rfl⟩
    · exact Finset.mem_map.mpr
        ⟨⟨x, hxR⟩, Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hxj, hxB⟩), rfl⟩
  have hcross_le := (cross_intersecting_hilton_milner (n := n - 2) (k := k - 1)
    (by omega) (by omega)).left hℰ₀_unif hℰ₁_unif hℰ₀_ne hℰ₁_ne hℰ_cross
  rw [hℰ₀_card, hℰ₁_card] at hcross_le
  have hℱ_ij_le : ℱ_ij.card ≤ (n - 2).choose (k - 2) := by
    have hbij : ℱ_ij.card ≤ (R.powersetCard (k - 2)).card := by
      refine Finset.card_le_card_of_injOn (fun A => (A.erase i).erase j) ?_ ?_
      · intro A hA
        obtain ⟨hAℱ, hiA, hjA⟩ := Finset.mem_filter.mp hA
        have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hAℱ)).right
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_erase.mpr
          ⟨Finset.ne_of_mem_erase hx, Finset.mem_erase.mpr
            ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx), Finset.mem_univ x⟩⟩,
          ?_⟩
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, hjA⟩),
          Finset.card_erase_of_mem hiA, hAk]
        omega
      · intro A₁ h1 A₂ h2 heq
        dsimp only at heq
        obtain ⟨_, hi1, hj1⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, hi2, hj2⟩ := Finset.mem_filter.mp h2
        have he1 : A₁.erase i = A₂.erase i := by
          rw [← Finset.insert_erase (Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, hj1⟩),
            ← Finset.insert_erase (Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, hj2⟩), heq]
        rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, he1]
    rwa [Finset.card_powersetCard, hR_card] at hbij
  have hP : (n - 1).choose (k - 1) = (n - 2).choose (k - 2) + (n - 2).choose (k - 1) := by
    simpa only [show n - 1 - 1 = n - 2 by omega, show k - 1 - 1 = k - 2 by omega] using
      choose_pascal_pred (a := n - 1) (b := k - 1) (by omega) (by omega)
  have hsub_nk : n - 2 - (k - 1) = n - k - 1 := by omega
  rw [hsub_nk] at hcross_le
  have hle_c : (n - k - 1).choose (k - 1) ≤ (n - 2).choose (k - 1) :=
    Nat.choose_le_choose _ (by omega)
  dsimp only [ℱ_i, ℱ_j] at hpart_card
  omega

/-- When `ℱ` is left-shifted, `1`-intersecting, contains `B₀ = {1, …, k}`, and `splitOne ℱ` lies
in a star, `splitOne ℱ` has size at most `(m - 1).choose (k - 2) - (m - k - 1).choose (k - 2)`. -/
private lemma hiltonMilner_star_splitOne_bound {m k : ℕ} (hk : 3 ≤ k) (hm : 2 * k ≤ m)
    {ℱ : Finset (Finset (Fin (m + 1)))} (hu : ℱ ⊆ univ.powersetCard k) (hi : IsTIntersecting 1 ℱ)
    (hsh : ∀ i j : Fin (m + 1), i < j → ∀ A ∈ ℱ, shiftSet i j A ∈ ℱ)
    (hB₀_mem : (univ.filter fun x : Fin (m + 1) => 1 ≤ x.val ∧ x.val ≤ k) ∈ ℱ)
    {z : Fin m} (hz : ∀ E ∈ splitOne ℱ, z ∈ E) :
    (splitOne ℱ).card ≤ (m - 1).choose (k - 2) - (m - k - 1).choose (k - 2) := by
  let z0m : Fin m := ⟨0, by omega⟩
  let B₀ : Finset (Fin (m + 1)) := univ.filter fun x => 1 ≤ x.val ∧ x.val ≤ k
  have hlast_notB₀ : Fin.last m ∉ B₀ := by
    simp only [B₀, Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and]
    omega
  -- By left-shiftedness, `splitOne ℱ` is also contained in the star centered at `0`.
  have h0_all : ∀ E ∈ splitOne ℱ, z0m ∈ E := by
    intro E hE
    by_cases hz0 : z.val = 0
    · exact (Fin.ext hz0 : z = z0m) ▸ hz E hE
    · by_contra h0not
      let A := insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m)))
      have h0_notA : z0m.castSucc ∉ A := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with hlast | hmap
        · exact Fin.castSucc_ne_last z0m hlast
        · obtain ⟨i, hiE, hiEq⟩ := Finset.mem_map.mp hmap
          exact h0not (Fin.castSucc_inj.mp hiEq ▸ hiE)
      have hzA : z.castSucc ∈ A :=
        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨z, hz E hE, rfl⟩)
      have hS_eq : shiftSet z0m.castSucc z.castSucc A =
          insert z0m.castSucc (A.erase z.castSucc) := by
        dsimp only [shiftSet]
        exact ite_eq_left ⟨hzA, h0_notA⟩
      have hlt_z : z0m.castSucc < z.castSucc := by fin_index [z0m]
      have hS_mem : shiftSet z0m.castSucc z.castSucc A ∈ ℱ :=
        hsh z0m.castSucc z.castSucc hlt_z A (mem_splitOne_iff.mp hE)
      have hlast_S : Fin.last m ∈ shiftSet z0m.castSucc z.castSucc A := by
        rw [hS_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨(Fin.castSucc_ne_last z).symm, Finset.mem_insert_self _ _⟩)
      have hres_mem : restrictCastSucc (shiftSet z0m.castSucc z.castSucc A) ∈ splitOne ℱ :=
        Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hS_mem, hlast_S⟩, rfl⟩
      have hz_in := hz _ hres_mem
      rw [restrictCastSucc, Finset.mem_filter, hS_eq, Finset.mem_insert] at hz_in
      rcases hz_in.right with h | h
      · exact hz0 (congrArg Fin.val (Fin.castSucc_inj.mp h))
      · exact Finset.notMem_erase _ _ h
  -- Deleting `0` injects `splitOne ℱ` into `(k - 2)`-subsets of `Fin m \ {0}` meeting `B₀m`.
  let U : Finset (Fin m) := univ.erase z0m
  let B₀m : Finset (Fin m) := univ.filter fun y => 1 ≤ y.val ∧ y.val ≤ k
  have hB₀m_sub : B₀m ⊆ U := fun y hy => Finset.mem_erase.mpr
    ⟨fun h => by
      have hy' := (Finset.mem_filter.mp hy).right
      have hv := congrArg Fin.val h
      dsimp [z0m] at hv
      omega,
     Finset.mem_univ y⟩
  have hB₀m_card : B₀m.card = k := by
    simpa only [Nat.lt_succ_iff, show k + 1 - 1 = k by omega] using
      card_filter_fin_val_Ico (n := m) (a := 1) (b := k + 1) (by omega)
  have hsub_card : (splitOne ℱ).card ≤
      ((U.powersetCard (k - 2)).filter fun T => (T ∩ B₀m).Nonempty).card := by
    refine Finset.card_le_card_of_injOn (fun E => E.erase z0m) ?_ ?_
    · intro E hE
      have hEk : E.card = k - 1 :=
        (Finset.mem_powersetCard.mp
          (splitOne_subset_powersetCard (by omega) hu hE)).right
      have h0E : z0m ∈ E := h0_all E hE
      have hcard_er : (E.erase z0m).card = k - 2 := by
        rw [Finset.card_erase_of_mem h0E, hEk]
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase z0m (Finset.subset_univ E), hcard_er⟩, ?_⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 <
        (insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m))) ∩ B₀).card by
          have h := hi _ (mem_splitOne_iff.mp hE) B₀ hB₀_mem
          omega)
      obtain ⟨hxE, hxB₀⟩ := Finset.mem_inter.mp hx
      obtain ⟨hx1, hxk⟩ := (Finset.mem_filter.mp hxB₀).right
      rcases Finset.mem_insert.mp hxE with rfl | hxmap
      · exact absurd hxB₀ hlast_notB₀
      · obtain ⟨i, hiE, hiEq⟩ := Finset.mem_map.mp hxmap
        have hi_val : i.val = x.val := congrArg Fin.val hiEq
        refine ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => ?_, hiE⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩⟩
        have hv := congrArg Fin.val h
        dsimp [z0m] at hv
        omega
    · intro E₁ h1 E₂ h2 heq
      dsimp only at heq
      rw [← Finset.insert_erase (h0_all E₁ h1), ← Finset.insert_erase (h0_all E₂ h2), heq]
  have hsub_m : m - 1 - k = m - k - 1 := by omega
  rw [card_powersetCard_inter_nonempty hB₀m_sub,
    Finset.card_erase_of_mem (Finset.mem_univ z0m), Finset.card_univ,
    Fintype.card_fin, hB₀m_card, hsub_m] at hsub_card
  exact hsub_card

/-- Inductive Hilton–Milner upper bound for all `2 ≤ k` and `2 * k ≤ n`. -/
private lemma hiltonMilner_bound :
    ∀ s : ℕ, ∀ n k : ℕ, n + k ≤ s → 2 ≤ k → 2 * k ≤ n →
      ∀ (ℱ : Finset (Finset (Fin n))),
        ℱ ⊆ univ.powersetCard k → IsTIntersecting 1 ℱ →
        (∀ x : Fin n, ∃ A ∈ ℱ, x ∉ A) →
        ℱ.card ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  intro s
  induction s with
  | zero =>
    intro n k hs hk'
    omega
  | succ s ih =>
    intro n k hs hk' hn'
    -- At `n = 2 * k`, `(n - k - 1).choose (k - 1) = 1`, so Erdős–Ko–Rado suffices.
    by_cases hn2k : n = 2 * k
    · intro ℱ hu hi _
      subst hn2k
      have hsub : 2 * k - k - 1 = k - 1 := by omega
      rw [hsub, Nat.choose_self]
      have hpos : 1 ≤ (2 * k - 1).choose (k - 1) := Nat.choose_pos (by omega)
      have hekr := erdos_ko_rado_card_le (by omega) le_rfl hu hi
      omega
    · -- `n ≥ 2 * k + 1`: inner induction on `famWeight ℱ`.
      have hn2k1 : 2 * k + 1 ≤ n := by omega
      suffices ∀ w : ℕ, ∀ (ℱ : Finset (Finset (Fin n))), famWeight ℱ ≤ w →
          ℱ ⊆ univ.powersetCard k → IsTIntersecting 1 ℱ →
          (∀ x : Fin n, ∃ A ∈ ℱ, x ∉ A) →
          ℱ.card ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 from
        fun ℱ hu hi hnt => this (famWeight ℱ) ℱ le_rfl hu hi hnt
      intro w
      induction w with
      | zero =>
        intro ℱ hw hu hi hnt
        exfalso
        obtain ⟨A, hA, _⟩ := hnt ⟨0, by omega⟩
        have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hA)).right
        have hsumA : ∑ x ∈ A, x.val = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hA).trans hw)
        have hsub0 : A ⊆ {⟨0, by omega⟩} := fun x hx => Finset.mem_singleton.mpr <| Fin.ext <|
          Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans hsumA.le)
        have hle := (Finset.card_le_card hsub0).trans_eq (Finset.card_singleton _)
        omega
      | succ w ihw =>
        intro ℱ hw hu hi hnt
        by_cases hsh : ∀ i j : Fin n, i < j → ∀ A ∈ ℱ, shiftSet i j A ∈ ℱ
        · -- Case B: `ℱ` is fully left-shifted and non-trivial.
          let z0 : Fin n := ⟨0, by omega⟩
          obtain ⟨A₀, hA₀, hA₀_0⟩ := hnt z0
          have hB₀_mem : (univ.filter fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ k) ∈ ℱ :=
            shifted_interval_one_to_k_mem (by omega) hsh hA₀
              (Finset.mem_powersetCard.mp (hu hA₀)).right hA₀_0
          by_cases hk2 : k = 2
          · subst hk2
            exact hiltonMilner_shifted_k2_bound (by omega) hu hi hsh hB₀_mem
          · -- `k ≥ 3` and `n = m + 1` with `2 * k ≤ m`: split at `Fin.last m`.
            have hk3 : 3 ≤ k := by omega
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            let ℱ0 := splitZero ℱ
            let ℱ1 := splitOne ℱ
            let B₀ : Finset (Fin (m + 1)) := univ.filter fun x => 1 ≤ x.val ∧ x.val ≤ k
            have hlast_notB₀ : Fin.last m ∉ B₀ := by
              simp only [B₀, Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and]
              omega
            let z0m : Fin m := ⟨0, by omega⟩
            have hnt0 : ∀ x : Fin m, ∃ E ∈ ℱ0, x ∉ E := by
              intro x
              by_cases hx : 1 ≤ x.val ∧ x.val ≤ k
              · have hlt_x : z0m.castSucc < x.castSucc := by fin_index [z0m]
                have hsh_mem : shiftSet z0m.castSucc x.castSucc B₀ ∈ ℱ :=
                  hsh z0m.castSucc x.castSucc hlt_x B₀ hB₀_mem
                have hsh_eq : shiftSet z0m.castSucc x.castSucc B₀ =
                    insert z0m.castSucc (B₀.erase x.castSucc) := by
                  dsimp only [shiftSet]
                  exact ite_eq_left ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, by
                    simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and,
                      Fin.val_castSucc, z0m]
                    omega⟩
                have hlast_notS : Fin.last m ∉ shiftSet z0m.castSucc x.castSucc B₀ := by
                  rw [hsh_eq, Finset.mem_insert, not_or]
                  exact ⟨(Fin.castSucc_ne_last z0m).symm,
                    fun h => hlast_notB₀ (Finset.mem_of_mem_erase h)⟩
                refine ⟨_, Finset.mem_image.mpr
                  ⟨_, Finset.mem_filter.mpr ⟨hsh_mem, hlast_notS⟩, rfl⟩, ?_⟩
                rw [restrictCastSucc, Finset.mem_filter, hsh_eq, Finset.mem_insert]
                rintro ⟨_, h1 | h2⟩
                · have hxz := congrArg Fin.val (Fin.castSucc_inj.mp h1)
                  dsimp [z0m] at hxz
                  omega
                · exact Finset.notMem_erase _ _ h2
              · refine ⟨_, Finset.mem_image.mpr
                  ⟨B₀, Finset.mem_filter.mpr ⟨hB₀_mem, hlast_notB₀⟩, rfl⟩, ?_⟩
                simp only [restrictCastSucc, Finset.mem_filter, Finset.mem_univ, true_and, B₀]
                exact hx
            have hIH0 : ℱ0.card ≤ (m - 1).choose (k - 1) - (m - k - 1).choose (k - 1) + 1 :=
              ih m k (by omega) hk' (by omega) ℱ0 (splitZero_subset_powersetCard hu)
                (splitZero_isTIntersecting hi) hnt0
            have hi1 : IsTIntersecting 1 ℱ1 :=
              splitOne_isTIntersecting_of_shifted le_rfl (by omega) (by omega) hu hi hsh
            have hIH1 : ℱ1.card ≤ (m - 1).choose (k - 2) - (m - k - 1).choose (k - 2) := by
              by_cases hnt1 : ∀ x : Fin m, ∃ E ∈ ℱ1, x ∉ E
              · have hbound1 := ih m (k - 1) (by omega) (by omega) (by omega) ℱ1
                  (splitOne_subset_powersetCard (by omega) hu) hi1 hnt1
                have hP : (m - (k - 1) - 1).choose (k - 2) =
                    (m - k - 1).choose (k - 3) + (m - k - 1).choose (k - 2) := by
                  simpa only [show m - (k - 1) - 1 - 1 = m - k - 1 by omega,
                    show k - 2 - 1 = k - 3 by omega] using
                    choose_pascal_pred (a := m - (k - 1) - 1) (b := k - 2) (by omega) (by omega)
                have hpos : 1 ≤ (m - k - 1).choose (k - 3) := Nat.choose_pos (by omega)
                have hle : (m - k - 1).choose (k - 3) + (m - k - 1).choose (k - 2) ≤
                    (m - 1).choose (k - 2) := by
                  rw [← hP]
                  exact Nat.choose_le_choose _ (by omega)
                have hksub : k - 1 - 1 = k - 2 := by omega
                rw [hksub, hP] at hbound1
                omega
              · push Not at hnt1
                obtain ⟨z, hz⟩ := hnt1
                exact hiltonMilner_star_splitOne_bound hk3 (by omega) hu hi hsh hB₀_mem hz
            have htot : ℱ.card = ℱ0.card + ℱ1.card := (card_splitZero_add_splitOne ℱ).symm
            have hP1 : m.choose (k - 1) = (m - 1).choose (k - 2) + (m - 1).choose (k - 1) := by
              simpa only [show k - 1 - 1 = k - 2 by omega] using
                choose_pascal_pred (a := m) (b := k - 1) (by omega) (by omega)
            have hP2 : (m - k).choose (k - 1) =
                (m - k - 1).choose (k - 2) + (m - k - 1).choose (k - 1) := by
              simpa only [show k - 1 - 1 = k - 2 by omega] using
                choose_pascal_pred (a := m - k) (b := k - 1) (by omega) (by omega)
            have hleA : (m - k - 1).choose (k - 1) ≤ (m - 1).choose (k - 1) :=
              Nat.choose_le_choose _ (by omega)
            have hleB : (m - k - 1).choose (k - 2) ≤ (m - 1).choose (k - 2) :=
              Nat.choose_le_choose _ (by omega)
            have hsub1 : m + 1 - 1 = m := by omega
            have hsub2 : m + 1 - k - 1 = m - k := by omega
            rw [hsub1, hsub2]
            omega
        · -- Not fully shifted: pick `i < j` with `shiftFam i j ℱ ≠ ℱ`.
          push Not at hsh
          obtain ⟨i, j, hij, A₀, hA₀, hnot⟩ := hsh
          have hne : shiftFam i j ℱ ≠ ℱ := fun heq =>
            hnot (heq ▸ Finset.mem_image.mpr ⟨A₀, hA₀, ite_eq_right hnot⟩)
          have hwt_lt := (famWeight_shiftFam_le hij ℱ).right hne
          have hcard_eq := card_shiftFam (i := i) (j := j) ℱ
          have hu' := shiftFam_subset_powersetCard i j hu
          have hi' := shiftFam_isTIntersecting (ne_of_lt hij) hi
          by_cases hnt' : ∀ x : Fin n, ∃ A ∈ shiftFam i j ℱ, x ∉ A
          · rw [← hcard_eq]
            exact ihw (shiftFam i j ℱ) (by omega) hu' hi' hnt'
          · push Not at hnt'
            obtain ⟨z, hz⟩ := hnt'
            exact hiltonMilner_trivial_shift_bound hk' hn2k1 hij hu hi hnt hz

/-- Sharp non-star `1`-intersecting `k`-uniform family on `Fin (2 * k)` (`2 ≤ k`) attaining the
Erdős–Ko–Rado bound `(2 * k - 1).choose (k - 1)`. -/
private lemma erdos_ko_rado_two_mul_counterexample {k : ℕ} (hk : 2 ≤ k) :
    ∃ ℱ : Finset (Finset (Fin (2 * k))),
      ℱ ⊆ univ.powersetCard k ∧ IsTIntersecting 1 ℱ ∧
      ℱ.card = (2 * k - 1).choose (k - 1) ∧
      ∀ x : Fin (2 * k), ∃ A ∈ ℱ, x ∉ A := by
  let z0 : Fin (2 * k) := ⟨0, by omega⟩
  let B₀ : Finset (Fin (2 * k)) := univ.filter fun x => 1 ≤ x.val ∧ x.val ≤ k
  have hB₀_card : B₀.card = k := by
    simpa only [Nat.lt_succ_iff, show k + 1 - 1 = k by omega] using
      card_filter_fin_val_Ico (n := 2 * k) (a := 1) (b := k + 1) (by omega)
  let B₀c : Finset (Fin (2 * k)) := univ \ B₀
  have hB₀c_card : B₀c.card = k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hB₀_card]
    omega
  have hB₀c_mem : B₀c ∈ starUniformFamily (2 * k) k z0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB₀c_card⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [B₀, z0]⟩⟩
  have hB₀_not_star : B₀ ∉ starUniformFamily (2 * k) k z0 := fun hm => by
    have h0 : z0 ∈ B₀ := (Finset.mem_filter.mp hm).right
    simp [B₀, z0] at h0
  let ℱ : Finset (Finset (Fin (2 * k))) := insert B₀ ((starUniformFamily (2 * k) k z0).erase B₀c)
  have hmeet_B₀ : ∀ {A : Finset (Fin (2 * k))},
      A ∈ (starUniformFamily (2 * k) k z0).erase B₀c → 1 ≤ (B₀ ∩ A).card := by
    intro A hA
    have hne : A ≠ B₀c := Finset.ne_of_mem_erase hA
    have hAk : A.card = k :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hA)).left).right
    by_contra h0
    have hemp : B₀ ∩ A = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub : A ⊆ B₀c := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxB => by
      have hmem : x ∈ B₀ ∩ A := Finset.mem_inter.mpr ⟨hxB, hx⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty x hmem⟩
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hB₀c_card, hAk]))
  refine ⟨ℱ, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB₀_card⟩
    · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hA')).left
  · intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl | hA' <;>
      rcases Finset.mem_insert.mp hB with rfl | hB'
    · rw [Finset.inter_self, hB₀_card]
      omega
    · exact hmeet_B₀ hB'
    · rw [Finset.inter_comm]
      exact hmeet_B₀ hA'
    · have h0A : z0 ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hA')).right
      have h0B : z0 ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB')).right
      exact Finset.card_pos.mpr ⟨z0, Finset.mem_inter.mpr ⟨h0A, h0B⟩⟩
  · have hstar_card := card_starUniformFamily (by omega : 1 ≤ k) z0
    finset_card [hstar_card]
  · intro x
    by_cases hxB₀ : x ∈ B₀
    · obtain ⟨hx1, hxk⟩ := (Finset.mem_filter.mp hxB₀).right
      obtain ⟨A, hAk, h0A, ⟨y, hyA, hy1, hyk⟩, hxA⟩ :=
        exists_mem_zero_inter_B₀_avoiding hk le_rfl hx1 hxk
      have hA_ne_c : A ≠ B₀c := fun h =>
        (Finset.mem_sdiff.mp (h ▸ hyA)).right
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hyk⟩)
      exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hA_ne_c,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAk⟩, h0A⟩⟩),
        hxA⟩
    · exact ⟨B₀, Finset.mem_insert_self B₀ _, hxB₀⟩

end HiltonMilnerHelpers

/-- **Hilton–Milner Theorem (1967) with Sharp Attainment:** for `2 ≤ k` and `2 * k + 1 ≤ n`,
every non-trivial `1`-intersecting `k`-uniform family on `Fin n` has size at most
`(n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 < (n - 1).choose (k - 1)`,
attained by `hiltonMilnerFamily n k`. -/
theorem hilton_milner_card_le_and_attained {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (∀ {ℱ : Finset (Finset (Fin n))},
      ℱ ⊆ univ.powersetCard k → IsTIntersecting 1 ℱ →
      (∀ x : Fin n, ∃ A ∈ ℱ, x ∉ A) →
      ℱ.card ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1) ∧
    (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 < (n - 1).choose (k - 1) ∧
    hiltonMilnerFamily n k ⊆ univ.powersetCard k ∧
    IsTIntersecting 1 (hiltonMilnerFamily n k) ∧
    (∀ x : Fin n, ∃ A ∈ hiltonMilnerFamily n k, x ∉ A) ∧
    (hiltonMilnerFamily n k).card = (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let B₀ : Finset (Fin n) := univ.filter fun x => 1 ≤ x.val ∧ x.val ≤ k
  have hB₀_card : B₀.card = k := by
    simpa only [Nat.lt_succ_iff, show k + 1 - 1 = k by omega] using
      card_filter_fin_val_Ico (n := n) (a := 1) (b := k + 1) (by omega)
  have h0_iff : ∀ {A : Finset (Fin n)}, (A.filter fun x : Fin n => x.val = 0).Nonempty ↔ z0 ∈ A :=
    fun {A} => ⟨fun ⟨x, hx⟩ => (Fin.ext (Finset.mem_filter.mp hx).right : x = z0) ▸
      (Finset.mem_filter.mp hx).left, fun hz => ⟨z0, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩⟩
  refine ⟨fun {ℱ} hu hi hnt => hiltonMilner_bound (n + k) n k le_rfl hk (by omega) ℱ hu hi hnt,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- Strict gap: `1 < (n - k - 1).choose (k - 1)`.
    have hP : (n - k - 1).choose (k - 1) =
        (n - k - 2).choose (k - 2) + (n - k - 2).choose (k - 1) := by
      simpa only [show n - k - 1 - 1 = n - k - 2 by omega, show k - 1 - 1 = k - 2 by omega] using
        choose_pascal_pred (a := n - k - 1) (b := k - 1) (by omega) (by omega)
    have ha_pos : 1 ≤ (n - k - 2).choose (k - 2) := Nat.choose_pos (by omega)
    have hb_pos : 1 ≤ (n - k - 2).choose (k - 1) := Nat.choose_pos (by omega)
    have hle : (n - k - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
      Nat.choose_le_choose _ (by omega)
    omega
  · -- `hiltonMilnerFamily n k ⊆ univ.powersetCard k`.
    intro A hA
    dsimp only [hiltonMilnerFamily] at hA
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB₀_card⟩
    · exact (Finset.mem_filter.mp hA').left
  · -- `IsTIntersecting 1 (hiltonMilnerFamily n k)`.
    intro A hA B hB
    dsimp only [hiltonMilnerFamily] at hA hB
    rcases Finset.mem_insert.mp hA with rfl | hA' <;> rcases Finset.mem_insert.mp hB with rfl | hB'
    · rw [Finset.inter_self, hB₀_card]
      omega
    · refine Finset.card_pos.mpr ?_
      rw [Finset.inter_comm]
      exact (Finset.mem_filter.mp hB').right.right
    · exact Finset.card_pos.mpr (Finset.mem_filter.mp hA').right.right
    · exact Finset.card_pos.mpr ⟨z0, Finset.mem_inter.mpr
        ⟨h0_iff.mp (Finset.mem_filter.mp hA').right.left,
         h0_iff.mp (Finset.mem_filter.mp hB').right.left⟩⟩
  · -- Non-triviality: `∀ x : Fin n, ∃ A ∈ hiltonMilnerFamily n k, x ∉ A`.
    intro x
    by_cases hxB₀ : x ∈ B₀
    · obtain ⟨hx1, hxk⟩ := (Finset.mem_filter.mp hxB₀).right
      obtain ⟨A, hAk, h0A, ⟨y, hyA, hy1, hyk⟩, hxA⟩ :=
        exists_mem_zero_inter_B₀_avoiding hk (by omega) hx1 hxk
      exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAk⟩, h0_iff.mpr h0A,
         ⟨y, Finset.mem_inter.mpr ⟨hyA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hyk⟩⟩⟩⟩),
        hxA⟩
    · exact ⟨B₀, Finset.mem_insert_self B₀ _, hxB₀⟩
  · -- Exact cardinality of `hiltonMilnerFamily n k`.
    dsimp only [hiltonMilnerFamily]
    let rest := (univ.powersetCard k).filter fun A : Finset (Fin n) =>
      (A.filter fun x : Fin n => x.val = 0).Nonempty ∧ (A ∩ B₀).Nonempty
    have hnot : B₀ ∉ rest := fun hm => by
      have h0 := h0_iff.mp (Finset.mem_filter.mp hm).right.left
      have hval := (Finset.mem_filter.mp h0).right
      dsimp [z0] at hval
      omega
    rw [Finset.card_insert_of_notMem hnot]
    let U : Finset (Fin n) := univ.erase z0
    have hB₀_sub : B₀ ⊆ U := fun x hx => Finset.mem_erase.mpr
      ⟨fun h => by
        have hval := (Finset.mem_filter.mp hx).right
        subst h
        dsimp [z0] at hval
        omega,
       Finset.mem_univ x⟩
    have hbij : rest.card =
        ((U.powersetCard (k - 1)).filter fun T => (T ∩ B₀).Nonempty).card := by
      refine Finset.card_nbij' (fun A => A.erase z0) (fun T => insert z0 T) ?_ ?_ ?_ ?_
      · intro A hA
        obtain ⟨hAp, h0ne, hBne⟩ := Finset.mem_filter.mp hA
        have h0A : z0 ∈ A := h0_iff.mp h0ne
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase z0 (Finset.subset_univ A),
           by rw [Finset.card_erase_of_mem h0A, (Finset.mem_powersetCard.mp hAp).right]⟩, ?_⟩
        obtain ⟨x, hx⟩ := hBne
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
        refine ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => ?_, hxA⟩, hxB⟩⟩
        have hval := (Finset.mem_filter.mp hxB).right
        subst h
        dsimp [z0] at hval
        omega
      · intro T hT
        obtain ⟨hTp, hTne⟩ := Finset.mem_filter.mp hT
        obtain ⟨hTU, hTk⟩ := Finset.mem_powersetCard.mp hTp
        have h0T : z0 ∉ T := fun hz => (Finset.mem_erase.mp (hTU hz)).left rfl
        have hcard_ins : (insert z0 T).card = k := by
          rw [Finset.card_insert_of_notMem h0T, hTk]
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_ins⟩,
          h0_iff.mpr (Finset.mem_insert_self z0 T), ?_⟩
        obtain ⟨x, hx⟩ := hTne
        obtain ⟨hxT, hxB⟩ := Finset.mem_inter.mp hx
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hxT, hxB⟩⟩
      · intro A hA
        exact Finset.insert_erase (h0_iff.mp (Finset.mem_filter.mp hA).right.left)
      · intro T hT
        exact Finset.erase_insert fun hz =>
          (Finset.mem_erase.mp
            ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).left).left hz)).left rfl
    have hsub_n : n - 1 - k = n - k - 1 := by omega
    rw [hbij, card_powersetCard_inter_nonempty hB₀_sub,
      Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
      hB₀_card, hsub_n]

/-- **Erdős–Ko–Rado Star Rigidity (`2 * k + 1 ≤ n`) & Sharp `n = 2 * k` Non-Star Counterexample:**
for `1 ≤ k` and `2 * k + 1 ≤ n`, a `1`-intersecting `k`-uniform family achieves
`(n - 1).choose (k - 1)` iff it is a full star `starUniformFamily n k x`; whereas at `n = 2 * k`
(`2 ≤ k`), non-star families attain equality. -/
theorem erdos_ko_rado_eq_iff_isStar_and_two_mul_counterexample :
    (∀ {n k : ℕ}, 1 ≤ k → 2 * k + 1 ≤ n → ∀ {ℱ : Finset (Finset (Fin n))},
      ℱ ⊆ univ.powersetCard k → IsTIntersecting 1 ℱ →
      (ℱ.card = (n - 1).choose (k - 1) ↔ ∃ x : Fin n, ℱ = starUniformFamily n k x)) ∧
    (∀ {k : ℕ}, 2 ≤ k → ∃ ℱ : Finset (Finset (Fin (2 * k))),
      ℱ ⊆ univ.powersetCard k ∧ IsTIntersecting 1 ℱ ∧
      ℱ.card = (2 * k - 1).choose (k - 1) ∧
      ∀ x : Fin (2 * k), ∃ A ∈ ℱ, x ∉ A) := by
  refine ⟨?_, fun hk => erdos_ko_rado_two_mul_counterexample hk⟩
  intro n k hk hn ℱ hu hi
  constructor
  · intro hcard
    by_cases hk1 : k = 1
    · subst hk1
      rw [Nat.sub_self, Nat.choose_zero_right] at hcard
      obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hcard
      have hA1 : A.card = 1 :=
        (Finset.mem_powersetCard.mp (hu (Finset.mem_singleton_self A))).right
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
      refine ⟨x, ?_⟩
      ext B
      rw [Finset.mem_singleton, starUniformFamily, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro rfl
        exact ⟨⟨Finset.subset_univ _, Finset.card_singleton x⟩, Finset.mem_singleton_self x⟩
      · rintro ⟨⟨_, hB1⟩, hxB⟩
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hB1
        rw [Finset.mem_singleton.mp hxB]
    · have hk2 : 2 ≤ k := by omega
      have hHM := hilton_milner_card_le_and_attained hk2 hn
      have hex_x : ∃ x : Fin n, ∀ A ∈ ℱ, x ∈ A := by
        by_contra hnt
        push Not at hnt
        have hle := hHM.left hu hi hnt
        have hlt := hHM.right.left
        omega
      obtain ⟨x, hx⟩ := hex_x
      have hsub : ℱ ⊆ starUniformFamily n k x := fun A hA =>
        Finset.mem_filter.mpr ⟨hu hA, hx A hA⟩
      exact ⟨x, Finset.eq_of_subset_of_card_le hsub (by rw [card_starUniformFamily hk x, hcard])⟩
  · rintro ⟨x, rfl⟩
    exact card_starUniformFamily hk x

end Cslib.Combinatorics.ExtremalSetFamily
