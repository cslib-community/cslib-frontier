/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Tauto

/-!
# Intersecting Set Families and Left-Shifting Engine

Core definitions for `t`-intersecting set families, uniform stars, and layer shadows, together with
the combinatorial left-shifting (compression) operator `shiftFam i j` used in the proofs of the
Hilton–Milner (1967), Frankl–Tokushige cross-intersecting, and Katona (1964) theorems.

## Main definitions

* `Cslib.Combinatorics.ExtremalSetFamily.IsTIntersecting`: every two members of `ℱ` meet in at
  least `t` elements.
* `Cslib.Combinatorics.ExtremalSetFamily.starUniformFamily`: full `k`-uniform star centered at `x`.
* `Cslib.Combinatorics.ExtremalSetFamily.layerShadow`: `ℓ`-shadow of a set family on `Fin n`.
* `Cslib.Combinatorics.ExtremalSetFamily.LeftShifting.shiftSet`, `shiftFam`, `famWeight`:
  elementary coordinate compression and its strictly decreasing potential function.

## Main results

* `Cslib.Combinatorics.ExtremalSetFamily.LeftShifting.exists_shifted_family`: every uniform
  `t`-intersecting family compresses to a fully left-shifted family of the same size without
  increasing any `ℓ`-shadow.
* `Cslib.Combinatorics.ExtremalSetFamily.LeftShifting.exists_shifted_pair`: every cross-intersecting
  pair of uniform families compresses simultaneously to a fully left-shifted cross-intersecting
  pair.
* `Cslib.Combinatorics.ExtremalSetFamily.LeftShifting.initInterval_mem_of_shifted`,
  `shifted_interval_one_to_k_mem`: canonical initial intervals present in left-shifted families.

## Implementation notes

Termination of repeated shifting is proved by induction on the integer coordinate weight
`famWeight ℱ = ∑ A ∈ ℱ, ∑ x ∈ A, x.val`, which drops strictly whenever `shiftFam i j ℱ ≠ ℱ` for
`i < j`. Injectivity of the per-set shifting map is factored once in `shiftFam_injOn` and reused
for both cardinality preservation and weight monotonicity.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.ExtremalSetFamily

open Finset
open scoped BigOperators

universe u

/-- A family `ℱ` of finite sets is `t`-intersecting if every pair of members meets in at least `t`
elements. -/
@[expose] def IsTIntersecting {α : Type u} [DecidableEq α] (t : ℕ)
    (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, t ≤ (A ∩ B).card

/-- The canonical full `k`-uniform star centered at `x : Fin n`. -/
@[expose] def starUniformFamily (n k : ℕ) (x : Fin n) : Finset (Finset (Fin n)) :=
  (univ.powersetCard k).filter (fun A => x ∈ A)

/-- The `ℓ`-shadow of a set family `𝒢` on `Fin n`: all `ℓ`-element subsets of members of `𝒢`. -/
@[expose] def layerShadow {n : ℕ} (ℓ : ℕ) (𝒢 : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  𝒢.biUnion (fun A => A.powersetCard ℓ)

namespace LeftShifting

/-- Elementary `(i, j)`-shift on a single finset: replaces `j` by `i` when `j ∈ A` and `i ∉ A`. -/
@[expose] def shiftSet {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

/-- Elementary `(i, j)`-compression on a set family `ℱ`. -/
@[expose] def shiftFam {n : ℕ} (i j : Fin n) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  ℱ.image fun A => if shiftSet i j A ∈ ℱ then A else shiftSet i j A

/-- Total coordinate weight of a set family on `Fin n`, strictly decreasing under nontrivial left
shifts (`i < j`). -/
@[expose] def famWeight {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ ℱ, ∑ x ∈ A, x.val

/-- Shifting preserves set cardinality. -/
private lemma card_shiftSet {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) :
    (shiftSet i j A).card = A.card := by
  dsimp only [shiftSet]
  split_ifs with h
  · finset_card
  · rfl

/-- Shifting a single set is idempotent. -/
private lemma shiftSet_idemp {n : ℕ} {i j : Fin n} (A : Finset (Fin n)) :
    shiftSet i j (shiftSet i j A) = shiftSet i j A := by
  dsimp only [shiftSet]
  by_cases h1 : j ∈ A ∧ i ∉ A <;> simp [h1]

/-- Injectivity of `shiftSet i j` on sets containing `j` and avoiding `i`. -/
private lemma shiftSet_eq_iff {n : ℕ} {i j : Fin n} {A B : Finset (Fin n)}
    (hjA : j ∈ A) (hiA : i ∉ A) (hjB : j ∈ B) (hiB : i ∉ B) :
    shiftSet i j A = shiftSet i j B → A = B := by
  intro heq
  dsimp only [shiftSet] at heq
  rw [ite_eq_left ⟨hjA, hiA⟩, ite_eq_left ⟨hjB, hiB⟩] at heq
  ext x
  by_cases hxi : x = i
  · subst hxi
    simp [hiA, hiB]
  · by_cases hxj : x = j
    · subst hxj
      simp [hjA, hjB]
    · have h1 := Finset.ext_iff.mp heq x
      simp only [Finset.mem_insert, Finset.mem_erase, hxi, hxj, false_or, ne_eq,
        not_false_eq_true, true_and] at h1
      exact h1

/-- If `shiftSet i j A ∉ ℱ` for `A ∈ ℱ`, then `j ∈ A` and `i ∉ A`. -/
private lemma mem_and_notMem_of_shiftSet_notMem {n : ℕ} {i j : Fin n}
    {ℱ : Finset (Finset (Fin n))} {A : Finset (Fin n)} (hA : A ∈ ℱ) (hs : shiftSet i j A ∉ ℱ) :
    j ∈ A ∧ i ∉ A := by
  by_contra hnot
  have hfix : shiftSet i j A = A := by simp [shiftSet, hnot]
  rw [hfix] at hs
  exact hs hA

/-- The per-set compression map is injective on `ℱ`. -/
private lemma shiftFam_injOn {n : ℕ} (i j : Fin n) (ℱ : Finset (Finset (Fin n))) :
    Set.InjOn (fun A => if shiftSet i j A ∈ ℱ then A else shiftSet i j A) ℱ := by
  intro A hA B hB heq
  dsimp only at heq
  split_ifs at heq with h1 h2 h2
  · exact heq
  · exfalso
    have hAs : shiftSet i j A = A := by
      rw [heq]
      exact shiftSet_idemp B
    apply h2
    rw [← heq, ← hAs]
    exact h1
  · exfalso
    have hBs : shiftSet i j B = B := by
      rw [← heq]
      exact shiftSet_idemp A
    apply h1
    rw [heq, ← hBs]
    exact h2
  · obtain ⟨hjA, hiA⟩ := mem_and_notMem_of_shiftSet_notMem hA h1
    obtain ⟨hjB, hiB⟩ := mem_and_notMem_of_shiftSet_notMem hB h2
    exact shiftSet_eq_iff hjA hiA hjB hiB heq

/-- Left-shifting preserves family cardinality. -/
lemma card_shiftFam {n : ℕ} {i j : Fin n} (ℱ : Finset (Finset (Fin n))) :
    (shiftFam i j ℱ).card = ℱ.card :=
  Finset.card_image_of_injOn (shiftFam_injOn i j ℱ)

/-- Left-shifting preserves `k`-uniformity. -/
lemma shiftFam_subset_powersetCard {n k : ℕ} (i j : Fin n)
    {ℱ : Finset (Finset (Fin n))} (hunif : ℱ ⊆ univ.powersetCard k) :
    shiftFam i j ℱ ⊆ univ.powersetCard k := by
  intro A' hA'
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
  have hAk : A.card = k := (Finset.mem_powersetCard.mp (hunif hA)).right
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  split_ifs
  · exact hAk
  · rw [card_shiftSet, hAk]

/-- Membership characterization for `shiftFam i j ℱ` when `i ≠ j`. -/
private lemma mem_shiftFam_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {ℱ : Finset (Finset (Fin n))} {A' : Finset (Fin n)} :
    A' ∈ shiftFam i j ℱ ↔
      (A' ∈ ℱ ∧ shiftSet i j A' ∈ ℱ) ∨
      (A' ∉ ℱ ∧ i ∈ A' ∧ j ∉ A' ∧ insert j (A'.erase i) ∈ ℱ) := by
  constructor
  · intro hA'
    obtain ⟨A, hA, hEq⟩ := Finset.mem_image.mp hA'
    by_cases hs : shiftSet i j A ∈ ℱ
    · rw [ite_eq_left hs] at hEq
      subst hEq
      exact Or.inl ⟨hA, hs⟩
    · rw [ite_eq_right hs] at hEq
      subst hEq
      have hAj := mem_and_notMem_of_shiftSet_notMem hA hs
      have hS : shiftSet i j A = insert i (A.erase j) := by simp [shiftSet, hAj]
      refine Or.inr ⟨hs, hS ▸ Finset.mem_insert_self i _, ?_, ?_⟩
      · rw [hS]
        simp [hij.symm]
      · have hinv : insert j ((shiftSet i j A).erase i) = A := by
          rw [hS]
          ext x
          by_cases hxi : x = i
          · subst hxi
            simp [hij, hAj.right]
          · by_cases hxj : x = j
            · subst hxj
              simp [hAj.left]
            · simp [hxi, hxj]
        rwa [hinv]
  · rintro (⟨hA, hs⟩ | ⟨hnot, hi, hj, hpre⟩)
    · exact Finset.mem_image.mpr ⟨A', hA, ite_eq_left hs⟩
    · have hS : shiftSet i j (insert j (A'.erase i)) = A' := by
        have hcond : j ∈ insert j (A'.erase i) ∧ i ∉ insert j (A'.erase i) :=
          ⟨Finset.mem_insert_self j _, by simp [hij]⟩
        simp only [shiftSet, hcond]
        ext x
        by_cases hxi : x = i
        · subst hxi
          simp [hi]
        · by_cases hxj : x = j
          · subst hxj
            simp [hij.symm, hj]
          · simp [hxi, hxj]
      exact Finset.mem_image.mpr ⟨insert j (A'.erase i), hpre, by rw [hS, ite_eq_right hnot]⟩

/-- A nontrivial left shift (`i < j`) strictly decreases the coordinate sum of a set. -/
private lemma sum_shiftSet_lt {n : ℕ} {i j : Fin n} (hij : i < j) {A : Finset (Fin n)}
    (hjA : j ∈ A) (hiA : i ∉ A) :
    ∑ x ∈ shiftSet i j A, x.val < ∑ x ∈ A, x.val := by
  have hS : shiftSet i j A = insert i (A.erase j) := by simp [shiftSet, hjA, hiA]
  rw [hS, Finset.sum_insert (fun hi => hiA (Finset.mem_of_mem_erase hi))]
  have hsumA : ∑ x ∈ A, x.val = j.val + ∑ x ∈ A.erase j, x.val :=
    (Finset.add_sum_erase A (fun x : Fin n => x.val) hjA).symm
  rw [hsumA]
  have hlt : i.val < j.val := hij
  omega

/-- Left-shifting (`i < j`) weakly decreases `famWeight`, and strictly decreases it whenever
`shiftFam i j ℱ ≠ ℱ`. -/
lemma famWeight_shiftFam_le {n : ℕ} {i j : Fin n} (hij : i < j) (ℱ : Finset (Finset (Fin n))) :
    famWeight (shiftFam i j ℱ) ≤ famWeight ℱ ∧
      (shiftFam i j ℱ ≠ ℱ → famWeight (shiftFam i j ℱ) < famWeight ℱ) := by
  -- Express the shifted weight as a sum over `ℱ` via injectivity of the shift map.
  have hwt_eq : famWeight (shiftFam i j ℱ) =
      ∑ A ∈ ℱ, ∑ x ∈ (if shiftSet i j A ∈ ℱ then A else shiftSet i j A), x.val :=
    Finset.sum_image (shiftFam_injOn i j ℱ)
  -- Each individual set either stays fixed or loses strictly positive coordinate sum.
  have hterm_le : ∀ A ∈ ℱ,
      ∑ x ∈ (if shiftSet i j A ∈ ℱ then A else shiftSet i j A), x.val ≤ ∑ x ∈ A, x.val := by
    intro A hA
    split_ifs with hs
    · exact le_rfl
    · obtain ⟨hjA, hiA⟩ := mem_and_notMem_of_shiftSet_notMem hA hs
      exact (sum_shiftSet_lt hij hjA hiA).le
  refine ⟨?_, fun hne => ?_⟩
  · rw [hwt_eq]
    exact Finset.sum_le_sum hterm_le
  · -- Strict inequality when `shiftFam i j ℱ ≠ ℱ`: some `A₀ ∈ ℱ` moves out of `ℱ`.
    have hex : ∃ A ∈ ℱ, shiftSet i j A ∉ ℱ := by
      by_contra hall
      push Not at hall
      apply hne
      ext A
      simp only [shiftFam, Finset.mem_image]
      constructor
      · rintro ⟨B, hB, rfl⟩
        rwa [ite_eq_left (hall B hB)]
      · intro hA
        exact ⟨A, hA, ite_eq_left (hall A hA)⟩
    obtain ⟨A₀, hA₀, hA₀s⟩ := hex
    have hstrict : ∑ x ∈ (if shiftSet i j A₀ ∈ ℱ then A₀ else shiftSet i j A₀), x.val <
        ∑ x ∈ A₀, x.val := by
      rw [ite_eq_right hA₀s]
      obtain ⟨hjA, hiA⟩ := mem_and_notMem_of_shiftSet_notMem hA₀ hA₀s
      exact sum_shiftSet_lt hij hjA hiA
    rw [hwt_eq]
    exact Finset.sum_lt_sum hterm_le ⟨A₀, hA₀, hstrict⟩

/-- Asymmetric intersection lower bound for one fixed set `A'` and one newly shifted set `B'`. -/
private lemma card_inter_ge_of_shift_right {n : ℕ} {i j : Fin n} (hij : i ≠ j) {t : ℕ}
    {ℰ₀ ℰ₁ : Finset (Finset (Fin n))}
    (hcross : ∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, t ≤ (A ∩ B).card)
    {A' B' : Finset (Fin n)} (hA : A' ∈ ℰ₀) (hAs : shiftSet i j A' ∈ ℰ₀)
    (hiB : i ∈ B') (hjB : j ∉ B') (hBpre : insert j (B'.erase i) ∈ ℰ₁) :
    t ≤ (A' ∩ B').card := by
  set B := insert j (B'.erase i)
  by_cases hcond : j ∈ A' ∧ i ∉ A'
  · -- Case 1: `A'` moves under `shiftSet i j`, matching `A' ∩ B'` with `shiftSet i j A' ∩ B`.
    have heq : shiftSet i j A' ∩ B = A' ∩ B' := by
      have hS : shiftSet i j A' = insert i (A'.erase j) := by simp [shiftSet, hcond]
      rw [hS]
      ext x
      by_cases hxi : x = i
      · subst hxi
        simp [B, hij, hcond.right]
      · by_cases hxj : x = j
        · subst hxj
          simp [B, hij.symm, hjB]
        · simp [B, hxi, hxj]
    rw [← heq]
    exact hcross _ hAs B hBpre
  · -- Case 2: Otherwise `|A' ∩ B| ≤ |A' ∩ B'|` directly.
    have hle : (A' ∩ B).card ≤ (A' ∩ B').card := by
      by_cases hjA' : j ∈ A'
      · have hiA' : i ∈ A' := by tauto
        have h1 : A' ∩ B = insert j ((A' ∩ B').erase i) := by
          ext x
          by_cases hxi : x = i
          · subst hxi
            simp [B, hij]
          · by_cases hxj : x = j
            · subst hxj
              simp [B, hjA']
            · simp [B, hxi, hxj]
        rw [h1]
        finset_card
      · refine Finset.card_le_card fun x hx => ?_
        have hx' := Finset.mem_inter.mp hx
        have hxj : x ≠ j := fun h => hjA' (h ▸ hx'.left)
        have hxB' : x ∈ B' :=
          (Finset.mem_erase.mp ((Finset.mem_insert.mp hx'.right).resolve_left hxj)).right
        exact Finset.mem_inter.mpr ⟨hx'.left, hxB'⟩
    exact (hcross A' hA B hBpre).trans hle

/-- Left-shifting preserves the `t`-intersecting property. -/
lemma shiftFam_isTIntersecting {n t : ℕ} (i j : Fin n)
    {ℱ : Finset (Finset (Fin n))} (hinter : IsTIntersecting t ℱ) :
    IsTIntersecting t (shiftFam i j ℱ) := by
  rcases eq_or_ne i j with rfl | hij
  · have hfix : shiftFam i i ℱ = ℱ := by
      ext A
      simp [shiftFam, shiftSet]
    rwa [hfix]
  intro A' hA' B' hB'
  rcases (mem_shiftFam_iff hij).mp hA' with ⟨hA, hAs⟩ | ⟨_, hiA, hjA, hApre⟩ <;>
    rcases (mem_shiftFam_iff hij).mp hB' with ⟨hB, hBs⟩ | ⟨_, hiB, hjB, hBpre⟩
  · exact hinter A' hA B' hB
  · exact card_inter_ge_of_shift_right hij hinter hA hAs hiB hjB hBpre
  · rw [Finset.inter_comm]
    exact card_inter_ge_of_shift_right hij hinter hB hBs hiA hjA hApre
  · -- Both `A'` and `B'` were shifted, so unshifting both preserves intersection cardinality.
    let A := insert j (A'.erase i)
    let B := insert j (B'.erase i)
    have hEq : (A ∩ B).card = (A' ∩ B').card := by
      have h1 : A ∩ B = insert j ((A' ∩ B').erase i) := by
        ext x
        by_cases hxi : x = i
        · subst hxi
          simp [A, B, hij]
        · by_cases hxj : x = j
          · subst hxj
            simp [A, B]
          · simp [A, B, hxi, hxj]
      rw [h1]
      finset_card
    rw [← hEq]
    exact hinter A hApre B hBpre

/-- Simultaneous left-shifting preserves the cross-intersecting property. -/
private lemma shiftFam_crossIntersecting {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {ℰ₀ ℰ₁ : Finset (Finset (Fin n))}
    (hcross : ∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty) :
    ∀ A' ∈ shiftFam i j ℰ₀, ∀ B' ∈ shiftFam i j ℰ₁, (A' ∩ B').Nonempty := by
  have hcross1 : ∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, 1 ≤ (A ∩ B).card := fun A hA B hB =>
    Finset.card_pos.mpr (hcross A hA B hB)
  have hcross1_sym : ∀ B ∈ ℰ₁, ∀ A ∈ ℰ₀, 1 ≤ (B ∩ A).card := fun B hB A hA => by
    rw [Finset.inter_comm]
    exact hcross1 A hA B hB
  intro A' hA' B' hB'
  rcases (mem_shiftFam_iff hij).mp hA' with ⟨hA, hAs⟩ | ⟨_, hiA, hjA, hApre⟩ <;>
    rcases (mem_shiftFam_iff hij).mp hB' with ⟨hB, hBs⟩ | ⟨_, hiB, hjB, hBpre⟩
  · exact hcross A' hA B' hB
  · exact Finset.card_pos.mp (card_inter_ge_of_shift_right hij hcross1 hA hAs hiB hjB hBpre)
  · rw [Finset.inter_comm]
    exact Finset.card_pos.mp (card_inter_ge_of_shift_right hij hcross1_sym hB hBs hiA hjA hApre)
  · exact ⟨i, Finset.mem_inter.mpr ⟨hiA, hiB⟩⟩

/-- Taking the `ℓ`-shadow commutes up to inclusion with left-shifting:
`∂_ℓ (shiftFam i j 𝒢) ⊆ shiftFam i j (∂_ℓ 𝒢)`. -/
private lemma layerShadow_shiftFam_subset {n ℓ : ℕ} {i j : Fin n} (hij : i ≠ j)
    (𝒢 : Finset (Finset (Fin n))) :
    layerShadow ℓ (shiftFam i j 𝒢) ⊆ shiftFam i j (layerShadow ℓ 𝒢) := by
  intro E hE
  obtain ⟨A', hA', hEA'⟩ := Finset.mem_biUnion.mp hE
  obtain ⟨hEsub, hEcard⟩ := Finset.mem_powersetCard.mp hEA'
  rw [mem_shiftFam_iff hij]
  by_cases hE_in : E ∈ layerShadow ℓ 𝒢
  · -- Case 1: `E` is already in `∂_ℓ 𝒢`; check that `shiftSet i j E` also lies in `∂_ℓ 𝒢`.
    left
    refine ⟨hE_in, ?_⟩
    by_cases hcond : j ∈ E ∧ i ∉ E
    · have hS : shiftSet i j E = insert i (E.erase j) := by simp [shiftSet, hcond]
      rcases (mem_shiftFam_iff hij).mp hA' with ⟨_, hAs⟩ | ⟨_, _, hjA, _⟩
      · refine Finset.mem_biUnion.mpr ⟨shiftSet i j A', hAs,
          Finset.mem_powersetCard.mpr ⟨?_, by rw [card_shiftSet, hEcard]⟩⟩
        have hjA' : j ∈ A' := hEsub hcond.left
        by_cases hiA' : i ∈ A'
        · have hfix : shiftSet i j A' = A' := by simp [shiftSet, hiA']
          rw [hfix, hS]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hiA'
          · exact hEsub (Finset.mem_of_mem_erase hx')
        · have hSA : shiftSet i j A' = insert i (A'.erase j) := by simp [shiftSet, hjA', hiA']
          rw [hSA, hS]
          intro x hx
          rcases Finset.mem_insert.mp hx with hxi | hx'
          · rw [hxi]
            exact Finset.mem_insert_self i _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨Finset.ne_of_mem_erase hx', hEsub (Finset.mem_of_mem_erase hx')⟩)
      · exact absurd (hEsub hcond.left) hjA
    · have hfix : shiftSet i j E = E := by simp [shiftSet, hcond]
      rwa [hfix]
  · -- Case 2: `E ∉ ∂_ℓ 𝒢` comes from a shifted superset `A'`, so its unshift lies in `∂_ℓ 𝒢`.
    right
    rcases (mem_shiftFam_iff hij).mp hA' with ⟨hA, _⟩ | ⟨_, hiA, hjA, hApre⟩
    · exfalso
      exact hE_in (Finset.mem_biUnion.mpr ⟨A', hA, hEA'⟩)
    · have hjE : j ∉ E := fun hj => hjA (hEsub hj)
      have hiE : i ∈ E := by
        by_contra hni
        apply hE_in
        refine Finset.mem_biUnion.mpr ⟨insert j (A'.erase i), hApre,
          Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, hEcard⟩⟩
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hx), hEsub hx⟩)
      refine ⟨hE_in, hiE, hjE, Finset.mem_biUnion.mpr ⟨insert j (A'.erase i), hApre,
        Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩⟩⟩
      · rcases Finset.mem_insert.mp hx with hxj | hx'
        · rw [hxj]
          exact Finset.mem_insert_self j _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨Finset.ne_of_mem_erase hx', hEsub (Finset.mem_of_mem_erase hx')⟩)
      · finset_card [hEcard]

/-- Every `k`-uniform `t`-intersecting family compresses to a fully left-shifted family of the same
cardinality without increasing its `ℓ`-shadow. -/
lemma exists_shifted_family {n k t : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hunif : ℱ ⊆ univ.powersetCard k) (hinter : IsTIntersecting t ℱ) (ℓ : ℕ) :
    ∃ ℱ' : Finset (Finset (Fin n)),
      ℱ'.card = ℱ.card ∧ ℱ' ⊆ univ.powersetCard k ∧ IsTIntersecting t ℱ' ∧
      (layerShadow ℓ ℱ').card ≤ (layerShadow ℓ ℱ).card ∧
      ∀ i j : Fin n, i < j → ∀ A ∈ ℱ', shiftSet i j A ∈ ℱ' := by
  suffices ∀ w : ℕ, ∀ 𝒢 : Finset (Finset (Fin n)), famWeight 𝒢 ≤ w →
      𝒢 ⊆ univ.powersetCard k → IsTIntersecting t 𝒢 →
      ∃ ℱ' : Finset (Finset (Fin n)),
        ℱ'.card = 𝒢.card ∧ ℱ' ⊆ univ.powersetCard k ∧ IsTIntersecting t ℱ' ∧
        (layerShadow ℓ ℱ').card ≤ (layerShadow ℓ 𝒢).card ∧
        ∀ i j : Fin n, i < j → ∀ A ∈ ℱ', shiftSet i j A ∈ ℱ' from
    this (famWeight ℱ) ℱ le_rfl hunif hinter
  intro w
  induction w with
  | zero =>
    intro 𝒢 hw hu hi
    refine ⟨𝒢, rfl, hu, hi, le_rfl, fun i j hij A hA => ?_⟩
    by_contra hnot
    have hne : shiftFam i j 𝒢 ≠ 𝒢 := fun heq => by
      have hmem : shiftSet i j A ∈ shiftFam i j 𝒢 :=
        Finset.mem_image.mpr ⟨A, hA, ite_eq_right hnot⟩
      exact hnot (heq ▸ hmem)
    have hlt := (famWeight_shiftFam_le hij 𝒢).right hne
    omega
  | succ w ih =>
    intro 𝒢 hw hu hi
    by_cases hdone : ∀ i j : Fin n, i < j → ∀ A ∈ 𝒢, shiftSet i j A ∈ 𝒢
    · exact ⟨𝒢, rfl, hu, hi, le_rfl, hdone⟩
    · push Not at hdone
      obtain ⟨i, j, hij, A, hA, hnot⟩ := hdone
      have hne : shiftFam i j 𝒢 ≠ 𝒢 := fun heq => by
        have hmem : shiftSet i j A ∈ shiftFam i j 𝒢 :=
          Finset.mem_image.mpr ⟨A, hA, ite_eq_right hnot⟩
        exact hnot (heq ▸ hmem)
      have hlt := (famWeight_shiftFam_le hij 𝒢).right hne
      obtain ⟨ℱ', h1, h2, h3, h4, h5⟩ := ih (shiftFam i j 𝒢) (by omega)
        (shiftFam_subset_powersetCard i j hu) (shiftFam_isTIntersecting i j hi)
      have hsh : (layerShadow ℓ (shiftFam i j 𝒢)).card ≤ (layerShadow ℓ 𝒢).card :=
        (Finset.card_le_card (layerShadow_shiftFam_subset (ne_of_lt hij) 𝒢)).trans
          (card_shiftFam _).le
      exact ⟨ℱ', h1.trans (card_shiftFam 𝒢), h2, h3, h4.trans hsh, h5⟩

/-- Every cross-intersecting pair of `k`-uniform families compresses simultaneously to a fully
left-shifted cross-intersecting pair of the same cardinalities. -/
lemma exists_shifted_pair {n k : ℕ} {ℰ₀ ℰ₁ : Finset (Finset (Fin n))}
    (hu0 : ℰ₀ ⊆ univ.powersetCard k) (hu1 : ℰ₁ ⊆ univ.powersetCard k)
    (hcross : ∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty) :
    ∃ ℰ₀' ℰ₁' : Finset (Finset (Fin n)),
      ℰ₀'.card = ℰ₀.card ∧ ℰ₁'.card = ℰ₁.card ∧
      ℰ₀' ⊆ univ.powersetCard k ∧ ℰ₁' ⊆ univ.powersetCard k ∧
      (∀ A ∈ ℰ₀', ∀ B ∈ ℰ₁', (A ∩ B).Nonempty) ∧
      (∀ i j : Fin n, i < j → ∀ A ∈ ℰ₀', shiftSet i j A ∈ ℰ₀') ∧
      (∀ i j : Fin n, i < j → ∀ B ∈ ℰ₁', shiftSet i j B ∈ ℰ₁') := by
  suffices ∀ w : ℕ, ∀ 𝒢₀ 𝒢₁ : Finset (Finset (Fin n)), famWeight 𝒢₀ + famWeight 𝒢₁ ≤ w →
      𝒢₀ ⊆ univ.powersetCard k → 𝒢₁ ⊆ univ.powersetCard k →
      (∀ A ∈ 𝒢₀, ∀ B ∈ 𝒢₁, (A ∩ B).Nonempty) →
      ∃ ℰ₀' ℰ₁' : Finset (Finset (Fin n)),
        ℰ₀'.card = 𝒢₀.card ∧ ℰ₁'.card = 𝒢₁.card ∧
        ℰ₀' ⊆ univ.powersetCard k ∧ ℰ₁' ⊆ univ.powersetCard k ∧
        (∀ A ∈ ℰ₀', ∀ B ∈ ℰ₁', (A ∩ B).Nonempty) ∧
        (∀ i j : Fin n, i < j → ∀ A ∈ ℰ₀', shiftSet i j A ∈ ℰ₀') ∧
        (∀ i j : Fin n, i < j → ∀ B ∈ ℰ₁', shiftSet i j B ∈ ℰ₁') from
    this (famWeight ℰ₀ + famWeight ℰ₁) ℰ₀ ℰ₁ le_rfl hu0 hu1 hcross
  intro w
  induction w with
  | zero =>
    intro 𝒢₀ 𝒢₁ hw h0 h1 hc
    have hst : ∀ (𝒢 : Finset (Finset (Fin n))), famWeight 𝒢 = 0 →
        ∀ i j : Fin n, i < j → ∀ A ∈ 𝒢, shiftSet i j A ∈ 𝒢 := fun 𝒢 h0w i j hij A hA => by
      by_contra hnot
      have hne : shiftFam i j 𝒢 ≠ 𝒢 := fun heq =>
        hnot (heq ▸ Finset.mem_image.mpr ⟨A, hA, ite_eq_right hnot⟩)
      have hlt := (famWeight_shiftFam_le hij 𝒢).right hne
      omega
    exact ⟨𝒢₀, 𝒢₁, rfl, rfl, h0, h1, hc, hst 𝒢₀ (by omega), hst 𝒢₁ (by omega)⟩
  | succ w ih =>
    intro 𝒢₀ 𝒢₁ hw h0 h1 hc
    by_cases hdone : (∀ i j : Fin n, i < j → ∀ A ∈ 𝒢₀, shiftSet i j A ∈ 𝒢₀) ∧
        (∀ i j : Fin n, i < j → ∀ B ∈ 𝒢₁, shiftSet i j B ∈ 𝒢₁)
    · exact ⟨𝒢₀, 𝒢₁, rfl, rfl, h0, h1, hc, hdone.left, hdone.right⟩
    · have hex : ∃ i j : Fin n, i < j ∧
          (shiftFam i j 𝒢₀ ≠ 𝒢₀ ∨ shiftFam i j 𝒢₁ ≠ 𝒢₁) := by
        by_contra hno
        push Not at hno
        apply hdone
        constructor <;> intro i j hij A hA <;> by_contra hnot
        · exact hnot ((hno i j hij).left ▸ Finset.mem_image.mpr ⟨A, hA, ite_eq_right hnot⟩)
        · exact hnot ((hno i j hij).right ▸ Finset.mem_image.mpr ⟨A, hA, ite_eq_right hnot⟩)
      obtain ⟨i, j, hij, hne⟩ := hex
      have hlt : famWeight (shiftFam i j 𝒢₀) + famWeight (shiftFam i j 𝒢₁) ≤ w := by
        have hle0 := (famWeight_shiftFam_le hij 𝒢₀).left
        have hle1 := (famWeight_shiftFam_le hij 𝒢₁).left
        rcases hne with hne0 | hne1
        · have hlt0 := (famWeight_shiftFam_le hij 𝒢₀).right hne0
          omega
        · have hlt1 := (famWeight_shiftFam_le hij 𝒢₁).right hne1
          omega
      obtain ⟨ℰ₀', ℰ₁', c0, c1, u0, u1, cr, s0, s1⟩ := ih (shiftFam i j 𝒢₀) (shiftFam i j 𝒢₁)
        hlt (shiftFam_subset_powersetCard i j h0) (shiftFam_subset_powersetCard i j h1)
        (shiftFam_crossIntersecting (ne_of_lt hij) hc)
      exact ⟨ℰ₀', ℰ₁', c0.trans (card_shiftFam 𝒢₀),
        c1.trans (card_shiftFam 𝒢₁), u0, u1, cr, s0, s1⟩

/-- Cardinality of the half-open `Fin n` coordinate interval
`{x : Fin n | a ≤ x.val ∧ x.val < b}`. -/
lemma card_filter_fin_val_Ico {n a b : ℕ} (hbn : b ≤ n) :
    (univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < b).card = b - a := by
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).right
  · intro x₁ _ x₂ _ h
    exact Fin.ext h
  · intro t ht
    obtain ⟨hta, htb⟩ := Finset.mem_Ico.mp ht
    exact ⟨⟨t, lt_of_lt_of_le htb hbn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hta, htb⟩, rfl⟩

/-- If `ℱ` is fully left-shifted and contains a `k`-set `A` supported on `{a, …, n - 1}`, then it
contains the contiguous block `{a, …, a + k - 1}`. -/
private lemma interval_mem_of_shifted {n a k : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hsh : ∀ i j : Fin n, i < j → ∀ A ∈ ℱ, shiftSet i j A ∈ ℱ)
    {A : Finset (Fin n)} (hA : A ∈ ℱ) (hAk : A.card = k) (hmin : ∀ x ∈ A, a ≤ x.val) :
    (univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < a + k) ∈ ℱ := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp hAk
    have hI0 : (univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < a + 0) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rwa [hI0, ← hA0]
  have hak : a + k ≤ n := by
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hAk.symm ▸ hkpos)
    have han : a ≤ n := le_trans (hmin x₀ hx₀) x₀.isLt.le
    have hsub : A ⊆ univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < n := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmin x hx, x.isLt⟩
    have hle := (Finset.card_le_card hsub).trans_eq (card_filter_fin_val_Ico le_rfl)
    omega
  set I := univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < a + k
  have hI_card : I.card = k := by
    simpa only [Nat.add_sub_cancel_left] using
      card_filter_fin_val_Ico (n := n) (a := a) (b := a + k) hak
  suffices ∀ w : ℕ, ∀ B ∈ ℱ, B.card = k → (∀ x ∈ B, a ≤ x.val) → (∑ x ∈ B, x.val) ≤ w → I ∈ ℱ from
    this (∑ x ∈ A, x.val) A hA hAk hmin le_rfl
  intro w
  induction w with
  | zero =>
    intro B hB hBk hBmin hBw
    have heq : B = I := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hI_card, hBk])
      have h0 : x.val = 0 := Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ =>
          Nat.zero_le _) hx).trans hBw)
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hBmin x hx)
      have hkpos : 0 < k := hBk ▸ Finset.card_pos.mpr ⟨x, hx⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rwa [← heq]
  | succ w ih =>
    intro B hB hBk hBmin hBw
    by_cases heq : B = I
    · rwa [← heq]
    · have hex_out : ∃ j ∈ B, j ∉ I := by
        by_contra hall
        push Not at hall
        exact heq (Finset.eq_of_subset_of_card_le hall (by rw [hI_card, hBk]))
      have hex_in : ∃ i ∈ I, i ∉ B := by
        by_contra hall
        push Not at hall
        exact heq (Finset.eq_of_subset_of_card_le hall (by rw [hBk, hI_card])).symm
      obtain ⟨j, hjB, hj_not⟩ := hex_out
      obtain ⟨i, hiI, hi_not⟩ := hex_in
      have hi' := (Finset.mem_filter.mp hiI).right
      have hj_ge := hBmin j hjB
      have hij : i < j := by
        have hj' : ¬ (a ≤ j.val ∧ j.val < a + k) := fun h =>
          hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Fin.lt_def.mpr (by omega)
      have hS : shiftSet i j B = insert i (B.erase j) := by simp [shiftSet, hjB, hi_not]
      have hmin' : ∀ x ∈ shiftSet i j B, a ≤ x.val := fun x hx => by
        rw [hS, Finset.mem_insert] at hx
        rcases hx with rfl | hx'
        · exact hi'.left
        · exact hBmin x (Finset.mem_of_mem_erase hx')
      have hsum : ∑ x ∈ shiftSet i j B, x.val ≤ w :=
        Nat.le_of_lt_succ ((sum_shiftSet_lt hij hjB hi_not).trans_le hBw)
      exact ih (shiftSet i j B) (hsh i j hij B hB) (by rw [card_shiftSet, hBk]) hmin' hsum

/-- If `ℱ` is fully left-shifted and contains a `k`-set `A`, then it contains `{0, …, k - 1}`. -/
lemma initInterval_mem_of_shifted {n k : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hsh : ∀ i j : Fin n, i < j → ∀ A ∈ ℱ, shiftSet i j A ∈ ℱ)
    {A : Finset (Fin n)} (hA : A ∈ ℱ) (hAk : A.card = k) :
    (univ.filter fun x : Fin n => x.val < k) ∈ ℱ := by
  simpa only [Nat.zero_le, true_and, Nat.zero_add] using
    interval_mem_of_shifted (a := 0) hsh hA hAk (fun _ _ => Nat.zero_le _)

/-- If `ℱ` is fully left-shifted and contains a `k`-set `A` avoiding `0` (`∀ x ∈ A, 1 ≤ x.val`),
then it contains `B₀ = {1, …, k}`. -/
lemma shifted_interval_one_to_k_mem {n k : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hsh : ∀ i j : Fin n, i < j → ∀ A ∈ ℱ, shiftSet i j A ∈ ℱ)
    {A : Finset (Fin n)} (hA : A ∈ ℱ) (hAk : A.card = k) (h0 : ∀ x ∈ A, 1 ≤ x.val) :
    (univ.filter fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ k) ∈ ℱ := by
  have hmem := interval_mem_of_shifted (a := 1) hsh hA hAk h0
  have heq : (univ.filter fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ k) =
      (univ.filter fun x : Fin n => 1 ≤ x.val ∧ x.val < 1 + k) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rwa [heq]

/-- Pascal's identity written with predecessor subtractions for `1 ≤ a` and `1 ≤ b`. -/
lemma choose_pascal_pred {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a.choose b = (a - 1).choose (b - 1) + (a - 1).choose b := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  exact Nat.choose_succ_succ a' b'

end LeftShifting

end Cslib.Combinatorics.ExtremalSetFamily
