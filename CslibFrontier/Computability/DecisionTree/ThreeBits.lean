/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.SubcubeSearch
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic

/-!
# Searching subcube partitions on at most three bits

An identifying tree needs at most six leaves per five cells. This original argument
counts how many cells the first query duplicates. On each side at most two coordinates
remain, so a single leaf per surviving cell suffices. If no coordinate is fixed in every
cell, a nontrivial three-bit partition consists of three edges and two points.

## Main results

* `IsPartition.exists_identifies_of_card_le_three` constructs a tree with the stated bound.
* `exists_four_bit_obstruction` shows that the factor already fails in dimension four.
-/

namespace Cslib.BitString.SubcubePartition

open Finset DecisionTree

variable {ι : Type*} {P : Finset (PartialAssignment ι)} {S : Finset ι}

/-- A subtree only has to be correct on inputs in the cells reaching it. -/
private def Reports (P : Finset (PartialAssignment ι)) (t : DecisionTree ι (PartialAssignment ι)) :
    Prop := ∀ ρ ∈ P, ∀ x, ρ.Agrees x → t.eval x = ρ

private theorem Reports.identifies {t : DecisionTree ι (PartialAssignment ι)}
    (h : Reports P t) (hp : IsPartition P) : Identifies P t := by
  intro x
  obtain ⟨ρ, ⟨hρ, ha⟩, _⟩ := hp x
  rw [h ρ hρ x ha]
  exact ⟨hρ, ha⟩

private theorem report_one (hne : P.Nonempty) (hc : P.card ≤ 1) :
    ∃ t, Reports P t ∧ t.leafCount = P.card := by
  obtain ⟨ρ, hρ⟩ := hne
  refine ⟨.leaf ρ, fun σ hσ _ _ => card_le_one.mp hc ρ hρ σ hσ, ?_⟩
  exact hc.antisymm' (card_pos.mpr ⟨ρ, hρ⟩)

private theorem join_branches (i : ι)
    (ht : ∀ b, ∃ t, Reports (queryBranch P i b) t ∧ t.leafCount = (queryBranch P i b).card) :
    ∃ t, Reports P t ∧ t.leafCount = P.card + (P.filter fun ρ => ρ i = none).card := by
  obtain ⟨t₀, h₀, hc₀⟩ := ht false
  obtain ⟨t₁, h₁, hc₁⟩ := ht true
  refine ⟨.node i t₀ t₁, ?_, by rw [leafCount, hc₀, hc₁, card_queryBranch_add_card_queryBranch]⟩
  intro ρ hρ x ha
  have hm : ρ ∈ queryBranch P i (x i) := by
    refine mem_filter.mpr ⟨hρ, fun h => ?_⟩
    have := ha i _ h
    simp at this
  cases h : x i
  · rw [h] at hm
    simpa [h] using h₀ ρ hm x ha
  · rw [h] at hm
    simpa [h] using h₁ ρ hm x ha

private theorem SeparatesOn.split (h : SeparatesOn P S) (hc : 1 < P.card) (hs : S.card ≤ 2) :
    ∃ i ∈ S, (∀ ρ ∈ P, ρ i ≠ none) ∧ ∃ ρ ∈ P, ∃ σ ∈ P, ρ i ≠ σ i := by
  classical
  obtain ⟨ρ, hr, σ, hσ, hne⟩ := one_lt_card.mp hc
  obtain ⟨i, hi, _, _, hd⟩ := h _ hr _ hσ hne
  by_cases hfix : ∀ τ ∈ P, τ i ≠ none
  · exact ⟨i, hi, hfix, ρ, hr, σ, hσ, hd⟩
  push Not at hfix
  obtain ⟨τ, hτ, hτi⟩ := hfix
  obtain ⟨υ, hυ, hne⟩ := exists_mem_ne hc τ
  obtain ⟨j, hj, hτj, _, hd⟩ := h _ hτ _ hυ hne.symm
  refine ⟨j, hj, ?_, τ, hτ, υ, hυ, hd⟩
  intro η hη hηj
  obtain ⟨k, hk, hτk, hηk, _⟩ := h _ hτ _ hη (fun e => hτj (e ▸ hηj))
  have hij : i ≠ j := fun he => hτj (he ▸ hτi)
  have hik : i ≠ k := fun he => hτk (he ▸ hτi)
  have hjk : j ≠ k := fun he => hηk (he ▸ hηj)
  have hsub : {i, j, k} ⊆ S := by
    simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hi (And.intro hj hk)
  have h3 := (card_le_card hsub).trans hs
  simp [hij, hik, hjk] at h3

private theorem report_two (hne : P.Nonempty) (h : SeparatesOn P S) (hs : S.card ≤ 2) :
    ∃ t, Reports P t ∧ t.leafCount = P.card := by
  classical
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    by_cases hc : P.card ≤ 1
    · exact report_one hne hc
    obtain ⟨i, hi, hfix, ρ, hρ, σ, hσ, hd⟩ := h.split (not_le.mp hc) hs
    have hb (b) : (queryBranch P i b).Nonempty := by
      by_cases he : ρ i = some (!b)
      · exact ⟨σ, mem_filter.mpr ⟨hσ, fun e => hd (he.trans e.symm)⟩⟩
      · exact ⟨ρ, mem_filter.mpr ⟨hρ, he⟩⟩
    have he : (P.filter fun τ => τ i = none) = ∅ := filter_eq_empty_iff.mpr hfix
    obtain ⟨t, ht, hc⟩ := join_branches i (P := P) fun b =>
      ih _ (erase_ssubset hi) (hb b) (h.queryBranch i b)
        ((card_le_card (erase_subset _ _)).trans hs)
    exact ⟨t, ht, by simpa [he] using hc⟩

variable [Fintype ι]

/-- If no coordinate is fixed in every cell, each cell must fix at least two coordinates. -/
private theorem fixes_two (hp : IsPartition P) (hc : 1 < P.card)
    (hmiss : ∀ i, ∃ ρ ∈ P, ρ i = none) {ρ : PartialAssignment ι} (hρ : ρ ∈ P) :
    1 < ρ.support.card := by
  obtain ⟨σ, hσ, hne⟩ := exists_mem_ne hc ρ
  obtain ⟨i, hi, _, _⟩ := hp.conflict hρ hσ hne.symm
  obtain ⟨τ, hτ, hτi⟩ := hmiss i
  obtain ⟨j, hj, hτj, _⟩ := hp.conflict hρ hτ (fun e => hi (e ▸ hτi))
  exact one_lt_card.mpr ⟨i, by simp [Option.isSome_iff_ne_none, hi],
    j, by simp [Option.isSome_iff_ne_none, hj], fun e => hτj (e ▸ hτi)⟩

/-- Two parallel edges conflict at a fixed bit. An edge in the remaining direction
would need a third value at that bit to avoid both. -/
private theorem one_edge (hp : IsPartition P) (hn : Fintype.card ι = 3)
    (hmiss : ∀ i, ∃ ρ ∈ P, ρ i = none) (hfix : ∀ ρ ∈ P, 1 < ρ.support.card)
    (hfree : ∀ ρ ∈ P, ρ.free.card ≤ 1) (i : ι) :
    (P.filter fun ρ => ρ i = none).card = 1 := by
  classical
  obtain ⟨ρ, hρ, hρi⟩ := hmiss i
  refine le_antisymm (card_le_one.mpr ?_) (card_pos.mpr ⟨ρ, mem_filter.mpr ⟨hρ, hρi⟩⟩)
  intro σ hσ τ hτ
  obtain ⟨hs, hsi⟩ := mem_filter.mp hσ
  obtain ⟨ht, hti⟩ := mem_filter.mp hτ
  by_contra hne
  obtain ⟨j, hsj, htj, hd⟩ := hp.conflict hs ht hne
  have hij : i ≠ j := fun e => hsj (e ▸ hsi)
  obtain ⟨k, hk, hkj⟩ := exists_mem_ne (hfix σ hs) j
  have hki : k ≠ i := by
    rintro rfl
    simp [hsi] at hk
  obtain ⟨υ, hυ, hυk⟩ := hmiss k
  have clash (η) (hη : η ∈ P) (hηi : η i = none) : υ j ≠ none ∧ η j ≠ υ j := by
    have hne : η ≠ υ := by
      rintro rfl
      exact hki (card_le_one.mp (hfree _ hη) k (by simp [hυk]) i (by simp [hηi]))
    obtain ⟨l, hl, hυl, hne⟩ := hp.conflict hη hυ hne
    have hlj : l = j := by
      by_contra hlj
      have hli : l ≠ i := fun e => hl (e ▸ hηi)
      have hlk : l ≠ k := fun e => hυl (e ▸ hυk)
      have := card_le_univ ({l, k, i, j} : Finset ι)
      simp [hli, hlj, hlk, hki, hkj, hij, hn] at this
    exact hlj ▸ And.intro hυl hne
  have noThird : ∀ a b c : Option Bool, a ≠ none → b ≠ none → c ≠ none →
      a ≠ c → b ≠ c → a = b := by decide
  obtain ⟨hυj, h₁⟩ := clash σ hs hsi
  exact hd (noThird _ _ _ hsj htj hυj h₁ (clash τ ht hti).2)

/-- In dimension three, a nontrivial partition has a query duplicating at most
one fifth of its cells. -/
private theorem cheap_query (hp : IsPartition P) (hn : Fintype.card ι = 3) (hc : 1 < P.card) :
    ∃ i, 5 * (P.filter fun ρ => ρ i = none).card ≤ P.card := by
  classical
  by_cases h : ∃ i, ∀ ρ ∈ P, ρ i ≠ none
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, by simp [filter_eq_empty_iff.mpr hi]⟩
  push Not at h
  have hfix (ρ) (hρ : ρ ∈ P) := fixes_two hp hc h hρ
  have hfree (ρ) (hρ : ρ ∈ P) : ρ.free.card ≤ 1 := by
    have := hfix ρ hρ
    have hs := card_add_card_compl ρ.free
    rw [PartialAssignment.compl_free, hn] at hs
    omega
  have hedge := one_edge hp hn h hfix hfree
  have hsum : ∑ ρ ∈ P, ρ.free.card = 3 := by
    simp only [PartialAssignment.free, card_filter]
    rw [sum_comm]
    simp [hedge, hn]
  have hcell (ρ) (hρ : ρ ∈ P) : 2 ^ ρ.free.card = ρ.free.card + 1 := by
    have := hfree ρ hρ
    have : ρ.free.card = 0 ∨ ρ.free.card = 1 := by omega
    rcases this with he | he <;> simp [he]
  have hv := hp.volume
  rw [sum_congr rfl hcell, sum_add_distrib, hsum, hn] at hv
  simp only [sum_const, smul_eq_mul, mul_one] at hv
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine ⟨i, ?_⟩
  rw [hedge]
  omega

/-- Every partition on at most three coordinates can be identified with at most six
decision tree leaves per five cells. -/
public theorem IsPartition.exists_identifies_of_card_le_three (hp : IsPartition P)
    (hn : Fintype.card ι ≤ 3) : ∃ t, Identifies P t ∧ 5 * t.leafCount ≤ 6 * P.card := by
  classical
  have hs : SeparatesOn P univ := by
    intro ρ hρ σ hσ hne
    obtain ⟨i, hi⟩ := hp.conflict hρ hσ hne
    exact ⟨i, mem_univ _, hi⟩
  obtain ⟨ρ, ⟨hρ, _⟩, _⟩ := hp (fun _ => false)
  by_cases hc : P.card ≤ 1
  · obtain ⟨t, ht, he⟩ := report_one ⟨ρ, hρ⟩ hc
    exact ⟨t, ht.identifies hp, by omega⟩
  by_cases h : Fintype.card ι ≤ 2
  · obtain ⟨t, ht, he⟩ := report_two ⟨ρ, hρ⟩ hs (by simpa using h)
    exact ⟨t, ht.identifies hp, by omega⟩
  obtain ⟨i, hi⟩ := cheap_query hp (by omega) (by omega)
  have he : (univ.erase i).card ≤ 2 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    omega
  have hb (b : Bool) : (queryBranch P i b).Nonempty := by
    obtain ⟨σ, ⟨hσ, ha⟩, _⟩ := hp (fun _ => b)
    exact ⟨σ, mem_filter.mpr ⟨hσ, fun e => by simpa using ha i _ e⟩⟩
  obtain ⟨t, ht, hc⟩ := join_branches i (P := P) fun b =>
    report_two (hb b) (hs.queryBranch i b) he
  exact ⟨t, ht.identifies hp, by omega⟩

omit [Fintype ι] in
/-- Each surviving cell requires a distinct leaf in the branch answering `b`. -/
private theorem card_queryBranch_le (hp : IsPartition P) (i : ι) (b : Bool)
    {t : DecisionTree ι (PartialAssignment ι)}
    (h : ∀ x, x i = b → t.eval x ∈ P ∧ (t.eval x).Agrees x) :
    (queryBranch P i b).card ≤ t.leafCount := by
  classical
  let A := (queryBranch P i b).image fun ρ => ρ.fill (fun _ => b)
  refine (card_le_card ?_).trans (t.card_image_eval_le_leafCount A)
  intro ρ hρ
  obtain ⟨hr, hi⟩ := mem_filter.mp hρ
  let y := ρ.fill fun _ => b
  have hy : y i = b := by
    cases b <;> rcases he : ρ i with _ | (_ | _) <;>
      simp [y, he] at hi ⊢
  exact mem_image.mpr ⟨y, mem_image.mpr ⟨ρ, hρ, rfl⟩,
    (hp y).unique (h y hy) ⟨hr, ρ.agrees_fill _⟩⟩

/-- A perfect matching of the four-cube with two edges in each direction. -/
private def fourBitMatching : Finset (PartialAssignment (Fin 4)) :=
  {![none, some false, some false, some false], ![none, some true, some true, some true],
    ![some false, none, some false, some true], ![some true, none, some false, some true],
    ![some false, some true, none, some false], ![some true, some true, none, some false],
    ![some false, some false, some true, none], ![some true, some false, some true, none]}

/-- On four bits the first query can be forced to duplicate two of eight cells, exceeding
the factor of six leaves per five cells even for a nonsingular partition. -/
public theorem exists_four_bit_obstruction :
    ∃ P : Finset (PartialAssignment (Fin 4)), IsPartition P ∧ Nonsingular P ∧ P.card = 8 ∧
      ∀ t, Identifies P t → 10 ≤ t.leafCount := by
  have hp : IsPartition fourBitMatching := by
    rw [isPartition_iff_card_filter]
    decide
  have hc : ∀ i b, (queryBranch fourBitMatching i b).card = 5 := by decide
  refine ⟨fourBitMatching, hp, ?_, by decide, ?_⟩
  · unfold Nonsingular
    decide
  intro t ht
  cases t with
  | leaf ρ =>
    have h := card_queryBranch_le hp 0 false (t := .leaf ρ) (fun x _ => ht x)
    rw [hc, leafCount] at h
    omega
  | node i t₀ t₁ =>
    have h₀ := card_queryBranch_le hp i false (t := t₀) (fun x hx => by simpa [hx] using ht x)
    have h₁ := card_queryBranch_le hp i true (t := t₁) (fun x hx => by simpa [hx] using ht x)
    rw [hc] at h₀ h₁
    exact Nat.add_le_add h₀ h₁

end Cslib.BitString.SubcubePartition
