/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Reindex
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Seed
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Select
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Leaf
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.VariableBound
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The equality cases in the variable bound

A selector coordinate separates an extremal partition into two smaller partitions on
disjoint coordinate sets. The variable bound must be tight on each side, so recursion
ends at the five-cell partition on three coordinates.

## Main definitions

* `IsSelectorTree` describes full binary trees of selections with copies of `seedThree`
  at the leaves, allowing changes of coordinates and flips of bits.

## Main results

* `isSelectorTree_iff` characterizes these trees as the nonsingular partitions with
  `5 * n + 5 = 4 * m` for `n` coordinates and `m` cells.
-/

namespace Cslib.BitString.SubcubePartition

open Finset

universe u

/-- A full binary tree with a fresh selector coordinate at each internal node and a
copy of the five-cell three-dimensional partition at each leaf. -/
public inductive IsSelectorTree : {ι : Type u} → Finset (PartialAssignment ι) → Prop where
  /-- A leaf allows a coordinate permutation and arbitrary bit flips. -/
  | leaf {ι : Type u} {P : Finset (PartialAssignment ι)} (x : ι → Bool) (e : ι ≃ Fin 3)
      (h : ∀ ρ, ρ ∈ P ↔
        (fun i => (ρ (e.symm i)).map (fun b => b ^^ x (e.symm i))) ∈ seedThree) :
      IsSelectorTree P
  /-- An internal node selects between two trees on disjoint coordinates. -/
  | node {ι κ ν : Type u} {L : Finset (PartialAssignment κ)} {R : Finset (PartialAssignment ν)}
      (e : Option (κ ⊕ ν) ≃ ι) (left : IsSelectorTree L) (right : IsSelectorTree R) :
      IsSelectorTree (reindex e (select L R))

variable {ι κ ν : Type u} {P : Finset (PartialAssignment ι)}

private theorem tree_properties (ht : IsSelectorTree P) :
    IsPartition P ∧ Nonsingular P ∧ Finite ι ∧ 5 * Nat.card ι + 5 = 4 * P.card := by
  induction ht with
  | @leaf ι P x e he =>
    obtain ⟨hp, hs, hc⟩ := of_eq_seedThree x e he
    refine ⟨hp, hs, Finite.of_equiv _ e.symm, ?_⟩
    simp [Nat.card_congr e, hc]
  | @node ι κ ν L R e _ _ ihL ihR =>
    obtain ⟨hp, hs, hf, hc⟩ := ihL
    obtain ⟨hq, ht, hg, hd⟩ := ihR
    have hn : Nonsingular (select L R) :=
      nonsingular_select_iff.mpr ⟨hs, ht, by omega, by omega⟩
    refine ⟨(hp.select hq).reindex e, hn.reindex e, Finite.of_equiv _ e, ?_⟩
    rw [← Nat.card_congr e, Finite.card_option, Nat.card_sum, card_reindex, card_select]
    omega

/-- Projecting the two sides of a selector recovers the two input families. -/
private theorem split_selector {S : Finset (PartialAssignment (Option (κ ⊕ ν)))}
    (hroot : ∀ ρ ∈ S, ρ none ≠ none)
    (hl : ∀ ρ ∈ S, ∀ j : κ, ρ (some (.inl j)) ≠ none → ρ none = some false)
    (hr : ∀ ρ ∈ S, ∀ j : ν, ρ (some (.inr j)) ≠ none → ρ none = some true) :
    ∃ L R, S = select L R := by
  classical
  let l := fun (ρ : PartialAssignment (Option (κ ⊕ ν))) (j : κ) => ρ (some (.inl j))
  let r := fun (ρ : PartialAssignment (Option (κ ⊕ ν))) (j : ν) => ρ (some (.inr j))
  have left (ρ) (hρ : ρ ∈ S) (hf : ρ none = some false) :
      (fun i => Option.elim i (some false) (Sum.elim (l ρ) fun _ => none)) = ρ := by
    funext i
    rcases i with _ | (i | j)
    · exact hf.symm
    · rfl
    · exact (not_ne_iff.mp (mt (hr ρ hρ j) (by simp [hf]))).symm
  have right (ρ) (hρ : ρ ∈ S) (ht : ρ none = some true) :
      (fun i => Option.elim i (some true) (Sum.elim (fun _ => none) (r ρ))) = ρ := by
    funext i
    rcases i with _ | (i | j)
    · exact ht.symm
    · exact (not_ne_iff.mp (mt (hl ρ hρ i) (by simp [ht]))).symm
    · rfl
  refine ⟨(S.filter fun ρ => ρ none = some false).image l,
    (S.filter fun ρ => ρ none = some true).image r, ?_⟩
  ext ρ
  simp only [mem_select, exists_mem_image, mem_filter, and_assoc]
  constructor
  · intro hρ
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hroot ρ hρ)
    cases b
    · exact .inl ⟨ρ, hρ, hb, left ρ hρ hb⟩
    · exact .inr ⟨ρ, hρ, hb, right ρ hρ hb⟩
  · rintro (⟨σ, hσ, hf, rfl⟩ | ⟨σ, hσ, ht, rfl⟩)
    · rwa [left σ hσ hf]
    · rwa [right σ hσ ht]

private theorem bound_of_two_le [Fintype ι] (hp : IsPartition P) (hs : Nonsingular P)
    (hc : 2 ≤ P.card) : 5 * Fintype.card ι + 5 ≤ 4 * P.card := by
  cases isEmpty_or_nonempty ι
  · have := card_le_one_of_subsingleton P
    omega
  · exact hp.variable_bound hs

/-- Split off a root, then recurse using equality in the two separate bounds. -/
private theorem tree_of_equality (n : ℕ) :
    ∀ {ι : Type u} [Fintype ι] {P : Finset (PartialAssignment ι)}, IsPartition P →
      Nonsingular P → Fintype.card ι = n → 5 * n + 5 = 4 * P.card → IsSelectorTree P := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ P hp hs hn he
    by_cases h3 : n = 3
    · obtain ⟨x, e, he⟩ := hp.eq_seedThree hs (hn.trans h3) (by omega)
      exact .leaf x e he
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i, hroot, hside⟩ := hp.selector_of_equality hs (by omega) (by omega)
    have assign (j : {j // j ≠ i}) := hside j j.property
    choose b hb using assign
    let A := {j // b j = false}
    let B := {j // ¬ b j = false}
    let c : A ⊕ B ≃ {j // j ≠ i} := Equiv.sumCompl (fun j => b j = false)
    let e : Option (A ⊕ B) ≃ ι := c.optionCongr.trans (Equiv.optionSubtypeNe i)
    let S := reindex e.symm P
    have fixed (ρ) (hρ : ρ ∈ S) : ρ none ≠ none := by
      have : ρ (e.symm (e none)) ≠ none := hroot _ (mem_reindex.mp hρ)
      simpa using this
    have branch (ρ) (hρ : ρ ∈ S) (j) :
        ρ (some j) ≠ none → ρ none = some (b (c j)) := by
      have h := hb (c j) _ (mem_reindex.mp hρ)
      change ρ (e.symm (e (some j))) ≠ none → ρ (e.symm (e none)) = some (b (c j)) at h
      simpa using h
    obtain ⟨L, R, heq⟩ := split_selector fixed
      (fun ρ hρ j hj => (branch ρ hρ (.inl j) hj).trans (congrArg some j.property))
      (fun ρ hρ j hj => (branch ρ hρ (.inr j) hj).trans
        (congrArg some (Bool.eq_true_of_not_eq_false j.property)))
    have hpart : IsPartition S := hp.reindex e.symm
    have hnons : Nonsingular S := hs.reindex e.symm
    have hcells : S.card = P.card := card_reindex _ _
    rw [heq] at hpart hnons hcells
    obtain ⟨hpL, hpR⟩ := isPartition_select_iff.mp hpart
    obtain ⟨hsL, hsR, hcL, hcR⟩ := nonsingular_select_iff.mp hnons
    have hL := bound_of_two_le hpL hsL hcL
    have hR := bound_of_two_le hpR hsR hcR
    have hsize := Fintype.card_congr e
    rw [Fintype.card_option, Fintype.card_sum] at hsize
    rw [card_select] at hcells
    have tL := ih (Fintype.card A) (by omega) hpL hsL rfl (by omega)
    have tR := ih (Fintype.card B) (by omega) hpR hsR rfl (by omega)
    have hP : reindex e (select L R) = P := by
      rw [← heq]
      ext ρ
      simp [S, Function.comp_assoc]
    exact hP ▸ IsSelectorTree.node e tL tR

/-- A family attains equality in the variable bound for nonsingular Boolean subcube
partitions exactly when it is a tree of three-coordinate leaves. -/
public theorem isSelectorTree_iff [Fintype ι] :
    IsSelectorTree P ↔ IsPartition P ∧ Nonsingular P ∧ 5 * Fintype.card ι + 5 = 4 * P.card := by
  constructor
  · intro ht
    obtain ⟨hp, hs, _, hc⟩ := tree_properties ht
    exact ⟨hp, hs, by simpa only [Nat.card_eq_fintype_card] using hc⟩
  · rintro ⟨hp, hs, he⟩
    exact tree_of_equality _ hp hs rfl he

end Cslib.BitString.SubcubePartition
