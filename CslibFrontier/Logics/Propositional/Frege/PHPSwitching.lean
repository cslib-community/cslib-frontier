/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.MatchingTree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pigeonhole Switching Lemma via Razborov's encoding

This module proves the Pitassi–Beame–Impagliazzo / Krajíček–Pudlák–Woods / Fu–Urquhart
**Pigeonhole Switching Lemma** for disjunctions of small partial matchings on `PHP^{n+1}_n`,
using Razborov's canonical matching decision tree and injective encoding method:

1. **Canonical matching decision tree (`canonTree`)**: given a list `F` of partial matchings
   (representing a DNF over `PHP^{n+1}_n`) and a base partial matching `ρ`, repeatedly finds the
   first matching `π ∈ F` consistent with `ρ`, queries both every unmatched pigeon and every
   unmatched hole of `π`, and recurses until either `ρ` extends some `π ∈ F` (`leaf true`) or `ρ`
   is inconsistent with every `π ∈ F` (`leaf false`).
2. **Leaf soundness (`canonTree_leaf_true_iff`, `canonTree_leaf_false_iff`)**: every `true`-leaf
   of `canonTree F ρ` extends some `π ∈ F`, and every `false`-leaf is inconsistent with every
   `π ∈ F`.
3. **Razborov encoding & decoding (`card_bad_canonTree_mul_pow_le`)**: any `ρ ∈ extensions ρ₀ ℓ`
   whose canonical tree has height `≥ 2 * s` yields a multi-stage witness consuming `s` fresh
   pairs into `ρ* ∈ extensions ρ₀ (ℓ - s)` together with `s` auxiliary records of cardinality
   `2 * r * ℓ * (ℓ + 1)`, from which `ρ` is uniquely recovered. Combined with
   `PartialMatching.card_extensions_sub_mul_pow_le`, this proves
   `#{ρ ∈ extensions ρ₀ ℓ | 2 * s ≤ (canonTree F ρ).height} * (ρ₀.freeHoles.card - ℓ + 1) ^ s ≤`
   `#(extensions ρ₀ ℓ) * (2 * r * (ℓ * (ℓ + 1)) ^ 2) ^ s`.
4. **Union-bound switching corollary (`two_pow_mul_card_bad_le`,
   `exists_extension_canonTree_height_lt`)**: for any family `ℱ` of `< 2 ^ s` disjunctions of
   width `≤ r`, when `s ≤ ℓ`, `ℓ ≤ ρ₀.freeHoles.card`, and `32 * r * ℓ ^ 4 ≤ ρ₀.freeHoles.card`,
   there exists `ρ ∈ extensions ρ₀ ℓ` such that every `F ∈ ℱ` has `(canonTree F ρ).height < 2 * s`.

## Main definitions

* `Cslib.Logic.PL.PHP.canonTree`: canonical pigeon-and-hole decision tree for a list of matchings.

## Main results

* `Cslib.Logic.PL.PHP.canonTree_leaf_true_iff`, `Cslib.Logic.PL.PHP.canonTree_leaf_false_iff`:
  exact semantic soundness of `canonTree` leaves.
* `Cslib.Logic.PL.PHP.card_bad_canonTree_mul_pow_le`: Pigeonhole Switching Lemma counting bound.
* `Cslib.Logic.PL.PHP.two_pow_mul_card_bad_le`: `2 ^ (-s)` switching fraction bound.
* `Cslib.Logic.PL.PHP.exists_extension_canonTree_height_lt`: union-bound existence of a good
  matching restriction simultaneously collapsing `< 2 ^ s` small-width matching DNFs.

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
-/

public section

namespace Cslib.Logic.PL.PHP

open Finset

variable {m n : ℕ}

/-! ### Pair lists, batch erasure, and batch insertion on partial matchings -/

/-- Canonical list of matched pigeon–hole pairs `(i, j)` of `π`, ordered by `Fin m`. -/
private def pairsOf (π : PartialMatching m n) : List (Fin m × Fin n) :=
  (List.finRange m).filterMap fun i => (π.toFun i).map fun j => (i, j)

private theorem mem_pairsOf_iff {π : PartialMatching m n} {i : Fin m} {j : Fin n} :
    (i, j) ∈ pairsOf π ↔ π.toFun i = some j := by
  simp only [pairsOf, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i', j', h1, h2⟩
    injection h2 with hi hj
    subst hi
    subst hj
    exact h1
  · intro h
    exact ⟨i, j, h, rfl⟩

private theorem length_pairsOf (π : PartialMatching m n) : (pairsOf π).length = π.size := by
  have hmap : (pairsOf π).map Prod.fst = (List.finRange m).filter fun i => (π.toFun i).isSome := by
    unfold pairsOf
    induction List.finRange m with
    | nil => rfl
    | cons a l ih =>
      cases h : π.toFun a <;> simp [h, ih]
  have hnodup : ((List.finRange m).filter fun i => (π.toFun i).isSome).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.length_map Prod.fst, hmap, ← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp [PartialMatching.dom]

/-- Pairs `(i, j)` of `π` whose pigeon `i` is not yet matched in `ρ`. -/
private def unmatchedPairs (ρ π : PartialMatching m n) : List (Fin m × Fin n) :=
  (List.finRange m).filterMap fun i =>
    match π.toFun i with
    | some j => if ρ.toFun i = none then some (i, j) else none
    | none => none

private theorem mem_unmatchedPairs_iff {ρ π : PartialMatching m n} {i : Fin m} {j : Fin n} :
    (i, j) ∈ unmatchedPairs ρ π ↔ π.toFun i = some j ∧ ρ.toFun i = none := by
  simp only [unmatchedPairs, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i', h⟩
    cases hπ : π.toFun i' with
    | none =>
      rw [hπ] at h
      cases h
    | some j' =>
      rw [hπ] at h
      split_ifs at h with hρ
      · injection h with hp
        injection hp with hi hj
        subst hi
        subst hj
        exact ⟨hπ, hρ⟩
  · rintro ⟨hπ, hρ⟩
    exact ⟨i, by simp [hπ, hρ]⟩

private theorem unmatchedPairs_eq_nil_iff {ρ π : PartialMatching m n} (hcons : ρ.Consistent π) :
    unmatchedPairs ρ π = [] ↔ ρ.Extends π := by
  constructor
  · intro hnil i j hπ
    cases hρ : ρ.toFun i with
    | none =>
      have hmem : (i, j) ∈ unmatchedPairs ρ π := mem_unmatchedPairs_iff.mpr ⟨hπ, hρ⟩
      rw [hnil] at hmem
      cases hmem
    | some j' =>
      rw [(hcons i i j' j hρ hπ).mp rfl]
  · intro hext
    rw [List.eq_nil_iff_forall_not_mem]
    rintro ⟨i, j⟩ hmem
    obtain ⟨hπ, hρ⟩ := mem_unmatchedPairs_iff.mp hmem
    have h := hext i j hπ
    rw [hρ] at h
    cases h

private theorem nodup_fst_unmatchedPairs (ρ π : PartialMatching m n) :
    ((unmatchedPairs ρ π).map Prod.fst).Nodup := by
  have hsub : List.Sublist ((unmatchedPairs ρ π).map Prod.fst) (List.finRange m) := by
    unfold unmatchedPairs
    induction List.finRange m with
    | nil => exact .slnil
    | cons a l ih =>
      cases hπ : π.toFun a with
      | none =>
        simp only [List.filterMap_cons, hπ]
        exact .cons a ih
      | some j =>
        by_cases hρ : ρ.toFun a = none
        · simp only [List.filterMap_cons, hπ, hρ, ↓reduceIte, List.map_cons]
          exact .cons_cons a ih
        · simp only [List.filterMap_cons, hπ, hρ, ↓reduceIte]
          exact .cons a ih
  exact (List.nodup_finRange m).sublist hsub

private theorem nodup_snd_unmatchedPairs (ρ π : PartialMatching m n) :
    ((unmatchedPairs ρ π).map Prod.snd).Nodup := by
  have hnodup : (unmatchedPairs ρ π).Nodup :=
    List.Nodup.of_map Prod.fst (nodup_fst_unmatchedPairs ρ π)
  rw [List.nodup_map_iff_inj_on hnodup]
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hj
  dsimp only at hj
  subst hj
  have hi := π.inj (mem_unmatchedPairs_iff.mp h₁).1 (mem_unmatchedPairs_iff.mp h₂).1
  subst hi
  rfl

/-- Erase a list of pigeons from a partial matching. -/
private def eraseAll (ρ : PartialMatching m n) : List (Fin m) → PartialMatching m n
  | [] => ρ
  | i :: is => (eraseAll ρ is).erase i

private theorem eraseAll_toFun (ρ : PartialMatching m n) (is : List (Fin m)) (k : Fin m) :
    (eraseAll ρ is).toFun k = if k ∈ is then none else ρ.toFun k := by
  induction is with
  | nil => simp [eraseAll]
  | cons i is ih =>
    by_cases hki : k = i
    · subst hki
      simp [eraseAll]
    · simp [eraseAll, PartialMatching.erase_toFun_ne _ hki, ih, hki]

/-- Batch-insert a list of pairs into a partial matching (skipping any pair whose hole is already
occupied). -/
private def insertAll (ρ : PartialMatching m n) : List (Fin m × Fin n) → PartialMatching m n
  | [] => ρ
  | (i, j) :: ps =>
    let ρ' := insertAll ρ ps
    if hj : ∀ i', ρ'.toFun i' ≠ some j then ρ'.insert i j hj else ρ'

/-- Predicate stating that `ps` is a pairwise vertex-disjoint list of pairs whose pigeons and holes
are all free in `ρ`. -/
private structure FreshPairs (ρ : PartialMatching m n) (ps : List (Fin m × Fin n)) : Prop where
  /-- Every pigeon in `ps` is unmatched in `ρ`. -/
  pigeonsFree : ∀ p ∈ ps, ρ.toFun p.1 = none
  /-- Every hole in `ps` is unmatched in `ρ`. -/
  holesFree : ∀ p ∈ ps, ∀ i', ρ.toFun i' ≠ some p.2
  /-- Pigeons in `ps` are pairwise distinct. -/
  pigeonsNodup : (ps.map Prod.fst).Nodup
  /-- Holes in `ps` are pairwise distinct. -/
  holesNodup : (ps.map Prod.snd).Nodup

private theorem FreshPairs.of_sublist {ρ : PartialMatching m n} {ps₁ ps₂ : List (Fin m × Fin n)}
    (h : FreshPairs ρ ps₂) (hsub : List.Sublist ps₁ ps₂) : FreshPairs ρ ps₁ where
  pigeonsFree := fun q hq => h.pigeonsFree q (hsub.subset hq)
  holesFree := fun q hq => h.holesFree q (hsub.subset hq)
  pigeonsNodup := h.pigeonsNodup.sublist (hsub.map Prod.fst)
  holesNodup := h.holesNodup.sublist (hsub.map Prod.snd)

private theorem FreshPairs.of_extends {ρ σ : PartialMatching m n} {ps : List (Fin m × Fin n)}
    (h : FreshPairs σ ps) (hσρ : σ.Extends ρ) : FreshPairs ρ ps where
  pigeonsFree := fun q hq => by
    have hσ := h.pigeonsFree q hq
    cases hρ : ρ.toFun q.1 with
    | none => rfl
    | some j =>
      have h' := hσρ q.1 j hρ
      rw [hσ] at h'
      cases h'
  holesFree := fun q hq i' hρ => h.holesFree q hq i' (hσρ i' q.2 hρ)
  pigeonsNodup := h.pigeonsNodup
  holesNodup := h.holesNodup

private theorem FreshPairs.unmatchedPairs {ρ π : PartialMatching m n} (hcons : ρ.Consistent π) :
    FreshPairs ρ (unmatchedPairs ρ π) where
  pigeonsFree := fun ⟨_, _⟩ h => (mem_unmatchedPairs_iff.mp h).2
  holesFree := fun ⟨i, j⟩ h i' hρ => by
    obtain ⟨hπ, hρi⟩ := mem_unmatchedPairs_iff.mp h
    have hi : i' = i := (hcons i' i j j hρ hπ).mpr rfl
    rw [hi, hρi] at hρ
    cases hρ
  pigeonsNodup := nodup_fst_unmatchedPairs ρ π
  holesNodup := nodup_snd_unmatchedPairs ρ π

private theorem insertAll_toFun_eq_some_iff {ρ : PartialMatching m n} {ps : List (Fin m × Fin n)}
    (h : FreshPairs ρ ps) {i : Fin m} {j : Fin n} :
    (insertAll ρ ps).toFun i = some j ↔ ρ.toFun i = some j ∨ (i, j) ∈ ps := by
  induction ps generalizing i j with
  | nil => simp [insertAll]
  | cons p ps ih =>
    rcases p with ⟨i₀, j₀⟩
    have htail := h.of_sublist (List.sublist_cons_self _ _)
    have hj₀_not_ps : j₀ ∉ ps.map Prod.snd := (List.nodup_cons.mp h.holesNodup).1
    have hi₀_not_ps : i₀ ∉ ps.map Prod.fst := (List.nodup_cons.mp h.pigeonsNodup).1
    have hj₀ : ∀ i', (insertAll ρ ps).toFun i' ≠ some j₀ := fun i' h' =>
      ((ih htail).mp h').elim (h.holesFree (i₀, j₀) (List.mem_cons_self ..) i')
        (fun hmem => hj₀_not_ps (List.mem_map.mpr ⟨(i', j₀), hmem, rfl⟩))
    unfold insertAll
    dsimp only
    split_ifs
    by_cases hii₀ : i = i₀
    · subst hii₀
      simp only [PartialMatching.insert_toFun_self, Option.some.injEq, List.mem_cons,
        Prod.mk.injEq, true_and]
      constructor
      · rintro rfl
        exact Or.inr (Or.inl rfl)
      · rintro (hρ | rfl | hmem)
        · rw [h.pigeonsFree (i, j₀) (List.mem_cons_self ..)] at hρ
          cases hρ
        · rfl
        · exact absurd (List.mem_map.mpr ⟨(i, j), hmem, rfl⟩) hi₀_not_ps
    · rw [PartialMatching.insert_toFun_ne _ hj₀ hii₀, ih htail]
      simp [hii₀]

private theorem insertAll_toFun_eq_none_iff {ρ : PartialMatching m n} {ps : List (Fin m × Fin n)}
    (h : FreshPairs ρ ps) {i : Fin m} :
    (insertAll ρ ps).toFun i = none ↔ ρ.toFun i = none ∧ i ∉ ps.map Prod.fst := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp only [ne_eq, insertAll_toFun_eq_some_iff h, not_or, List.mem_map, Prod.exists,
    exists_and_right, exists_eq_right, not_exists]
  exact ⟨fun hall => ⟨Option.eq_none_iff_forall_ne_some.mpr fun j => (hall j).1,
      fun j hj => (hall j).2 hj⟩,
    fun ⟨hρ, hnot⟩ j => ⟨by simp [hρ], hnot j⟩⟩

private theorem insertAll_extends {ρ : PartialMatching m n} {ps : List (Fin m × Fin n)}
    (h : FreshPairs ρ ps) : (insertAll ρ ps).Extends ρ :=
  fun _ _ hρ => (insertAll_toFun_eq_some_iff h).mpr (Or.inl hρ)

private theorem insertAll_freeHoles_card {ρ : PartialMatching m n} {ps : List (Fin m × Fin n)}
    (h : FreshPairs ρ ps) : (insertAll ρ ps).freeHoles.card = ρ.freeHoles.card - ps.length := by
  induction ps with
  | nil => simp [insertAll]
  | cons p ps ih =>
    rcases p with ⟨i₀, j₀⟩
    have htail := h.of_sublist (List.sublist_cons_self _ _)
    have hj₀ : ∀ i', (insertAll ρ ps).toFun i' ≠ some j₀ := fun i' h' =>
      ((insertAll_toFun_eq_some_iff htail).mp h').elim
        (h.holesFree (i₀, j₀) (List.mem_cons_self ..) i')
        (fun hmem => (List.nodup_cons.mp h.holesNodup).1 (List.mem_map.mpr ⟨(i', j₀), hmem, rfl⟩))
    have hi₀ : (insertAll ρ ps).toFun i₀ = none :=
      (insertAll_toFun_eq_none_iff htail).mpr
        ⟨h.pigeonsFree (i₀, j₀) (List.mem_cons_self ..), (List.nodup_cons.mp h.pigeonsNodup).1⟩
    unfold insertAll
    dsimp only
    split_ifs
    rw [PartialMatching.card_freeHoles_insert _ hi₀ hj₀, ih htail, List.length_cons]
    omega

private theorem eraseAll_insertAll_append {ρ : PartialMatching m n} {ps₁ ps₂ : List (Fin m × Fin n)}
    (h : FreshPairs ρ (ps₁ ++ ps₂)) :
    eraseAll (insertAll ρ (ps₁ ++ ps₂)) (ps₁.map Prod.fst) = insertAll ρ ps₂ := by
  have h₂ : FreshPairs ρ ps₂ := h.of_sublist (List.sublist_append_right ps₁ ps₂)
  refine PartialMatching.ext (funext fun k => ?_)
  rw [eraseAll_toFun]
  split_ifs with hk
  · symm
    refine (insertAll_toFun_eq_none_iff h₂).mpr ⟨?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
      exact h.pigeonsFree p (List.mem_append_left ps₂ hp)
    · have hnodup := h.pigeonsNodup
      rw [List.map_append, List.nodup_append] at hnodup
      exact fun hk₂ => hnodup.2.2 k hk k hk₂ rfl
  · cases hcur : (insertAll ρ ps₂).toFun k with
    | some j =>
      exact (insertAll_toFun_eq_some_iff h).mpr <|
        ((insertAll_toFun_eq_some_iff h₂).mp hcur).imp_right (List.mem_append_right ps₁)
    | none =>
      obtain ⟨hρ, hk₂⟩ := (insertAll_toFun_eq_none_iff h₂).mp hcur
      refine (insertAll_toFun_eq_none_iff h).mpr ⟨hρ, ?_⟩
      rw [List.map_append, List.mem_append]
      exact not_or.mpr ⟨hk, hk₂⟩

private theorem insertAll_toFun_none_of_fresh_insert {ρ : PartialMatching m n}
    {ps : List (Fin m × Fin n)} {i : Fin m} {j : Fin n}
    (hi : ρ.toFun i = none) (hj : ∀ i', ρ.toFun i' ≠ some j)
    (h : FreshPairs (ρ.insert i j hj) ps) :
    (insertAll ρ ps).toFun i = none :=
  (insertAll_toFun_eq_none_iff (h.of_extends (PartialMatching.extends_insert hi hj))).mpr
    ⟨hi, fun hmem => by
      obtain ⟨⟨i', j'⟩, hp, rfl⟩ := List.mem_map.mp hmem
      have hfree := h.pigeonsFree (i', j') hp
      simp at hfree⟩

private theorem insertAll_insert_comm {ρ : PartialMatching m n} {ps : List (Fin m × Fin n)}
    {i : Fin m} {j : Fin n} (hi : ρ.toFun i = none) (hj : ∀ i', ρ.toFun i' ≠ some j)
    (h : FreshPairs (ρ.insert i j hj) ps) :
    ∃ hj' : ∀ i', (insertAll ρ ps).toFun i' ≠ some j,
      insertAll (ρ.insert i j hj) ps = (insertAll ρ ps).insert i j hj' := by
  have hρ : FreshPairs ρ ps := h.of_extends (PartialMatching.extends_insert hi hj)
  have hj' : ∀ i', (insertAll ρ ps).toFun i' ≠ some j := fun i' h' =>
    ((insertAll_toFun_eq_some_iff hρ).mp h').elim (hj i')
      (fun hmem => h.holesFree (i', j) hmem i (PartialMatching.insert_toFun_self ρ hj))
  refine ⟨hj', PartialMatching.ext (funext fun k => ?_)⟩
  by_cases hki : k = i
  · subst hki
    rw [PartialMatching.insert_toFun_self]
    exact (insertAll_toFun_eq_some_iff h).mpr (Or.inl (PartialMatching.insert_toFun_self ρ hj))
  · rw [PartialMatching.insert_toFun_ne _ hj' hki]
    cases hcur : (insertAll ρ ps).toFun k with
    | some j' =>
      exact (insertAll_toFun_eq_some_iff h).mpr <|
        ((insertAll_toFun_eq_some_iff hρ).mp hcur).imp_left
          (fun hEq => (PartialMatching.insert_toFun_ne ρ hj hki).trans hEq)
    | none =>
      obtain ⟨hρk, hnot⟩ := (insertAll_toFun_eq_none_iff hρ).mp hcur
      exact (insertAll_toFun_eq_none_iff h).mpr
        ⟨(PartialMatching.insert_toFun_ne ρ hj hki).trans hρk, hnot⟩

/-! ### Canonical matching decision tree (`canonTree`) -/

/-- The first partial matching in `F` consistent with `ρ`, if any. -/
private def firstConsistent (F : List (PartialMatching m n)) (ρ : PartialMatching m n) :
    Option (PartialMatching m n) :=
  F.find? fun π => decide (ρ.Consistent π)

private theorem firstConsistent_eq_none_iff {F : List (PartialMatching m n)}
    {ρ : PartialMatching m n} :
    firstConsistent F ρ = none ↔ ∀ π ∈ F, ¬ ρ.Consistent π := by
  simp [firstConsistent, List.find?_eq_none]

private theorem firstConsistent_mem_and_consistent {F : List (PartialMatching m n)}
    {ρ π : PartialMatching m n} (h : firstConsistent F ρ = some π) :
    π ∈ F ∧ ρ.Consistent π := by
  unfold firstConsistent at h
  have hdec := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hdec⟩

/-- Monotonicity of `firstConsistent`: extending `ρ` to a matching `σ` that remains consistent with
`π` preserves `firstConsistent F σ = some π`. -/
private theorem firstConsistent_eq_of_extends {F : List (PartialMatching m n)}
    {ρ σ π : PartialMatching m n} (hfirst : firstConsistent F ρ = some π)
    (hσρ : σ.Extends ρ) (hcons : σ.Consistent π) :
    firstConsistent F σ = some π := by
  induction F with
  | nil => cases hfirst
  | cons π' rest ih =>
    simp only [firstConsistent, List.find?_cons] at hfirst ⊢
    by_cases hc : ρ.Consistent π'
    · simp only [decide_eq_true hc] at hfirst
      injection hfirst with hEq
      subst hEq
      simp [decide_eq_true hcons]
    · have hnotσ : ¬ σ.Consistent π' := fun hσ => hc (hσ.mono_left hσρ)
      simp only [decide_eq_false hc] at hfirst
      simp only [decide_eq_false hnotσ]
      exact ih hfirst

/-- Query every unmatched pigeon and hole appearing in `ps`, then continue with `cont`. -/
private def queryPairs :
    List (Fin m × Fin n) → (PartialMatching m n → MatchingTree m n) →
    PartialMatching m n → MatchingTree m n
  | [], cont, ρ => cont ρ
  | (i, j) :: ps, cont, ρ =>
    match ρ.toFun i with
    | some _ =>
      if hj : ∀ i', ρ.toFun i' ≠ some j then
        .queryHole j fun i' =>
          if ρ.toFun i' = none then queryPairs ps cont (ρ.insert i' j hj)
          else .leaf false
      else
        queryPairs ps cont ρ
    | none =>
      .queryPigeon i fun j' =>
        if hj' : ∀ i', ρ.toFun i' ≠ some j' then
          let ρ₁ := ρ.insert i j' hj'
          if hj : ∀ i', ρ₁.toFun i' ≠ some j then
            .queryHole j fun i' =>
              if ρ₁.toFun i' = none then queryPairs ps cont (ρ₁.insert i' j hj)
              else .leaf false
          else
            queryPairs ps cont ρ₁
        else
          .leaf false

/-- Fuel-bounded canonical matching decision tree for a list of matchings `F`. -/
private def canonTreeAux (F : List (PartialMatching m n)) :
    ℕ → PartialMatching m n → MatchingTree m n
  | 0, _ => .leaf false
  | fuel + 1, ρ =>
    match firstConsistent F ρ with
    | none => .leaf false
    | some π =>
      let ps := unmatchedPairs ρ π
      if ps.isEmpty then .leaf true
      else queryPairs ps (canonTreeAux F fuel) ρ

/-- Canonical matching decision tree for a disjunction `F` of partial matchings from `ρ`. -/
def canonTree (F : List (PartialMatching m n)) (ρ : PartialMatching m n) :
    MatchingTree m n :=
  canonTreeAux F (n + 1) ρ

private theorem extends_freeHoles_subset {σ ρ : PartialMatching m n} (h : σ.Extends ρ) :
    σ.freeHoles ⊆ ρ.freeHoles := fun j hj =>
  PartialMatching.mem_freeHoles_iff.mpr fun i hi =>
    PartialMatching.mem_freeHoles_iff.mp hj i (h i j hi)

private theorem card_freeHoles_lt_of_extends_insert {ρ ρ' : PartialMatching m n}
    {i : Fin m} {j : Fin n} (hi : ρ.toFun i = none) (hj : ∀ i', ρ.toFun i' ≠ some j)
    (hExt : ρ'.Extends (ρ.insert i j hj)) :
    ρ'.freeHoles.card < ρ.freeHoles.card := by
  have hle := Finset.card_le_card (extends_freeHoles_subset hExt)
  rw [PartialMatching.card_freeHoles_insert ρ hi hj] at hle
  have hpos : 0 < ρ.freeHoles.card :=
    Finset.card_pos.mpr ⟨j, PartialMatching.mem_freeHoles_iff.mpr hj⟩
  omega

private theorem leaves_queryPairs_mem {ps : List (Fin m × Fin n)}
    {cont : PartialMatching m n → MatchingTree m n} {ρ σ : PartialMatching m n} {b : Bool}
    (hmem : (σ, b) ∈ MatchingTree.leaves ρ (queryPairs ps cont ρ)) :
    ∃ ρ', ρ'.Extends ρ ∧ (σ, b) ∈ MatchingTree.leaves ρ' (cont ρ') ∧
      (∀ p ∈ ps, (ρ.toFun p.1 = none ∨ ∀ i', ρ.toFun i' ≠ some p.2) →
        ρ'.freeHoles.card < ρ.freeHoles.card) := by
  induction ps generalizing ρ with
  | nil => exact ⟨ρ, .refl ρ, hmem, fun _ h => by cases h⟩
  | cons p ps ih =>
    rcases p with ⟨i, j⟩
    unfold queryPairs at hmem
    cases hi : ρ.toFun i with
    | some j₀ =>
      simp only [hi] at hmem
      split_ifs at hmem with hj
      · rw [MatchingTree.leaves] at hmem
        split_ifs at hmem
        obtain ⟨i', -, hmem'⟩ := List.mem_flatMap.mp hmem
        split_ifs at hmem' with hi'
        · obtain ⟨ρ', hExt, hleaf, _⟩ := ih hmem'
          exact ⟨ρ', hExt.trans (PartialMatching.extends_insert hi' hj), hleaf,
            fun _ _ _ => card_freeHoles_lt_of_extends_insert hi' hj hExt⟩
        · cases hmem'
      · obtain ⟨ρ', hExt, hleaf, hdrop⟩ := ih hmem
        refine ⟨ρ', hExt, hleaf, fun q hq hfree => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · rcases hfree with hnone | hjfree
          · rw [hi] at hnone
            cases hnone
          · exact absurd hjfree hj
        · exact hdrop q hq' hfree
    | none =>
      simp only [hi] at hmem
      unfold MatchingTree.leaves at hmem
      simp only [hi] at hmem
      obtain ⟨j', -, hmem'⟩ := List.mem_flatMap.mp hmem
      split_ifs at hmem' with hj' hj
      · rw [MatchingTree.leaves] at hmem'
        split_ifs at hmem' with hj2
        · obtain ⟨i', -, hmem''⟩ := List.mem_flatMap.mp hmem'
          split_ifs at hmem'' with hi'
          · obtain ⟨ρ', hExt, hleaf, _⟩ := ih hmem''
            have hExt₁ : ρ'.Extends (ρ.insert i j' hj') :=
              hExt.trans (PartialMatching.extends_insert hi' hj)
            exact ⟨ρ', hExt₁.trans (PartialMatching.extends_insert hi hj'), hleaf,
              fun _ _ _ => card_freeHoles_lt_of_extends_insert hi hj' hExt₁⟩
          · cases hmem''
        · exact absurd hj hj2
      · obtain ⟨ρ', hExt, hleaf, _⟩ := ih hmem'
        exact ⟨ρ', hExt.trans (PartialMatching.extends_insert hi hj'), hleaf,
          fun _ _ _ => card_freeHoles_lt_of_extends_insert hi hj' hExt⟩
      · cases hmem'

private theorem canonTreeAux_leaf_sound {F : List (PartialMatching m n)} {fuel : ℕ}
    {ρ σ : PartialMatching m n} {b : Bool} (hfuel : ρ.freeHoles.card < fuel)
    (hmem : (σ, b) ∈ MatchingTree.leaves ρ (canonTreeAux F fuel ρ)) :
    (b = true → ∃ π ∈ F, σ.Extends π) ∧ (b = false → ∀ π ∈ F, ¬ σ.Consistent π) := by
  induction fuel generalizing ρ with
  | zero => omega
  | succ fuel ih =>
    unfold canonTreeAux at hmem
    cases hfc : firstConsistent F ρ with
    | none =>
      simp only [hfc, MatchingTree.leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨hσ, rfl⟩ := hmem
      subst hσ
      exact ⟨fun h => Bool.noConfusion h, fun _ => firstConsistent_eq_none_iff.mp hfc⟩
    | some π =>
      simp only [hfc] at hmem
      obtain ⟨hπF, hπcons⟩ := firstConsistent_mem_and_consistent hfc
      split_ifs at hmem with hemp
      · simp only [MatchingTree.leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨hσ, rfl⟩ := hmem
        subst hσ
        have hnil : unmatchedPairs σ π = [] := List.isEmpty_iff.mp hemp
        exact ⟨fun _ => ⟨π, hπF, (unmatchedPairs_eq_nil_iff hπcons).mp hnil⟩,
          fun h => Bool.noConfusion h⟩
      · obtain ⟨ρ', -, hleaf, hdrop⟩ := leaves_queryPairs_mem hmem
        have hne : unmatchedPairs ρ π ≠ [] := fun h => hemp (List.isEmpty_iff.mpr h)
        obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
        have hfree : ρ.toFun p.1 = none := (mem_unmatchedPairs_iff.mp hp).2
        have hlt : ρ'.freeHoles.card < ρ.freeHoles.card := hdrop p hp (Or.inl hfree)
        exact ih (by omega) hleaf

/-- Every `true`-leaf of `canonTree F ρ` extends some matching `π ∈ F`. -/
theorem canonTree_leaf_true_iff {F : List (PartialMatching m n)} {ρ σ : PartialMatching m n}
    {b : Bool} (hmem : (σ, b) ∈ MatchingTree.leaves ρ (canonTree F ρ)) :
    b = true ↔ ∃ π ∈ F, σ.Extends π := by
  have hfuel : ρ.freeHoles.card < n + 1 := by
    have hcard := ρ.card_freeHoles_add_size
    omega
  obtain ⟨ht, hf⟩ := canonTreeAux_leaf_sound hfuel hmem
  refine ⟨ht, fun ⟨π, hπF, hExt⟩ => ?_⟩
  cases b with
  | true => rfl
  | false => exact absurd (PartialMatching.Consistent.of_extends (.refl σ) hExt) (hf rfl π hπF)

/-- Every `false`-leaf of `canonTree F ρ` is inconsistent with every matching `π ∈ F`. -/
theorem canonTree_leaf_false_iff {F : List (PartialMatching m n)} {ρ σ : PartialMatching m n}
    {b : Bool} (hmem : (σ, b) ∈ MatchingTree.leaves ρ (canonTree F ρ)) :
    b = false ↔ ∀ π ∈ F, ¬ σ.Consistent π := by
  have hfuel : ρ.freeHoles.card < n + 1 := by
    have hcard := ρ.card_freeHoles_add_size
    omega
  obtain ⟨ht, hf⟩ := canonTreeAux_leaf_sound hfuel hmem
  refine ⟨hf, fun hnot => ?_⟩
  cases b with
  | false => rfl
  | true =>
    obtain ⟨π, hπF, hExt⟩ := ht rfl
    exact absurd (PartialMatching.Consistent.of_extends (.refl σ) hExt) (hnot π hπF)

/-! ### Razborov encoding and decoding for the Pigeonhole Switching Lemma -/

/-- Auxiliary record per encoded pair in Razborov's PHP switching encoding. -/
private structure AuxStep (r ℓ : ℕ) where
  pairIdx : Fin r
  endOfStage : Bool
  holeRank : Fin ℓ
  pigeonRank : Fin (ℓ + 1)
  deriving DecidableEq

private def auxStepEquiv (r ℓ : ℕ) : AuxStep r ℓ ≃ Fin r × Bool × Fin ℓ × Fin (ℓ + 1) where
  toFun s := ⟨s.pairIdx, s.endOfStage, s.holeRank, s.pigeonRank⟩
  invFun := fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (r ℓ : ℕ) : Fintype (AuxStep r ℓ) :=
  Fintype.ofEquiv _ (auxStepEquiv r ℓ).symm

private theorem card_auxStep (r ℓ : ℕ) :
    Fintype.card (AuxStep r ℓ) = 2 * r * ℓ * (ℓ + 1) := by
  rw [Fintype.card_congr (auxStepEquiv r ℓ)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- A valid single-stage trace of `queryPairs ps` from `ρ` to `ρ'`, recording query depth `h`. -/
private inductive QueryPairsTrace {m n : ℕ} :
    List (Fin m × Fin n) → PartialMatching m n → PartialMatching m n → ℕ → Prop
  | nil (ρ : PartialMatching m n) : QueryPairsTrace [] ρ ρ 0
  | skipBoth {i : Fin m} {j : Fin n} {ps : List (Fin m × Fin n)}
      {ρ ρ' : PartialMatching m n} {h : ℕ}
      (hi : (ρ.toFun i).isSome) (hj : ¬ ∀ i', ρ.toFun i' ≠ some j)
      (rest : QueryPairsTrace ps ρ ρ' h) :
      QueryPairsTrace ((i, j) :: ps) ρ ρ' h
  | holeOnly {i : Fin m} {j : Fin n} {ps : List (Fin m × Fin n)}
      {ρ ρ' : PartialMatching m n} {h : ℕ}
      (hi : (ρ.toFun i).isSome) (hj : ∀ i', ρ.toFun i' ≠ some j)
      {i' : Fin m} (hi' : ρ.toFun i' = none)
      (rest : QueryPairsTrace ps (ρ.insert i' j hj) ρ' h) :
      QueryPairsTrace ((i, j) :: ps) ρ ρ' (1 + h)
  | pigeonOnly {i : Fin m} {j : Fin n} {ps : List (Fin m × Fin n)}
      {ρ ρ' : PartialMatching m n} {h : ℕ}
      (hi : ρ.toFun i = none) {j' : Fin n} (hj' : ∀ i', ρ.toFun i' ≠ some j')
      (hj : ¬ ∀ i', (ρ.insert i j' hj').toFun i' ≠ some j)
      (rest : QueryPairsTrace ps (ρ.insert i j' hj') ρ' h) :
      QueryPairsTrace ((i, j) :: ps) ρ ρ' (1 + h)
  | both {i : Fin m} {j : Fin n} {ps : List (Fin m × Fin n)}
      {ρ ρ' : PartialMatching m n} {h : ℕ}
      (hi : ρ.toFun i = none) {j' : Fin n} (hj' : ∀ i', ρ.toFun i' ≠ some j')
      (hj : ∀ i', (ρ.insert i j' hj').toFun i' ≠ some j)
      {i' : Fin m} (hi' : (ρ.insert i j' hj').toFun i' = none)
      (rest : QueryPairsTrace ps ((ρ.insert i j' hj').insert i' j hj) ρ' h) :
      QueryPairsTrace ((i, j) :: ps) ρ ρ' (2 + h)

private theorem QueryPairsTrace.extends {ps : List (Fin m × Fin n)}
    {ρ ρ' : PartialMatching m n} {h : ℕ} (tr : QueryPairsTrace ps ρ ρ' h) : ρ'.Extends ρ := by
  induction tr with
  | nil => exact .refl _
  | skipBoth _ _ _ ih => exact ih
  | holeOnly _ hj hi' _ ih => exact ih.trans (PartialMatching.extends_insert hi' hj)
  | pigeonOnly hi hj' _ _ ih => exact ih.trans (PartialMatching.extends_insert hi hj')
  | both hi hj' hj hi' _ ih =>
    exact (ih.trans (PartialMatching.extends_insert hi' hj)).trans
      (PartialMatching.extends_insert hi hj')

private theorem QueryPairsTrace.height_le {ps : List (Fin m × Fin n)}
    {ρ ρ' : PartialMatching m n} {h : ℕ} (tr : QueryPairsTrace ps ρ ρ' h) :
    h ≤ 2 * ps.length := by
  induction tr with
  | nil => simp
  | skipBoth _ _ _ ih | holeOnly _ _ _ _ ih | pigeonOnly _ _ _ _ ih | both _ _ _ _ _ ih =>
    simp only [List.length_cons]
    omega

private theorem QueryPairsTrace.allMatched {ps : List (Fin m × Fin n)}
    {ρ ρ' : PartialMatching m n} {h : ℕ} (tr : QueryPairsTrace ps ρ ρ' h) :
    ∀ p ∈ ps, p.1 ∈ ρ'.dom ∧ p.2 ∈ ρ'.ran := by
  induction tr with
  | nil =>
    intro _ hmem
    cases hmem
  | skipBoth hi hj rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · push Not at hj
      obtain ⟨i', hi'⟩ := hj
      obtain ⟨j₀, hj₀⟩ := Option.isSome_iff_exists.mp hi
      exact ⟨PartialMatching.mem_dom_iff.mpr ⟨j₀, rest.extends _ _ hj₀⟩,
        PartialMatching.mem_ran_iff.mpr ⟨i', rest.extends _ _ hi'⟩⟩
    · exact ih q hq'
  | holeOnly hi hj hi' rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · obtain ⟨j₀, hj₀⟩ := Option.isSome_iff_exists.mp hi
      have hExt := rest.extends.trans (PartialMatching.extends_insert hi' hj)
      exact ⟨PartialMatching.mem_dom_iff.mpr ⟨j₀, hExt _ _ hj₀⟩,
        PartialMatching.mem_ran_iff.mpr
          ⟨_, rest.extends _ _ (PartialMatching.insert_toFun_self _ hj)⟩⟩
    · exact ih q hq'
  | pigeonOnly hi hj' hj rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · push Not at hj
      obtain ⟨i', hi'⟩ := hj
      exact ⟨PartialMatching.mem_dom_iff.mpr
          ⟨_, rest.extends _ _ (PartialMatching.insert_toFun_self _ hj')⟩,
        PartialMatching.mem_ran_iff.mpr ⟨i', rest.extends _ _ hi'⟩⟩
    · exact ih q hq'
  | both hi hj' hj hi' rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · have hExt₁ := rest.extends.trans (PartialMatching.extends_insert hi' hj)
      exact ⟨PartialMatching.mem_dom_iff.mpr
          ⟨_, hExt₁ _ _ (PartialMatching.insert_toFun_self _ hj')⟩,
        PartialMatching.mem_ran_iff.mpr
          ⟨_, rest.extends _ _ (PartialMatching.insert_toFun_self _ hj)⟩⟩
    · exact ih q hq'

private theorem QueryPairsTrace.nil_eq {ρ ρ' : PartialMatching m n} {h : ℕ}
    (tr : QueryPairsTrace [] ρ ρ' h) : ρ' = ρ := by
  cases tr
  rfl

private theorem exists_of_le_one_add_sup {α : Type*} [Fintype α] {f : α → ℕ} {k : ℕ}
    (hk : 2 ≤ k) (hle : k ≤ 1 + Finset.univ.sup f) : ∃ a : α, k - 1 ≤ f a := by
  have hpos : 0 < k - 1 := by omega
  obtain ⟨a, -, ha⟩ := (Finset.le_sup_iff (s := Finset.univ) (f := f) hpos).mp (by omega)
  exact ⟨a, ha⟩

/-- Extract a valid `QueryPairsTrace` whenever the height requirement strictly exceeds
`2 * ps.length`. -/
private theorem exists_queryPairsTrace_of_height {ps : List (Fin m × Fin n)}
    {cont : PartialMatching m n → MatchingTree m n} {ρ : PartialMatching m n} {k : ℕ}
    (hk : 2 * ps.length < k) (hle : k ≤ (queryPairs ps cont ρ).height) :
    ∃ ρ' h, QueryPairsTrace ps ρ ρ' h ∧ k - h ≤ (cont ρ').height := by
  induction ps generalizing ρ k with
  | nil => exact ⟨ρ, 0, .nil ρ, hle⟩
  | cons p ps ih =>
    rcases p with ⟨i, j⟩
    simp only [List.length_cons] at hk
    unfold queryPairs at hle
    cases hi : ρ.toFun i with
    | some j₀ =>
      simp only [hi] at hle
      have hisSome : (ρ.toFun i).isSome := by simp [hi]
      split_ifs at hle with hj
      · rw [MatchingTree.height] at hle
        obtain ⟨i', hi'le⟩ := exists_of_le_one_add_sup (by omega) hle
        split_ifs at hi'le with hi'
        · obtain ⟨ρ', h, tr, hcont⟩ := ih (by omega) hi'le
          exact ⟨ρ', 1 + h, .holeOnly hisSome hj hi' tr, by omega⟩
        · simp only [MatchingTree.height_leaf] at hi'le
          omega
      · obtain ⟨ρ', h, tr, hcont⟩ := ih (by omega) hle
        exact ⟨ρ', h, .skipBoth hisSome hj tr, hcont⟩
    | none =>
      simp only [hi] at hle
      rw [MatchingTree.height] at hle
      obtain ⟨j', hj'le⟩ := exists_of_le_one_add_sup (by omega) hle
      split_ifs at hj'le with hj' hj
      · rw [MatchingTree.height] at hj'le
        obtain ⟨i', hi'le⟩ := exists_of_le_one_add_sup (by omega) hj'le
        split_ifs at hi'le with hi'
        · obtain ⟨ρ', h, tr, hcont⟩ := ih (by omega) (by omega : k - 2 ≤ _)
          exact ⟨ρ', 2 + h, .both hi hj' hj hi' tr, by omega⟩
        · simp only [MatchingTree.height_leaf] at hi'le
          omega
      · obtain ⟨ρ', h, tr, hcont⟩ := ih (by omega) hj'le
        exact ⟨ρ', 1 + h, .pigeonOnly hi hj' hj tr, by omega⟩
      · simp only [MatchingTree.height_leaf] at hj'le
        omega

/-- Multi-stage witness extracted from a high canonical matching tree (`2 * need ≤ height`). -/
private inductive BadWitness (F : List (PartialMatching (n + 1) n)) :
    ℕ → PartialMatching (n + 1) n → List (Fin (n + 1) × Fin n) → Prop
  | last {need : ℕ} {ρ π : PartialMatching (n + 1) n}
      (hneed : 1 ≤ need)
      (hfc : firstConsistent F ρ = some π)
      (hlen : need ≤ (unmatchedPairs ρ π).length) :
      BadWitness F need ρ ((unmatchedPairs ρ π).take need)
  | step {need h : ℕ} {ρ ρ' π : PartialMatching (n + 1) n}
      {future : List (Fin (n + 1) × Fin n)}
      (hfc : firstConsistent F ρ = some π)
      (hne : unmatchedPairs ρ π ≠ [])
      (hlt : (unmatchedPairs ρ π).length < need)
      (tr : QueryPairsTrace (unmatchedPairs ρ π) ρ ρ' h)
      (rest : BadWitness F (need - (unmatchedPairs ρ π).length) ρ' future) :
      BadWitness F need ρ (unmatchedPairs ρ π ++ future)

private theorem exists_badWitness {F : List (PartialMatching (n + 1) n)}
    {fuel need : ℕ} {ρ : PartialMatching (n + 1) n}
    (hneed : 1 ≤ need) (hle : 2 * need ≤ (canonTreeAux F fuel ρ).height) :
    ∃ future, BadWitness F need ρ future := by
  induction fuel generalizing need ρ with
  | zero =>
    simp only [canonTreeAux, MatchingTree.height_leaf] at hle
    omega
  | succ fuel ih =>
    unfold canonTreeAux at hle
    cases hfc : firstConsistent F ρ with
    | none =>
      simp only [hfc, MatchingTree.height_leaf] at hle
      omega
    | some π =>
      simp only [hfc] at hle
      split_ifs at hle with hemp
      · simp only [MatchingTree.height_leaf] at hle
        omega
      · set ps := unmatchedPairs ρ π
        have hne : ps ≠ [] := fun h => hemp (List.isEmpty_iff.mpr h)
        by_cases hlen : need ≤ ps.length
        · exact ⟨ps.take need, .last hneed hfc hlen⟩
        · push Not at hlen
          obtain ⟨ρ', h, tr, hcont⟩ :=
            exists_queryPairsTrace_of_height (k := 2 * need) (by omega) hle
          have hhle := tr.height_le
          obtain ⟨future, hw⟩ := ih (need := need - ps.length) (ρ := ρ') (by omega) (by omega)
          exact ⟨ps ++ future, .step hfc hne hlen tr hw⟩

private theorem BadWitness.length_eq {F : List (PartialMatching (n + 1) n)}
    {need : ℕ} {ρ : PartialMatching (n + 1) n} {future : List (Fin (n + 1) × Fin n)}
    (w : BadWitness F need ρ future) : future.length = need := by
  induction w with
  | last _ _ hlen => simp [List.length_take, Nat.min_eq_left hlen]
  | step _ _ hlt _ _ ih =>
    simp only [List.length_append, ih]
    omega

private theorem BadWitness.freshPairs {F : List (PartialMatching (n + 1) n)}
    {need : ℕ} {ρ : PartialMatching (n + 1) n} {future : List (Fin (n + 1) × Fin n)}
    (w : BadWitness F need ρ future) : FreshPairs ρ future := by
  induction w with
  | @last need ρ π _ hfc _ =>
    have hcons := (firstConsistent_mem_and_consistent hfc).2
    exact (FreshPairs.unmatchedPairs hcons).of_sublist (List.take_sublist need _)
  | @step need h ρ ρ' π future hfc _ _ tr rest ih =>
    have hcons := (firstConsistent_mem_and_consistent hfc).2
    have hps := FreshPairs.unmatchedPairs hcons
    have hfutρ := ih.of_extends tr.extends
    refine
      { pigeonsFree := fun q hq =>
          (List.mem_append.mp hq).elim (hps.pigeonsFree q) (hfutρ.pigeonsFree q)
        holesFree := fun q hq =>
          (List.mem_append.mp hq).elim (hps.holesFree q) (hfutρ.holesFree q)
        pigeonsNodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hps.pigeonsNodup, ih.pigeonsNodup, fun a ha b hb hEq => ?_⟩
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          obtain ⟨q, hq, hqb⟩ := List.mem_map.mp hb
          exact PartialMatching.notMem_dom_iff.mpr
            ((hqb.trans hEq.symm) ▸ ih.pigeonsFree q hq) (tr.allMatched p hp).1
        holesNodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hps.holesNodup, ih.holesNodup, fun a ha b hb hEq => ?_⟩
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          obtain ⟨q, hq, hqb⟩ := List.mem_map.mp hb
          exact PartialMatching.notMem_ran_iff.mpr
            ((hqb.trans hEq.symm) ▸ ih.holesFree q hq) (tr.allMatched p hp).2 }

/-- Split a flat list of auxiliary steps into stage chunks delimited by `endOfStage = true`. -/
private def splitStages {r ℓ : ℕ} : List (AuxStep r ℓ) → List (List (AuxStep r ℓ))
  | [] => []
  | a :: as =>
    if a.endOfStage then
      [a] :: splitStages as
    else
      match splitStages as with
      | [] => [[a]]
      | c :: cs => (a :: c) :: cs

private theorem splitStages_append {r ℓ : ℕ} {c rest : List (AuxStep r ℓ)}
    (hc : c ≠ []) (hinit : ∀ x ∈ c.dropLast, x.endOfStage = false)
    (hlast : (c.getLast hc).endOfStage = true) :
    splitStages (c ++ rest) = c :: splitStages rest := by
  induction c with
  | nil => exact absurd rfl hc
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      simp [splitStages, hlast]
    | cons b l' =>
      have ha : a.endOfStage = false :=
        hinit a (by simp)
      have hne : b :: l' ≠ [] := List.cons_ne_nil b l'
      have hinit' : ∀ x ∈ (b :: l').dropLast, x.endOfStage = false :=
        fun x hx => hinit x (by simp [hx])
      have hlast' : ((b :: l').getLast hne).endOfStage = true := by
        simpa using hlast
      have hrec := ih hne hinit' hlast'
      rw [List.cons_append]
      conv_lhs => unfold splitStages
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      rw [hrec]

/-- Helper to look up the index of an element in a list. -/
private def findIdxOf {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: xs => if x = a then 0 else findIdxOf a xs + 1

private theorem findIdxOf_lt {α : Type*} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    findIdxOf a l < l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold findIdxOf
    split_ifs with hxa
    · exact Nat.zero_lt_succ _
    · rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd rfl hxa
      · exact Nat.succ_lt_succ (ih hxs)

private theorem getElem?_findIdxOf {α : Type*} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    l[findIdxOf a l]? = some a := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold findIdxOf
    split_ifs with hxa
    · subst hxa
      simp
    · rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd rfl hxa
      · simpa using ih hxs

/-- Replay one non-final stage's branch choices during decoding. -/
private def replayStage {r ℓ : ℕ} :
    List (AuxStep r ℓ) → List (Fin (n + 1) × Fin n) →
    PartialMatching (n + 1) n → List (Fin (n + 1)) →
    Option (PartialMatching (n + 1) n × List (Fin (n + 1)))
  | [], [], τ, ins => some (τ, ins)
  | s :: ss, (i, j) :: ps, τ, ins =>
    let step1 : Option (PartialMatching (n + 1) n × List (Fin (n + 1))) :=
      match τ.toFun i with
      | some _ => some (τ, ins)
      | none =>
        match (τ.freeHoles.sort (· ≤ ·))[s.holeRank.val]? with
        | none => none
        | some j' =>
          if hj' : ∀ i', τ.toFun i' ≠ some j' then
            some (τ.insert i j' hj', i :: ins)
          else none
    match step1 with
    | none => none
    | some (τ₁, ins₁) =>
      if hj : ∀ i', τ₁.toFun i' ≠ some j then
        match (τ₁.freePigeons.sort (· ≤ ·))[s.pigeonRank.val]? with
        | none => none
        | some i' =>
          if τ₁.toFun i' = none then
            replayStage ss ps (τ₁.insert i' j hj) (i' :: ins₁)
          else none
      else
        replayStage ss ps τ₁ ins₁
  | _, _, _, _ => none

/-- Decode a list of stage chunks starting from `τ` and accumulated inserted pigeons `ins`. -/
private def decodeChunks {r ℓ : ℕ} (F : List (PartialMatching (n + 1) n)) :
    List (List (AuxStep r ℓ)) → PartialMatching (n + 1) n → List (Fin (n + 1)) →
    Option (PartialMatching (n + 1) n)
  | [], τ, ins => some (eraseAll τ ins)
  | chunk :: rest, τ, ins =>
    match firstConsistent F τ with
    | none => none
    | some π =>
      let allPairs := pairsOf π
      match chunk.mapM fun s => allPairs[s.pairIdx.val]? with
      | none => none
      | some ps =>
        let τ' := eraseAll τ (ps.map Prod.fst)
        match rest with
        | [] => some (eraseAll τ' ins)
        | _ :: _ =>
          match replayStage chunk ps τ' ins with
          | none => none
          | some (τNext, insNext) => decodeChunks F rest τNext insNext

/-- Full Razborov decoder from `(ρ*, aux)` back to `ρ`. -/
private def decode {r ℓ s : ℕ} (F : List (PartialMatching (n + 1) n))
    (code : PartialMatching (n + 1) n × (Fin s → AuxStep r ℓ)) :
    Option (PartialMatching (n + 1) n) :=
  decodeChunks F (splitStages (List.ofFn code.2)) code.1 []

private theorem dropLast_cons_endOfStage {r ℓ : ℕ} {st : AuxStep r ℓ} {ch : List (AuxStep r ℓ)}
    (hchne : ch ≠ []) (hst : st.endOfStage = false)
    (hinit : ∀ x ∈ ch.dropLast, x.endOfStage = false) :
    ∀ x ∈ (st :: ch).dropLast, x.endOfStage = false := by
  cases ch with
  | nil => exact absurd rfl hchne
  | cons c cs =>
    intro x hx
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c cs), List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hst
    · exact hinit x hx'

private theorem getLast_cons_endOfStage {r ℓ : ℕ} {st : AuxStep r ℓ} {ch : List (AuxStep r ℓ)}
    (hchne : ch ≠ []) (hlast : ∀ h, (ch.getLast h).endOfStage = true) :
    ∀ h, ((st :: ch).getLast h).endOfStage = true := by
  intro _
  rw [List.getLast_cons hchne]
  exact hlast hchne

private theorem replayStage_skipBoth {r ℓ : ℕ} {st : AuxStep r ℓ} {ss : List (AuxStep r ℓ)}
    {i : Fin (n + 1)} {j : Fin n} {ps : List (Fin (n + 1) × Fin n)}
    {τ : PartialMatching (n + 1) n} {ins : List (Fin (n + 1))} {j₀ : Fin n}
    (hi : τ.toFun i = some j₀) (hj : ¬ ∀ i', τ.toFun i' ≠ some j) :
    replayStage (st :: ss) ((i, j) :: ps) τ ins = replayStage ss ps τ ins := by
  conv_lhs => unfold replayStage
  simp only [hi, hj, ↓reduceDIte]

private theorem replayStage_holeOnly {r ℓ : ℕ} {st : AuxStep r ℓ} {ss : List (AuxStep r ℓ)}
    {i i' : Fin (n + 1)} {j j₀ : Fin n} {ps : List (Fin (n + 1) × Fin n)}
    {τ : PartialMatching (n + 1) n} {ins : List (Fin (n + 1))}
    (hi : τ.toFun i = some j₀) (hj : ∀ i', τ.toFun i' ≠ some j)
    (hpr : (τ.freePigeons.sort (· ≤ ·))[st.pigeonRank.val]? = some i')
    (hi' : τ.toFun i' = none) :
    replayStage (st :: ss) ((i, j) :: ps) τ ins =
      replayStage ss ps (τ.insert i' j hj) (i' :: ins) := by
  conv_lhs => unfold replayStage
  simp only [hi]
  split_ifs
  simp only [hpr, hi', ↓reduceIte]

private theorem replayStage_pigeonOnly {r ℓ : ℕ} {st : AuxStep r ℓ} {ss : List (AuxStep r ℓ)}
    {i : Fin (n + 1)} {j j' : Fin n} {ps : List (Fin (n + 1) × Fin n)}
    {τ : PartialMatching (n + 1) n} {ins : List (Fin (n + 1))}
    (hi : τ.toFun i = none)
    (hhr : (τ.freeHoles.sort (· ≤ ·))[st.holeRank.val]? = some j')
    (hj' : ∀ i', τ.toFun i' ≠ some j')
    (hj : ¬ ∀ i', (τ.insert i j' hj').toFun i' ≠ some j) :
    replayStage (st :: ss) ((i, j) :: ps) τ ins =
      replayStage ss ps (τ.insert i j' hj') (i :: ins) := by
  conv_lhs => unfold replayStage
  simp only [hi, hhr]
  split_ifs
  dsimp only
  split_ifs
  rfl

private theorem replayStage_both {r ℓ : ℕ} {st : AuxStep r ℓ} {ss : List (AuxStep r ℓ)}
    {i i' : Fin (n + 1)} {j j' : Fin n} {ps : List (Fin (n + 1) × Fin n)}
    {τ : PartialMatching (n + 1) n} {ins : List (Fin (n + 1))}
    (hi : τ.toFun i = none)
    (hhr : (τ.freeHoles.sort (· ≤ ·))[st.holeRank.val]? = some j')
    (hj' : ∀ i', τ.toFun i' ≠ some j')
    (hj : ∀ i', (τ.insert i j' hj').toFun i' ≠ some j)
    (hpr : ((τ.insert i j' hj').freePigeons.sort (· ≤ ·))[st.pigeonRank.val]? = some i')
    (hi' : (τ.insert i j' hj').toFun i' = none) :
    replayStage (st :: ss) ((i, j) :: ps) τ ins =
      replayStage ss ps ((τ.insert i j' hj').insert i' j hj) (i' :: i :: ins) := by
  conv_lhs => unfold replayStage
  simp only [hi, hhr]
  split_ifs
  dsimp only
  split_ifs
  simp only [hpr, hi', ↓reduceIte]

private theorem findIdxOf_pairsOf_lt {r : ℕ} {π : PartialMatching (n + 1) n} (hπ : π.size ≤ r)
    {p : Fin (n + 1) × Fin n} (hp : π.toFun p.1 = some p.2) :
    findIdxOf p (pairsOf π) < r :=
  (findIdxOf_lt (mem_pairsOf_iff.mpr hp)).trans_le ((length_pairsOf π).trans_le hπ)

private theorem encodeLastChunk {r ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {π : PartialMatching (n + 1) n} (hπ : π.size ≤ r)
    {ps : List (Fin (n + 1) × Fin n)} (hne : ps ≠ [])
    (hsub : ∀ p ∈ ps, π.toFun p.1 = some p.2) :
    ∃ chunk : List (AuxStep r ℓ),
      chunk.length = ps.length ∧
      chunk ≠ [] ∧
      (∀ x ∈ chunk.dropLast, x.endOfStage = false) ∧
      (∀ hch : chunk ≠ [], (chunk.getLast hch).endOfStage = true) ∧
      (chunk.mapM fun s => (pairsOf π)[s.pairIdx.val]?) = some ps := by
  let mkStep (p : Fin (n + 1) × Fin n) (hp : p ∈ ps) (isLast : Bool) : AuxStep r ℓ :=
    { pairIdx := ⟨findIdxOf p (pairsOf π), findIdxOf_pairsOf_lt hπ (hsub p hp)⟩
      endOfStage := isLast
      holeRank := ⟨0, hℓ⟩
      pigeonRank := ⟨0, Nat.succ_pos ℓ⟩ }
  induction ps with
  | nil => exact absurd rfl hne
  | cons p ps ih =>
    cases ps with
    | nil =>
      let st := mkStep p (List.mem_cons_self ..) true
      refine ⟨[st], rfl, List.cons_ne_nil _ _, (fun _ h => by cases h), fun _ => rfl, ?_⟩
      have hmem : p ∈ pairsOf π := mem_pairsOf_iff.mpr (hsub p (List.mem_cons_self ..))
      simp [st, mkStep, getElem?_findIdxOf hmem]
    | cons q qs =>
      have hsub' : ∀ x ∈ q :: qs, π.toFun x.1 = some x.2 :=
        fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      obtain ⟨ch, hlen, hchne, hinit, hlast, hmap⟩ := ih (List.cons_ne_nil _ _) hsub'
      let st := mkStep p (List.mem_cons_self ..) false
      refine ⟨st :: ch, by simp [hlen], List.cons_ne_nil _ _,
        dropLast_cons_endOfStage hchne rfl hinit,
        getLast_cons_endOfStage hchne hlast, ?_⟩
      have hmem : p ∈ pairsOf π := mem_pairsOf_iff.mpr (hsub p (List.mem_cons_self ..))
      simp [st, mkStep, getElem?_findIdxOf hmem, hmap]

private theorem exists_pigeonRank_of_free {ℓ : ℕ} {ρ : PartialMatching (n + 1) n}
    {future : List (Fin (n + 1) × Fin n)} (hρℓ : ρ.freeHoles.card ≤ ℓ)
    (hfut : FreshPairs ρ future) {i' : Fin (n + 1)}
    (hi' : (insertAll ρ future).toFun i' = none) :
    ∃ pr : Fin (ℓ + 1), ((insertAll ρ future).freePigeons.sort (· ≤ ·))[pr.val]? = some i' := by
  have hmem : i' ∈ (insertAll ρ future).freePigeons.sort (· ≤ ·) :=
    (Finset.mem_sort _).mpr (PartialMatching.mem_freePigeons_iff.mpr hi')
  have hcard : ((insertAll ρ future).freePigeons.sort (· ≤ ·)).length ≤ ℓ + 1 := by
    rw [Finset.length_sort, PartialMatching.card_freePigeons_eq (Nat.le_succ n),
      insertAll_freeHoles_card hfut]
    omega
  exact ⟨⟨findIdxOf i' _, (findIdxOf_lt hmem).trans_le hcard⟩, getElem?_findIdxOf hmem⟩

private theorem exists_holeRank_of_free {ℓ : ℕ} {ρ : PartialMatching (n + 1) n}
    {future : List (Fin (n + 1) × Fin n)} (hρℓ : ρ.freeHoles.card ≤ ℓ)
    (hfut : FreshPairs ρ future) {j' : Fin n}
    (hj' : ∀ i', (insertAll ρ future).toFun i' ≠ some j') :
    ∃ hr : Fin ℓ, ((insertAll ρ future).freeHoles.sort (· ≤ ·))[hr.val]? = some j' := by
  have hmem : j' ∈ (insertAll ρ future).freeHoles.sort (· ≤ ·) :=
    (Finset.mem_sort _).mpr (PartialMatching.mem_freeHoles_iff.mpr hj')
  have hcard : ((insertAll ρ future).freeHoles.sort (· ≤ ·)).length ≤ ℓ := by
    rw [Finset.length_sort, insertAll_freeHoles_card hfut]
    omega
  exact ⟨⟨findIdxOf j' _, (findIdxOf_lt hmem).trans_le hcard⟩, getElem?_findIdxOf hmem⟩

/-- Predicate packaging the encoded auxiliary chunk properties for a single stage trace. -/
private def StageChunkSpec {r ℓ : ℕ} (π ρ ρ' : PartialMatching (n + 1) n)
    (ps future : List (Fin (n + 1) × Fin n)) (chunk : List (AuxStep r ℓ)) : Prop :=
  chunk.length = ps.length ∧
  chunk ≠ [] ∧
  (∀ x ∈ chunk.dropLast, x.endOfStage = false) ∧
  (∀ hch : chunk ≠ [], (chunk.getLast hch).endOfStage = true) ∧
  (chunk.mapM fun s => (pairsOf π)[s.pairIdx.val]?) = some ps ∧
  ∀ ins : List (Fin (n + 1)),
    ∃ insNew : List (Fin (n + 1)),
      replayStage chunk ps (insertAll ρ future) ins =
        some (insertAll ρ' future, insNew ++ ins) ∧
      (∀ k ∈ insNew, ρ.toFun k = none) ∧
      (∀ k, ρ'.toFun k ≠ ρ.toFun k → k ∈ insNew)

private theorem encodeStageChunk_cons {r ℓ : ℕ} {π ρ ρNext ρ' : PartialMatching (n + 1) n}
    (hπ : π.size ≤ r) {i : Fin (n + 1)} {j : Fin n}
    {ps future : List (Fin (n + 1) × Fin n)} {h : ℕ}
    (hij : π.toFun i = some j) (hr : Fin ℓ) (pr : Fin (ℓ + 1))
    (stepIns : List (Fin (n + 1))) (hstepExt : ρNext.Extends ρ)
    (hstepFree : ∀ k ∈ stepIns, ρ.toFun k = none)
    (hstepDiff : ∀ k, ρNext.toFun k ≠ ρ.toFun k → k ∈ stepIns)
    (hreplay : ∀ (isLast : Bool) (ss : List (AuxStep r ℓ)) (ins : List (Fin (n + 1))),
      replayStage (⟨⟨findIdxOf (i, j) (pairsOf π), findIdxOf_pairsOf_lt hπ hij⟩,
        isLast, hr, pr⟩ :: ss) ((i, j) :: ps) (insertAll ρ future) ins =
        replayStage ss ps (insertAll ρNext future) (stepIns ++ ins))
    (hrest : QueryPairsTrace ps ρNext ρ' h)
    (ih : ps ≠ [] → ∃ chunk : List (AuxStep r ℓ), StageChunkSpec π ρNext ρ' ps future chunk) :
    ∃ chunk : List (AuxStep r ℓ), StageChunkSpec π ρ ρ' ((i, j) :: ps) future chunk := by
  have hmem : (i, j) ∈ pairsOf π := mem_pairsOf_iff.mpr hij
  have hidx : findIdxOf (i, j) (pairsOf π) < r := findIdxOf_pairsOf_lt hπ hij
  cases ps with
  | nil =>
    have hEq := hrest.nil_eq
    subst hEq
    refine ⟨[⟨⟨findIdxOf (i, j) (pairsOf π), hidx⟩, true, hr, pr⟩], rfl, List.cons_ne_nil _ _,
      (fun _ h => by cases h), fun _ => rfl, by simp [getElem?_findIdxOf hmem], fun ins => ?_⟩
    refine ⟨stepIns, ?_, hstepFree, hstepDiff⟩
    rw [hreplay]
    rfl
  | cons q qs =>
    obtain ⟨ch, hlen, hchne, hinit, hlast, hmap, hrep⟩ := ih (List.cons_ne_nil _ _)
    refine ⟨⟨⟨findIdxOf (i, j) (pairsOf π), hidx⟩, false, hr, pr⟩ :: ch,
      by simp [hlen], List.cons_ne_nil _ _,
      dropLast_cons_endOfStage hchne rfl hinit,
      getLast_cons_endOfStage hchne hlast,
      by simp [getElem?_findIdxOf hmem, hmap], fun ins => ?_⟩
    obtain ⟨insNew, hrepEq, hfree, hdiff⟩ := hrep (stepIns ++ ins)
    refine ⟨insNew ++ stepIns, by rw [hreplay, hrepEq, List.append_assoc], ?_, ?_⟩
    · intro k hk
      rcases List.mem_append.mp hk with h1 | h2
      · have hkNext := hfree k h1
        cases hρk : ρ.toFun k with
        | none => rfl
        | some j₀ =>
          have hcontra := hstepExt k j₀ hρk
          rw [hkNext] at hcontra
          cases hcontra
      · exact hstepFree k h2
    · intro k hne
      by_cases hkEq : ρNext.toFun k = ρ.toFun k
      · exact List.mem_append_left _ (hdiff k (hkEq ▸ hne))
      · exact List.mem_append_right _ (hstepDiff k hkEq)

private theorem insert_mem_singleton_of_ne {ρ : PartialMatching (n + 1) n} {i k : Fin (n + 1)}
    {j : Fin n} (hj : ∀ i', ρ.toFun i' ≠ some j) (hne : (ρ.insert i j hj).toFun k ≠ ρ.toFun k) :
    k ∈ [i] := by
  by_cases hki : k = i
  · simp [hki]
  · exact absurd (PartialMatching.insert_toFun_ne ρ hj hki) hne

private theorem encodeStageChunk_both {r ℓ : ℕ} {π ρ ρ' : PartialMatching (n + 1) n}
    (hπ : π.size ≤ r) (hρℓ : ρ.freeHoles.card ≤ ℓ)
    {i i' : Fin (n + 1)} {j j' : Fin n} {ps future : List (Fin (n + 1) × Fin n)} {h : ℕ}
    (hij : π.toFun i = some j) (hi : ρ.toFun i = none) (hj' : ∀ i₀, ρ.toFun i₀ ≠ some j')
    (hj : ∀ i₀, (ρ.insert i j' hj').toFun i₀ ≠ some j)
    (hi' : (ρ.insert i j' hj').toFun i' = none)
    (rest : QueryPairsTrace ps ((ρ.insert i j' hj').insert i' j hj) ρ' h)
    (hfut : FreshPairs ρ' future)
    (ih : ps ≠ [] →
      ∃ chunk : List (AuxStep r ℓ),
        StageChunkSpec π ((ρ.insert i j' hj').insert i' j hj) ρ' ps future chunk) :
    ∃ chunk : List (AuxStep r ℓ), StageChunkSpec π ρ ρ' ((i, j) :: ps) future chunk := by
  let ρ₁ := ρ.insert i j' hj'
  let ρ₂ := ρ₁.insert i' j hj
  have hExt₁ := PartialMatching.extends_insert hi hj'
  have hExt₂ := PartialMatching.extends_insert hi' hj
  have hfut₂ := hfut.of_extends rest.extends
  have hfut₁ := hfut₂.of_extends hExt₂
  have hfutρ := hfut₁.of_extends hExt₁
  obtain ⟨hj'τ, hcomm₁⟩ := insertAll_insert_comm hi hj' hfut₁
  obtain ⟨hjτ, hcomm₂⟩ := insertAll_insert_comm hi' hj hfut₂
  have hiτ := insertAll_toFun_none_of_fresh_insert hi hj' hfut₁
  obtain ⟨hr, hhrEq⟩ := exists_holeRank_of_free hρℓ hfutρ hj'τ
  have hi'τ := insertAll_toFun_none_of_fresh_insert hi' hj hfut₂
  obtain ⟨pr, hprEq⟩ := exists_pigeonRank_of_free
    ((Finset.card_le_card (extends_freeHoles_subset hExt₁)).trans hρℓ) hfut₁ hi'τ
  have hjτ' : ∀ i₀, ((insertAll ρ future).insert i j' hj'τ).toFun i₀ ≠ some j := hcomm₁ ▸ hjτ
  have hprEq' : (((insertAll ρ future).insert i j' hj'τ).freePigeons.sort (· ≤ ·))[pr.val]? =
      some i' := hcomm₁ ▸ hprEq
  have hi'τ' : ((insertAll ρ future).insert i j' hj'τ).toFun i' = none := hcomm₁ ▸ hi'τ
  have hcomm₂' : insertAll ρ₂ future =
      ((insertAll ρ future).insert i j' hj'τ).insert i' j hjτ' := by
    rw [hcomm₂]
    refine PartialMatching.ext (funext fun k => ?_)
    by_cases hki' : k = i'
    · subst hki'
      simp
    · simp only [PartialMatching.insert_toFun_ne _ _ hki']
      exact congrArg (fun τ => τ.toFun k) hcomm₁
  have hi'ρ : ρ.toFun i' = none := by
    cases hρk : ρ.toFun i' with
    | none => rfl
    | some j₀ =>
      have hcontra := hExt₁ i' j₀ hρk
      rw [hi'] at hcontra
      cases hcontra
  refine encodeStageChunk_cons hπ hij hr pr [i', i] (hExt₂.trans hExt₁)
    (fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> assumption)
    (fun k hne => by
      by_cases hki' : k = i'
      · simp [hki']
      · by_cases hki : k = i
        · simp [hki]
        · exact absurd ((PartialMatching.insert_toFun_ne ρ₁ hj hki').trans
            (PartialMatching.insert_toFun_ne ρ hj' hki)) hne)
    (fun _ _ _ => ?_) rest ih
  rw [replayStage_both hiτ hhrEq hj'τ hjτ' hprEq' hi'τ', ← hcomm₂']
  rfl

private theorem encodeStageChunk {r ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {π ρ ρ' : PartialMatching (n + 1) n} (hπ : π.size ≤ r) (hρℓ : ρ.freeHoles.card ≤ ℓ)
    {ps future : List (Fin (n + 1) × Fin n)} {h : ℕ}
    (tr : QueryPairsTrace ps ρ ρ' h) (hne : ps ≠ [])
    (hsub : ∀ p ∈ ps, π.toFun p.1 = some p.2)
    (hfut : FreshPairs ρ' future) :
    ∃ chunk : List (AuxStep r ℓ), StageChunkSpec π ρ ρ' ps future chunk := by
  have hzeroH : Fin ℓ := ⟨0, hℓ⟩
  have hzeroP : Fin (ℓ + 1) := ⟨0, Nat.succ_pos ℓ⟩
  induction tr with
  | nil => exact absurd rfl hne
  | @skipBoth i j ps ρ ρ' h hi hj rest ih =>
    have hfutρ := hfut.of_extends rest.extends
    obtain ⟨j₀, hj₀ρ⟩ := Option.isSome_iff_exists.mp hi
    have hj₀ := insertAll_extends hfutρ _ _ hj₀ρ
    have hτj : ¬ ∀ i', (insertAll ρ future).toFun i' ≠ some j := by
      push Not at hj ⊢
      obtain ⟨i', hi'⟩ := hj
      exact ⟨i', insertAll_extends hfutρ _ _ hi'⟩
    exact encodeStageChunk_cons hπ (hsub (i, j) (List.mem_cons_self ..)) hzeroH hzeroP [] (.refl ρ)
      (fun _ h => by cases h) (fun _ h => absurd rfl h)
      (fun _ _ _ => replayStage_skipBoth hj₀ hτj) rest
      (fun hne' => ih hρℓ hne' (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hfut)
  | @holeOnly i j ps ρ ρ' h hi hj i' hi' rest ih =>
    have hExt₁ := PartialMatching.extends_insert hi' hj
    have hfut₁ := hfut.of_extends rest.extends
    have hfutρ := hfut₁.of_extends hExt₁
    obtain ⟨j₀, hj₀ρ⟩ := Option.isSome_iff_exists.mp hi
    have hj₀ := insertAll_extends hfutρ _ _ hj₀ρ
    obtain ⟨hjτ, hcomm⟩ := insertAll_insert_comm hi' hj hfut₁
    have hi'τ := insertAll_toFun_none_of_fresh_insert hi' hj hfut₁
    obtain ⟨pr, hprEq⟩ := exists_pigeonRank_of_free hρℓ hfutρ hi'τ
    refine encodeStageChunk_cons hπ (hsub (i, j) (List.mem_cons_self ..)) hzeroH pr [i'] hExt₁
      (fun k hk => List.mem_singleton.mp hk ▸ hi')
      (fun k hne => insert_mem_singleton_of_ne hj hne)
      (fun _ _ _ => ?_) rest
      (fun hne' => ih ((Finset.card_le_card (extends_freeHoles_subset hExt₁)).trans hρℓ) hne'
        (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hfut)
    rw [replayStage_holeOnly hj₀ hjτ hprEq hi'τ, ← hcomm]
    rfl
  | @pigeonOnly i j ps ρ ρ' h hi j' hj' hj rest ih =>
    have hExt₁ := PartialMatching.extends_insert hi hj'
    have hfut₁ := hfut.of_extends rest.extends
    have hfutρ := hfut₁.of_extends hExt₁
    obtain ⟨hj'τ, hcomm₁⟩ := insertAll_insert_comm hi hj' hfut₁
    have hiτ := insertAll_toFun_none_of_fresh_insert hi hj' hfut₁
    obtain ⟨hr, hhrEq⟩ := exists_holeRank_of_free hρℓ hfutρ hj'τ
    have hτ₁j : ¬ ∀ i', ((insertAll ρ future).insert i j' hj'τ).toFun i' ≠ some j := by
      rw [← hcomm₁]
      push Not at hj ⊢
      obtain ⟨i₀, hi₀⟩ := hj
      exact ⟨i₀, insertAll_extends hfut₁ _ _ hi₀⟩
    refine encodeStageChunk_cons hπ (hsub (i, j) (List.mem_cons_self ..)) hr hzeroP [i] hExt₁
      (fun k hk => List.mem_singleton.mp hk ▸ hi)
      (fun k hne => insert_mem_singleton_of_ne hj' hne)
      (fun _ _ _ => ?_) rest
      (fun hne' => ih ((Finset.card_le_card (extends_freeHoles_subset hExt₁)).trans hρℓ) hne'
        (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hfut)
    rw [replayStage_pigeonOnly hiτ hhrEq hj'τ hτ₁j, ← hcomm₁]
    rfl
  | @both i j ps ρ ρ' h hi j' hj' hj i' hi' rest ih =>
    have hExt :=
      (PartialMatching.extends_insert hi' hj).trans (PartialMatching.extends_insert hi hj')
    exact encodeStageChunk_both hπ hρℓ (hsub (i, j) (List.mem_cons_self ..)) hi hj' hj hi' rest hfut
      (fun hne' => ih ((Finset.card_le_card (extends_freeHoles_subset hExt)).trans hρℓ) hne'
        (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hfut)

/-- Predicate packaging the decoded inverse property of an auxiliary list for a `BadWitness`. -/
private def BadWitnessCodeSpec {r ℓ : ℕ} (F : List (PartialMatching (n + 1) n))
    (need : ℕ) (ρ : PartialMatching (n + 1) n) (future : List (Fin (n + 1) × Fin n))
    (aux : List (AuxStep r ℓ)) : Prop :=
  aux.length = need ∧
  splitStages aux ≠ [] ∧
  ∀ (ρBase : PartialMatching (n + 1) n) (ins : List (Fin (n + 1))),
    (∀ k ∈ ins, ρBase.toFun k = none) →
    (∀ k, ρ.toFun k ≠ ρBase.toFun k → k ∈ ins) →
    decodeChunks F (splitStages aux) (insertAll ρ future) ins = some ρBase

private theorem encodeBadWitness_last {r ℓ need : ℕ} {F : List (PartialMatching (n + 1) n)}
    (hF : ∀ π ∈ F, π.size ≤ r) (hℓ : 1 ≤ ℓ) {ρ π : PartialMatching (n + 1) n}
    (hneed : 1 ≤ need) (hfc : firstConsistent F ρ = some π)
    (hlen : need ≤ (unmatchedPairs ρ π).length) :
    ∃ aux : List (AuxStep r ℓ),
      BadWitnessCodeSpec F need ρ ((unmatchedPairs ρ π).take need) aux := by
  obtain ⟨hπF, hπcons⟩ := firstConsistent_mem_and_consistent hfc
  set ps := (unmatchedPairs ρ π).take need
  have hpsLen : ps.length = need := by simp [ps, List.length_take, Nat.min_eq_left hlen]
  have hpsNe : ps ≠ [] := by
    intro h
    rw [h] at hpsLen
    simp at hpsLen
    omega
  have hpsSub : ∀ p ∈ ps, π.toFun p.1 = some p.2 := fun p hp =>
    (mem_unmatchedPairs_iff.mp (List.mem_of_mem_take hp)).1
  obtain ⟨ch, hchLen, hchNe, hinit, hlast, hmap⟩ :=
    encodeLastChunk (ℓ := ℓ) hℓ (hF π hπF) hpsNe hpsSub
  have hsplit : splitStages ch = [ch] := by
    simpa [splitStages] using splitStages_append (rest := []) hchNe hinit (hlast hchNe)
  refine ⟨ch, hchLen.trans hpsLen, hsplit ▸ List.cons_ne_nil _ _,
    fun ρBase ins hinsFree hinsDiff => ?_⟩
  have hfresh : FreshPairs ρ ps :=
    (FreshPairs.unmatchedPairs hπcons).of_sublist (List.take_sublist need _)
  have hconsτ : (insertAll ρ ps).Consistent π := by
    intro i₁ i₂ j₁ j₂ h₁ h₂
    rcases (insertAll_toFun_eq_some_iff hfresh).mp h₁ with hρ₁ | hmem₁
    · exact hπcons i₁ i₂ j₁ j₂ hρ₁ h₂
    · have hπ₁ := hpsSub (i₁, j₁) hmem₁
      exact ⟨fun hi => Option.some.inj (hπ₁.symm.trans (hi ▸ h₂)),
        fun hj => π.inj hπ₁ (hj ▸ h₂)⟩
  have hfcτ : firstConsistent F (insertAll ρ ps) = some π :=
    firstConsistent_eq_of_extends hfc (insertAll_extends hfresh) hconsτ
  have herase : eraseAll (insertAll ρ ps) (ps.map Prod.fst) = ρ := by
    simpa [insertAll] using eraseAll_insertAll_append (ρ := ρ) (ps₁ := ps) (ps₂ := [])
      (by simpa using hfresh)
  rw [hsplit]
  conv_lhs => unfold decodeChunks
  simp only [hfcτ, hmap, herase]
  congr 1
  refine PartialMatching.ext (funext fun k => ?_)
  rw [eraseAll_toFun]
  split_ifs with hk
  · exact (hinsFree k hk).symm
  · by_contra hne
    exact hk (hinsDiff k hne)

private theorem encodeBadWitness_step {r ℓ need h : ℕ} {F : List (PartialMatching (n + 1) n)}
    (hF : ∀ π ∈ F, π.size ≤ r) (hℓ : 1 ≤ ℓ) {ρ ρ' π : PartialMatching (n + 1) n}
    (hρℓ : ρ.freeHoles.card ≤ ℓ) {future : List (Fin (n + 1) × Fin n)}
    (hfc : firstConsistent F ρ = some π) (hne : unmatchedPairs ρ π ≠ [])
    (hlt : (unmatchedPairs ρ π).length < need)
    (tr : QueryPairsTrace (unmatchedPairs ρ π) ρ ρ' h)
    (rest : BadWitness F (need - (unmatchedPairs ρ π).length) ρ' future)
    (ih : ∃ aux : List (AuxStep r ℓ),
      BadWitnessCodeSpec F (need - (unmatchedPairs ρ π).length) ρ' future aux) :
    ∃ aux : List (AuxStep r ℓ), BadWitnessCodeSpec F need ρ (unmatchedPairs ρ π ++ future) aux := by
  obtain ⟨hπF, hπcons⟩ := firstConsistent_mem_and_consistent hfc
  set ps := unmatchedPairs ρ π
  obtain ⟨auxRest, hauxLen, hauxSplitNe, hdecRest⟩ := ih
  have hpsSub : ∀ p ∈ ps, π.toFun p.1 = some p.2 := fun p hp =>
    (mem_unmatchedPairs_iff.mp hp).1
  obtain ⟨ch, hchLen, hchNe, hinit, hlast, hmap, hrep⟩ :=
    encodeStageChunk (ℓ := ℓ) hℓ (hF π hπF) hρℓ tr hne hpsSub rest.freshPairs
  have hsplit : splitStages (ch ++ auxRest) = ch :: splitStages auxRest :=
    splitStages_append hchNe hinit (hlast hchNe)
  refine ⟨ch ++ auxRest, ?_, hsplit ▸ List.cons_ne_nil _ _,
    fun ρBase ins hinsFree hinsDiff => ?_⟩
  · simp only [List.length_append, hchLen, hauxLen]
    omega
  have hbigFresh : FreshPairs ρ (ps ++ future) :=
    (BadWitness.step hfc hne hlt tr rest).freshPairs
  have hτExtπ : (insertAll ρ (ps ++ future)).Extends π := by
    intro i j hπ
    cases hρi : ρ.toFun i with
    | some j' =>
      have hjEq : j' = j := (hπcons i i j' j hρi hπ).mp rfl
      exact (insertAll_toFun_eq_some_iff hbigFresh).mpr (Or.inl (hjEq ▸ hρi))
    | none =>
      exact (insertAll_toFun_eq_some_iff hbigFresh).mpr
        (Or.inr (List.mem_append_left future (mem_unmatchedPairs_iff.mpr ⟨hπ, hρi⟩)))
  have hfcτ : firstConsistent F (insertAll ρ (ps ++ future)) = some π :=
    firstConsistent_eq_of_extends hfc (insertAll_extends hbigFresh)
      (PartialMatching.Consistent.of_extends (.refl _) hτExtπ)
  have herase := eraseAll_insertAll_append hbigFresh
  obtain ⟨insNew, hrepEq, hnewFree, hnewDiff⟩ := hrep ins
  cases hs : splitStages auxRest with
  | nil => exact absurd hs hauxSplitNe
  | cons c cs' =>
    rw [hsplit, hs]
    conv_lhs => unfold decodeChunks
    simp only [hfcτ, hmap, herase, hrepEq]
    rw [← hs]
    refine hdecRest ρBase (insNew ++ ins) ?_ ?_
    · intro k hk
      rcases List.mem_append.mp hk with h1 | h2
      · have hkρ := hnewFree k h1
        by_contra hneBase
        exact absurd (hinsFree k (hinsDiff k (hkρ.symm ▸ Ne.symm hneBase))) hneBase
      · exact hinsFree k h2
    · intro k hneBase
      by_cases hρk : ρ'.toFun k = ρ.toFun k
      · exact List.mem_append_right _ (hinsDiff k (hρk ▸ hneBase))
      · exact List.mem_append_left _ (hnewDiff k hρk)

private theorem encodeBadWitness {r ℓ : ℕ} {F : List (PartialMatching (n + 1) n)}
    (hF : ∀ π ∈ F, π.size ≤ r) (hℓ : 1 ≤ ℓ)
    {need : ℕ} {ρ : PartialMatching (n + 1) n} {future : List (Fin (n + 1) × Fin n)}
    (hρℓ : ρ.freeHoles.card ≤ ℓ) (w : BadWitness F need ρ future) :
    ∃ aux : List (AuxStep r ℓ), BadWitnessCodeSpec F need ρ future aux := by
  induction w with
  | last hneed hfc hlen => exact encodeBadWitness_last hF hℓ hneed hfc hlen
  | step hfc hne hlt tr rest ih =>
    exact encodeBadWitness_step hF hℓ hρℓ hfc hne hlt tr rest
      (ih ((Finset.card_le_card (extends_freeHoles_subset tr.extends)).trans hρℓ))

private theorem card_bad_canonTree_le {ρ₀ : PartialMatching (n + 1) n} {ℓ s r : ℕ}
    {F : List (PartialMatching (n + 1) n)}
    (hF : ∀ π ∈ F, π.size ≤ r) (hs1 : 1 ≤ s) (hsℓ : s ≤ ℓ) :
    ((ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height).card ≤
      (ρ₀.extensions (ℓ - s)).card * (2 * r * ℓ * (ℓ + 1)) ^ s := by
  set bad := (ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height
  have hex : ∀ ρ ∈ bad,
      ∃ code : PartialMatching (n + 1) n × (Fin s → AuxStep r ℓ),
        code.1 ∈ ρ₀.extensions (ℓ - s) ∧ decode F code = some ρ := by
    intro ρ hρ
    obtain ⟨hρExt, hbad⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hExt₀, hfreeρ⟩ := PartialMatching.mem_extensions_iff.mp hρExt
    obtain ⟨future, hw⟩ := exists_badWitness hs1 hbad
    obtain ⟨aux, hauxLen, -, hdec⟩ :=
      encodeBadWitness hF (hs1.trans hsℓ) (le_of_eq hfreeρ) hw
    let f : Fin s → AuxStep r ℓ := fun k => aux[k.val]'(hauxLen ▸ k.isLt)
    have hfList : List.ofFn f = aux := by
      refine List.ext_getElem (by simp [hauxLen]) fun i hi _ => ?_
      simp [f]
    have hfresh := hw.freshPairs
    have hρStarMem : insertAll ρ future ∈ ρ₀.extensions (ℓ - s) := by
      refine PartialMatching.mem_extensions_iff.mpr
        ⟨(insertAll_extends hfresh).trans hExt₀, ?_⟩
      rw [insertAll_freeHoles_card hfresh, hfreeρ, hw.length_eq]
    refine ⟨(insertAll ρ future, f), hρStarMem, ?_⟩
    unfold decode
    rw [hfList]
    exact hdec ρ [] (fun _ h => by cases h) (fun _ h => absurd rfl h)
  classical
  choose enc hencMem hencDec using fun (ρ : bad) => hex ρ.val ρ.property
  have hcardSub : bad.card = Fintype.card bad := (Fintype.card_coe bad).symm
  have htarget : Fintype.card ((ρ₀.extensions (ℓ - s)) × (Fin s → AuxStep r ℓ)) =
      (ρ₀.extensions (ℓ - s)).card * (2 * r * ℓ * (ℓ + 1)) ^ s := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, card_auxStep, Fintype.card_fin]
  rw [hcardSub, ← htarget]
  refine Fintype.card_le_of_injective
    (fun ρ : bad => (⟨(enc ρ).1, hencMem ρ⟩, (enc ρ).2)) ?_
  intro ρ₁ ρ₂ hEq
  have hcodeEq : enc ρ₁ = enc ρ₂ :=
    Prod.ext (congrArg (fun p => p.1.val) hEq) (congrArg (fun p => p.2) hEq)
  have h1 := hencDec ρ₁
  have h2 := hencDec ρ₂
  rw [hcodeEq] at h1
  exact Subtype.ext (Option.some.inj (h1.symm.trans h2))

/-- **Pigeonhole Switching Lemma (counting form)**: for any disjunction `F` of partial matchings
each of size `≤ r`, the number of `ℓ`-free-hole extensions `ρ` of `ρ₀` whose canonical tree has
height `≥ 2 * s` satisfies the Razborov switching bound. -/
theorem card_bad_canonTree_mul_pow_le {ρ₀ : PartialMatching (n + 1) n} {ℓ s r : ℕ}
    {F : List (PartialMatching (n + 1) n)}
    (hF : ∀ π ∈ F, π.size ≤ r) (hsℓ : s ≤ ℓ) (hℓ : ℓ ≤ ρ₀.freeHoles.card) :
    ((ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height).card *
        (ρ₀.freeHoles.card - ℓ + 1) ^ s ≤
      (ρ₀.extensions ℓ).card * (2 * r * (ℓ * (ℓ + 1)) ^ 2) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · simp
  set bad := (ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height
  have hinjCard := card_bad_canonTree_le (ρ₀ := ρ₀) hF hs1 hsℓ
  have hratio := PartialMatching.card_extensions_sub_mul_pow_le (ρ := ρ₀) hsℓ hℓ
  calc bad.card * (ρ₀.freeHoles.card - ℓ + 1) ^ s
      ≤ (ρ₀.extensions (ℓ - s)).card * (2 * r * ℓ * (ℓ + 1)) ^ s *
          (ρ₀.freeHoles.card - ℓ + 1) ^ s :=
        Nat.mul_le_mul_right _ hinjCard
    _ = (ρ₀.extensions (ℓ - s)).card * (ρ₀.freeHoles.card - ℓ + 1) ^ s *
          (2 * r * ℓ * (ℓ + 1)) ^ s := by ring
    _ ≤ (ρ₀.extensions ℓ).card * (ℓ * (ℓ + 1)) ^ s * (2 * r * ℓ * (ℓ + 1)) ^ s :=
        Nat.mul_le_mul_right _ hratio
    _ = (ρ₀.extensions ℓ).card * ((ℓ * (ℓ + 1)) * (2 * r * ℓ * (ℓ + 1))) ^ s := by
        rw [mul_assoc, ← mul_pow]
    _ = (ρ₀.extensions ℓ).card * (2 * r * (ℓ * (ℓ + 1)) ^ 2) ^ s := by
        congr 2
        ring

/-- Half-probability switching corollary: when `s ≤ ℓ` and `32 * r * ℓ ^ 4 ≤ ρ₀.freeHoles.card`,
at most a `2 ^ (-s)` fraction of `ℓ`-free-hole extensions have canonical tree height `≥ 2 * s`. -/
theorem two_pow_mul_card_bad_le {ρ₀ : PartialMatching (n + 1) n} {ℓ s r : ℕ}
    {F : List (PartialMatching (n + 1) n)}
    (hF : ∀ π ∈ F, π.size ≤ r) (hsℓ : s ≤ ℓ) (hparam : 32 * r * ℓ ^ 4 ≤ ρ₀.freeHoles.card) :
    2 ^ s * ((ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height).card ≤
      (ρ₀.extensions ℓ).card := by
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · simp
  by_cases hℓ : ℓ ≤ ρ₀.freeHoles.card
  · have hsw := card_bad_canonTree_mul_pow_le hF hsℓ hℓ
    set bad := (ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have hzero : (0 : ℕ) ^ s = 0 := Nat.zero_pow (by omega)
      simp only [mul_zero, zero_mul, hzero] at hsw
      have hpos : 0 < (ρ₀.freeHoles.card - ℓ + 1) ^ s := Nat.pow_pos (by omega)
      have hbad0 : bad.card = 0 := by
        rcases Nat.eq_zero_or_pos bad.card with h0 | hbp
        · exact h0
        · exact absurd hsw (not_le.mpr (Nat.mul_pos hbp hpos))
      simp [hbad0]
    · have hℓ1 : 1 ≤ ℓ := by omega
      have hbase : 2 * (2 * r * (ℓ * (ℓ + 1)) ^ 2) ≤ ρ₀.freeHoles.card - ℓ + 1 := by
        have h4 : 2 * (2 * r * (ℓ * (ℓ + 1)) ^ 2) ≤ 16 * r * ℓ ^ 4 := by
          have h1 : ℓ * (ℓ + 1) ≤ 2 * ℓ ^ 2 := by nlinarith
          have h2 : (ℓ * (ℓ + 1)) ^ 2 ≤ 4 * ℓ ^ 4 := by
            calc (ℓ * (ℓ + 1)) ^ 2 ≤ (2 * ℓ ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
              _ = 4 * ℓ ^ 4 := by ring
          calc 2 * (2 * r * (ℓ * (ℓ + 1)) ^ 2) = 4 * r * (ℓ * (ℓ + 1)) ^ 2 := by ring
            _ ≤ 4 * r * (4 * ℓ ^ 4) := Nat.mul_le_mul_left _ h2
            _ = 16 * r * ℓ ^ 4 := by ring
        have hℓpow : ℓ ≤ ℓ ^ 4 := le_self_pow₀ hℓ1 (by decide)
        have hℓ16 : ℓ ≤ 16 * r * ℓ ^ 4 := hℓpow.trans (Nat.le_mul_of_pos_left _ (by omega))
        have h32 : 32 * r * ℓ ^ 4 = 2 * (16 * r * ℓ ^ 4) := by ring
        omega
      have hpow : 2 ^ s * (2 * r * (ℓ * (ℓ + 1)) ^ 2) ^ s ≤ (ρ₀.freeHoles.card - ℓ + 1) ^ s := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left hbase s
      have hmul : 2 ^ s * bad.card * (2 * r * (ℓ * (ℓ + 1)) ^ 2) ^ s ≤
          (ρ₀.extensions ℓ).card * (2 * r * (ℓ * (ℓ + 1)) ^ 2) ^ s := by
        calc 2 ^ s * bad.card * (2 * r * (ℓ * (ℓ + 1)) ^ 2) ^ s
            = bad.card * (2 ^ s * (2 * r * (ℓ * (ℓ + 1)) ^ 2) ^ s) := by ring
          _ ≤ bad.card * (ρ₀.freeHoles.card - ℓ + 1) ^ s := Nat.mul_le_mul_left _ hpow
          _ ≤ (ρ₀.extensions ℓ).card * (2 * r * (ℓ * (ℓ + 1)) ^ 2) ^ s := hsw
      have hposBase : 0 < (2 * r * (ℓ * (ℓ + 1)) ^ 2) ^ s :=
        Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by omega) hrpos)
          (Nat.pow_pos (n := 2) (Nat.mul_pos (by omega) (by omega))))
      exact Nat.le_of_mul_le_mul_right hmul hposBase
  · have hemp : ρ₀.extensions ℓ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      obtain ⟨hExt, hfree⟩ := PartialMatching.mem_extensions_iff.mp hσ
      exact hℓ (hfree ▸ Finset.card_le_card (extends_freeHoles_subset hExt))
    simp [hemp]

/-- **Union-bound existence of a good matching restriction**: for any family `ℱ` of `< 2 ^ s`
disjunctions of partial matchings of size `≤ r`, when `s ≤ ℓ`, `ℓ ≤ ρ₀.freeHoles.card`, and
`32 * r * ℓ ^ 4 ≤ ρ₀.freeHoles.card`, there exists `ρ ∈ extensions ρ₀ ℓ` making every `F ∈ ℱ`
have canonical tree height strictly less than `2 * s`. -/
theorem exists_extension_canonTree_height_lt {ρ₀ : PartialMatching (n + 1) n} {ℓ s r : ℕ}
    {ℱ : Finset (List (PartialMatching (n + 1) n))}
    (hℱwidth : ∀ F ∈ ℱ, ∀ π ∈ F, π.size ≤ r) (hℱcard : ℱ.card < 2 ^ s)
    (hsℓ : s ≤ ℓ) (hℓ : ℓ ≤ ρ₀.freeHoles.card) (hparam : 32 * r * ℓ ^ 4 ≤ ρ₀.freeHoles.card) :
    ∃ ρ ∈ ρ₀.extensions ℓ, ∀ F ∈ ℱ, (canonTree F ρ).height < 2 * s := by
  set badAll := ℱ.biUnion fun F =>
    (ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height
  have hnonempty : 0 < (ρ₀.extensions ℓ).card :=
    Finset.card_pos.mpr (PartialMatching.extensions_nonempty (Nat.le_succ n) ρ₀ hℓ)
  have hlt : badAll.card < (ρ₀.extensions ℓ).card := by
    have hmul : 2 ^ s * badAll.card < 2 ^ s * (ρ₀.extensions ℓ).card := by
      calc 2 ^ s * badAll.card
          ≤ 2 ^ s * ∑ F ∈ ℱ, ((ρ₀.extensions ℓ).filter fun ρ =>
              2 * s ≤ (canonTree F ρ).height).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ F ∈ ℱ, 2 ^ s * ((ρ₀.extensions ℓ).filter fun ρ =>
              2 * s ≤ (canonTree F ρ).height).card := Finset.mul_sum ..
        _ ≤ ∑ _F ∈ ℱ, (ρ₀.extensions ℓ).card :=
            Finset.sum_le_sum fun F hF =>
              two_pow_mul_card_bad_le (hℱwidth F hF) hsℓ hparam
        _ = ℱ.card * (ρ₀.extensions ℓ).card := by simp
        _ < 2 ^ s * (ρ₀.extensions ℓ).card := Nat.mul_lt_mul_of_pos_right hℱcard hnonempty
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨ρ, hρmem, hρnotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ρ, hρmem, fun F hF => ?_⟩
  by_contra hge
  push Not at hge
  exact hρnotBad (Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_filter.mpr ⟨hρmem, hge⟩⟩)

end Cslib.Logic.PL.PHP
