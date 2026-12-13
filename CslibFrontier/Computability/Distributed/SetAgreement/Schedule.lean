/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic

/-!
# One-shot Immediate Snapshot (`IS`) schedules and ordered-partition enumeration

Formalizes one-shot Immediate Snapshot (`IS`) schedules as ordered partitions `(B₁, …, Bₖ)` of a
finite participating process set `U : Finset V` into nonempty pairwise-disjoint concurrent
write-scan blocks ([BorowskyGafni1997], §§3.4–3.5, p. 5), together with their prefix-union snapshot
evaluation (`blocksSnapshot`, `ISSchedule.snapshot`), computable `Fintype` enumeration
(`orderedPartitionsAux`, `allISchedules`), and full-system extension (`ISSchedule.extendToUniv`).

## Main definitions

* `Cslib.Distributed.SetAgreement.unionBlocks`, `Cslib.Distributed.SetAgreement.blocksSnapshot`:
  block-list union and prefix-union snapshot evaluation.
* `Cslib.Distributed.SetAgreement.ISSchedule`, `Cslib.Distributed.SetAgreement.ISSchedule.snapshot`:
  one-shot immediate-snapshot schedule (ordered partition of `U : Finset V`) and its induced
  per-process snapshot map.
* `Cslib.Distributed.SetAgreement.orderedPartitionsAux`,
  `Cslib.Distributed.SetAgreement.allISchedules`: computable enumeration of all ordered partitions
  of `U`.
* `Cslib.Distributed.SetAgreement.ISSchedule.empty`,
  `Cslib.Distributed.SetAgreement.ISSchedule.extendToUniv`: empty-set schedule and full-system
  schedule extension.

## Main results

* `Cslib.Distributed.SetAgreement.self_mem_blocksSnapshot`,
  `Cslib.Distributed.SetAgreement.blocksSnapshot_containment`,
  `Cslib.Distributed.SetAgreement.blocksSnapshot_immediacy`: Borowsky–Gafni axioms on raw block
  lists.
* `Cslib.Distributed.SetAgreement.mem_orderedPartitionsAux`,
  `Cslib.Distributed.SetAgreement.mem_allISchedules`: completeness of the ordered-partition
  enumeration.
* `Cslib.Distributed.SetAgreement.ISSchedule.snapshot_extendToUniv_of_mem`: extending an active-set
  schedule preserves snapshots of all participating processes.

## References

* [E. Borowsky, E. Gafni, *A Simple Algorithmically Reasoned Characterization of Wait-Free
  Computations*][BorowskyGafni1997]
-/

public section

namespace Cslib.Distributed.SetAgreement

open Finset

section OrderedPartitions

variable {V : Type*} [DecidableEq V]

/-- Union of a list of process blocks `B₁, …, Bₖ`. -/
@[expose]
def unionBlocks (bs : List (Finset V)) : Finset V :=
  bs.foldr (· ∪ ·) ∅

@[simp]
theorem unionBlocks_nil : unionBlocks ([] : List (Finset V)) = ∅ := rfl

@[simp]
theorem unionBlocks_cons (B : Finset V) (bs : List (Finset V)) :
    unionBlocks (B :: bs) = B ∪ unionBlocks bs := rfl

@[simp]
theorem unionBlocks_append (bs₁ bs₂ : List (Finset V)) :
    unionBlocks (bs₁ ++ bs₂) = unionBlocks bs₁ ∪ unionBlocks bs₂ := by
  induction bs₁ with
  | nil => simp only [List.nil_append, unionBlocks_nil, empty_union]
  | cons B bs₁ ih => simp only [List.cons_append, unionBlocks_cons, ih, union_assoc]

theorem mem_unionBlocks {bs : List (Finset V)} {p : V} :
    p ∈ unionBlocks bs ↔ ∃ B ∈ bs, p ∈ B := by
  induction bs with
  | nil => simp only [unionBlocks_nil, notMem_empty, List.not_mem_nil, false_and, exists_false]
  | cons B bs ih =>
    simp only [unionBlocks_cons, mem_union, ih, List.mem_cons, exists_eq_or_imp]

theorem disjoint_unionBlocks_right {B : Finset V} {bs : List (Finset V)} :
    Disjoint B (unionBlocks bs) ↔ ∀ C ∈ bs, Disjoint B C := by
  induction bs with
  | nil => simp
  | cons C bs ih =>
    simp only [unionBlocks_cons, disjoint_union_right, ih, List.mem_cons, forall_eq_or_imp]

theorem card_unionBlocks_of_pairwise_disjoint {bs : List (Finset V)}
    (hdisj : bs.Pairwise Disjoint) :
    #(unionBlocks bs) = (bs.map Finset.card).sum := by
  induction bs with
  | nil => rfl
  | cons B bs ih =>
    rw [List.pairwise_cons] at hdisj
    rw [unionBlocks_cons, card_union_of_disjoint (disjoint_unionBlocks_right.mpr hdisj.1),
      List.map_cons, List.sum_cons, ih hdisj.2]

theorem length_le_card_unionBlocks {bs : List (Finset V)}
    (hne : ∀ B ∈ bs, B.Nonempty) (hdisj : bs.Pairwise Disjoint) :
    bs.length ≤ #(unionBlocks bs) := by
  rw [card_unionBlocks_of_pairwise_disjoint hdisj]
  induction bs with
  | nil => simp only [List.length_nil, List.map_nil, List.sum_nil, le_refl]
  | cons B bs ih =>
    rw [List.pairwise_cons] at hdisj
    have hB : 1 ≤ #B := (hne B List.mem_cons_self).card_pos
    have htl := ih (fun C hC => hne C (List.mem_cons_of_mem B hC)) hdisj.2
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Prefix-union snapshot returned to process `p` by executing ordered concurrent blocks `bs`:
if `p` appears in block `Bⱼ`, `p` observes `B₁ ∪ ⋯ ∪ Bⱼ`; if `p ∉ unionBlocks bs`, `∅`. -/
@[expose]
def blocksSnapshot : List (Finset V) → V → Finset V
  | [], _ => ∅
  | B :: bs, p =>
    if p ∈ B then B
    else if p ∈ unionBlocks bs then B ∪ blocksSnapshot bs p
    else ∅

@[simp]
theorem blocksSnapshot_nil (p : V) : blocksSnapshot ([] : List (Finset V)) p = ∅ := rfl

theorem blocksSnapshot_of_notMem {bs : List (Finset V)} {p : V} (hp : p ∉ unionBlocks bs) :
    blocksSnapshot bs p = ∅ := by
  cases bs with
  | nil => rfl
  | cons B bs =>
    simp only [unionBlocks_cons, mem_union, not_or] at hp
    simp only [blocksSnapshot, hp.1, hp.2, ↓reduceIte]

theorem blocksSnapshot_cons_of_mem {B : Finset V} {bs : List (Finset V)} {p : V} (hp : p ∈ B) :
    blocksSnapshot (B :: bs) p = B := by
  simp only [blocksSnapshot, hp, ↓reduceIte]

theorem blocksSnapshot_cons_of_notMem {B : Finset V} {bs : List (Finset V)} {p : V}
    (hpB : p ∉ B) (hp : p ∈ unionBlocks bs) :
    blocksSnapshot (B :: bs) p = B ∪ blocksSnapshot bs p := by
  simp only [blocksSnapshot, hpB, hp, ↓reduceIte]

theorem blocksSnapshot_append_of_mem_left {bs₁ bs₂ : List (Finset V)} {p : V}
    (hp : p ∈ unionBlocks bs₁) :
    blocksSnapshot (bs₁ ++ bs₂) p = blocksSnapshot bs₁ p := by
  induction bs₁ with
  | nil => simp only [unionBlocks_nil, notMem_empty] at hp
  | cons B bs₁ ih =>
    by_cases hpB : p ∈ B
    · simp only [List.cons_append, blocksSnapshot_cons_of_mem hpB]
    · have hp₁ : p ∈ unionBlocks bs₁ := by
        simp only [unionBlocks_cons, mem_union, hpB, false_or] at hp
        exact hp
      have hp₁₂ : p ∈ unionBlocks (bs₁ ++ bs₂) := by
        simp only [unionBlocks_append, mem_union, hp₁, true_or]
      rw [List.cons_append, blocksSnapshot_cons_of_notMem hpB hp₁₂,
        blocksSnapshot_cons_of_notMem hpB hp₁, ih hp₁]

theorem self_mem_blocksSnapshot {bs : List (Finset V)} {p : V} (hp : p ∈ unionBlocks bs) :
    p ∈ blocksSnapshot bs p := by
  induction bs with
  | nil => simp only [unionBlocks_nil, notMem_empty] at hp
  | cons B bs ih =>
    by_cases hpB : p ∈ B
    · rw [blocksSnapshot_cons_of_mem hpB]
      exact hpB
    · have hp' : p ∈ unionBlocks bs := by
        simp only [unionBlocks_cons, mem_union, hpB, false_or] at hp
        exact hp
      rw [blocksSnapshot_cons_of_notMem hpB hp']
      exact mem_union_right B (ih hp')

theorem blocksSnapshot_subset_unionBlocks (bs : List (Finset V)) (p : V) :
    blocksSnapshot bs p ⊆ unionBlocks bs := by
  induction bs with
  | nil => simp only [blocksSnapshot_nil, unionBlocks_nil, Subset.refl]
  | cons B bs ih =>
    by_cases hpB : p ∈ B
    · rw [blocksSnapshot_cons_of_mem hpB, unionBlocks_cons]
      exact subset_union_left
    · by_cases hp : p ∈ unionBlocks bs
      · rw [blocksSnapshot_cons_of_notMem hpB hp, unionBlocks_cons]
        exact union_subset_union_right ih
      · rw [blocksSnapshot_of_notMem (by simp only [unionBlocks_cons, mem_union, hpB, hp, or_self,
          not_false_eq_true])]
        exact empty_subset _

theorem blocksSnapshot_containment {bs : List (Finset V)} {p q : V}
    (hp : p ∈ unionBlocks bs) (hq : q ∈ unionBlocks bs) :
    blocksSnapshot bs p ⊆ blocksSnapshot bs q ∨ blocksSnapshot bs q ⊆ blocksSnapshot bs p := by
  induction bs with
  | nil => simp only [unionBlocks_nil, notMem_empty] at hp
  | cons B bs ih =>
    by_cases hpB : p ∈ B
    · left
      rw [blocksSnapshot_cons_of_mem hpB]
      by_cases hqB : q ∈ B
      · rw [blocksSnapshot_cons_of_mem hqB]
      · have hq' : q ∈ unionBlocks bs := by
          simp only [unionBlocks_cons, mem_union, hqB, false_or] at hq
          exact hq
        rw [blocksSnapshot_cons_of_notMem hqB hq']
        exact subset_union_left
    · by_cases hqB : q ∈ B
      · right
        have hp' : p ∈ unionBlocks bs := by
          simp only [unionBlocks_cons, mem_union, hpB, false_or] at hp
          exact hp
        rw [blocksSnapshot_cons_of_mem hqB, blocksSnapshot_cons_of_notMem hpB hp']
        exact subset_union_left
      · have hp' : p ∈ unionBlocks bs := by
          simp only [unionBlocks_cons, mem_union, hpB, false_or] at hp
          exact hp
        have hq' : q ∈ unionBlocks bs := by
          simp only [unionBlocks_cons, mem_union, hqB, false_or] at hq
          exact hq
        rw [blocksSnapshot_cons_of_notMem hpB hp', blocksSnapshot_cons_of_notMem hqB hq']
        rcases ih hp' hq' with h | h
        · exact Or.inl (union_subset_union_right h)
        · exact Or.inr (union_subset_union_right h)

theorem blocksSnapshot_immediacy {bs : List (Finset V)} (hdisj : bs.Pairwise Disjoint) {p q : V}
    (hq : q ∈ unionBlocks bs) (hpq : p ∈ blocksSnapshot bs q) :
    blocksSnapshot bs p ⊆ blocksSnapshot bs q := by
  induction bs with
  | nil => simp only [unionBlocks_nil, notMem_empty] at hq
  | cons B bs ih =>
    rw [List.pairwise_cons] at hdisj
    by_cases hqB : q ∈ B
    · rw [blocksSnapshot_cons_of_mem hqB] at hpq ⊢
      rw [blocksSnapshot_cons_of_mem hpq]
    · have hq' : q ∈ unionBlocks bs := by
        simp only [unionBlocks_cons, mem_union, hqB, false_or] at hq
        exact hq
      rw [blocksSnapshot_cons_of_notMem hqB hq'] at hpq ⊢
      by_cases hpB : p ∈ B
      · rw [blocksSnapshot_cons_of_mem hpB]
        exact subset_union_left
      · have hp_mem : p ∈ blocksSnapshot bs q := (mem_union.mp hpq).resolve_left hpB
        have hp' : p ∈ unionBlocks bs := blocksSnapshot_subset_unionBlocks bs q hp_mem
        rw [blocksSnapshot_cons_of_notMem hpB hp']
        exact union_subset_union_right (ih hdisj.2 hq' hp_mem)

/-- A one-shot Immediate Snapshot (`IS`) schedule over active processes `U : Finset V`: an ordered
partition `(B₁, …, Bₖ)` of `U` into nonempty pairwise-disjoint concurrent write-scan blocks
([BorowskyGafni1997], §§3.4–3.5, p. 5). -/
@[ext]
structure ISSchedule (U : Finset V) where
  /-- Ordered list of concurrent write-then-snapshot blocks. -/
  blocks : List (Finset V)
  /-- Every block in the schedule is nonempty. -/
  blocks_nonempty : ∀ B ∈ blocks, B.Nonempty
  /-- Distinct blocks in the schedule are pairwise disjoint. -/
  blocks_pairwise_disjoint : blocks.Pairwise Disjoint
  /-- The union of all blocks equals the active process set `U`. -/
  union_blocks : unionBlocks blocks = U

instance instDecidableEqISSchedule (U : Finset V) : DecidableEq (ISSchedule U) :=
  fun π₁ π₂ => decidable_of_iff (π₁.blocks = π₂.blocks) ISSchedule.ext_iff.symm

/-- Auxiliary enumeration of ordered partitions of `rem` of length at most `k`. -/
@[expose]
def orderedPartitionsAux : ℕ → Finset V → Finset (List (Finset V))
  | 0, rem => if rem = ∅ then {[]} else ∅
  | k + 1, rem =>
    (if rem = ∅ then {[]} else ∅) ∪
      (rem.powerset.filter Finset.Nonempty).biUnion fun B =>
        (orderedPartitionsAux k (rem \ B)).image (B :: ·)

theorem mem_orderedPartitionsAux {k : ℕ} {rem : Finset V} {bs : List (Finset V)} :
    bs ∈ orderedPartitionsAux k rem ↔
      bs.length ≤ k ∧ (∀ B ∈ bs, B.Nonempty) ∧ bs.Pairwise Disjoint ∧ unionBlocks bs = rem := by
  induction k generalizing rem bs with
  | zero =>
    simp only [orderedPartitionsAux, Nat.le_zero, List.length_eq_zero_iff]
    split_ifs with hrem
    · subst hrem
      constructor
      · intro h
        rw [mem_singleton.mp h]
        exact ⟨rfl, by simp, List.Pairwise.nil, rfl⟩
      · rintro ⟨rfl, -, -, -⟩
        exact mem_singleton_self []
    · simp only [notMem_empty, false_iff, not_and]
      rintro rfl _ _ hu
      exact hrem hu.symm
  | succ k ih =>
    simp only [orderedPartitionsAux, mem_union, mem_biUnion, mem_filter, mem_powerset, mem_image]
    cases bs with
    | nil =>
      constructor
      · rintro (h | ⟨B, -, tl, -, hcons⟩)
        · split_ifs at h with hrem
          · exact ⟨Nat.zero_le _, by simp, List.Pairwise.nil, hrem.symm⟩
          · exact absurd h (notMem_empty _)
        · cases hcons
      · rintro ⟨-, -, -, hu⟩
        left
        have hrem : rem = ∅ := hu.symm
        simp only [hrem, ↓reduceIte, mem_singleton]
    | cons B tl =>
      constructor
      · rintro (h | ⟨B', ⟨hB'sub, hB'ne⟩, tl', htl', hcons⟩)
        · split_ifs at h <;> simp at h
        · obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
          obtain ⟨hlen, hne, hdisj, hu⟩ := ih.mp htl'
          have hdisjB : Disjoint B' (unionBlocks tl') := by
            rw [hu]
            exact disjoint_sdiff_self_right
          exact ⟨Nat.succ_le_succ hlen, List.forall_mem_cons.mpr ⟨hB'ne, hne⟩,
            List.pairwise_cons.mpr ⟨disjoint_unionBlocks_right.mp hdisjB, hdisj⟩,
            by rw [unionBlocks_cons, hu, union_sdiff_of_subset hB'sub]⟩
      · rintro ⟨hlen, hne, hdisj, hu⟩
        right
        rw [List.pairwise_cons] at hdisj
        have hBne : B.Nonempty := hne B List.mem_cons_self
        have hBsub : B ⊆ rem := by
          rw [← hu, unionBlocks_cons]
          exact subset_union_left
        have hdisjB : Disjoint B (unionBlocks tl) := disjoint_unionBlocks_right.mpr hdisj.1
        have hu_tl : unionBlocks tl = rem \ B := by
          rw [← hu, unionBlocks_cons, union_sdiff_cancel_left hdisjB]
        exact ⟨B, ⟨hBsub, hBne⟩, tl, ih.mpr ⟨Nat.le_of_succ_le_succ hlen,
          (List.forall_mem_cons.mp hne).2, hdisj.2, hu_tl⟩, rfl⟩

/-- Computable `Finset` of all one-shot `IS` schedules on `U`. -/
@[expose]
def allISchedules (U : Finset V) : Finset (ISSchedule U) :=
  (orderedPartitionsAux #U U).attach.map
    ⟨fun (x : {bs // bs ∈ orderedPartitionsAux #U U}) =>
      ({ blocks := x.val
         blocks_nonempty := by
           obtain ⟨-, hne, -, -⟩ := mem_orderedPartitionsAux.mp x.property
           exact hne
         blocks_pairwise_disjoint := by
           obtain ⟨-, -, hdisj, -⟩ := mem_orderedPartitionsAux.mp x.property
           exact hdisj
         union_blocks := by
           obtain ⟨-, -, -, hu⟩ := mem_orderedPartitionsAux.mp x.property
           exact hu } : ISSchedule U),
     fun _ _ h => Subtype.ext (congrArg ISSchedule.blocks h)⟩

theorem mem_allISchedules {U : Finset V} (π : ISSchedule U) : π ∈ allISchedules U := by
  unfold allISchedules
  rw [mem_map]
  have hlen : π.blocks.length ≤ #U := by
    have h := length_le_card_unionBlocks π.blocks_nonempty π.blocks_pairwise_disjoint
    rwa [π.union_blocks] at h
  have hbs : π.blocks ∈ orderedPartitionsAux #U U :=
    mem_orderedPartitionsAux.mpr ⟨hlen, π.blocks_nonempty, π.blocks_pairwise_disjoint,
      π.union_blocks⟩
  exact ⟨⟨π.blocks, hbs⟩, mem_attach _ _, rfl⟩

instance instFintypeISSchedule (U : Finset V) : Fintype (ISSchedule U) where
  elems := allISchedules U
  complete := mem_allISchedules

/-- The unique one-shot `IS` schedule on the empty process set `∅`. -/
@[expose]
def ISSchedule.empty : ISSchedule (∅ : Finset V) where
  blocks := []
  blocks_nonempty _ h := nomatch h
  blocks_pairwise_disjoint := List.Pairwise.nil
  union_blocks := rfl

@[simp]
theorem ISSchedule.blocks_eq_nil_of_empty (π : ISSchedule (∅ : Finset V)) : π.blocks = [] := by
  cases h : π.blocks with
  | nil => rfl
  | cons B bs =>
    have hne := π.blocks_nonempty B (h ▸ List.mem_cons_self)
    have hu := π.union_blocks
    rw [h, unionBlocks_cons, union_eq_empty] at hu
    exact absurd hu.1 hne.ne_empty

instance instUniqueISScheduleEmpty : Unique (ISSchedule (∅ : Finset V)) where
  default := ISSchedule.empty
  uniq π := ISSchedule.ext π.blocks_eq_nil_of_empty

/-- Snapshot set observed by process `p` in one-shot `IS` schedule `π : ISSchedule U`. -/
@[expose]
def ISSchedule.snapshot {U : Finset V} (π : ISSchedule U) (p : V) : Finset V :=
  blocksSnapshot π.blocks p

theorem ISSchedule.snapshot_of_notMem {U : Finset V} (π : ISSchedule U) {p : V} (hp : p ∉ U) :
    π.snapshot p = ∅ :=
  blocksSnapshot_of_notMem fun h => hp (π.union_blocks ▸ h)

theorem ISSchedule.self_mem_snapshot {U : Finset V} (π : ISSchedule U) {p : V} (hp : p ∈ U) :
    p ∈ π.snapshot p :=
  self_mem_blocksSnapshot (π.union_blocks.symm ▸ hp)

theorem ISSchedule.snapshot_subset {U : Finset V} (π : ISSchedule U) (p : V) :
    π.snapshot p ⊆ U := by
  have h := blocksSnapshot_subset_unionBlocks π.blocks p
  rwa [π.union_blocks] at h

theorem ISSchedule.snapshot_containment {U : Finset V} (π : ISSchedule U) {p q : V}
    (hp : p ∈ U) (hq : q ∈ U) :
    π.snapshot p ⊆ π.snapshot q ∨ π.snapshot q ⊆ π.snapshot p :=
  blocksSnapshot_containment (π.union_blocks.symm ▸ hp) (π.union_blocks.symm ▸ hq)

theorem ISSchedule.snapshot_immediacy {U : Finset V} (π : ISSchedule U) {p q : V}
    (hq : q ∈ U) (hpq : p ∈ π.snapshot q) :
    π.snapshot p ⊆ π.snapshot q :=
  blocksSnapshot_immediacy π.blocks_pairwise_disjoint (π.union_blocks.symm ▸ hq) hpq

/-- Extend an `IS` schedule on `U` to all of `Finset.univ` by scheduling all remaining processes
`univ \ U` concurrently in a single trailing block (when `(univ \ U).Nonempty`). -/
@[expose]
def ISSchedule.extendToUniv [Fintype V] {U : Finset V}
    (π : ISSchedule U) : ISSchedule (univ : Finset V) :=
  if hrem : (univ \ U).Nonempty then
    { blocks := π.blocks ++ [univ \ U]
      blocks_nonempty := fun B hB => by
        rcases List.mem_append.mp hB with hB | hB
        · exact π.blocks_nonempty B hB
        · rw [List.mem_singleton.mp hB]
          exact hrem
      blocks_pairwise_disjoint := by
        rw [List.pairwise_append]
        refine ⟨π.blocks_pairwise_disjoint, List.pairwise_singleton _ _, fun A hA C hC => ?_⟩
        rw [List.mem_singleton.mp hC]
        have hAU : A ⊆ U := by
          rw [← π.union_blocks]
          intro x hx
          exact mem_unionBlocks.mpr ⟨A, hA, hx⟩
        exact Disjoint.mono_left hAU disjoint_sdiff_self_right
      union_blocks := by
        rw [unionBlocks_append, π.union_blocks, unionBlocks_cons, unionBlocks_nil, union_empty,
          union_sdiff_of_subset (subset_univ U)] }
  else
    have hU : U = univ := by
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hrem
      exact Subset.antisymm (subset_univ U) hrem
    hU ▸ π

theorem ISSchedule.snapshot_extendToUniv_of_mem [Fintype V]
    {U : Finset V} (π : ISSchedule U) {p : V} (hp : p ∈ U) :
    π.extendToUniv.snapshot p = π.snapshot p := by
  unfold ISSchedule.extendToUniv
  split_ifs with hrem
  · exact blocksSnapshot_append_of_mem_left (π.union_blocks.symm ▸ hp)
  · have hU : U = univ := by
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hrem
      exact Subset.antisymm (subset_univ U) hrem
    subst hU
    rfl

end OrderedPartitions

end Cslib.Distributed.SetAgreement
