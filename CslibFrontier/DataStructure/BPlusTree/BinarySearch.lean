/-
Copyright (c) 2027 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.BPlusTree.Rank
public import CslibFrontier.Foundations.Data.List.Bisect
import CslibFrontier.DataStructure.MultiWay.Basic

/-!
# Binary in-node search in B+-trees

`lookupM` and `rankM` scan the separators of an interior node and the entries of a leaf from the
left. This file gives the variants that search both by bisection. The trees are the B+-trees of
`Cslib.DataStructure.BPlusTree`; the bisection and the proofs here are original to this
development.

The search itself is `Cslib.bisectM` of `Foundations.Data.List.Bisect`: given a test that holds
on a prefix of a list and fails after it, it returns the length of that prefix.

* In an interior node, `slotBinM` bisects the separators with the test "the separator is at most
  the query". The prefix is the separators that `slotM` passes, so its length is the position of
  the child to enter.
* In a leaf, `leafSlotBinM` bisects the entries with the test "the key is below the query". The
  length of the prefix is the rank of the query in the leaf. Lookup reads the entry at that
  position and spends one more comparison to test its key for equality.

As in `Lookup`, each operation is defined once over a monad `m` with a comparator
`le : α → α → m Bool`, and the pure operations are the `Id` instantiations. There is no
node-visit action. The separators and the entries are held in lists, so bisection saves
comparisons and nothing else. Costs are stated in `Comparisons.BinarySearch`.

Bisection is correct only when the test holds on a prefix (`Cslib.idRun_bisectM`). Under the
search invariant the separators of a node are strictly increasing
(`SearchInvariant.pairwise_separators`) and the entries of a leaf are sorted, which gives
`lookupBin_eq_lookup` and `rankBin_eq_rank`; these hold in particular on well-formed trees. On
other inputs the binary operations are unspecified.

`lookupBinM` and `rankBinM` use well-founded recursion and are not exposed. `lookupBinM_leaf`
and `lookupBinM_node`, and `rankBinM_leaf` and `rankBinM_node` are their equations.

## Main definitions

* `slotBinM`, `slotBin`: binary search among the separators of a node.
* `leafSlotBinM`: binary search among the entries of a leaf.
* `lookupBinM`, `lookupBin`, `containsBinM`, `containsBin`: lookup and the membership test by
  binary in-node search.
* `rankBinM`, `rankBin`: rank by binary in-node search.

## Main results

* `map_slotBinM`, `map_leafSlotBinM`, `map_lookupBinM`, `map_containsBinM`,
  `map_rankBinM`: a monad morphism commutes with the operations.
* `slotBin_eq_slot`: on increasing separators, binary and linear separator search agree.
* `lookupBin_eq_lookup`, `containsBin_eq_contains`, `rankBin_eq_rank`: under the search
  invariant, the operations by binary in-node search are `lookup`, `contains` and `rank`.
-/

public section

universe w

namespace Cslib.DataStructure.BPlusTree

open Cslib.SortedAssoc (leI)

section Polymorphic

variable {α β γ : Type} {m : Type → Type w} [Monad m]

/-- Binary search among the separators of a node: the number of leading separators that are at
most `k`, which is the position of the child a search for `k` enters. One comparison per
probe. -/
@[expose] def slotBinM (le : α → α → m Bool) (k : α) (rest : List (Branch α β)) : m ℕ :=
  bisectM (fun e => le e.1 k) rest

/-- Binary search among the entries of a leaf: the number of leading entries whose key is below
`k`. One comparison per probe. -/
@[expose] def leafSlotBinM (le : α → α → m Bool) (k : α) (entries : List (α × β)) : m ℕ :=
  bisectM (fun e => do return !(← le k e.1)) entries

/-- Lookup with binary in-node search. At an interior node, search the separators and descend
into the child at the position found, counting the first child as the zeroth. In a leaf, search
the entries for the first key not below `k` and test it for equality with one more
comparison. -/
def lookupBinM (le : α → α → m Bool) (k : α) : BPlusTree α β → m (Option β)
  | .leaf entries => do
    let i ← leafSlotBinM le k entries
    match entries[i]? with
    | some e => do if ← le e.1 k then pure (some e.2) else pure none
    | none => pure none
  | .node first rest => do
    let i ← slotBinM le k rest
    match _ : (node first rest).children[i]? with
    | some c => lookupBinM le k c
    | none => pure none
termination_by tr => sizeOf tr
decreasing_by exact sizeOf_lt_of_mem_children (List.mem_of_getElem? ‹_›)

/-- Membership test with binary in-node search: whether lookup succeeds. -/
@[expose] def containsBinM (le : α → α → m Bool) (k : α) (tr : BPlusTree α β) : m Bool := do
  return (← lookupBinM le k tr).isSome

/-- Rank with binary in-node search. At an interior node, search the separators, add the pure
sizes of the children before the position found, and descend into the child at that position.
In a leaf, the rank is the position found by the search of the entries. Sizes of subtrees are
uncharged client computation, as in `rankM`. -/
def rankBinM (le : α → α → m Bool) (k : α) : BPlusTree α β → m ℕ
  | .leaf entries => leafSlotBinM le k entries
  | .node first rest => do
    let i ← slotBinM le k rest
    let below ← (match _ : (node first rest).children[i]? with
      | some c => rankBinM le k c
      | none => pure 0)
    return (((node first rest).children.take i).map size).sum + below
termination_by tr => sizeOf tr
decreasing_by exact sizeOf_lt_of_mem_children (List.mem_of_getElem? ‹_›)

/-- Lookup in a leaf: search the entries and test the key found for equality. -/
theorem lookupBinM_leaf (le : α → α → m Bool) (k : α) (entries : List (α × β)) :
    lookupBinM le k (.leaf entries) = (do
      let i ← leafSlotBinM le k entries
      match entries[i]? with
      | some e => do if ← le e.1 k then pure (some e.2) else pure none
      | none => pure none) := by
  rw [lookupBinM]
  rfl

/-- Lookup at an interior node: search the separators and descend into the child found. -/
theorem lookupBinM_node (le : α → α → m Bool) (k : α) (first : BPlusTree α β)
    (rest : List (Branch α β)) :
    lookupBinM le k (.node first rest) = (do
      let i ← slotBinM le k rest
      match (node first rest).children[i]? with
      | some c => lookupBinM le k c
      | none => pure none) := by
  rw [lookupBinM]
  refine bind_congr fun i => ?_
  split <;> split <;> simp_all

/-- Rank in a leaf is the position found by the search of its entries. -/
theorem rankBinM_leaf (le : α → α → m Bool) (k : α) (entries : List (α × β)) :
    rankBinM le k (.leaf entries) = leafSlotBinM le k entries := by
  rw [rankBinM]

/-- Rank at an interior node: search the separators, count the children before the position
found, and descend into the child at that position. -/
theorem rankBinM_node (le : α → α → m Bool) (k : α) (first : BPlusTree α β)
    (rest : List (Branch α β)) :
    rankBinM le k (.node first rest) = (do
      let i ← slotBinM le k rest
      let below ← (match (node first rest).children[i]? with
        | some c => rankBinM le k c
        | none => pure 0)
      return (((node first rest).children.take i).map size).sum + below) := by
  rw [rankBinM]
  refine bind_congr fun i => ?_
  congr 1
  split <;> split <;> simp_all

end Polymorphic

section Transfer

open Cslib (IsMonadHom)

variable {α β γ : Type} {m n : Type → Type*} [Monad m] [Monad n]
  {f : {γ : Type} → m γ → n γ}

/-- A monad morphism commutes with the binary separator search. -/
theorem map_slotBinM (hf : IsMonadHom m n f) (le : α → α → m Bool) (k : α)
    (rest : List (Branch α β)) :
    f (slotBinM le k rest) = slotBinM (fun a b => f (le a b)) k rest :=
  map_bisectM hf _ rest

/-- A monad morphism commutes with the binary search of a leaf. -/
theorem map_leafSlotBinM (hf : IsMonadHom m n f) (le : α → α → m Bool) (k : α)
    (entries : List (α × β)) :
    f (leafSlotBinM le k entries) = leafSlotBinM (fun a b => f (le a b)) k entries := by
  simp [leafSlotBinM, map_bisectM hf, hf.map_bind, hf.map_pure]

private theorem map_childOpt {δ : Type} (hf : IsMonadHom m n f) (d : δ)
    {g₁ : BPlusTree α β → m δ} {g₂ : BPlusTree α β → n δ} {first : BPlusTree α β}
    {rest : List (Branch α β)} (ih : ∀ c ∈ (node first rest).children, f (g₁ c) = g₂ c) (i : ℕ) :
    f (match (node first rest).children[i]? with | some c => g₁ c | none => pure d) =
      match (node first rest).children[i]? with | some c => g₂ c | none => pure d := by
  rcases hc : (node first rest).children[i]? with _ | c
  · exact hf.map_pure d
  · exact ih c (List.mem_of_getElem? hc)

/-- A monad morphism commutes with lookup by binary in-node search. -/
theorem map_lookupBinM (hf : IsMonadHom m n f) (le : α → α → m Bool) (k : α)
    (tr : BPlusTree α β) :
    f (lookupBinM le k tr) = lookupBinM (fun a b => f (le a b)) k tr := by
  induction tr with
  | leaf entries =>
    simp only [lookupBinM_leaf, hf.map_bind, map_leafSlotBinM hf]
    refine bind_congr fun i => ?_
    rcases entries[i]? with _ | e <;> simp [hf.map_bind, hf.map_pure, apply_ite f]
  | node first rest ihf ihr =>
    have ih : ∀ c ∈ (node first rest).children,
        f (lookupBinM le k c) = lookupBinM (fun a b => f (le a b)) k c :=
      fun _ hc => MultiWay.forall_mem_children (child := Branch.child)
        (P := fun c => f (lookupBinM le k c) = lookupBinM (fun a b => f (le a b)) k c) ihf ihr hc
    simp only [lookupBinM_node, hf.map_bind, map_slotBinM hf, map_childOpt hf none ih]

/-- A monad morphism commutes with the membership test by binary in-node search. -/
theorem map_containsBinM (hf : IsMonadHom m n f) (le : α → α → m Bool) (k : α)
    (tr : BPlusTree α β) :
    f (containsBinM le k tr) = containsBinM (fun a b => f (le a b)) k tr := by
  simp [containsBinM, hf.map_bind, hf.map_pure, map_lookupBinM hf]

/-- A monad morphism commutes with rank by binary in-node search. -/
theorem map_rankBinM (hf : IsMonadHom m n f) (le : α → α → m Bool) (k : α)
    (tr : BPlusTree α β) :
    f (rankBinM le k tr) = rankBinM (fun a b => f (le a b)) k tr := by
  induction tr with
  | leaf entries => simp only [rankBinM_leaf, map_leafSlotBinM hf]
  | node first rest ihf ihr =>
    have ih : ∀ c ∈ (node first rest).children,
        f (rankBinM le k c) = rankBinM (fun a b => f (le a b)) k c :=
      fun _ hc => MultiWay.forall_mem_children (child := Branch.child)
        (P := fun c => f (rankBinM le k c) = rankBinM (fun a b => f (le a b)) k c) ihf ihr hc
    simp only [rankBinM_node, hf.map_bind, hf.map_pure, map_slotBinM hf, map_childOpt hf 0 ih]

end Transfer

section Pure

variable {α β γ : Type} [LinearOrder α] {t : ℕ} {tr : BPlusTree α β}

/-- Pure binary separator search: the `Id` instantiation of `slotBinM`. -/
def slotBin (k : α) (rest : List (Branch α β)) : ℕ := Id.run (slotBinM leI k rest)

/-- Pure lookup by binary in-node search: the `Id` instantiation of `lookupBinM`. -/
def lookupBin (k : α) (tr : BPlusTree α β) : Option β := Id.run (lookupBinM leI k tr)

/-- Pure membership test by binary in-node search: the `Id` instantiation of `containsBinM`. -/
def containsBin (k : α) (tr : BPlusTree α β) : Bool := Id.run (containsBinM leI k tr)

/-- Pure rank by binary in-node search: the `Id` instantiation of `rankBinM`. -/
def rankBin (k : α) (tr : BPlusTree α β) : ℕ := Id.run (rankBinM leI k tr)

/-- `slotBin` is the `Id` instantiation of `slotBinM`. -/
theorem slotBin_def (k : α) (rest : List (Branch α β)) :
    slotBin k rest = Id.run (slotBinM leI k rest) := (rfl)

/-- `lookupBin` is the `Id` instantiation of `lookupBinM`. -/
theorem lookupBin_def (k : α) : lookupBin k tr = Id.run (lookupBinM leI k tr) := (rfl)

/-- `containsBin` is the `Id` instantiation of `containsBinM`. -/
theorem containsBin_def (k : α) : containsBin k tr = Id.run (containsBinM leI k tr) := (rfl)

/-- `rankBin` is the `Id` instantiation of `rankBinM`. -/
theorem rankBin_def (k : α) : rankBin k tr = Id.run (rankBinM leI k tr) := (rfl)

/-- Membership by binary in-node search is success of the lookup. -/
@[simp] theorem containsBin_eq_isSome_lookupBin (k : α) :
    containsBin k tr = (lookupBin k tr).isSome := (rfl)

/-! ### Agreement with linear search -/

/-- On increasing separators, binary search finds the position that linear search finds. On other
lists it is unspecified. -/
theorem slotBin_eq_slot (k : α) {rest : List (Branch α β)}
    (hs : rest.Pairwise fun a b => a.1 ≤ b.1) : slotBin k rest = slot k rest := by
  rw [slot_eq_length_takeWhile, slotBin, slotBinM,
    idRun_bisectM _ (hs.imp fun {a b} hab => by
      simpa [leI] using fun (hb : b.1 ≤ k) => hab.trans hb)]
  simp [leI]

/-- On a sorted leaf, the binary search of the entries returns the rank of the query. -/
private theorem idRun_leafSlotBinM {entries : List (α × β)} (h : entries.IsSortedAssoc) (k : α) :
    Id.run (leafSlotBinM leI k entries) = SortedAssoc.rank k entries := by
  rw [SortedAssoc.rank_eq_length_takeWhile h, leafSlotBinM,
    idRun_bisectM _ (h.pairwise.imp fun {a b} hab => by
      simpa [leI] using fun (hb : b.1 < k) => hab.trans hb)]
  simp [leI, ← not_le]

/-- The scan of a list for a key, through the number of leading keys below the query: the entry
at that position is the only candidate. -/
private theorem idRun_lookupM_eq_getElem? (k : α) (l : List (α × β)) :
    Id.run (SortedAssoc.lookupM leI k l) =
      ((l[(l.takeWhile fun p => decide (p.1 < k)).length]?).filter
        fun e => decide (e.1 ≤ k)).map Prod.snd := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k', v⟩ := p
    rw [SortedAssoc.idRun_lookupM_cons]
    by_cases hk : k ≤ k'
    · by_cases hk' : k' ≤ k
      · simp [hk, hk', not_lt.2 hk]
      · simp [hk, hk', not_lt.2 hk, lt_of_not_ge hk']
    · simp [hk, lt_of_not_ge hk, ih]

/-- The separators of a node under the search invariant are strictly increasing: a child among
the branches has a key, which is at least its separator and below every later one. -/
theorem SearchInvariant.pairwise_separators {first : BPlusTree α β} {rest : List (Branch α β)}
    (h : SearchInvariant t (.node first rest)) : rest.Pairwise fun a b => a.1 < b.1 :=
  h.separated.pairwise.imp_of_mem fun {a _} ha _ hab => by
    obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos (l := a.child.toList)
      ((h.occupied a.child (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))).size_pos h.two_le)
    exact (h.separated.le_of_mem ha hp).trans_lt (hab p hp)

/-- Lookup by binary in-node search in a leaf: the entry at the position found by the search,
when its key is at most the query. -/
theorem lookupBin_leaf (k : α) (entries : List (α × β)) :
    lookupBin k (.leaf entries) =
      ((entries[Id.run (leafSlotBinM leI k entries)]?).filter
        fun e => decide (e.1 ≤ k)).map Prod.snd := by
  simp only [lookupBin, lookupBinM_leaf, Id.run_bind]
  rcases entries[Id.run (leafSlotBinM leI k entries)]? with _ | ⟨k', v⟩
  · rfl
  · by_cases hk : k' ≤ k
    · simp [leI, hk]
    · simp [leI, hk, lt_of_not_ge hk]

/-- Lookup by binary in-node search at an interior node descends into the child at the position
found by the search. -/
theorem lookupBin_node (k : α) (first : BPlusTree α β) (rest : List (Branch α β)) :
    lookupBin k (.node first rest) =
      (node first rest).children[slotBin k rest]?.bind (lookupBin k) := by
  simp only [lookupBin, slotBin, lookupBinM_node, Id.run_bind]
  rcases (node first rest).children[Id.run (slotBinM leI k rest)]? with _ | c <;> rfl

/-- Rank by binary in-node search in a leaf is the position found by the search. -/
theorem rankBin_leaf (k : α) (entries : List (α × β)) :
    rankBin k (.leaf entries) = Id.run (leafSlotBinM leI k entries) := by
  rw [rankBin, rankBinM_leaf]

/-- Rank by binary in-node search at an interior node: the sizes of the children before the
position found by the search, and the rank in the child at that position. -/
theorem rankBin_node (k : α) (first : BPlusTree α β) (rest : List (Branch α β)) :
    rankBin k (.node first rest) =
      (((node first rest).children.take (slotBin k rest)).map size).sum +
        ((node first rest).children[slotBin k rest]?.map (rankBin k)).getD 0 := by
  simp only [rankBin, slotBin, rankBinM_node, Id.run_bind]
  rcases (node first rest).children[Id.run (slotBinM leI k rest)]? with _ | c <;>
    simp [rankBin]

/-- Linear lookup at a node, through the position found by the separator search. -/
private theorem lookup_node_eq_slot (k : α) (first : BPlusTree α β) (rest : List (Branch α β)) :
    lookup k (.node first rest) = (node first rest).children[slot k rest]?.bind (lookup k) := by
  induction rest generalizing first with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨s, c⟩ := e
    by_cases hk : s ≤ k
    · simpa [hk] using ih c
    · simp [hk]

/-- Linear rank at a node, through the position found by the separator search. -/
private theorem rank_node_eq_slot (k : α) (first : BPlusTree α β) (rest : List (Branch α β)) :
    rank k (.node first rest) =
      (((node first rest).children.take (slot k rest)).map size).sum +
        ((node first rest).children[slot k rest]?.map (rank k)).getD 0 := by
  induction rest generalizing first with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨s, c⟩ := e
    by_cases hk : s ≤ k
    · simp [hk, ih c]
      omega
    · simp [hk]

private theorem eq_of_searchInvariant {δ : Type} {f g : BPlusTree α β → δ} (k : α)
    (hleaf : ∀ entries : List (α × β), entries.IsSortedAssoc →
      f (.leaf entries) = g (.leaf entries))
    (hnode : ∀ first rest, slotBin k rest = slot k rest →
      (∀ (i : ℕ), ∀ c ∈ (node first rest).children[i]?, f c = g c) →
      f (.node first rest) = g (.node first rest))
    (h : SearchInvariant t tr) : f tr = g tr := by
  induction tr with
  | leaf entries => exact hleaf entries (by simpa using h.sorted)
  | node first rest ihf ihr =>
    refine hnode first rest
      (slotBin_eq_slot k (h.pairwise_separators.imp fun hab => hab.le)) fun _ c hc => ?_
    have hmem := List.mem_of_getElem? hc
    exact MultiWay.forall_mem_children (child := Branch.child)
      (P := fun c => SearchInvariant t c → f c = g c) ihf ihr hmem (h.child hmem)

/-- Under the search invariant, in particular on a well-formed tree, lookup by binary in-node
search is lookup. -/
theorem lookupBin_eq_lookup (h : SearchInvariant t tr) (k : α) : lookupBin k tr = lookup k tr :=
  eq_of_searchInvariant k
    (fun entries hs => by
      rw [lookupBin_leaf, lookup_leaf, idRun_lookupM_eq_getElem?, idRun_leafSlotBinM hs,
        SortedAssoc.rank_eq_length_takeWhile hs])
    (fun first rest hs ih => by
      rw [lookupBin_node, lookup_node_eq_slot, hs]
      rcases hc : (node first rest).children[slot k rest]? with _ | c
      · rfl
      · simp [ih _ c hc]) h

/-- Under the search invariant, the membership test by binary in-node search is `contains`. -/
theorem containsBin_eq_contains (h : SearchInvariant t tr) (k : α) :
    containsBin k tr = contains k tr := by
  rw [containsBin_eq_isSome_lookupBin, lookupBin_eq_lookup h, contains_eq_isSome_lookup]

/-- Under the search invariant, in particular on a well-formed tree, rank by binary in-node
search is rank. -/
theorem rankBin_eq_rank (h : SearchInvariant t tr) (k : α) : rankBin k tr = rank k tr :=
  eq_of_searchInvariant k
    (fun entries hs => by
      rw [rankBin_leaf, rank_leaf, idRun_leafSlotBinM hs, SortedAssoc.idRun_rankM hs])
    (fun first rest hs ih => by
      rw [rankBin_node, rank_node_eq_slot, hs]
      rcases hc : (node first rest).children[slot k rest]? with _ | c
      · rfl
      · simp [ih _ c hc]) h

end Pure

end Cslib.DataStructure.BPlusTree
