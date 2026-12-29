/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.DA.Reachable
public import CslibFrontier.Foundations.Data.List.Sort
public import Mathlib.Data.FinEnum
public import Mathlib.Data.List.Lex

/-!
# Computable Moore Partition Refinement and Shortest Distinguishing Words

This module implements computable BFS reachable-state pruning, Moore's partition-refinement
algorithm, and global shortest distinguishing-word extraction for complete finite deterministic
automata (`Cslib.Automata.DA.FinAcc`) over finite alphabets
([Moore1956]; [BassinoDavidNicaud2009, Sections 2.2--2.3]).

Every public definition and typeclass instance is completely computable (zero `noncomputable`
declarations) and runs without any semantic equivalence oracle:

1. **Numbering-independent partitions.** `Refines`, `SamePartition`, `partitionBlocks`, and
   `blockCount` compare state colorings modulo block renumbering.
2. **Computable BFS reachability.** Requiring only `[Fintype State] [DecidableEq State]` and
   `[FinEnum α]` (without needing `[FinEnum State]`), `reachableList` and `reachableFinDA` prune
   unreachable states into an accessible DFA on `Fin M.reachableList.length`.
3. **Materialized `Vector`-backed Moore refinement.** `initPartitionVec` and `refinePartitionVec`
   sort successor-block signatures lexicographically into contiguous block indices stored in
   `Vector ℕ n`, proving `k`-equivalence (`mooreRoundVec_eq_iff`) and `n - b` / `n - 2`
   stabilization bounds (`mooreRoundVec_stabilizes_at_sub`, `mooreRoundVec_stabilizes_at_sub_two`).
4. **Early-terminating trace and shortest distinguishing words.** `mooreTrace` halts once
   `blockCount` stops growing; `distinguishingWord` backtracks from the first split round to return
   `none` iff states are equivalent, `some []` iff acceptance differs, and a global shortest
   distinguishing word of length at most `mooreStrictRefinements` otherwise.

Scope note: this module proves algorithmic correctness, `k`-equivalence, `n - b` / `n - 2`
refinement-round bounds, and shortest distinguishing-word optimality
([BassinoDavidNicaud2009, Sections 2.2--2.3]); it does not formalize Word-RAM running-time bounds
or the Section 3 average-case analysis.

## Main definitions

* `Refines`, `SamePartition`, `partitionBlocks`, `blockCount`: numbering-independent partition
  refinement, equality, block-set view, and block count on a finite type.
* `idxOfSortVec`: materialized `Vector ℕ n` canonical ascending value numbering via
  `List.insertSortedUnique`.
* `reachableList`, `reachableIndex`, `reachableFinDA`: computable BFS reachable-state enumeration
  and accessible indexed DFA on `Fin M.reachableList.length`.
* `initPartitionVec`, `mooreSignatureVec`, `refinePartitionVec`, `mooreRoundVec`: materialized
  `Vector ℕ n` Moore partition-refinement operators via sorted successor-block signatures.
* `mooreTraceLoop`, `mooreTrace`, `mooreFinalVec`, `mooreRounds`, `mooreInitialBlocks`,
  `mooreStrictRefinements`, `mooreFinalPartition`: early-terminating refinement trace and
  stabilized partition without a semantic equivalence oracle.
* `Distinguishes`, `distinguishingWordOfTrace`, `distinguishingWord`: distinguishability predicate
  and shortest distinguishing-word extractor from the refinement trace.

## Main results

* `samePartition_iff_partitionBlocks_eq`, `card_partitionBlocks_eq_blockCount`,
  `blockCount_lt_of_refines_not_samePartition`, `samePartition_iff_blockCount_eq_of_refines`:
  numbering-independent partition equivalence and strict block-count growth under strict
  refinement.
* `idxOfSortVec_eq_iff`, `image_idxOfSortVec`, `blockCount_idxOfSortVec`: equality
  characterization, contiguous `0, ..., card - 1` range, and block count of `idxOfSortVec`.
* `mem_reachableList_iff_mem_reachable`, `language_reachableFinDA`, `reachable_reachableFinDA`:
  exactness and language preservation of BFS reachable-state pruning.
* `mooreRoundVec_eq_iff`, `samePartition_mooreRoundVec_of_le`, `mooreRoundVec_stabilizes_at_sub`,
  `mooreRoundVec_stabilizes_at_sub_two`: `k`-equivalence, fixed-point propagation, and `n - b` /
  `n - 2` stabilization bounds.
* `mooreStrictRefinements_le_sub`, `mooreStrictRefinements_minimal`, `mooreFinalPartition_eq_iff`:
  minimality and semantic exactness of the early-terminating refinement loop.
* `distinguishingWord_eq_none_iff`, `distinguishingWord_eq_some_nil_iff`,
  `distinguishingWord_spec`, `length_distinguishingWord_le_rounds`: soundness, completeness,
  round-0 characterization, and global length optimality of `distinguishingWord`.

## References

* [F. Bassino, J. David, and C. Nicaud, *On the Average Complexity of Moore's State Minimization
  Algorithm*, STACS 2009, LIPIcs Vol. 3, pp. 123--134][BassinoDavidNicaud2009]
* [E. F. Moore, *Gedanken-Experiments on Sequential Machines*, Automata Studies, Annals of
  Mathematics Studies No. 34, pp. 129--153][Moore1956]
-/

public section

namespace Cslib.Automata.DA.FinAcc

open Cslib Cslib.Automata Cslib.Automata.Acceptor

/-! ### 1. Numbering-independent partitions and canonical sorting -/

section Partitions

variable {R : Type*}

/-- Partition `π'` refines partition `π` when equal `π'`-labels force equal `π`-labels. -/
@[expose] def Refines (π' π : R → ℕ) : Prop :=
  ∀ p q : R, π' p = π' q → π p = π q

/-- Two state-coloring maps induce the same partition iff they identify the same pairs of
states (independent of block numbering). -/
@[expose] def SamePartition (π₁ π₂ : R → ℕ) : Prop :=
  ∀ p q : R, π₁ p = π₁ q ↔ π₂ p = π₂ q

/-- Computable decidability of numbering-independent partition equality on a finite type. -/
instance instDecidableSamePartition [Fintype R] (π₁ π₂ : R → ℕ) :
    Decidable (SamePartition π₁ π₂) :=
  inferInstanceAs (Decidable (∀ p q : R, π₁ p = π₁ q ↔ π₂ p = π₂ q))

/-- Set of nonempty equivalence-class blocks induced by `π`, independent of block numbering. -/
@[expose] def partitionBlocks [Fintype R] [DecidableEq R] (π : R → ℕ) : Finset (Finset R) :=
  Finset.univ.image fun q => Finset.univ.filter fun r => π r = π q

/-- Number of distinct blocks attained by `π` on `R`. -/
@[expose] def blockCount [Fintype R] (π : R → ℕ) : ℕ :=
  (Finset.univ.image π).card

/-- Canonical numbering of the distinct values of `f : Fin n → β` in strictly ascending order
`0, ..., card - 1`, materialized as a `Vector ℕ n` so the sorted duplicate-free value list is
computed once per call via `List.insertSortedUnique`. -/
@[expose] def idxOfSortVec {n : ℕ} {β : Type*} [LinearOrder β] (f : Fin n → β) : Vector ℕ n :=
  let vals : Vector β n := Vector.ofFn f
  let sorted := vals.toList.foldr List.insertSortedUnique []
  Vector.ofFn fun q => sorted.idxOf vals[q]

private theorem idxOfSortVec_getElem {n : ℕ} {β : Type*} [LinearOrder β] (f : Fin n → β)
    (q : Fin n) :
    (idxOfSortVec f)[q] =
      ((Vector.ofFn f).toList.foldr List.insertSortedUnique []).idxOf (f q) := by
  simp only [idxOfSortVec, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]

private theorem length_foldr_insertSortedUnique_toList_ofFn {n : ℕ} {β : Type*} [LinearOrder β]
    (f : Fin n → β) :
    ((Vector.ofFn f).toList.foldr List.insertSortedUnique []).length =
      (Finset.univ.image f).card := by
  rw [← List.toFinset_card_of_nodup (Cslib.ForMathlib.List.nodup_foldr_insertSortedUnique _)]
  congr 1
  ext x
  simp only [List.mem_toFinset, Cslib.ForMathlib.List.mem_foldr_insertSortedUnique,
    Vector.mem_toList_iff, Vector.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]

/-- Two coordinates receive the same canonical index in `idxOfSortVec f` iff `f` takes the same
value on them. -/
theorem idxOfSortVec_eq_iff {n : ℕ} {β : Type*} [LinearOrder β] (f : Fin n → β)
    (p q : Fin n) : (idxOfSortVec f)[p] = (idxOfSortVec f)[q] ↔ f p = f q := by
  let sorted := (Vector.ofFn f).toList.foldr List.insertSortedUnique []
  have hmem : ∀ i : Fin n, f i ∈ sorted := fun i =>
    (Cslib.ForMathlib.List.mem_foldr_insertSortedUnique _ _).mpr
      (Vector.mem_toList_iff.mpr (Vector.mem_ofFn.mpr ⟨i, rfl⟩))
  have hp : sorted.idxOf (f p) < sorted.length := List.idxOf_lt_length_of_mem (hmem p)
  have hq : sorted.idxOf (f q) < sorted.length := List.idxOf_lt_length_of_mem (hmem q)
  rw [idxOfSortVec_getElem, idxOfSortVec_getElem]
  refine ⟨fun h => ?_, congrArg sorted.idxOf⟩
  have heq : sorted.idxOf (f p) = sorted.idxOf (f q) := h
  calc f p = sorted[sorted.idxOf (f p)]'hp := (List.getElem_idxOf hp).symm
    _ = sorted[sorted.idxOf (f q)]'hq := by simp only [heq]
    _ = f q := List.getElem_idxOf hq

private theorem idxOfSortVec_lt_card {n : ℕ} {β : Type*} [LinearOrder β] (f : Fin n → β)
    (q : Fin n) : (idxOfSortVec f)[q] < (Finset.univ.image f).card := by
  rw [idxOfSortVec_getElem]
  have hmem : f q ∈ (Vector.ofFn f).toList.foldr List.insertSortedUnique [] :=
    (Cslib.ForMathlib.List.mem_foldr_insertSortedUnique _ _).mpr
      (Vector.mem_toList_iff.mpr (Vector.mem_ofFn.mpr ⟨q, rfl⟩))
  have hlt := List.idxOf_lt_length_of_mem hmem
  rwa [length_foldr_insertSortedUnique_toList_ofFn] at hlt

/-- The entries of `idxOfSortVec f` cover the contiguous range `0, ..., card - 1`. -/
theorem image_idxOfSortVec {n : ℕ} {β : Type*} [LinearOrder β] (f : Fin n → β) :
    Finset.univ.image (idxOfSortVec f).get = Finset.range (Finset.univ.image f).card := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    exact idxOfSortVec_lt_card f q
  · intro hk
    let sorted := (Vector.ofFn f).toList.foldr List.insertSortedUnique []
    have hk' : k < sorted.length := by rwa [length_foldr_insertSortedUnique_toList_ofFn]
    have hmem : sorted[k]'hk' ∈ (Vector.ofFn f).toList :=
      (Cslib.ForMathlib.List.mem_foldr_insertSortedUnique _ _).mp (List.getElem_mem hk')
    obtain ⟨q, hq⟩ := Vector.mem_ofFn.mp (Vector.mem_toList_iff.mp hmem)
    refine ⟨q, ?_⟩
    change (idxOfSortVec f)[q] = k
    rw [idxOfSortVec_getElem, hq]
    exact (Cslib.ForMathlib.List.nodup_foldr_insertSortedUnique _).idxOf_getElem k hk'

/-- The block count of `idxOfSortVec f` equals the number of distinct values of `f`. -/
@[scoped grind =]
theorem blockCount_idxOfSortVec {n : ℕ} {β : Type*} [LinearOrder β] (f : Fin n → β) :
    blockCount (idxOfSortVec f).get = (Finset.univ.image f).card := by
  rw [blockCount, image_idxOfSortVec, Finset.card_range]

/-- Reflexivity of `SamePartition`. -/
theorem SamePartition.refl (π : R → ℕ) : SamePartition π π :=
  fun _ _ => Iff.rfl

/-- Symmetry of `SamePartition`. -/
theorem SamePartition.symm {π₁ π₂ : R → ℕ} (h : SamePartition π₁ π₂) : SamePartition π₂ π₁ :=
  fun p q => (h p q).symm

/-- Transitivity of `SamePartition`. -/
theorem SamePartition.trans {π₁ π₂ π₃ : R → ℕ}
    (h₁ : SamePartition π₁ π₂) (h₂ : SamePartition π₂ π₃) : SamePartition π₁ π₃ :=
  fun p q => (h₁ p q).trans (h₂ p q)

private theorem eq_of_partitionBlocks_eq [Fintype R] [DecidableEq R] {π₁ π₂ : R → ℕ}
    (heq : partitionBlocks π₁ = partitionBlocks π₂) {p q : R} (hpq : π₁ p = π₁ q) :
    π₂ p = π₂ q := by
  have hmem : (Finset.univ.filter fun r => π₁ r = π₁ p) ∈ partitionBlocks π₂ := by
    rw [← heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hmem
  have hp : p ∈ Finset.univ.filter fun r => π₂ r = π₂ s := by
    rw [hs]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hq : q ∈ Finset.univ.filter fun r => π₂ r = π₂ s := by
    rw [hs]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hpq.symm
  exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm

/-- Two colorings induce the same partition iff they have the same set of equivalence-class
blocks. -/
theorem samePartition_iff_partitionBlocks_eq [Fintype R] [DecidableEq R] (π₁ π₂ : R → ℕ) :
    SamePartition π₁ π₂ ↔ partitionBlocks π₁ = partitionBlocks π₂ := by
  constructor
  · intro h
    refine Finset.image_congr fun q _ => ?_
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h r q
  · intro heq p q
    exact ⟨eq_of_partitionBlocks_eq heq, eq_of_partitionBlocks_eq heq.symm⟩

/-- The number of blocks in `partitionBlocks π` equals `blockCount π`. -/
@[scoped grind =]
theorem card_partitionBlocks_eq_blockCount [Fintype R] [DecidableEq R] (π : R → ℕ) :
    (partitionBlocks π).card = blockCount π := by
  let mkBlock : ℕ → Finset R := fun k => Finset.univ.filter fun r => π r = k
  have himg : partitionBlocks π = (Finset.univ.image π).image mkBlock := by
    rw [partitionBlocks, Finset.image_image]
    rfl
  rw [himg, blockCount]
  refine Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq => ?_
  obtain ⟨q₁, -, rfl⟩ := Finset.mem_image.mp hk₁
  have hmem : q₁ ∈ mkBlock k₂ := by
    rw [← heq]
    simp only [mkBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Finset.mem_filter.mp hmem).2

/-- A partition on `R` has at most `Fintype.card R` blocks. -/
theorem blockCount_le_card [Fintype R] (π : R → ℕ) : blockCount π ≤ Fintype.card R := by
  simpa only [blockCount, Finset.card_univ] using Finset.card_image_le (s := Finset.univ) (f := π)

scoped grind_pattern blockCount_le_card => blockCount π

private theorem extend_apply_of_refines {π' π : R → ℕ} (h : Refines π' π) (r : R) :
    Function.extend π' π (fun _ => 0) (π' r) = π r := by
  classical
  have hex : ∃ r' : R, π' r' = π' r := ⟨r, rfl⟩
  simp only [Function.extend_def, hex, ↓reduceDIte]
  exact h _ r (Classical.choose_spec hex)

/-- A refining partition has at least as many blocks as the coarser partition. -/
theorem blockCount_le_of_refines [Fintype R] {π' π : R → ℕ} (h : Refines π' π) :
    blockCount π ≤ blockCount π' := by
  let g := Function.extend π' π (fun _ => 0)
  have hsub : Finset.univ.image π ⊆ (Finset.univ.image π').image g := by
    intro x hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr
      ⟨π' r, Finset.mem_image_of_mem π' (Finset.mem_univ r), extend_apply_of_refines h r⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- A strictly finer partition has strictly more blocks. -/
theorem blockCount_lt_of_refines_not_samePartition [Fintype R] {π' π : R → ℕ}
    (href : Refines π' π) (hne : ¬ SamePartition π' π) :
    blockCount π < blockCount π' := by
  have hexPair : ∃ p q : R, π p = π q ∧ π' p ≠ π' q := by
    by_contra hall
    push Not at hall
    exact hne fun p q => ⟨href p q, fun hpq => hall p q hpq⟩
  obtain ⟨p, q, hpq, hne'⟩ := hexPair
  let g := Function.extend π' π (fun _ => 0)
  have hsub : Finset.univ.image π ⊆ ((Finset.univ.image π').erase (π' q)).image g := by
    intro x hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    by_cases hrq : π' r = π' q
    · refine Finset.mem_image.mpr ⟨π' p,
        Finset.mem_erase.mpr ⟨hne', Finset.mem_image_of_mem π' (Finset.mem_univ p)⟩, ?_⟩
      exact (extend_apply_of_refines href p).trans (hpq.trans (href r q hrq).symm)
    · refine Finset.mem_image.mpr ⟨π' r,
        Finset.mem_erase.mpr ⟨hrq, Finset.mem_image_of_mem π' (Finset.mem_univ r)⟩, ?_⟩
      exact extend_apply_of_refines href r
  calc blockCount π
    _ ≤ (((Finset.univ.image π').erase (π' q)).image g).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ.image π').erase (π' q)).card := Finset.card_image_le
    _ < (Finset.univ.image π').card :=
      Finset.card_erase_lt_of_mem (Finset.mem_image_of_mem π' (Finset.mem_univ q))

/-- Under refinement, two partitions coincide (independent of numbering) iff they have the same
number of blocks. -/
theorem samePartition_iff_blockCount_eq_of_refines [Fintype R] {π' π : R → ℕ}
    (href : Refines π' π) : SamePartition π' π ↔ blockCount π = blockCount π' := by
  constructor
  · intro hsame
    exact le_antisymm (blockCount_le_of_refines href)
      (blockCount_le_of_refines fun p q hpq => (hsame p q).mpr hpq)
  · intro hcard
    by_contra hne
    exact (blockCount_lt_of_refines_not_samePartition href hne).ne hcard

end Partitions

/-! ### 2. Computable BFS reachable-state pruning -/

section Reachable

variable {State α : Type*} [DecidableEq State]

/-- One breadth-first expansion step appending unseen one-letter successors without duplicates. -/
@[expose] def reachStepList (alpha : List α) (tr : State → α → State) (xs : List State) :
    List State :=
  let nexts := (xs.flatMap fun q => alpha.map (tr q)).dedup
  xs ++ nexts.filter (· ∉ xs)

/-- Early-terminating breadth-first reachability loop halting once a step adds no new states. -/
@[expose] def reachLoop (alpha : List α) (tr : State → α → State) :
    ℕ → List State → List State
  | 0, xs => xs
  | fuel + 1, xs =>
    let ys := reachStepList alpha tr xs
    if ys.length = xs.length then xs else reachLoop alpha tr fuel ys

private theorem prefix_reachStepList (alpha : List α) (tr : State → α → State) (xs : List State) :
    xs <+: reachStepList alpha tr xs :=
  List.prefix_append xs _

private theorem nodup_reachStepList (alpha : List α) (tr : State → α → State) {xs : List State}
    (hxs : xs.Nodup) : (reachStepList alpha tr xs).Nodup := by
  refine List.nodup_append.mpr ⟨hxs, (List.nodup_dedup _).filter _, fun x hx y hy hxy => ?_⟩
  subst hxy
  exact of_decide_eq_true (List.mem_filter.mp hy).2 hx

private theorem closed_of_length_reachStepList_eq (alpha : List α) (tr : State → α → State)
    {xs : List State} (hlen : (reachStepList alpha tr xs).length = xs.length) :
    ∀ p ∈ xs, ∀ a ∈ alpha, tr p a ∈ xs := by
  intro p hp a ha
  have hnil : ((xs.flatMap fun q => alpha.map (tr q)).dedup.filter (· ∉ xs)) = [] := by
    have hlen' : xs.length +
        ((xs.flatMap fun q => alpha.map (tr q)).dedup.filter (· ∉ xs)).length = xs.length := by
      simpa only [reachStepList, List.length_append] using hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  by_contra hnot
  have hmem : tr p a ∈ (xs.flatMap fun q => alpha.map (tr q)).dedup := by
    rw [List.mem_dedup, List.mem_flatMap]
    exact ⟨p, hp, List.mem_map.mpr ⟨a, ha, rfl⟩⟩
  have hfilt : tr p a ∈ (xs.flatMap fun q => alpha.map (tr q)).dedup.filter (· ∉ xs) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true hnot⟩
  rw [hnil] at hfilt
  exact List.not_mem_nil hfilt

private theorem prefix_reachLoop (alpha : List α) (tr : State → α → State) (fuel : ℕ)
    (xs : List State) : xs <+: reachLoop alpha tr fuel xs := by
  induction fuel generalizing xs with
  | zero => exact List.prefix_refl xs
  | succ fuel ih =>
    simp only [reachLoop]
    split_ifs
    · exact List.prefix_refl xs
    · exact (prefix_reachStepList alpha tr xs).trans (ih _)

private theorem nodup_reachLoop (alpha : List α) (tr : State → α → State) (fuel : ℕ)
    {xs : List State} (hxs : xs.Nodup) : (reachLoop alpha tr fuel xs).Nodup := by
  induction fuel generalizing xs with
  | zero => exact hxs
  | succ fuel ih =>
    simp only [reachLoop]
    split_ifs
    · exact hxs
    · exact ih (nodup_reachStepList alpha tr hxs)

private theorem reachLoop_sound (M : DA.FinAcc State α) (alpha : List α) (fuel : ℕ)
    {xs : List State} (hxs : ∀ q ∈ xs, ∃ w : List α, M.mtr M.start w = q) :
    ∀ q ∈ reachLoop alpha M.tr fuel xs, ∃ w : List α, M.mtr M.start w = q := by
  induction fuel generalizing xs with
  | zero => exact hxs
  | succ fuel ih =>
    simp only [reachLoop]
    split_ifs
    · exact hxs
    · refine ih fun q hq => ?_
      rcases List.mem_append.mp hq with hq | hq
      · exact hxs q hq
      · obtain ⟨p, hp, hpa⟩ := List.mem_flatMap.mp (List.mem_dedup.mp (List.mem_filter.mp hq).1)
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hpa
        obtain ⟨w, rfl⟩ := hxs p hp
        exact ⟨w ++ [a], FLTS.mtr_concat_eq⟩

private theorem reachLoop_closed [Fintype State] (alpha : List α) (tr : State → α → State)
    (fuel : ℕ) {xs : List State} (hxs : xs.Nodup)
    (hfuel : Fintype.card State ≤ xs.length + fuel) :
    ∀ p ∈ reachLoop alpha tr fuel xs, ∀ a ∈ alpha, tr p a ∈ reachLoop alpha tr fuel xs := by
  induction fuel generalizing xs with
  | zero =>
    intro p _ a _
    have hcard : xs.toFinset.card = Fintype.card State := by
      refine le_antisymm (Finset.card_le_univ _) ?_
      rw [List.toFinset_card_of_nodup hxs]
      omega
    exact List.mem_toFinset.mp (Finset.eq_univ_of_card xs.toFinset hcard ▸ Finset.mem_univ (tr p a))
  | succ fuel ih =>
    simp only [reachLoop]
    split_ifs with hlen
    · exact closed_of_length_reachStepList_eq alpha tr hlen
    · have hle := (prefix_reachStepList alpha tr xs).length_le
      exact ih (nodup_reachStepList alpha tr hxs) (by omega)

variable [Fintype State] [FinEnum α]

/-- Computable duplicate-free list of all states reachable from `M.start`, starting at index `0`
with `M.start`. Requires only `[Fintype State] [DecidableEq State] [FinEnum α]`. -/
@[expose] def reachableList (M : DA.FinAcc State α) : List State :=
  reachLoop (FinEnum.toList α) M.tr (Fintype.card State) [M.start]

/-- `M.reachableList` has no duplicate states. -/
theorem nodup_reachableList (M : DA.FinAcc State α) : M.reachableList.Nodup :=
  nodup_reachLoop (FinEnum.toList α) M.tr (Fintype.card State) (List.nodup_singleton M.start)

/-- The start state is the initial element of `M.reachableList`. -/
theorem start_mem_reachableList (M : DA.FinAcc State α) : M.start ∈ M.reachableList :=
  (prefix_reachLoop (FinEnum.toList α) M.tr (Fintype.card State) [M.start]).subset
    (List.mem_singleton_self M.start)

/-- `M.reachableList` always contains at least `M.start`. -/
theorem one_le_length_reachableList (M : DA.FinAcc State α) : 1 ≤ M.reachableList.length :=
  (prefix_reachLoop (FinEnum.toList α) M.tr (Fintype.card State) [M.start]).length_le

scoped grind_pattern one_le_length_reachableList => M.reachableList.length

/-- `M.reachableList` has length at most `Fintype.card State`. -/
theorem length_reachableList_le_card (M : DA.FinAcc State α) :
    M.reachableList.length ≤ Fintype.card State := by
  rw [← List.toFinset_card_of_nodup M.nodup_reachableList]
  exact Finset.card_le_univ _

scoped grind_pattern length_reachableList_le_card => M.reachableList.length

/-- Index `0` of `M.reachableList` is `M.start`. -/
@[simp, scoped grind =]
theorem getElem_zero_reachableList (M : DA.FinAcc State α) :
    M.reachableList[0]'(M.one_le_length_reachableList) = M.start := by
  obtain ⟨t, ht⟩ := prefix_reachLoop (FinEnum.toList α) M.tr (Fintype.card State) [M.start]
  have hlen : 0 < M.reachableList.length := M.one_le_length_reachableList
  have hcons : M.reachableList = M.start :: t := ht.symm
  simp only [hcons, List.getElem_cons_zero]

/-- `M.reachableList` is closed under single-letter transitions. -/
theorem tr_mem_reachableList (M : DA.FinAcc State α) {q : State} (hq : q ∈ M.reachableList)
    (a : α) : M.tr q a ∈ M.reachableList :=
  reachLoop_closed (FinEnum.toList α) M.tr (Fintype.card State) (List.nodup_singleton M.start)
    (by simp only [List.length_singleton]; omega) q hq a (FinEnum.mem_toList a)

/-- `M.reachableList` is closed under word transitions. -/
theorem mtr_mem_reachableList (M : DA.FinAcc State α) {q : State} (hq : q ∈ M.reachableList)
    (w : List α) : M.mtr q w ∈ M.reachableList := by
  induction w generalizing q with
  | nil => exact hq
  | cons a w ih => exact ih (M.tr_mem_reachableList hq a)

/-- `M.reachableList` enumerates exactly the states in CSLib's `M.toDA.reachable` set. -/
theorem mem_reachableList_iff_mem_reachable {State : Type} [Fintype State] [DecidableEq State]
    (M : DA.FinAcc State α) (q : State) : q ∈ M.reachableList ↔ q ∈ M.toDA.reachable := by
  constructor
  · intro hq
    exact reachLoop_sound M (FinEnum.toList α) (Fintype.card State)
      (fun s hs => ⟨[], (List.mem_singleton.mp hs).symm⟩) q hq
  · rintro ⟨w, rfl⟩
    exact M.mtr_mem_reachableList M.start_mem_reachableList w

/-- Index of a reachable state `q` inside `M.reachableList`. -/
@[expose] def reachableIndex (M : DA.FinAcc State α) (q : State) (hq : q ∈ M.reachableList) :
    Fin M.reachableList.length :=
  ⟨M.reachableList.idxOf q, List.idxOf_lt_length_of_mem hq⟩

/-- Looking up `M.reachableIndex q hq` in `M.reachableList` recovers `q`. -/
@[simp, scoped grind =]
theorem getElem_reachableList_reachableIndex (M : DA.FinAcc State α) (q : State)
    (hq : q ∈ M.reachableList) : M.reachableList[(M.reachableIndex q hq).val] = q :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem hq)

/-- Indexing the `i`-th state of `M.reachableList` recovers `i`. -/
@[simp, scoped grind =]
theorem reachableIndex_getElem_reachableList (M : DA.FinAcc State α)
    (i : Fin M.reachableList.length) :
    M.reachableIndex M.reachableList[i.val] (List.getElem_mem i.isLt) = i :=
  Fin.ext (M.nodup_reachableList.idxOf_getElem i.val i.isLt)

/-- Accessible DFA obtained by restricting `M` to its reachable states indexed by
`Fin M.reachableList.length`. -/
@[expose] def reachableFinDA (M : DA.FinAcc State α) :
    DA.FinAcc (Fin M.reachableList.length) α where
  tr i a :=
    M.reachableIndex (M.tr M.reachableList[i.val] a)
      (M.tr_mem_reachableList (List.getElem_mem i.isLt) a)
  start := ⟨0, M.one_le_length_reachableList⟩
  accept := { i | M.reachableList[i.val] ∈ M.accept }

/-- Computable acceptance predicate for `M.reachableFinDA`. -/
instance instDecidablePredMemAcceptReachableFinDA (M : DA.FinAcc State α)
    [DecidablePred (· ∈ M.accept)] : DecidablePred (· ∈ M.reachableFinDA.accept) :=
  fun i => inferInstanceAs (Decidable (M.reachableList[i.val] ∈ M.accept))

/-- Running `M.reachableFinDA` intertwines with running `M` via `M.reachableList`. -/
@[simp, scoped grind =]
theorem getElem_reachableList_mtr_reachableFinDA (M : DA.FinAcc State α)
    (i : Fin M.reachableList.length) (w : List α) :
    M.reachableList[(M.reachableFinDA.mtr i w).val] = M.mtr M.reachableList[i.val] w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    change M.reachableList[(M.reachableFinDA.mtr (M.reachableFinDA.tr i a) w).val] =
      M.mtr (M.tr M.reachableList[i.val] a) w
    rw [ih]
    simp only [reachableFinDA, getElem_reachableList_reachableIndex]

/-- Restricting `M` to `M.reachableFinDA` preserves the accepted language. -/
@[simp, scoped grind =]
theorem language_reachableFinDA (M : DA.FinAcc State α) :
    Acceptor.language M.reachableFinDA = Acceptor.language M := by
  ext w
  change M.reachableList[(M.reachableFinDA.mtr M.reachableFinDA.start w).val] ∈ M.accept ↔
    M.mtr M.start w ∈ M.accept
  rw [getElem_reachableList_mtr_reachableFinDA]
  change M.mtr (M.reachableList[0]'(M.one_le_length_reachableList)) w ∈ M.accept ↔
    M.mtr M.start w ∈ M.accept
  rw [getElem_zero_reachableList]

/-- Every state of `M.reachableFinDA` is reachable from its start state. -/
theorem reachable_reachableFinDA (M : DA.FinAcc State α) (i : Fin M.reachableList.length) :
    ∃ w : List α, M.reachableFinDA.mtr M.reachableFinDA.start w = i := by
  obtain ⟨w, hw⟩ := reachLoop_sound M (FinEnum.toList α) (Fintype.card State)
    (fun s hs => ⟨[], (List.mem_singleton.mp hs).symm⟩) _ (List.getElem_mem i.isLt)
  refine ⟨w, Fin.ext ?_⟩
  have hget : M.reachableList[(M.reachableFinDA.mtr M.reachableFinDA.start w).val] =
      M.reachableList[i.val] := by
    rw [getElem_reachableList_mtr_reachableFinDA]
    change M.mtr (M.reachableList[0]'(M.one_le_length_reachableList)) w = M.reachableList[i.val]
    rw [getElem_zero_reachableList, hw]
  exact (M.nodup_reachableList.getElem_inj_iff).mp hget

end Reachable

/-! ### 3. Materialized `Vector`-backed Moore partition refinement -/

section MooreRefinement

variable {n : ℕ} {α : Type*}

/-- Round-0 Moore partition separating accepting and rejecting states with contiguous block
indices `0, ..., b - 1` (`b ≤ 2`). -/
@[expose] def initPartitionVec (D : DA.FinAcc (Fin n) α) [DecidablePred (· ∈ D.accept)] :
    Vector ℕ n :=
  idxOfSortVec fun i : Fin n => if i ∈ D.accept then (1 : ℕ) else 0

/-- Successor-block signature `(v[i], v[D.tr i a₁], ..., v[D.tr i aₖ])` for Moore refinement
(following [BassinoDavidNicaud2009, Sections 2.2-2.3]). -/
@[expose] def mooreSignatureVec [FinEnum α] (D : DA.FinAcc (Fin n) α) (v : Vector ℕ n)
    (i : Fin n) : List ℕ :=
  v[i] :: (FinEnum.toList α).map fun a => v[D.tr i a]

/-- One Moore partition-refinement step sorting successor-block signatures lexicographically
into contiguous block numbers `0, ..., m - 1` stored in a materialized `Vector ℕ n`. -/
@[expose] def refinePartitionVec [FinEnum α] (D : DA.FinAcc (Fin n) α) (v : Vector ℕ n) :
    Vector ℕ n :=
  idxOfSortVec (D.mooreSignatureVec v)

/-- Materialized `k`-th round Moore partition vector on `Fin n`. -/
@[expose] def mooreRoundVec [FinEnum α] (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] : ℕ → Vector ℕ n
  | 0 => D.initPartitionVec
  | k + 1 => D.refinePartitionVec (D.mooreRoundVec k)

/-- Round-0 Moore partition identifies two states iff they agree on acceptance. -/
theorem initPartitionVec_eq_iff (D : DA.FinAcc (Fin n) α) [DecidablePred (· ∈ D.accept)]
    (i j : Fin n) :
    D.initPartitionVec[i] = D.initPartitionVec[j] ↔ (i ∈ D.accept ↔ j ∈ D.accept) := by
  rw [initPartitionVec, idxOfSortVec_eq_iff]
  split_ifs <;> simp_all

/-- The initial Moore partition has at most `2` blocks (accepting vs. rejecting). -/
theorem blockCount_initPartitionVec_le_two (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] : blockCount D.initPartitionVec.get ≤ 2 := by
  rw [initPartitionVec, blockCount_idxOfSortVec]
  have hsub :
      (Finset.univ.image fun i : Fin n => if i ∈ D.accept then (1 : ℕ) else 0) ⊆ {0, 1} := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, or_true, true_or]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

scoped grind_pattern blockCount_initPartitionVec_le_two => blockCount D.initPartitionVec.get

variable [FinEnum α]

/-- One Moore refinement step identifies two states iff they share the current block and all
one-letter transitions land in matching current blocks. -/
theorem refinePartitionVec_eq_iff (D : DA.FinAcc (Fin n) α) (v : Vector ℕ n) (i j : Fin n) :
    (D.refinePartitionVec v)[i] = (D.refinePartitionVec v)[j] ↔
      v[i] = v[j] ∧ ∀ a : α, v[D.tr i a] = v[D.tr j a] := by
  simp only [refinePartitionVec, idxOfSortVec_eq_iff, mooreSignatureVec, List.cons.injEq,
    List.map_inj_left]
  refine and_congr Iff.rfl ⟨fun h a => h a (FinEnum.mem_toList a), fun h a _ => h a⟩

/-- `refinePartitionVec` always refines the previous partition vector. -/
theorem refines_refinePartitionVec (D : DA.FinAcc (Fin n) α) (v : Vector ℕ n) :
    Refines (D.refinePartitionVec v).get v.get :=
  fun i j h => ((D.refinePartitionVec_eq_iff v i j).mp h).1

/-- Every round of `mooreRoundVec` uses contiguous block numbers `0, ..., blockCount - 1`. -/
theorem image_mooreRoundVec (D : DA.FinAcc (Fin n) α) [DecidablePred (· ∈ D.accept)] (k : ℕ) :
    Finset.univ.image (D.mooreRoundVec k).get =
      Finset.range (blockCount (D.mooreRoundVec k).get) := by
  cases k with
  | zero =>
    change Finset.univ.image D.initPartitionVec.get =
      Finset.range (blockCount D.initPartitionVec.get)
    rw [initPartitionVec, image_idxOfSortVec, blockCount_idxOfSortVec]
  | succ k =>
    change Finset.univ.image (D.refinePartitionVec (D.mooreRoundVec k)).get =
      Finset.range (blockCount (D.refinePartitionVec (D.mooreRoundVec k)).get)
    rw [refinePartitionVec, image_idxOfSortVec, blockCount_idxOfSortVec]

/-- **Moore `k`-equivalence theorem** (following [BassinoDavidNicaud2009, Sections 2.2-2.3]):
two states occupy the same block at round `k` iff they agree on acceptance of all words of
length at most `k`. -/
theorem mooreRoundVec_eq_iff (D : DA.FinAcc (Fin n) α) [DecidablePred (· ∈ D.accept)]
    (k : ℕ) (i j : Fin n) :
    (D.mooreRoundVec k)[i] = (D.mooreRoundVec k)[j] ↔
      ∀ w : List α, w.length ≤ k → (D.mtr i w ∈ D.accept ↔ D.mtr j w ∈ D.accept) := by
  induction k generalizing i j with
  | zero =>
    rw [mooreRoundVec, initPartitionVec_eq_iff]
    constructor
    · intro h w hw
      obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
      exact h
    · exact fun h => h [] (Nat.zero_le 0)
  | succ k ih =>
    rw [mooreRoundVec, refinePartitionVec_eq_iff, ih]
    constructor
    · rintro ⟨hcur, hnext⟩ w hw
      cases w with
      | nil => exact hcur [] (Nat.zero_le k)
      | cons a w =>
        exact (ih (D.tr i a) (D.tr j a)).mp (hnext a) w (Nat.le_of_succ_le_succ hw)
    · intro hall
      refine ⟨fun w hw => hall w (Nat.le_succ_of_le hw), fun a => ?_⟩
      exact (ih (D.tr i a) (D.tr j a)).mpr fun w hw => hall (a :: w) (Nat.succ_le_succ hw)

private theorem samePartition_refinePartitionVec_of_samePartition (D : DA.FinAcc (Fin n) α)
    {v₁ v₂ : Vector ℕ n} (h : SamePartition v₁.get v₂.get) :
    SamePartition (D.refinePartitionVec v₁).get (D.refinePartitionVec v₂).get := by
  intro i j
  change (D.refinePartitionVec v₁)[i] = (D.refinePartitionVec v₁)[j] ↔
    (D.refinePartitionVec v₂)[i] = (D.refinePartitionVec v₂)[j]
  rw [refinePartitionVec_eq_iff, refinePartitionVec_eq_iff]
  exact and_congr (h i j) (forall_congr' fun a => h (D.tr i a) (D.tr j a))

private theorem samePartition_mooreRoundVec_add (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] {k : ℕ}
    (hstab : SamePartition (D.mooreRoundVec k).get (D.mooreRoundVec (k + 1)).get) (d : ℕ) :
    SamePartition (D.mooreRoundVec k).get (D.mooreRoundVec (k + d)).get ∧
      SamePartition (D.mooreRoundVec (k + d)).get (D.mooreRoundVec (k + d + 1)).get := by
  induction d with
  | zero => exact ⟨SamePartition.refl _, hstab⟩
  | succ d ih =>
    exact ⟨ih.1.trans ih.2, D.samePartition_refinePartitionVec_of_samePartition ih.2⟩

/-- **Fixed-point propagation** (following [BassinoDavidNicaud2009, Sections 2.2-2.3]): once two
consecutive Moore rounds induce the same partition, every later round induces that same
partition. -/
theorem samePartition_mooreRoundVec_of_le (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] {k j : ℕ}
    (hstab : SamePartition (D.mooreRoundVec k).get (D.mooreRoundVec (k + 1)).get) (hkj : k ≤ j) :
    SamePartition (D.mooreRoundVec k).get (D.mooreRoundVec j).get := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  exact (D.samePartition_mooreRoundVec_add hstab d).1

/-- Once Moore's partition stabilizes at round `k`, it agrees with full Myhill-Nerode
behavioral equivalence over all words. -/
theorem mooreRoundVec_eq_iff_all_words_of_stabilizes (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] {k : ℕ}
    (hstab : SamePartition (D.mooreRoundVec k).get (D.mooreRoundVec (k + 1)).get) (i j : Fin n) :
    (D.mooreRoundVec k)[i] = (D.mooreRoundVec k)[j] ↔
      ∀ w : List α, D.mtr i w ∈ D.accept ↔ D.mtr j w ∈ D.accept := by
  constructor
  · intro hij w
    have hsame := D.samePartition_mooreRoundVec_of_le hstab (le_max_left k w.length)
    have hmax : (D.mooreRoundVec (max k w.length))[i] = (D.mooreRoundVec (max k w.length))[j] :=
      (hsame i j).mp hij
    exact (D.mooreRoundVec_eq_iff (max k w.length) i j).mp hmax w (le_max_right k w.length)
  · intro hall
    exact (D.mooreRoundVec_eq_iff k i j).mpr fun w _ => hall w

/-- When all states share the same acceptance status (`blockCount = 1`), Moore's partition
stabilizes immediately at round `0` (zero strict refinements). -/
theorem samePartition_mooreRoundVec_zero_one_of_blockCount_eq_one (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] (hb : blockCount D.initPartitionVec.get = 1) :
    SamePartition (D.mooreRoundVec 0).get (D.mooreRoundVec 1).get := by
  have hall : ∀ i j : Fin n, D.initPartitionVec[i] = D.initPartitionVec[j] := by
    intro i j
    exact Finset.card_le_one.mp (Nat.le_of_eq hb)
      D.initPartitionVec[i] (Finset.mem_image_of_mem D.initPartitionVec.get (Finset.mem_univ i))
      D.initPartitionVec[j] (Finset.mem_image_of_mem D.initPartitionVec.get (Finset.mem_univ j))
  intro i j
  change D.initPartitionVec[i] = D.initPartitionVec[j] ↔
    (D.refinePartitionVec D.initPartitionVec)[i] = (D.refinePartitionVec D.initPartitionVec)[j]
  rw [refinePartitionVec_eq_iff]
  exact ⟨fun _ => ⟨hall i j, fun a => hall (D.tr i a) (D.tr j a)⟩, fun h => h.1⟩

/-- **Unified `n - b` stabilization theorem**: Moore's refinement stabilizes by round
`n - b`, where `b = blockCount D.initPartitionVec.get ≤ 2`. -/
theorem mooreRoundVec_stabilizes_at_sub (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] :
    SamePartition (D.mooreRoundVec (n - blockCount D.initPartitionVec.get)).get
      (D.mooreRoundVec (n - blockCount D.initPartitionVec.get + 1)).get := by
  set b := blockCount D.initPartitionVec.get
  have hb_le : b ≤ n := by
    simpa only [Fintype.card_fin] using blockCount_le_card D.initPartitionVec.get
  by_contra hnot
  have hstep : ∀ j ≤ n - b,
      blockCount (D.mooreRoundVec j).get + 1 ≤ blockCount (D.mooreRoundVec (j + 1)).get := by
    intro j hj
    have hne : ¬ SamePartition (D.mooreRoundVec (j + 1)).get (D.mooreRoundVec j).get := by
      intro hsame
      have h1 := D.samePartition_mooreRoundVec_of_le hsame.symm hj
      have h2 := D.samePartition_mooreRoundVec_of_le hsame.symm (Nat.le_succ_of_le hj)
      exact hnot (h1.symm.trans h2)
    exact blockCount_lt_of_refines_not_samePartition
      (D.refines_refinePartitionVec (D.mooreRoundVec j)) hne
  have hgrow : ∀ m ≤ n - b + 1, b + m ≤ blockCount (D.mooreRoundVec m).get := by
    intro m hm
    induction m with
    | zero => simp only [Nat.add_zero, mooreRoundVec, b, le_refl]
    | succ m ih =>
      have hlt := hstep m (Nat.le_of_succ_le_succ hm)
      have ihm := ih (Nat.le_of_succ_le hm)
      omega
  have hbound : blockCount (D.mooreRoundVec (n - b + 1)).get ≤ n := by
    simpa only [Fintype.card_fin] using blockCount_le_card (D.mooreRoundVec (n - b + 1)).get
  have hbig := hgrow (n - b + 1) le_rfl
  omega

/-- **Classical `n - 2` stabilization bound** (following
[BassinoDavidNicaud2009, Sections 2.2-2.3]): Moore's refinement stabilizes by round `n - 2` for
every `n : ℕ`. -/
theorem mooreRoundVec_stabilizes_at_sub_two (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] :
    SamePartition (D.mooreRoundVec (n - 2)).get (D.mooreRoundVec (n - 2 + 1)).get := by
  have hb2 := D.blockCount_initPartitionVec_le_two
  rcases Nat.le_succ_iff.mp hb2 with hb1 | hb2eq
  · rcases Nat.le_succ_iff.mp hb1 with hb0 | hb1eq
    · have hstab := D.mooreRoundVec_stabilizes_at_sub
      have hn0 : n = 0 := by
        by_contra hne
        have hpos : 0 < blockCount D.initPartitionVec.get :=
          Finset.card_pos.mpr
            ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hne⟩)⟩
        omega
      subst hn0
      simpa only [Nat.zero_sub] using hstab
    · have h0 := D.samePartition_mooreRoundVec_zero_one_of_blockCount_eq_one hb1eq
      have h1 := D.samePartition_mooreRoundVec_of_le h0 (Nat.zero_le (n - 2))
      have h2 := D.samePartition_mooreRoundVec_of_le h0 (Nat.zero_le (n - 2 + 1))
      exact h1.symm.trans h2
  · simpa only [hb2eq] using D.mooreRoundVec_stabilizes_at_sub

end MooreRefinement

/-! ### 4. Early-terminating refinement trace without a semantic oracle -/

section TraceLoop

variable {n : ℕ} {State α : Type*} [FinEnum α]

section TraceFin

variable (D : DA.FinAcc (Fin n) α) [DecidablePred (· ∈ D.accept)]

-- Canonical reverse trace `[mooreRoundVec k, ..., mooreRoundVec 0]` of length `k + 1`.
private def mooreRoundTrace : ℕ → List (Vector ℕ n)
  | 0 => [D.initPartitionVec]
  | k + 1 => D.mooreRoundVec (k + 1) :: mooreRoundTrace k

omit [DecidablePred (· ∈ D.accept)] in
/-- Early-terminating Moore refinement loop accumulating the reverse partition trace and halting
as soon as `blockCount` stops growing. -/
@[expose] def mooreTraceLoop : ℕ → Vector ℕ n → List (Vector ℕ n) → List (Vector ℕ n)
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
    let next := D.refinePartitionVec cur
    if blockCount next.get = blockCount cur.get then acc
    else mooreTraceLoop fuel next (next :: acc)

/-- Computable early-terminating reverse trace of Moore partition vectors for `D`. -/
@[expose] def mooreTrace : List (Vector ℕ n) :=
  let v₀ := D.initPartitionVec
  D.mooreTraceLoop (n - blockCount v₀.get) v₀ [v₀]

/-- Stabilized partition vector returned by the early-terminating Moore refinement loop. -/
@[expose] def mooreFinalVec : Vector ℕ n :=
  D.mooreTrace.headD D.initPartitionVec

/-- Exact number of strict refinement rounds executed by `D.mooreTrace`. -/
@[expose] def mooreRounds : ℕ :=
  D.mooreTrace.length - 1

@[local simp]
private theorem length_mooreRoundTrace (k : ℕ) : (D.mooreRoundTrace k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [mooreRoundTrace, List.length_cons, ih]

@[local simp]
private theorem headD_mooreRoundTrace (k : ℕ) (d : Vector ℕ n) :
    (D.mooreRoundTrace k).headD d = D.mooreRoundVec k := by
  cases k <;> rfl

private theorem mooreTraceLoop_spec (fuel k : ℕ)
    (hfuel : n - blockCount D.initPartitionVec.get ≤ k + fuel)
    (hstrict : ∀ j < k, blockCount (D.mooreRoundVec j).get <
      blockCount (D.mooreRoundVec (j + 1)).get) :
    ∃ r, k ≤ r ∧ r ≤ k + fuel ∧
      D.mooreTraceLoop fuel (D.mooreRoundVec k) (D.mooreRoundTrace k) = D.mooreRoundTrace r ∧
      (∀ j < r, blockCount (D.mooreRoundVec j).get <
        blockCount (D.mooreRoundVec (j + 1)).get) ∧
      SamePartition (D.mooreRoundVec r).get (D.mooreRoundVec (r + 1)).get := by
  induction fuel generalizing k with
  | zero =>
    have hstab := D.mooreRoundVec_stabilizes_at_sub
    have h1 : SamePartition (D.mooreRoundVec (n - blockCount D.initPartitionVec.get)).get
        (D.mooreRoundVec k).get := D.samePartition_mooreRoundVec_of_le hstab (by omega)
    have h2 : SamePartition (D.mooreRoundVec (n - blockCount D.initPartitionVec.get)).get
        (D.mooreRoundVec (k + 1)).get := D.samePartition_mooreRoundVec_of_le hstab (by omega)
    exact ⟨k, le_rfl, Nat.le_add_right k 0, rfl, hstrict, h1.symm.trans h2⟩
  | succ fuel ih =>
    simp only [mooreTraceLoop]
    split_ifs with hcard
    · have hsame := (samePartition_iff_blockCount_eq_of_refines
        (D.refines_refinePartitionVec (D.mooreRoundVec k))).mpr hcard.symm
      exact ⟨k, le_rfl, Nat.le_add_right k (fuel + 1), rfl, hstrict, hsame.symm⟩
    · have hlt : blockCount (D.mooreRoundVec k).get <
          blockCount (D.mooreRoundVec (k + 1)).get := by
        have hle := blockCount_le_of_refines (D.refines_refinePartitionVec (D.mooreRoundVec k))
        change blockCount (D.mooreRoundVec k).get <
          blockCount (D.refinePartitionVec (D.mooreRoundVec k)).get
        omega
      have hstrict' : ∀ j < k + 1, blockCount (D.mooreRoundVec j).get <
          blockCount (D.mooreRoundVec (j + 1)).get := fun j hj =>
        (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hstrict j) fun h => h ▸ hlt
      obtain ⟨r, hkr, hrle, htrace, hstr, hstab⟩ := ih (k + 1) (by omega) hstrict'
      exact ⟨r, by omega, by omega, htrace, hstr, hstab⟩

private theorem mooreTrace_spec :
    D.mooreTrace = D.mooreRoundTrace D.mooreRounds ∧
      D.mooreRounds ≤ n - blockCount D.initPartitionVec.get ∧
      (∀ j < D.mooreRounds, blockCount (D.mooreRoundVec j).get <
        blockCount (D.mooreRoundVec (j + 1)).get) ∧
      SamePartition (D.mooreRoundVec D.mooreRounds).get
        (D.mooreRoundVec (D.mooreRounds + 1)).get := by
  obtain ⟨r, -, hrle, htrace, hstr, hstab⟩ :=
    D.mooreTraceLoop_spec (n - blockCount D.initPartitionVec.get) 0 (by omega)
      (fun j hj => absurd hj (Nat.not_lt_zero j))
  change D.mooreTrace = D.mooreRoundTrace r at htrace
  have hr : D.mooreRounds = r := by
    rw [mooreRounds, htrace, length_mooreRoundTrace, Nat.add_sub_cancel]
  rw [hr]
  exact ⟨htrace, by omega, hstr, hstab⟩

-- `D.mooreTrace` equals the canonical reverse trace of `D.mooreRounds` rounds.
private theorem mooreTrace_eq_roundTrace : D.mooreTrace = D.mooreRoundTrace D.mooreRounds :=
  D.mooreTrace_spec.1

/-- `D.mooreFinalVec` equals `D.mooreRoundVec D.mooreRounds`. -/
@[scoped grind =]
theorem mooreFinalVec_eq_mooreRoundVec : D.mooreFinalVec = D.mooreRoundVec D.mooreRounds := by
  simp only [mooreFinalVec, mooreTrace_eq_roundTrace, headD_mooreRoundTrace]

/-- The early-terminating loop performs at most `n - b` strict refinements. -/
theorem mooreRounds_le_sub : D.mooreRounds ≤ n - blockCount D.initPartitionVec.get :=
  D.mooreTrace_spec.2.1

scoped grind_pattern mooreRounds_le_sub => D.mooreRounds

/-- Every round prior to `D.mooreRounds` strictly increases the number of blocks. -/
theorem mooreRounds_strict {k : ℕ} (hk : k < D.mooreRounds) :
    blockCount (D.mooreRoundVec k).get < blockCount (D.mooreRoundVec (k + 1)).get :=
  D.mooreTrace_spec.2.2.1 k hk

/-- Moore's partition stabilizes at `D.mooreRounds`. -/
theorem mooreRounds_stabilizes :
    SamePartition (D.mooreRoundVec D.mooreRounds).get
      (D.mooreRoundVec (D.mooreRounds + 1)).get :=
  D.mooreTrace_spec.2.2.2

/-- `D.mooreRounds` is the least round at which Moore's partition stabilizes. -/
theorem mooreRounds_minimal {k : ℕ}
    (hstab : SamePartition (D.mooreRoundVec k).get (D.mooreRoundVec (k + 1)).get) :
    D.mooreRounds ≤ k := by
  by_contra hlt
  have hstrict := D.mooreRounds_strict (Nat.lt_of_not_ge hlt)
  have heq := (samePartition_iff_blockCount_eq_of_refines
    (D.refines_refinePartitionVec (D.mooreRoundVec k))).mp hstab.symm
  exact hstrict.ne heq

/-- `D.mooreFinalVec` uses contiguous block numbers `0, ..., blockCount - 1`. -/
theorem image_mooreFinalVec :
    Finset.univ.image D.mooreFinalVec.get = Finset.range (blockCount D.mooreFinalVec.get) := by
  rw [mooreFinalVec_eq_mooreRoundVec]
  exact D.image_mooreRoundVec D.mooreRounds

/-- Every block index in `D.mooreFinalVec` is strictly less than
`blockCount D.mooreFinalVec.get`. -/
theorem mooreFinalVec_lt_blockCount (i : Fin n) :
    D.mooreFinalVec[i] < blockCount D.mooreFinalVec.get := by
  have hmem : D.mooreFinalVec[i] ∈ Finset.univ.image D.mooreFinalVec.get :=
    Finset.mem_image_of_mem D.mooreFinalVec.get (Finset.mem_univ i)
  rw [image_mooreFinalVec] at hmem
  exact Finset.mem_range.mp hmem

scoped grind_pattern mooreFinalVec_lt_blockCount => D.mooreFinalVec[i]

/-- Two states of `D` have the same final Moore block iff they are behaviorally equivalent over
all input words. -/
theorem mooreFinalVec_eq_iff (i j : Fin n) :
    D.mooreFinalVec[i] = D.mooreFinalVec[j] ↔
      ∀ w : List α, D.mtr i w ∈ D.accept ↔ D.mtr j w ∈ D.accept := by
  rw [mooreFinalVec_eq_mooreRoundVec]
  exact D.mooreRoundVec_eq_iff_all_words_of_stabilizes D.mooreRounds_stabilizes i j

end TraceFin

variable [Fintype State] [DecidableEq State]

/-- Initial number of nonempty blocks (`1` or `2`) among the reachable states of `M`. -/
@[expose] def mooreInitialBlocks (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)] : ℕ :=
  blockCount M.reachableFinDA.initPartitionVec.get

/-- Exact number of strict Moore refinement rounds executed on the reachable states of `M`. -/
@[expose] def mooreStrictRefinements (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)] : ℕ :=
  M.reachableFinDA.mooreRounds

/-- Final Moore block identifier assigned to a reachable state of `M`. -/
@[expose] def mooreFinalPartition (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    (q : State) (hq : q ∈ M.reachableList) : ℕ :=
  M.reachableFinDA.mooreFinalVec[M.reachableIndex q hq]

/-- **Strict-refinement bound on reachable states** (following
[BassinoDavidNicaud2009, Sections 2.2-2.3]): Moore's loop performs at most
`M.reachableList.length - M.mooreInitialBlocks` strict refinements. -/
theorem mooreStrictRefinements_le_sub (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)] :
    M.mooreStrictRefinements ≤ M.reachableList.length - M.mooreInitialBlocks :=
  M.reachableFinDA.mooreRounds_le_sub

scoped grind_pattern mooreStrictRefinements_le_sub => M.mooreStrictRefinements

/-- `M.mooreStrictRefinements` is the least round at which the reachable partition stabilizes. -/
theorem mooreStrictRefinements_minimal (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    {k : ℕ} (hstab : SamePartition (M.reachableFinDA.mooreRoundVec k).get
      (M.reachableFinDA.mooreRoundVec (k + 1)).get) : M.mooreStrictRefinements ≤ k :=
  M.reachableFinDA.mooreRounds_minimal hstab

/-- Two reachable states of `M` share the same final Moore block iff they accept the exact same
residual language. -/
theorem mooreFinalPartition_eq_iff (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    (p q : State) (hp : p ∈ M.reachableList) (hq : q ∈ M.reachableList) :
    M.mooreFinalPartition p hp = M.mooreFinalPartition q hq ↔
      ∀ w : List α, M.mtr p w ∈ M.accept ↔ M.mtr q w ∈ M.accept := by
  rw [mooreFinalPartition, mooreFinalPartition, M.reachableFinDA.mooreFinalVec_eq_iff]
  refine forall_congr' fun w => ?_
  change (M.reachableList[(M.reachableFinDA.mtr (M.reachableIndex p hp) w).val] ∈ M.accept ↔
      M.reachableList[(M.reachableFinDA.mtr (M.reachableIndex q hq) w).val] ∈ M.accept) ↔ _
  rw [getElem_reachableList_mtr_reachableFinDA, getElem_reachableList_mtr_reachableFinDA,
    getElem_reachableList_reachableIndex, getElem_reachableList_reachableIndex]

end TraceLoop

/-! ### 5. Shortest distinguishing words from the refinement trace -/

section DistinguishingWords

variable {n : ℕ} {State α : Type*}

/-- Word `w` distinguishes states `p` and `q` in `M` when one reaches an accepting state on `w`
and the other does not. -/
@[expose] def Distinguishes (M : DA.FinAcc State α) (p q : State) (w : List α) : Prop :=
  ¬ (M.mtr p w ∈ M.accept ↔ M.mtr q w ∈ M.accept)

variable [FinEnum α]

/-- Extract a shortest distinguishing word for states `i, j` from a reverse Moore partition trace
by backtracking from the first split round. -/
@[expose] def distinguishingWordOfTrace (D : DA.FinAcc (Fin n) α) :
    List (Vector ℕ n) → Fin n → Fin n → Option (List α)
  | [], _, _ => none
  | [v₀], i, j => if v₀[i] = v₀[j] then none else some []
  | _ :: v :: rest, i, j =>
    if v[i] ≠ v[j] then
      D.distinguishingWordOfTrace (v :: rest) i j
    else
      match (FinEnum.toList α).find? (fun a => decide (v[D.tr i a] ≠ v[D.tr j a])) with
      | none => none
      | some a => (D.distinguishingWordOfTrace (v :: rest) (D.tr i a) (D.tr j a)).map (a :: ·)

private theorem distinguishingWordOfTrace_mooreRoundTrace_succ (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] (k : ℕ) (i j : Fin n) :
    D.distinguishingWordOfTrace (D.mooreRoundTrace (k + 1)) i j =
      if (D.mooreRoundVec k)[i] ≠ (D.mooreRoundVec k)[j] then
        D.distinguishingWordOfTrace (D.mooreRoundTrace k) i j
      else
        match (FinEnum.toList α).find?
            (fun a => decide ((D.mooreRoundVec k)[D.tr i a] ≠ (D.mooreRoundVec k)[D.tr j a])) with
        | none => none
        | some a =>
          (D.distinguishingWordOfTrace (D.mooreRoundTrace k) (D.tr i a) (D.tr j a)).map
            (a :: ·) := by
  cases k <;> rfl

private theorem distinguishingWordOfTrace_roundTrace_none_iff (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] (k : ℕ) (i j : Fin n) :
    D.distinguishingWordOfTrace (D.mooreRoundTrace k) i j = none ↔
      (D.mooreRoundVec k)[i] = (D.mooreRoundVec k)[j] := by
  induction k generalizing i j with
  | zero =>
    simp only [mooreRoundTrace, distinguishingWordOfTrace, mooreRoundVec]
    by_cases h : D.initPartitionVec[i] = D.initPartitionVec[j]
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, reduceCtorEq]
  | succ k ih =>
    rw [distinguishingWordOfTrace_mooreRoundTrace_succ]
    split_ifs with hne
    · rw [ih]
      exact ⟨fun heq => absurd heq hne,
        fun h => absurd ((D.refines_refinePartitionVec (D.mooreRoundVec k)) i j h) hne⟩
    · push Not at hne
      rw [mooreRoundVec, refinePartitionVec_eq_iff]
      cases hfind : (FinEnum.toList α).find?
          (fun a => decide ((D.mooreRoundVec k)[D.tr i a] ≠ (D.mooreRoundVec k)[D.tr j a])) with
      | none =>
        simp only [true_iff, hne, true_and]
        intro a
        have hfalse := List.find?_eq_none.mp hfind a (FinEnum.mem_toList a)
        exact Classical.byContradiction fun hne' => hfalse (decide_eq_true hne')
      | some a =>
        have hdec := List.find?_some hfind
        have hne_a : (D.mooreRoundVec k)[D.tr i a] ≠ (D.mooreRoundVec k)[D.tr j a] :=
          of_decide_eq_true hdec
        have hnotnone : D.distinguishingWordOfTrace (D.mooreRoundTrace k)
            (D.tr i a) (D.tr j a) ≠ none :=
          mt (ih (D.tr i a) (D.tr j a)).mp hne_a
        simp only [Option.map_eq_none_iff, hnotnone, false_iff, not_and, not_forall]
        exact fun _ => ⟨a, hne_a⟩

private theorem distinguishingWordOfTrace_roundTrace_spec (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] (k : ℕ) (i j : Fin n) {w : List α}
    (hw : D.distinguishingWordOfTrace (D.mooreRoundTrace k) i j = some w) :
    D.Distinguishes i j w ∧ w.length ≤ k ∧
      ∀ u : List α, D.Distinguishes i j u → w.length ≤ u.length := by
  induction k generalizing i j w with
  | zero =>
    simp only [mooreRoundTrace, distinguishingWordOfTrace] at hw
    by_cases heq : D.initPartitionVec[i] = D.initPartitionVec[j]
    · simp only [heq, ↓reduceIte, reduceCtorEq] at hw
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hw
      subst hw
      have hdist : D.Distinguishes i j [] := by
        simpa only [Distinguishes, FLTS.mtr_nil_eq, ← D.initPartitionVec_eq_iff i j] using heq
      exact ⟨hdist, Nat.zero_le 0, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    rw [distinguishingWordOfTrace_mooreRoundTrace_succ] at hw
    split_ifs at hw with hne
    · obtain ⟨hdist, hlen, hmin⟩ := ih i j hw
      exact ⟨hdist, Nat.le_succ_of_le hlen, hmin⟩
    · push Not at hne
      cases hfind : (FinEnum.toList α).find?
          (fun a => decide ((D.mooreRoundVec k)[D.tr i a] ≠ (D.mooreRoundVec k)[D.tr j a])) with
      | none =>
        rw [hfind] at hw
        cases hw
      | some a =>
        rw [hfind] at hw
        obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
        obtain ⟨hdist', hlen', -⟩ := ih (D.tr i a) (D.tr j a) hw'
        refine ⟨hdist', Nat.succ_le_succ hlen', fun u hu => ?_⟩
        have huk : k + 1 ≤ u.length := by
          by_contra hlt
          exact hu ((D.mooreRoundVec_eq_iff k i j).mp hne u
            (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)))
        simp only [List.length_cons]
        omega

variable [Fintype State] [DecidableEq State]

/-- Computable shortest distinguishing word between two reachable states of `M`, returning `none`
iff the states are Myhill-Nerode equivalent. -/
@[expose] def distinguishingWord (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    (p q : State) (hp : p ∈ M.reachableList) (hq : q ∈ M.reachableList) : Option (List α) :=
  M.reachableFinDA.distinguishingWordOfTrace M.reachableFinDA.mooreTrace
    (M.reachableIndex p hp) (M.reachableIndex q hq)

/-- `M.distinguishingWord p q hp hq` returns `none` iff `p` and `q` have identical residual
languages. -/
theorem distinguishingWord_eq_none_iff (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    (p q : State) (hp : p ∈ M.reachableList) (hq : q ∈ M.reachableList) :
    M.distinguishingWord p q hp hq = none ↔
      ∀ w : List α, M.mtr p w ∈ M.accept ↔ M.mtr q w ∈ M.accept := by
  rw [distinguishingWord, M.reachableFinDA.mooreTrace_eq_roundTrace,
    M.reachableFinDA.distinguishingWordOfTrace_roundTrace_none_iff,
    ← M.reachableFinDA.mooreFinalVec_eq_mooreRoundVec]
  exact M.mooreFinalPartition_eq_iff p q hp hq

/-- **Optimality of `distinguishingWord`**: whenever `M.distinguishingWord p q hp hq = some w`,
`w` distinguishes `p` and `q` and has global minimum length among all distinguishing words. -/
theorem distinguishingWord_spec (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    {p q : State} {hp : p ∈ M.reachableList} {hq : q ∈ M.reachableList} {w : List α}
    (hw : M.distinguishingWord p q hp hq = some w) :
    M.Distinguishes p q w ∧ ∀ u : List α, M.Distinguishes p q u → w.length ≤ u.length := by
  rw [distinguishingWord, M.reachableFinDA.mooreTrace_eq_roundTrace] at hw
  obtain ⟨hdist, -, hmin⟩ := M.reachableFinDA.distinguishingWordOfTrace_roundTrace_spec
    M.reachableFinDA.mooreRounds (M.reachableIndex p hp) (M.reachableIndex q hq) hw
  have hiff : ∀ u : List α,
      M.reachableFinDA.Distinguishes (M.reachableIndex p hp) (M.reachableIndex q hq) u ↔
        M.Distinguishes p q u := fun u => by
    change ¬ (M.reachableList[(M.reachableFinDA.mtr (M.reachableIndex p hp) u).val] ∈ M.accept ↔
        M.reachableList[(M.reachableFinDA.mtr (M.reachableIndex q hq) u).val] ∈ M.accept) ↔
      ¬ (M.mtr p u ∈ M.accept ↔ M.mtr q u ∈ M.accept)
    rw [getElem_reachableList_mtr_reachableFinDA, getElem_reachableList_mtr_reachableFinDA,
      getElem_reachableList_reachableIndex, getElem_reachableList_reachableIndex]
  exact ⟨(hiff w).mp hdist, fun u hu => hmin u ((hiff u).mpr hu)⟩

/-- `M.distinguishingWord p q hp hq` returns `some []` iff `p` and `q` already differ in
acceptance (round 0). -/
theorem distinguishingWord_eq_some_nil_iff (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    (p q : State) (hp : p ∈ M.reachableList) (hq : q ∈ M.reachableList) :
    M.distinguishingWord p q hp hq = some [] ↔ ¬ (p ∈ M.accept ↔ q ∈ M.accept) := by
  constructor
  · intro hnil
    exact (M.distinguishingWord_spec hnil).1
  · intro hdiff
    have hne : M.distinguishingWord p q hp hq ≠ none :=
      fun hnone => hdiff ((M.distinguishingWord_eq_none_iff p q hp hq).mp hnone [])
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
    have hw0 : w = [] :=
      List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ((M.distinguishingWord_spec hw).2 [] hdiff))
    rw [hw, hw0]

/-- Any shortest distinguishing word returned by `distinguishingWord` has length at most
`M.mooreStrictRefinements`. -/
theorem length_distinguishingWord_le_rounds (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    {p q : State} {hp : p ∈ M.reachableList} {hq : q ∈ M.reachableList} {w : List α}
    (hw : M.distinguishingWord p q hp hq = some w) :
    w.length ≤ M.mooreStrictRefinements := by
  rw [distinguishingWord, M.reachableFinDA.mooreTrace_eq_roundTrace] at hw
  exact (M.reachableFinDA.distinguishingWordOfTrace_roundTrace_spec
    M.reachableFinDA.mooreRounds (M.reachableIndex p hp) (M.reachableIndex q hq) hw).2.1

end DistinguishingWords

end Cslib.Automata.DA.FinAcc
