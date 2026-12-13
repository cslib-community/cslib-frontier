/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Data.List.Sort

/-!
# Stable Key-Indexed Bottom-Up Merge Sort on the Word RAM

This module implements deterministic `O(n log n)` bottom-up iterative key-indexed permutation merge
sort (`mergeSortPerm`) over `Cslib.WordRAM.Basis.standard`. Given an `n`-word array `keys : List ℕ`
at `keyBase`, an `n`-word output slice at `permBase`, and an `n`-word scratch buffer at `bufBase`
(`keyBase + n ≤ permBase` and `permBase + n ≤ bufBase`), `mergeSortPerm` initializes
`perm[0..n) := [0, …, n - 1]` and performs `⌈log₂ n⌉` bottom-up merge passes using
`Cslib.WordRAM.ArrayCopy.program` for each pass's copy-back step.

Because equal keys break ties toward the left run, `mergeSortPerm` preserves the strict asymmetric
order `StableKeyOrder keys`, so indexing any list `xs` by the resulting permutation `perm` agrees
propositionally (`=`) with Lean's stable `List.mergeSort` (`filterMap_getElem?_eq_mergeSort`).

## Main definitions

* `Cslib.Algorithms.WordRAM.MergeSort.Reg.len`, `Cslib.Algorithms.WordRAM.MergeSort.Reg.keyBase`,
  `Cslib.Algorithms.WordRAM.MergeSort.Reg.permBase`,
  `Cslib.Algorithms.WordRAM.MergeSort.Reg.bufBase`: caller parameter registers of the 18-register
  program.
* `Cslib.Algorithms.WordRAM.MergeSort.StableKeyOrder`: strict tie-breaking key order
  `keys[a] < keys[b] ∨ (keys[a] = keys[b] ∧ a < b)`.
* `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm`: structured 18-register Word-RAM key-indexed
  merge sort program.

## Main results

* `Cslib.Algorithms.WordRAM.MergeSort.not_readsWidth_mergeSortPerm`: `mergeSortPerm` never reads
  the physical word width.
* `Cslib.Algorithms.WordRAM.MergeSort.isRandFree_mergeSortPerm`: `mergeSortPerm` is deterministic
  (randomness-free).
* `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm_exec`: `52 * n * ⌈log₂ n⌉ + 5 * n + 7`
  instruction bound producing a stable index permutation `perm` of `List.range keys.length`,
  modifying only the `permBase` and `bufBase` slices.
* `Cslib.Algorithms.WordRAM.MergeSort.filterMap_getElem?_eq_mergeSort`: indexing `xs` by any stable
  key permutation equals `xs.mergeSort (fun x y => decide (key x ≤ key y))`.

## References

* [D. E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*,
  Section 5.2.4][Knuth1998]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*
  (3rd ed.), Section 2.3][CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.MergeSort

open Cslib.WordRAM

/-- Strict tie-breaking key order on `0 .. keys.length - 1`: orders indices by strictly increasing
`keys.getD · 0`, breaking ties by smaller original index. -/
@[expose] def StableKeyOrder (keys : List ℕ) (a b : ℕ) : Prop :=
  keys.getD a 0 < keys.getD b 0 ∨ (keys.getD a 0 = keys.getD b 0 ∧ a < b)

theorem StableKeyOrder.le {keys : List ℕ} {a b : ℕ} (h : StableKeyOrder keys a b) :
    keys.getD a 0 ≤ keys.getD b 0 := by
  rcases h with h | ⟨h, _⟩ <;> omega

theorem StableKeyOrder.asym {keys : List ℕ} {a b : ℕ} (h : StableKeyOrder keys a b) :
    ¬ StableKeyOrder keys b a := by
  simp only [StableKeyOrder] at h ⊢; omega

/-! ## Pure Stability Equivalence with `List.mergeSort` -/

private theorem pairwise_stable_merge {β : Type*} (k idx : β → ℕ) {A B : List β}
    (hA : A.Pairwise (fun p q => k p < k q ∨ (k p = k q ∧ idx p < idx q)))
    (hB : B.Pairwise (fun p q => k p < k q ∨ (k p = k q ∧ idx p < idx q)))
    (hAB : ∀ p ∈ A, ∀ q ∈ B, idx p < idx q) :
    (List.merge A B (fun p q => decide (k p ≤ k q))).Pairwise
      (fun p q => k p < k q ∨ (k p = k q ∧ idx p < idx q)) := by
  induction A generalizing B with
  | nil => simpa using hB
  | cons a as iha =>
    induction B with
    | nil => simpa using hA
    | cons b bs ihb =>
      rw [List.cons_merge_cons]
      obtain ⟨ha_as, has_pw⟩ := List.pairwise_cons.mp hA
      obtain ⟨hb_bs, hbs_pw⟩ := List.pairwise_cons.mp hB
      by_cases hle : k a ≤ k b
      · simp only [decide_eq_true hle, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun z hz => ?_, iha has_pw hB fun p hp q hq =>
          hAB p (List.mem_cons_of_mem a hp) q hq⟩
        rcases List.mem_append.mp ((List.merge_perm_append _).subset hz) with hzas | hzbs
        · exact ha_as z hzas
        · have hab_idx : idx a < idx z := hAB a List.mem_cons_self z hzbs
          rcases List.mem_cons.mp hzbs with rfl | hzb'
          · omega
          · have hbz := hb_bs z hzb'; omega
      · have hlt : k b < k a := by omega
        simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun z hz => ?_, ihb hbs_pw fun p hp q hq =>
          hAB p hp q (List.mem_cons_of_mem b hq)⟩
        rcases List.mem_append.mp ((List.merge_perm_append _).subset hz) with hzas | hzbs
        · rcases List.mem_cons.mp hzas with rfl | hza'
          · exact Or.inl hlt
          · have haz := ha_as z hza'; omega
        · exact hb_bs z hzbs

private theorem pairwise_stableKeyOrder_merge {keys A B : List ℕ}
    (hA : A.Pairwise (StableKeyOrder keys)) (hB : B.Pairwise (StableKeyOrder keys))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    (List.merge A B (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0))).Pairwise
      (StableKeyOrder keys) :=
  pairwise_stable_merge (keys.getD · 0) id hA hB hAB

private theorem pairwise_stablePair_merge {α : Type*} (key : α → ℕ)
    {A B : List (α × ℕ)}
    (hA : A.Pairwise (fun p q => key p.1 < key q.1 ∨ (key p.1 = key q.1 ∧ p.2 < q.2)))
    (hB : B.Pairwise (fun p q => key p.1 < key q.1 ∨ (key p.1 = key q.1 ∧ p.2 < q.2)))
    (hAB : ∀ p ∈ A, ∀ q ∈ B, p.2 < q.2) :
    (List.merge A B (fun p q => decide (key p.1 ≤ key q.1))).Pairwise
      (fun p q => key p.1 < key q.1 ∨ (key p.1 = key q.1 ∧ p.2 < q.2)) :=
  pairwise_stable_merge (fun p => key p.1) Prod.snd hA hB hAB

private theorem map_fst_merge_zip {α : Type*} (key : α → ℕ) (A B : List (α × ℕ)) :
    (List.merge A B (fun p q => decide (key p.1 ≤ key q.1))).map Prod.fst =
      List.merge (A.map Prod.fst) (B.map Prod.fst) (fun x y => decide (key x ≤ key y)) := by
  induction A generalizing B with
  | nil => simp
  | cons a as iha =>
    induction B with
    | nil => simp
    | cons b bs ihb =>
      rw [List.cons_merge_cons, List.map_cons, List.map_cons, List.cons_merge_cons]
      by_cases h : decide (key a.1 ≤ key b.1) = true
      · simp [h, iha (b :: bs)]
      · simp [h, ihb]

private theorem mergeSort_zipIdx_spec {α : Type*} (xs : List α) (key : α → ℕ) (s : ℕ) :
    (((xs.zipIdx s).mergeSort (fun p q => decide (key p.1 ≤ key q.1))).Pairwise
      (fun p q => key p.1 < key q.1 ∨ (key p.1 = key q.1 ∧ p.2 < q.2))) ∧
    ((xs.zipIdx s).mergeSort (fun p q => decide (key p.1 ≤ key q.1))).map Prod.fst =
      xs.mergeSort (fun x y => decide (key x ≤ key y)) := by
  suffices ∀ k (xs : List α) (s : ℕ), xs.length ≤ k →
      (((xs.zipIdx s).mergeSort (fun p q => decide (key p.1 ≤ key q.1))).Pairwise
        (fun p q => key p.1 < key q.1 ∨ (key p.1 = key q.1 ∧ p.2 < q.2))) ∧
      ((xs.zipIdx s).mergeSort (fun p q => decide (key p.1 ≤ key q.1))).map Prod.fst =
        xs.mergeSort (fun x y => decide (key x ≤ key y)) from this xs.length xs s le_rfl
  intro k
  induction k with
  | zero =>
    intro xs s hk
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    simp
  | succ k ih =>
    intro xs s hk
    rcases xs with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
    · simp
    · simp
    · have hL_le : ((x₁ :: x₂ :: rest).take ((rest.length + 3) / 2)).length ≤ k := by
        rw [List.length_take_of_le (by simp; omega)]
        simp only [List.length_cons] at hk; omega
      have hR_le : ((x₁ :: x₂ :: rest).drop ((rest.length + 3) / 2)).length ≤ k := by
        rw [List.length_drop]
        simp only [List.length_cons] at hk ⊢; omega
      obtain ⟨hpwL, hmapL⟩ := ih ((x₁ :: x₂ :: rest).take ((rest.length + 3) / 2)) s hL_le
      obtain ⟨hpwR, hmapR⟩ := ih ((x₁ :: x₂ :: rest).drop ((rest.length + 3) / 2))
        (s + ((x₁ :: x₂ :: rest).take ((rest.length + 3) / 2)).length) hR_le
      let L := (x₁ :: x₂ :: rest).take ((rest.length + 3) / 2)
      let R := (x₁ :: x₂ :: rest).drop ((rest.length + 3) / 2)
      have hLR : L ++ R = x₁ :: x₂ :: rest := List.take_append_drop _ _
      have hlenL : L.length = (rest.length + 3) / 2 :=
        List.length_take_of_le (by simp; omega)
      have hlenR : R.length = (rest.length + 2) - (rest.length + 3) / 2 := by
        simp [R]
      have hzip : (x₁ :: x₂ :: rest).zipIdx s = L.zipIdx s ++ R.zipIdx (s + L.length) := by
        rw [← hLR, List.zipIdx_append]
      have hms_zip :
          ((x₁ :: x₂ :: rest).zipIdx s).mergeSort (fun p q => decide (key p.1 ≤ key q.1)) =
            List.merge
              ((L.zipIdx s).mergeSort (fun p q => decide (key p.1 ≤ key q.1)))
              ((R.zipIdx (s + L.length)).mergeSort (fun p q => decide (key p.1 ≤ key q.1)))
              (fun p q => decide (key p.1 ≤ key q.1)) := by
        rw [hzip]
        exact List.mergeSort_append (L.zipIdx s) (R.zipIdx (s + L.length))
          (by simp [hlenL, hlenR]; omega) (by simp [hlenL, hlenR]; omega)
      have hms_plain :
          (x₁ :: x₂ :: rest).mergeSort (fun x y => decide (key x ≤ key y)) =
            List.merge
              (L.mergeSort (fun x y => decide (key x ≤ key y)))
              (R.mergeSort (fun x y => decide (key x ≤ key y)))
              (fun x y => decide (key x ≤ key y)) := by
        rw [← hLR]
        exact List.mergeSort_append L R
          (by simp [hlenL, hlenR]; omega) (by simp [hlenL, hlenR]; omega)
      constructor
      · rw [hms_zip]
        refine pairwise_stablePair_merge key hpwL hpwR fun p hp q hq => ?_
        have hp' := List.snd_lt_add_of_mem_zipIdx ((List.mergeSort_perm _ _).subset hp)
        have hq' := List.le_snd_of_mem_zipIdx ((List.mergeSort_perm _ _).subset hq)
        omega
      · rw [hms_zip, map_fst_merge_zip, hmapL, hmapR, hms_plain]

/-- Indexing `xs : List α` by any permutation `perm` of `List.range xs.length` ordered by
`StableKeyOrder (xs.map key)` yields `xs.mergeSort (fun x y => decide (key x ≤ key y))`
identically. -/
theorem filterMap_getElem?_eq_mergeSort {α : Type*} (xs : List α) (key : α → ℕ)
    {perm : List ℕ} (hperm : perm.Perm (List.range xs.length))
    (hpw : perm.Pairwise (StableKeyOrder (xs.map key))) :
    perm.filterMap (xs[·]?) = xs.mergeSort (fun x y => decide (key x ≤ key y)) := by
  let Z := xs.zipIdx 0
  have hZ_len : Z.length = xs.length := by simp [Z]
  have hperm_Z : (perm.filterMap (Z[·]?)).Perm Z := by
    conv_rhs => rw [← List.filterMap_range_getElem? (xs := Z), hZ_len]
    exact hperm.filterMap (Z[·]?)
  have hpw_Z : (perm.filterMap (Z[·]?)).Pairwise
      (fun p q => key p.1 < key q.1 ∨ (key p.1 = key q.1 ∧ p.2 < q.2)) := by
    have hbound : ∀ i ∈ perm, i < xs.length := fun i hi => List.mem_range.mp (hperm.subset hi)
    have h1 : ∀ {L : List ℕ}, (∀ i ∈ L, i < xs.length) →
        L.Pairwise (StableKeyOrder (xs.map key)) →
        (L.filterMap (Z[·]?)).Pairwise
          (fun p q => key p.1 < key q.1 ∨ (key p.1 = key q.1 ∧ p.2 < q.2)) := by
      intro L hL hLpw
      induction hLpw with
      | nil => exact .nil
      | @cons a as ha _ ih =>
        have ha_lt : a < xs.length := hL a List.mem_cons_self
        have haZ : a < Z.length := by omega
        rw [List.filterMap_cons_some (List.getElem?_eq_getElem haZ), List.pairwise_cons]
        refine ⟨fun q hq => ?_, ih fun i hi => hL i (List.mem_cons_of_mem a hi)⟩
        rcases List.mem_filterMap.mp hq with ⟨b, hb_mem, hb_eq⟩
        have hb_lt : b < xs.length := hL b (List.mem_cons_of_mem a hb_mem)
        have hbZ : b < Z.length := by omega
        rw [List.getElem?_eq_getElem hbZ, Option.some.injEq] at hb_eq
        subst hb_eq
        have hab := ha b hb_mem
        simp only [StableKeyOrder, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem ha_lt, List.getElem?_eq_getElem hb_lt,
          Option.map_some, Option.getD_some] at hab
        simpa [Z] using hab
    exact h1 hbound hpw
  obtain ⟨hms_pw, hms_map⟩ := mergeSort_zipIdx_spec xs key 0
  have heq_Z : perm.filterMap (Z[·]?) =
      Z.mergeSort (fun p q => decide (key p.1 ≤ key q.1)) :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => absurd hab (by omega)) hpw_Z hms_pw
      (hperm_Z.trans (List.mergeSort_perm _ _).symm)
  have hmap_fm : ∀ {L : List ℕ}, (∀ i ∈ L, i < xs.length) →
      (L.filterMap (Z[·]?)).map Prod.fst = L.filterMap (xs[·]?) := by
    intro L hbound
    induction L with
    | nil => rfl
    | cons a as ih =>
      have ha_lt : a < xs.length := hbound a List.mem_cons_self
      have haZ : a < Z.length := by omega
      rw [List.filterMap_cons_some (List.getElem?_eq_getElem haZ),
        List.filterMap_cons_some (List.getElem?_eq_getElem ha_lt),
        List.map_cons, ih (fun i hi => hbound i (List.mem_cons_of_mem a hi))]
      simp [Z]
  rw [← hmap_fm (fun i hi => List.mem_range.mp (hperm.subset hi)), heq_Z, hms_map]

/-! ## Private Slice & Memory Helpers -/

private def slice {α : Type*} (L : List α) (a k : ℕ) : List α :=
  (L.drop a).take k

private theorem slice_zero {α : Type*} (L : List α) (a : ℕ) : slice L a 0 = [] := by
  simp [slice]

private theorem slice_eq_cons {α : Type*} (L : List α) {a b : ℕ} (hab : a < b)
    (hb : b ≤ L.length) :
    slice L a (b - a) = L[a]'(by omega) :: slice L (a + 1) (b - (a + 1)) := by
  have ha : a < L.length := by omega
  rw [slice, List.drop_eq_getElem_cons ha, show b - a = (b - (a + 1)) + 1 by omega,
    List.take_succ_cons]
  rfl

private theorem take_append_slice {α : Type*} (L : List α) {a b : ℕ} (hab : a ≤ b) :
    L.take a ++ slice L a (b - a) = L.take b := by
  rw [slice, ← List.take_add, Nat.add_sub_of_le hab]

private theorem slice_append_left {α : Type*} {xs ys : List α} {a k : ℕ}
    (h : a + k ≤ xs.length) : slice (xs ++ ys) a k = slice xs a k := by
  rw [slice, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]
  rfl

private theorem holdsList_read_key {kb pb : ℕ} {keys L : List ℕ} {mem : ℕ → ℕ}
    (hkeys : Block.HoldsList kb keys mem) (hL : Block.HoldsList pb L mem)
    (hbound : ∀ v ∈ L, v < keys.length) {p : ℕ} (hp : p < L.length) :
    mem (pb + p) = L[p] ∧ L[p] < keys.length ∧ mem (kb + L[p]) = keys.getD L[p] 0 := by
  have hu : L[p] < keys.length := hbound _ (List.getElem_mem hp)
  refine ⟨hL.get p hp, hu, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  exact hkeys.get _ hu

/-! ## Registers (`Fin 18`) and Structured Program -/

namespace Reg

/-- Number of elements `n = keys.length` to sort. -/
abbrev len : Fin 18 := 0
/-- Base address `kb` of the `n`-word key array `keys`. -/
abbrev keyBase : Fin 18 := 1
/-- Base address `pb` of the `n`-word output index permutation `perm`. -/
abbrev permBase : Fin 18 := 2
/-- Base address `bb` of the `n`-word merge scratch buffer. -/
abbrev bufBase : Fin 18 := 3

private abbrev one : Fin 18 := 4
private abbrev step : Fin 18 := 5
private abbrev wRun : Fin 18 := 6
private abbrev lo : Fin 18 := 7
private abbrev mid : Fin 18 := 8
private abbrev hi : Fin 18 := 9
private abbrev pA : Fin 18 := 10
private abbrev pB : Fin 18 := 11
private abbrev outIdx : Fin 18 := 12
private abbrev uA : Fin 18 := 13
private abbrev wA : Fin 18 := 14
private abbrev uB : Fin 18 := 15
private abbrev wB : Fin 18 := 16
private abbrev addr : Fin 18 := 17

end Reg

open Reg

private def copyMap : Fin 7 → Fin 18
  | 0 => bufBase
  | 1 => permBase
  | 2 => len
  | 3 => step
  | 4 => addr
  | 5 => uA
  | 6 => one

private theorem copyMap_injective : Function.Injective copyMap := by decide

private def initPermBody : Code .standard 18 := ram[
  addr ← permBase + step;
  *addr ← step;
  step ← step + one ]

private def mergeElemBody : Code .standard 18 := ram[
  if pA < mid then [
    if pB < hi then [
      addr ← permBase + pA; uA ← *addr;
      addr ← permBase + pB; uB ← *addr;
      addr ← keyBase + uA; wA ← *addr;
      addr ← keyBase + uB; wB ← *addr;
      if wB < wA then [
        addr ← bufBase + outIdx; *addr ← uB; pB ← pB + one
      ] else [
        addr ← bufBase + outIdx; *addr ← uA; pA ← pA + one
      ]
    ] else [
      addr ← permBase + pA; uA ← *addr;
      addr ← bufBase + outIdx; *addr ← uA; pA ← pA + one
    ]
  ] else [
    addr ← permBase + pB; uB ← *addr;
    addr ← bufBase + outIdx; *addr ← uB; pB ← pB + one
  ];
  outIdx ← outIdx + one ]

private def mergePassSetup : Code .standard 18 := ram[
  mid ← lo + wRun;
  if len < mid then [ mid ← len ] else [ mid ← mid ];
  hi ← mid + wRun;
  if len < hi then [ hi ← len ] else [ hi ← hi ];
  pA ← lo;
  pB ← mid;
  outIdx ← lo ]

private def mergePassBody : Code .standard 18 :=
  .seq mergePassSetup (.seq (.loop (.lt outIdx hi) mergeElemBody) (.op (.copy lo hi)))

private def outerPassBody : Code .standard 18 := ram[
  one ← #1;
  lo ← #0;
  while lo < len do [ ⟪mergePassBody⟫ ];
  ⟪ArrayCopy.program.rename copyMap⟫;
  wRun ← wRun + wRun ]

/-- Deterministic bottom-up iterative key-indexed permutation merge sort over `Basis.standard`. -/
def mergeSortPerm : Code .standard 18 := ram[
  one ← #1;
  step ← #0;
  while step < len do [ ⟪initPermBody⟫ ];
  wRun ← #1;
  while wRun < len do [ ⟪outerPassBody⟫ ] ]

/-- `mergeSortPerm` never reads the physical word width. -/
theorem not_readsWidth_mergeSortPerm : ¬ mergeSortPerm.ReadsWidth := by
  decide

/-- `mergeSortPerm` is deterministic (randomness-free). -/
theorem isRandFree_mergeSortPerm : mergeSortPerm.IsRandFree := by
  decide

/-! ## Loop Invariants and Execution Proof -/

/-- Each block of the given width is stable-sorted and contains only indices in the
corresponding original interval. The last block may be shorter than the width. -/
structure StableRuns (keys : List ℕ) (width : ℕ) (indices : List ℕ) : Prop where
  /-- Every block is sorted by key and then by original index. -/
  ordered : ∀ q : ℕ, ((indices.drop (q * width)).take width).Pairwise (StableKeyOrder keys)
  /-- Every index in a block belongs to that block's original interval. -/
  index_bounds : ∀ q a : ℕ, a ∈ (indices.drop (q * width)).take width →
    q * width ≤ a ∧ a < (q + 1) * width

/-- The completed prefix of a pass permutes the same prefix of the source and has
stable-sorted, range-bounded blocks at the new width. -/
structure StableMergePrefix (keys source : List ℕ) (width written : ℕ)
    (output : List ℕ) : Prop where
  /-- The output occupies exactly the written prefix. -/
  length_eq : output.length = written
  /-- The output contains exactly the indices of the written part of the source. -/
  perm : output.Perm (source.take written)
  /-- The written blocks have the new width. -/
  runs : StableRuns keys width output

private structure OuterInv (keys : List ℕ) (pb bb : ℕ) (x_mem : ℕ → ℕ) (y : Data 18) : Prop where
  mod : Modifies ((Block.mk pb keys.length).footprint ∪ (Block.mk bb keys.length).footprint)
    x_mem y.mem
  state :
    ∃ (pass : ℕ) (L : List ℕ),
      pass ≤ Nat.clog 2 keys.length ∧
      y.regs wRun = 2 ^ pass ∧
      Block.HoldsList pb L y.mem ∧
      L.Perm (List.range keys.length) ∧
      StableRuns keys (2 ^ pass) L

private structure MidInv (keys L : List ℕ) (bb W : ℕ)
    (y_mem : ℕ → ℕ) (u : Data 18) : Prop where
  lo_le : u.regs lo ≤ keys.length
  lo_div : u.regs lo < keys.length → ∃ p : ℕ, u.regs lo = p * (2 * W)
  mod : Modifies (Block.mk bb keys.length).footprint y_mem u.mem
  state :
    ∃ acc : List ℕ,
      Block.HoldsList bb acc u.mem ∧ StableMergePrefix keys L (2 * W) (u.regs lo) acc

private structure InInv (keys L : List ℕ) (bb lo_v mid_v hi_v : ℕ)
    (u_mem : ℕ → ℕ) (idx_v : ℕ) (v : Data 18) : Prop where
  pA_lo : lo_v ≤ v.regs pA
  pA_hi : v.regs pA ≤ mid_v
  pB_lo : mid_v ≤ v.regs pB
  pB_hi : v.regs pB ≤ hi_v
  idx_lo : lo_v ≤ idx_v
  rem_sum : (mid_v - v.regs pA) + (hi_v - v.regs pB) = hi_v - idx_v
  mod : Modifies (Block.mk (bb + lo_v) (hi_v - lo_v)).footprint u_mem v.mem
  state :
    ∃ pref : List ℕ,
      pref.length = idx_v - lo_v ∧
      Block.HoldsList (bb + lo_v) pref v.mem ∧
      pref ++ List.merge (slice L (v.regs pA) (mid_v - v.regs pA))
          (slice L (v.regs pB) (hi_v - v.regs pB))
          (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0)) =
        List.merge (slice L lo_v (mid_v - lo_v)) (slice L mid_v (hi_v - mid_v))
          (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0))

private theorem mergeElemBody_exec {w kb pb bb lo_v mid_v hi_v : ℕ}
    (keys L : List ℕ) (u_mem : ℕ → ℕ)
    (hL_len : L.length = keys.length)
    (hL_bound : ∀ v ∈ L, v < keys.length)
    (hhi_le : hi_v ≤ keys.length)
    (hdisj1 : kb + keys.length ≤ pb) (hdisj2 : pb + keys.length ≤ bb)
    (hfit : Fits w (bb + 2 * keys.length + 1))
    (hu_keys : Block.HoldsList kb keys u_mem)
    (hu_L : Block.HoldsList pb L u_mem)
    (v : Data 18)
    (hvo : v.regs one = 1) (hvkb : v.regs keyBase = kb)
    (hvpb : v.regs permBase = pb) (hvbb : v.regs bufBase = bb)
    (hvmid : v.regs mid = mid_v) (hvhi : v.regs hi = hi_v)
    {k : ℕ} (hk : v.regs outIdx = k)
    (hv : InInv keys L bb lo_v mid_v hi_v u_mem k v)
    (hlt_in : k < hi_v) :
    WP w mergeElemBody v fun v' t => t ≤ 16 ∧
      v'.regs outIdx = k + 1 ∧
      InInv keys L bb lo_v mid_v hi_v u_mem (k + 1) v' := by
  subst hk
  obtain ⟨hpa1, hpa2, hpb1, hpb2, hidx_lo, hrem_sum, hmod_in, pref, hpref_len, hpref_mem,
    hmerge_inv⟩ := hv
  have hv_keys : Block.HoldsList kb keys v.mem := by
    ram_keep hu_keys using hmod_in
  have hv_L : Block.HoldsList pb L v.mem := by
    ram_keep hu_L using hmod_in
  have hstep (elem pa' pb' : ℕ) (v' : Data 18)
      (hbds : lo_v ≤ pa' ∧ pa' ≤ mid_v ∧ mid_v ≤ pb' ∧ pb' ≤ hi_v ∧
        (mid_v - pa') + (hi_v - pb') = hi_v - (v.regs outIdx + 1))
      (hmrg : elem :: List.merge (slice L pa' (mid_v - pa')) (slice L pb' (hi_v - pb'))
          (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0)) =
        List.merge (slice L (v.regs pA) (mid_v - v.regs pA))
          (slice L (v.regs pB) (hi_v - v.regs pB))
          (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0)))
      (hmem : v'.mem = Function.update v.mem (bb + v.regs outIdx) elem)
      (hpA : v'.regs pA = pa') (hpB : v'.regs pB = pb')
      (hout : v'.regs outIdx = v.regs outIdx + 1) :
      v'.regs outIdx = v.regs outIdx + 1 ∧
        InInv keys L bb lo_v mid_v hi_v u_mem (v.regs outIdx + 1) v' := by
    obtain ⟨hpA1, hpA2, hpB1, hpB2, hrem⟩ := hbds
    have haddr : bb + lo_v + pref.length = bb + v.regs outIdx := by
      rw [hpref_len, Nat.add_assoc, Nat.add_sub_of_le hidx_lo]
    have hwrite := Modifies.write_of_owns (m := v.mem) (base := bb + lo_v) (n := hi_v - lo_v)
      (a := bb + v.regs outIdx) ⟨Nat.add_le_add_left hidx_lo bb, by
        rw [Nat.add_assoc, Nat.add_sub_of_le (hidx_lo.trans hlt_in.le)]
        exact Nat.add_lt_add_left hlt_in bb⟩ elem
    refine ⟨hout, ⟨hpA ▸ hpA1, hpA ▸ hpA2, hpB ▸ hpB1, hpB ▸ hpB2, by omega,
      by rwa [hpA, hpB], ?_, pref ++ [elem], by simp [hpref_len]; omega, ?_, ?_⟩⟩
    · simpa only [hmem, Finset.union_self] using hmod_in.trans hwrite
    · simpa only [hmem, haddr] using hpref_mem.append_one elem
    · rw [List.append_assoc, List.singleton_append, hpA, hpB, hmrg, hmerge_inv]
  unfold mergeElemBody
  by_cases hcA : v.regs pA < mid_v
  · obtain ⟨hread_uA, huA_lt_n, hread_wA⟩ :=
      holdsList_read_key hv_keys hv_L hL_bound (by omega : v.regs pA < L.length)
    have hslA := slice_eq_cons L hcA (by omega)
    by_cases hcB : v.regs pB < hi_v
    · obtain ⟨hread_uB, huB_lt_n, hread_wB⟩ :=
        holdsList_read_key hv_keys hv_L hL_bound (by omega : v.regs pB < L.length)
      have hslB := slice_eq_cons L hcB (by omega)
      by_cases hcW : keys.getD L[v.regs pB] 0 < keys.getD L[v.regs pA] 0
      · have hcmp_f : decide (keys.getD L[v.regs pA] 0 ≤ keys.getD L[v.regs pB] 0) = false := by
          simp only [decide_eq_false_iff_not]; omega
        wram_exec * [hvo, hvkb, hvpb, hvbb, hvmid, hvhi, hcA, hcB,
          hread_uA, hread_uB, hread_wA, hread_wB, hcW]
        refine hstep L[v.regs pB] (v.regs pA) (v.regs pB + 1) _ (by omega) ?_ ?_ ?_ ?_ ?_
        · rw [hslA, hslB, List.cons_merge_cons, hcmp_f]; rfl
        all_goals wram_simp [Data.write_mem]
      · have hcmp_t : decide (keys.getD L[v.regs pA] 0 ≤ keys.getD L[v.regs pB] 0) = true := by
          simp only [decide_eq_true_eq]; omega
        wram_exec * [hvo, hvkb, hvpb, hvbb, hvmid, hvhi, hcA, hcB,
          hread_uA, hread_uB, hread_wA, hread_wB, hcW]
        refine hstep L[v.regs pA] (v.regs pA + 1) (v.regs pB) _ (by omega) ?_ ?_ ?_ ?_ ?_
        · rw [hslA, hslB, List.cons_merge_cons, hcmp_t]; rfl
        all_goals wram_simp [Data.write_mem]
    · have hsubB : hi_v - v.regs pB = 0 := by omega
      have hslB : slice L (v.regs pB) (hi_v - v.regs pB) = [] := by rw [hsubB, slice_zero]
      wram_exec * [hvo, hvpb, hvbb, hvmid, hvhi, hcA, hcB, hread_uA]
      refine hstep L[v.regs pA] (v.regs pA + 1) (v.regs pB) _ (by omega) ?_ ?_ ?_ ?_ ?_
      · simp [hslA, hslB]
      all_goals wram_simp [Data.write_mem]
  · have hcB : v.regs pB < hi_v := by omega
    have hread_uB : v.mem (pb + v.regs pB) = L[v.regs pB]'(by omega) := hv_L.get _ (by omega)
    have hsubA : mid_v - v.regs pA = 0 := by omega
    have hslA : slice L (v.regs pA) (mid_v - v.regs pA) = [] := by rw [hsubA, slice_zero]
    have hslB := slice_eq_cons L hcB (by omega)
    wram_exec * [hvo, hvpb, hvbb, hvmid, hcA, hread_uB]
    refine hstep L[v.regs pB] (v.regs pA) (v.regs pB + 1) _ (by omega) ?_ ?_ ?_ ?_ ?_
    · simp [hslA, hslB]
    all_goals wram_simp [Data.write_mem]

private theorem mergePassSetup_exec {w bb W lo_v mid_v hi_v : ℕ}
    (keys L : List ℕ) (u : Data 18)
    (hW_lt : W < keys.length) (hlo_lt : lo_v < keys.length)
    (hmid_def : mid_v = min keys.length (lo_v + W))
    (hhi_def : hi_v = min keys.length (mid_v + W))
    (hfit : Fits w (bb + 2 * keys.length + 1))
    (hun : u.regs len = keys.length) (huw : u.regs wRun = W) (hlo_def : u.regs lo = lo_v) :
    ∃ u1 : Data 18, ExecWithin w mergePassSetup u u1 11 ∧
      u1.regs mid = mid_v ∧ u1.regs hi = hi_v ∧ u1.regs outIdx = lo_v ∧
      InInv keys L bb lo_v mid_v hi_v u.mem lo_v u1 := by
  have hle1 : lo_v ≤ mid_v := by omega
  have hle2 : mid_v ≤ hi_v := by omega
  have hrem : (mid_v - lo_v) + (hi_v - mid_v) = hi_v - lo_v := by omega
  have hinv (u1 : Data 18) (hmem : u1.mem = u.mem)
      (hmid : u1.regs mid = mid_v) (hhi : u1.regs hi = hi_v)
      (hpA : u1.regs pA = lo_v) (hpB : u1.regs pB = mid_v) (hout : u1.regs outIdx = lo_v) :
      u1.regs mid = mid_v ∧ u1.regs hi = hi_v ∧ u1.regs outIdx = lo_v ∧
        InInv keys L bb lo_v mid_v hi_v u.mem lo_v u1 :=
    ⟨hmid, hhi, hout, ⟨hpA.symm ▸ le_rfl, hpA.symm ▸ hle1, hpB.symm ▸ le_rfl, hpB.symm ▸ hle2,
      le_rfl, by rwa [hpA, hpB], hmem ▸ Modifies.refl _ _, [], by simp,
      Block.holdsList_nil _ _, by simp [hpA, hpB]⟩⟩
  unfold mergePassSetup
  by_cases hm1 : keys.length < lo_v + W
  · have hm_eq : mid_v = keys.length := by omega
    have hh2 : keys.length < keys.length + W := by omega
    have hh_eq : hi_v = keys.length := by omega
    wram_exec * [hun, huw, hlo_def, hm1, hh2]
    refine hinv _ rfl ?_ ?_ ?_ ?_ ?_
    all_goals wram_simp [hlo_def, hm_eq, hh_eq]
  · have hm_eq : mid_v = lo_v + W := by omega
    by_cases hh2 : keys.length < mid_v + W
    · have hh_eq : hi_v = keys.length := by omega
      have hh2' : keys.length < lo_v + W + W := by omega
      wram_exec * [hun, huw, hlo_def, hm1, hh2']
      refine hinv _ rfl ?_ ?_ ?_ ?_ ?_
      all_goals wram_simp [hlo_def, hm_eq, hh_eq]
    · have hh_eq : hi_v = lo_v + W + W := by omega
      have hh2' : ¬ (keys.length < lo_v + W + W) := by omega
      wram_exec * [hun, huw, hlo_def, hm1, hh2']
      refine hinv _ rfl ?_ ?_ ?_ ?_ ?_
      all_goals wram_simp [hlo_def, hm_eq, hh_eq]

private theorem mergeRuns_stable {keys L M : List ℕ} {W p lo_v mid_v hi_v : ℕ}
    (hL_len : L.length = keys.length)
    (hlo_eq : lo_v = p * (2 * W))
    (hmid_def : mid_v = min keys.length (lo_v + W))
    (hhi_def : hi_v = min keys.length (mid_v + W))
    (hruns : StableRuns keys W L)
    (hM_eq : M = List.merge (slice L lo_v (mid_v - lo_v)) (slice L mid_v (hi_v - mid_v))
      (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0))) :
    M.Pairwise (StableKeyOrder keys) ∧
      (∀ z ∈ M, p * (2 * W) ≤ z ∧ z < (p + 1) * (2 * W)) := by
  have h2pW : (2 * p) * W = lo_v := by rw [hlo_eq, Nat.mul_comm 2 p, Nat.mul_assoc]
  have hA_eq : slice L lo_v (mid_v - lo_v) = slice L ((2 * p) * W) W := by
    rw [h2pW]; simp only [slice]
    have hmid_sub : mid_v - lo_v = min W (L.drop lo_v).length := by simp [hL_len]; omega
    rw [hmid_sub, ← List.take_eq_take_min]
  have hB_cases :
      slice L mid_v (hi_v - mid_v) = slice L ((2 * p + 1) * W) W ∨
        slice L mid_v (hi_v - mid_v) = [] := by
    by_cases hm_lt : lo_v + W < keys.length
    · have hm_eq : mid_v = (2 * p + 1) * W := by
        have h1 : (2 * p + 1) * W = lo_v + W := by rw [Nat.add_mul, Nat.one_mul, h2pW]
        rw [h1]; omega
      left
      rw [hm_eq]; simp only [slice]
      have hhi_sub : hi_v - (2 * p + 1) * W = min W (L.drop ((2 * p + 1) * W)).length := by
        simp [hL_len, ← hm_eq]; omega
      rw [hhi_sub, ← List.take_eq_take_min]
    · right
      rw [show hi_v - mid_v = 0 by omega, slice_zero]
  have hB_pw : (slice L mid_v (hi_v - mid_v)).Pairwise (StableKeyOrder keys) := by
    rcases hB_cases with hB_eq | hB_nil
    · exact hB_eq ▸ hruns.ordered (2 * p + 1)
    · rw [hB_nil]; exact .nil
  have hB_sub : ∀ y ∈ slice L mid_v (hi_v - mid_v), y ∈ slice L ((2 * p + 1) * W) W := by
    intro y hy
    rcases hB_cases with hB_eq | hB_nil
    · rwa [← hB_eq]
    · rw [hB_nil] at hy; simp at hy
  have hM_perm : M.Perm (slice L lo_v (mid_v - lo_v) ++ slice L mid_v (hi_v - mid_v)) := by
    rw [hM_eq]; exact List.merge_perm_append _
  refine ⟨?_, fun z hz => ?_⟩
  · rw [hM_eq]
    refine pairwise_stableKeyOrder_merge (hA_eq ▸ hruns.ordered (2 * p)) hB_pw fun a ha b hb => ?_
    have ha' := hruns.index_bounds (2 * p) a (by rwa [hA_eq] at ha)
    have hb' := hruns.index_bounds (2 * p + 1) b (hB_sub b hb)
    omega
  · rcases List.mem_append.mp (hM_perm.subset hz) with hzA | hzB
    · have h1 := hruns.index_bounds (2 * p) z (by rwa [hA_eq] at hzA)
      have hp1 : 2 * p * W = p * (2 * W) := by rw [Nat.mul_comm 2 p, Nat.mul_assoc]
      have hp2 : (2 * p + 1) * W ≤ (p + 1) * (2 * W) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, ← hp1]; omega
      omega
    · have h1 := hruns.index_bounds (2 * p + 1) z (hB_sub z hzB)
      have hp1 : p * (2 * W) ≤ (2 * p + 1) * W := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm p 2]; omega
      have hp2 : (2 * p + 1 + 1) * W = (p + 1) * (2 * W) := by
        change (2 * (p + 1)) * W = (p + 1) * (2 * W)
        rw [Nat.mul_comm 2 (p + 1), Nat.mul_assoc]
      omega

/-- The initial list of original indices has stable runs of width one. -/
theorem stableRuns_range (keys : List ℕ) : StableRuns keys 1 (List.range keys.length) := by
  constructor
  · intro q
    have hlen : ((List.range keys.length).drop (q * 1) |>.take 1).length ≤ 1 := by
      simp only [List.length_take]
      exact Nat.min_le_left ..
    generalize hb : ((List.range keys.length).drop (q * 1)).take 1 = b at hlen ⊢
    cases b with
    | nil => exact .nil
    | cons a b =>
      cases b with
      | nil => exact List.pairwise_singleton _ _
      | cons x xs => simp at hlen
  · intro q a ha
    simp only [Nat.mul_one] at ha ⊢
    by_cases hq : q < keys.length
    · have hq' : q < (List.range keys.length).length := by simpa using hq
      rw [List.drop_eq_getElem_cons hq', List.take_succ_cons, List.take_zero,
        List.mem_singleton, List.getElem_range] at ha
      subst a
      exact ⟨le_rfl, Nat.lt_succ_self _⟩
    · rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hq), List.take_nil] at ha
      exact (List.not_mem_nil ha).elim

/-- A merge pass starts with an empty written prefix. -/
theorem stableMergePrefix_empty (keys source : List ℕ) (width : ℕ) :
    StableMergePrefix keys source width 0 [] := by
  refine ⟨rfl, by simp, ⟨?_, ?_⟩⟩
  · intro q
    simp
  · intro q a ha
    simp at ha

/-- Appending the merge of the two adjacent source blocks advances the output prefix.
The target block has twice the width and remains stable-sorted and range-bounded. -/
theorem stableMergePrefix_step {keys source output merged : List ℕ} {width p lo mid hi : ℕ}
    (hlen : source.length = keys.length)
    (hs : StableRuns keys width source)
    (ho : StableMergePrefix keys source (2 * width) lo output)
    (hlo : lo = p * (2 * width))
    (hmid : mid = min keys.length (lo + width))
    (hhi : hi = min keys.length (mid + width))
    (hm : merged = ((source.drop lo).take (mid - lo)).merge
      ((source.drop mid).take (hi - mid)) (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0))) :
    StableMergePrefix keys source (2 * width) hi (output ++ merged) := by
  have hlen_pre := ho.perm.length_eq
  rw [ho.length_eq, List.length_take, hlen] at hlen_pre
  have hlo_le : lo ≤ keys.length := by omega
  have hM_len : merged.length = hi - lo := by
    rw [hm]
    have hml := (List.merge_perm_append (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0))
      (xs := (source.drop lo).take (mid - lo)) (ys := (source.drop mid).take (hi - mid))).length_eq
    rw [hml, List.length_append, List.length_take, List.length_take, List.length_drop,
      List.length_drop, hlen]
    omega
  have hM_le : merged.length ≤ 2 * width := by omega
  obtain ⟨hmOrder, hmRange⟩ :=
    mergeRuns_stable hlen hlo hmid hhi hs hm
  have hmPerm : merged.Perm (slice source lo (mid - lo) ++ slice source mid (hi - mid)) :=
    hm ▸ List.merge_perm_append _
  have htake :
      source.take lo ++ (slice source lo (mid - lo) ++ slice source mid (hi - mid)) =
        source.take hi := by
    rw [← List.append_assoc, take_append_slice source (by omega : lo ≤ mid),
      take_append_slice source (by omega : mid ≤ hi)]
  have hblock (q : ℕ) :
      slice (output ++ merged) (q * (2 * width)) (2 * width) =
        slice output (q * (2 * width)) (2 * width) ∨
      (q = p ∧ slice (output ++ merged) (q * (2 * width)) (2 * width) = merged) ∨
      slice (output ++ merged) (q * (2 * width)) (2 * width) = [] := by
    rcases lt_trichotomy q p with hqp | rfl | hpq
    · exact Or.inl (slice_append_left (by rw [ho.length_eq, hlo]; stride_omega))
    · have hqEq : q * (2 * width) = output.length := hlo.symm.trans ho.length_eq.symm
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rw [slice, hqEq, List.drop_left' rfl, List.take_of_length_le hM_le]
    · have hend : (output ++ merged).length ≤ q * (2 * width) := by
        simp only [List.length_append, ho.length_eq, hlo]
        stride_omega
      refine Or.inr (Or.inr ?_)
      rw [slice, List.drop_eq_nil_of_le hend, List.take_nil]
  refine ⟨by simp only [List.length_append, ho.length_eq, hM_len]; omega, ?_, ⟨?_, ?_⟩⟩
  · rw [← htake]
    exact ho.perm.append hmPerm
  · intro q
    change (slice (output ++ merged) (q * (2 * width)) (2 * width)).Pairwise _
    rcases hblock q with h | ⟨-, h⟩ | h
    · rw [h]
      exact ho.runs.ordered q
    · rwa [h]
    · rw [h]
      exact .nil
  · intro q a ha
    change a ∈ slice (output ++ merged) (q * (2 * width)) (2 * width) at ha
    rcases hblock q with h | ⟨rfl, h⟩ | h
    · exact ho.runs.index_bounds q a (by rw [h] at ha; exact ha)
    · exact hmRange a (h ▸ ha)
    · simp [h] at ha

/-- When the run width covers the full input, its indices are stable-sorted. -/
theorem StableRuns.finish {keys indices : List ℕ} {width : ℕ}
    (h : StableRuns keys width indices) (hlen : indices.length ≤ width) :
    indices.Pairwise (StableKeyOrder keys) := by
  simpa only [Nat.zero_mul, List.drop_zero, List.take_of_length_le hlen] using h.ordered 0

/-- A completed pass whose width covers the full input returns a stable permutation. -/
theorem StableMergePrefix.finish {keys source output : List ℕ} {width : ℕ}
    (h : StableMergePrefix keys source width source.length output)
    (hlen : source.length ≤ width) : output.Perm source ∧ output.Pairwise (StableKeyOrder keys) :=
  ⟨by simpa only [List.take_length] using h.perm, h.runs.finish (h.length_eq ▸ hlen)⟩

private theorem mergePassBody_exec {w kb pb bb W : ℕ}
    (keys L : List ℕ) (y_mem : ℕ → ℕ)
    (hL_len : L.length = keys.length)
    (hL_bound : ∀ v ∈ L, v < keys.length)
    (hruns : StableRuns keys W L) (hW_pos : 0 < W) (hW_lt : W < keys.length)
    (hdisj1 : kb + keys.length ≤ pb) (hdisj2 : pb + keys.length ≤ bb)
    (hfit : Fits w (bb + 2 * keys.length + 1))
    (u : Data 18)
    (huo : u.regs one = 1) (hun : u.regs len = keys.length)
    (hukb : u.regs keyBase = kb) (hupb : u.regs permBase = pb)
    (hubb : u.regs bufBase = bb) (huw : u.regs wRun = W)
    (hu_keys : Block.HoldsList kb keys u.mem)
    (hu_L : Block.HoldsList pb L u.mem)
    (hu : MidInv keys L bb W y_mem u)
    (hlo_lt : u.regs lo < keys.length) :
    WP w mergePassBody u fun u' t =>
      MidInv keys L bb W y_mem u' ∧
      t + 2 + 34 * (keys.length - u'.regs lo) ≤ 34 * (keys.length - u.regs lo) := by
  obtain ⟨hulo_le, hulo_div, hmodM_u, acc, hacc_mem, hacc⟩ := hu
  let lo_v := u.regs lo
  have hacc_len : acc.length = lo_v := hacc.length_eq
  obtain ⟨p, hlo_eq⟩ : ∃ p, lo_v = p * (2 * W) := hulo_div hlo_lt
  let mid_v := min keys.length (lo_v + W)
  let hi_v := min keys.length (mid_v + W)
  have hhi_eq : hi_v = min keys.length (lo_v + 2 * W) := by dsimp [hi_v, mid_v]; omega
  unfold mergePassBody
  wram_call (mergePassSetup_exec (mid_v := mid_v) (hi_v := hi_v) keys L u hW_lt hlo_lt rfl rfl
    hfit hun huw rfl) framed with v₁ m₁ ⟨hmid1, hhi1, hout1, hP1⟩
  wram_loop_count (InInv keys L bb lo_v mid_v hi_v u.mem) limit hi_v cost 16 [hhi1, hout1]
  · intro k hlt v₂ m₂ hk_eq hIk
    exact mergeElemBody_exec keys L u.mem hL_len hL_bound (by omega) hdisj1 hdisj2 hfit
      hu_keys hu_L _ (by wram_simp [huo]) (by wram_simp [hukb]) (by wram_simp [hupb])
      (by wram_simp [hubb]) (by wram_simp [hmid1]) (by wram_simp [hhi1])
      (by wram_simp [hk_eq]) hIk hlt
  · intro v₂ m₂ _ hP2
    obtain ⟨hpa1, hpa2, hpb1, hpb2, _, hrem_end, hmod_u2, M, hM_len, hM_mem, hM_eq⟩ := hP2
    have hpA_end : v₂ pA = mid_v := by wram_simp at hpa2 hpb2 hrem_end; omega
    have hpB_end : v₂ pB = hi_v := by wram_simp at hpa2 hpb2 hrem_end; omega
    wram_simp at hM_eq hmod_u2 hM_mem
    rw [hpA_end, hpB_end, Nat.sub_self, Nat.sub_self, slice_zero, slice_zero] at hM_eq
    simp only [List.nil_merge, List.append_nil] at hM_eq
    have hprefix := stableMergePrefix_step hL_len hruns hacc hlo_eq rfl rfl hM_eq
    wram_exec * [hhi1]
    refine ⟨⟨by wram_simp; omega, ?_, ?_, acc ++ M, ?_, by wram_simp; exact hprefix⟩, ?_⟩
    · intro hlt_hi
      wram_simp at hlt_hi ⊢
      have hhi_full : hi_v = lo_v + 2 * W := by omega
      exact ⟨p + 1, by rw [hhi_full, hlo_eq, Nat.add_mul, Nat.one_mul]⟩
    · wram_simp
      rw [Modifies.block_iff]
      intro a ha; dsimp only at ha
      exact (Modifies.block_iff.mp hmod_u2 a (by dsimp only; omega)).trans
        (Modifies.block_iff.mp hmodM_u a (by dsimp only; omega))
    · have hprev : Block.HoldsList bb acc m₂ := by
        ram_keep hacc_mem using hmod_u2
      simpa only [Data.set_mem, Data.havoc_mem] using hprev.append (hacc_len ▸ hM_mem)
    · wram_simp [hout1]
      omega

/-- **`O(n log n)` Word-RAM Stable Key-Indexed Permutation Merge Sort**: given `keys : List ℕ` at
`kb` and disjoint `n`-word output and scratch blocks at `pb` and `bb` (`kb + n ≤ pb` and
`pb + n ≤ bb`), `mergeSortPerm` halts within `52 * n * Nat.clog 2 n + 5 * n + 7` instructions,
modifying only the `n`-word blocks at `pb` and `bb`, and writes a permutation `perm` of
`List.range n` at `pb` sorted under both `StableKeyOrder keys` and
`fun a b => keys.getD a 0 ≤ keys.getD b 0`. -/
theorem mergeSortPerm_exec {w kb pb bb : ℕ} (keys : List ℕ) (x : Data 18)
    (hn : x.regs len = keys.length)
    (hkb : x.regs keyBase = kb) (hpb : x.regs permBase = pb) (hbb : x.regs bufBase = bb)
    (hkeys : Block.HoldsList kb keys x.mem)
    (hdisj1 : kb + keys.length ≤ pb) (hdisj2 : pb + keys.length ≤ bb)
    (hfit : Fits w (bb + 2 * keys.length + 1)) :
    ∃ y : Data 18, ExecWithin w mergeSortPerm x y
        (52 * keys.length * Nat.clog 2 keys.length + 5 * keys.length + 7) ∧
      ∃ perm : List ℕ,
        Modifies ((Block.mk pb keys.length).footprint ∪ (Block.mk bb keys.length).footprint)
          x.mem y.mem ∧
        Block.HoldsList pb perm y.mem ∧
        perm.Perm (List.range keys.length) ∧
        perm.Pairwise (StableKeyOrder keys) ∧
        perm.Pairwise (fun a b => keys.getD a 0 ≤ keys.getD b 0) ∧
        y.regs len = keys.length ∧
        y.regs keyBase = kb ∧ y.regs permBase = pb ∧ y.regs bufBase = bb := by
  let PInit (s : ℕ) (y : Data 18) : Prop :=
    Modifies (Block.mk pb keys.length).footprint x.mem y.mem ∧
      Block.HoldsList pb (List.range s) y.mem
  unfold mergeSortPerm
  wram_exec *
  wram_loop_count PInit limit keys.length cost 3 [hn, List.range_zero]
  · exact ⟨Modifies.refl _ _, Block.holdsList_nil _ _⟩
  · intro s hlt v m hs_eq ⟨hmod, hpre⟩
    wram_exec * [initPermBody, hpb, hs_eq]
    refine ⟨by wram_simp, ?_, ?_⟩
    · wram_simp [Data.write_mem]
      have hwrite := Modifies.write_of_owns (m := m) (base := pb) (n := keys.length)
        (a := pb + s) (by omega) s
      simpa only [Finset.union_self] using hmod.trans hwrite
    · wram_simp [Data.write_mem]
      simpa only [List.range_succ, List.length_range] using hpre.append_one s
  · intro vI mI _ ⟨hmodI, hpreI⟩
    wram_exec *
    wram_loop_invariant (OuterInv keys pb bb x.mem) measure
      (fun y => Nat.clog 2 keys.length - Nat.log 2 (y.regs wRun)) cost (41 * keys.length + 9) [hn]
    · refine ⟨?_, 0, List.range keys.length, Nat.zero_le _, by wram_simp; rfl,
        by wram_simp [hpreI], List.Perm.refl _, stableRuns_range keys⟩
      wram_simp
      exact hmodI.mono Finset.subset_union_left
    · intro vO mO ⟨hmodO, pass, L, hpass_le, hwrun, hL_hold, hL_perm, hRuns⟩ hc
      wram_simp at hmodO hwrun hL_hold
      have hL_len : L.length = keys.length := by simpa using hL_perm.length_eq
      have hL_bound : ∀ v ∈ L, v < keys.length := fun v hv => List.mem_range.mp (hL_perm.subset hv)
      let W := 2 ^ pass
      have hW_lt : W < keys.length := by omega
      have hpass_lt : pass < Nat.clog 2 keys.length :=
        (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hW_lt
      have hy_keys : Block.HoldsList kb keys mO :=
        hkeys.frame fun a ha _ => hmodO a (by
          simp only [Finset.mem_union, Block.mem_footprint, Block.Owns]
          omega)
      unfold outerPassBody
      wram_exec *
      let midPot (u : Data 18) : ℕ := 34 * (keys.length - u.regs lo)
      wram_loop_potential (MidInv keys L bb W mO) potential midPot [hn]
      · exact ⟨by wram_simp; omega, fun _ => ⟨0, by wram_simp; simp⟩,
          by wram_simp [Modifies.refl], [], Block.holdsList_nil _ _,
          by wram_simp; exact stableMergePrefix_empty keys L (2 * W)⟩
      · intro vM mM hIM hcu
        exact mergePassBody_exec keys L mO hL_len hL_bound hRuns (Nat.two_pow_pos pass) hW_lt
          hdisj1 hdisj2 hfit _ (by wram_simp) (by wram_simp [hn]) (by wram_simp [hkb])
          (by wram_simp [hpb]) (by wram_simp [hbb]) (by wram_simp [hwrun])
          (by ram_keep hy_keys using hIM.mod)
          (by ram_keep hL_hold using hIM.mod) hIM (by wram_simp [hcu])
      · intro vM mM ⟨hulo_le, _, hmodM_end, L', hL'_mem, hfull⟩ hstopM
        wram_simp at hulo_le hmodM_end hL'_mem hfull
        have hlo_end : vM lo = keys.length := by omega
        rw [hlo_end] at hfull
        have hL'_perm : L'.Perm L := by simpa only [← hL_len, List.take_length] using hfull.perm
        have hsep : bb + keys.length ≤ pb ∨ pb + keys.length ≤ bb ∨ bb = pb :=
          Or.inr (Or.inl hdisj2)
        have hfit1 : Fits w 1 := by fits
        have hf_src : Fits w (bb + keys.length) := by fits
        have hf_dst : Fits w (pb + keys.length) := by fits
        wram_call @ArrayCopy.exec_of_separated_or_eq renamed copyMap_injective
          [hfit1, hbb, hpb, hn, hf_src, hf_dst, hsep]
          with uC ⟨⟨huCm, huCs, huCd, huCl⟩, hout_cp⟩
        wram_simp [copyMap, ArrayCopy.src, ArrayCopy.dst, ArrayCopy.len, hbb, hpb, hn] at huCm
        have huCw : uC.regs wRun = W := (hout_cp wRun (by decide)).trans (by wram_simp [hwrun]; rfl)
        wram_exec * [huCw, midPot]
        have hpow_succ : W + W = 2 ^ (pass + 1) := by simp [W, Nat.pow_succ]; omega
        refine ⟨⟨?_, pass + 1, L', by omega,
          by wram_simp [hpow_succ], ?_, hL'_perm.trans hL_perm, ?_⟩, ?_⟩
        · wram_simp
          intro a ha
          have hnot : ¬(pb ≤ a ∧ a < pb + keys.length) ∧ ¬(bb ≤ a ∧ a < bb + keys.length) := by
            simpa only [Finset.mem_union, Block.mem_footprint, Block.Owns, not_or] using ha
          rw [huCm, ArrayCopy.copyPrefix_outside (by omega)]
          exact (Modifies.block_iff.mp hmodM_end a (by dsimp only; omega)).trans (hmodO a ha)
        · intro i
          change uC.mem (pb + i.val) = L'[i.val]
          rw [huCm, ArrayCopy.copyPrefix_read (hfull.length_eq ▸ i.isLt)]
          exact hL'_mem i
        · rw [← hpow_succ, ← two_mul]
          exact hfull.runs
        · wram_simp [hpow_succ, hwrun, Nat.log_pow Nat.one_lt_two]
          omega
    · intro vF mF ⟨hmodF, pass, perm, _, hwrunF, hperm_hold, hperm_range, hruns⟩ hstopF
      wram_simp at hmodF hwrunF hperm_hold
      have hge_n : keys.length ≤ 2 ^ pass := by omega
      have hperm_len : perm.length = keys.length := by simpa using hperm_range.length_eq
      have hperm_stable : perm.Pairwise (StableKeyOrder keys) :=
        hruns.finish (hperm_len ▸ hge_n)
      refine ⟨?_, perm, hmodF, hperm_hold, hperm_range, hperm_stable,
        hperm_stable.imp StableKeyOrder.le, hkb, hpb, hbb⟩
      simp only [Nat.log_one_right, Nat.sub_zero]
      have h1 : Nat.clog 2 keys.length * (41 * keys.length + 9 + 2) ≤
          Nat.clog 2 keys.length * (52 * keys.length) := by
        rcases eq_or_ne keys.length 0 with h0 | hpos
        · simp [h0]
        · exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_comm (Nat.clog 2 keys.length) (52 * keys.length)] at h1
      omega

end Cslib.Algorithms.WordRAM.MergeSort
