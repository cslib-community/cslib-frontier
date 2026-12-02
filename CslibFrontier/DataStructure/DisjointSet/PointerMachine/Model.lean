/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PointerMachine.WordRAM.Natural
public import CslibFrontier.DataStructure.DisjointSet.UnionFind
import Mathlib.Data.Finset.Card

/-!
# Pointer-Machine Forest Layout and Representation for Disjoint Sets

This module defines the pointer-machine record layout and heap representation for union-by-rank
disjoint-set forests with path compression ([Tarjan1975], [Tarjan1979], [CLRS2009] Chapter 21)
over the natural scalar basis `Cslib.PointerMachine.WordRAM.Natural.model`.

Each element `i : Fin n` resides at a distinct heap address `addr i` (`Function.Injective addr`).
Every heap record has:
* `1` pointer field `Field.parent` (`0`), pointing to `some (addr ⟨uf.parent i, _⟩)` (self-pointer
  at roots);
* `extra + 1` natural scalar fields: `Field.rank` (`0`) storing `uf.rank i`, plus `extra`
  arbitrary client payload fields preserved untouched by every disjoint-set operation.

The register file (`6` pointer registers, `regs + 3` data registers) separates internal scratch
registers (`PtrReg.*`, `DataReg.tagAns`, `DataReg.rk1`, `DataReg.rk2`) from `regs` client scalar
registers (`DataReg.clientData`). Because records are addressed purely by opaque heap handles
`addr : Fin n → ℕ`, a forest can coexist in the same heap alongside unrelated external records,
and `makeSet` dynamically allocates fresh singleton records via `Batteries.UnionFind.push`.

## Main definitions

* `Cslib.DataStructure.DisjointSet.PointerMachine.layout`: fixed pointer-machine record and
  register layout parameterized by `extra` client payload fields and `regs` client data registers.
* `Cslib.DataStructure.DisjointSet.PointerMachine.Field.parent`, `Field.rank`, `Field.extraField`:
  record field indices for parent pointers, union-by-rank ranks, and client payloads.
* `Cslib.DataStructure.DisjointSet.PointerMachine.PtrReg.argX`, `PtrReg.argY`, `PtrReg.cur`,
  `PtrReg.next`, `PtrReg.root1`, `PtrReg.root2`: pointer register indices.
* `Cslib.DataStructure.DisjointSet.PointerMachine.DataReg.tagAns`, `DataReg.rk1`, `DataReg.rk2`,
  `DataReg.clientData`: scalar register indices.
* `Cslib.DataStructure.DisjointSet.PointerMachine.RepresentsForest`: cell-for-cell heap coupling
  between a pointer-machine heap at injective addresses `addr : Fin n → ℕ` and a concrete
  `Batteries.UnionFind` forest of size `n`.

## Main results

* `RepresentsForest.addr_lt`: every represented element address lies inside the allocated heap.
* `RepresentsForest.size_le_length`: a represented `n`-element forest requires at least `n` heap
  records (`n ≤ heap.length`).
* `RepresentsForest.empty`: any heap represents the empty `0`-element forest for any `Fin 0 → ℕ`.
* `RepresentsForest.push`: appending a self-parented rank-`0` singleton record extends
  `RepresentsForest heap addr uf` to `uf.push` at `Fin.snoc addr heap.length`.
* `RepresentsForest.snoc_ofSize_add`, `RepresentsForest.cast_ofSize_add`: contiguous offset-map
  transport helpers for iterated `UnionFind.ofSize` construction.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms* (3rd
  ed.), MIT Press, 2009, Chapter 21][CLRS2009].
* [R. E. Tarjan, *Efficiency of a Good But Not Linear Set Union Algorithm*, JACM 22(2),
  pp. 215–225, 1975][Tarjan1975].
* [R. E. Tarjan, *A class of algorithms which require nonlinear time to maintain disjoint sets*,
  JCSS 18(2), pp. 110–127, 1979][Tarjan1979].
-/

public section

namespace Cslib.DataStructure.DisjointSet.PointerMachine

open Cslib.PointerMachine
open Cslib.PointerMachine.WordRAM.Natural (model)

/-! ## Record and register layout -/

/-- Pointer-machine layout for disjoint-set forests: `6` pointer registers, `regs + 3` scalar
registers (`tagAns`, `rk1`, `rk2`, plus `regs` preserved client registers), `1` pointer field
(`parent`), and `extra + 1` scalar fields (`rank`, plus `extra` preserved payload fields). -/
abbrev layout (extra regs : ℕ) : Layout := ⟨6, regs + 3, 1, extra + 1⟩

namespace Field

/-- Pointer field `0`: parent pointer (self-pointer at tree roots). -/
abbrev parent {extra regs : ℕ} : Fin (layout extra regs).ptrFields := ⟨0, Nat.zero_lt_one⟩

/-- Scalar field `0`: tree rank for union by rank. -/
abbrev rank {extra regs : ℕ} : Fin (layout extra regs).dataFields := ⟨0, Nat.succ_pos _⟩

/-- Client payload field `j + 1` (`0 ≤ j < extra`), preserved untouched by all operations. -/
abbrev extraField {extra regs : ℕ} (j : Fin extra) : Fin (layout extra regs).dataFields :=
  ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

end Field

namespace PtrReg

/-- Input element handle `x` (and newly allocated handle returned by `makeSet`). -/
abbrev argX {extra regs : ℕ} : Fin (layout extra regs).ptrRegs := ⟨0, Nat.zero_lt_succ 5⟩

/-- Input element handle `y` for binary operations (`same`, `union`). -/
abbrev argY {extra regs : ℕ} : Fin (layout extra regs).ptrRegs :=
  ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 4)⟩

/-- Traversal cursor in pass 1 (root search) and pass 2 (path compression). -/
abbrev cur {extra regs : ℕ} : Fin (layout extra regs).ptrRegs :=
  ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))⟩

/-- Next-node scratch register holding `cur[parent]`. -/
abbrev next {extra regs : ℕ} : Fin (layout extra regs).ptrRegs :=
  ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))⟩

/-- Output root register for `find` on `argX`. -/
abbrev root1 {extra regs : ℕ} : Fin (layout extra regs).ptrRegs :=
  ⟨4, Nat.lt_of_succ_lt (Nat.lt_succ_self 5)⟩

/-- Output root register for `find` on `argY`. -/
abbrev root2 {extra regs : ℕ} : Fin (layout extra regs).ptrRegs := ⟨5, Nat.lt_succ_self 5⟩

end PtrReg

namespace DataReg

/-- Operation selector on entry (`0 = same`, `1 = union`) and Boolean result on exit
(`0 = false`, `1 = true`). -/
abbrev tagAns {extra regs : ℕ} : Fin (layout extra regs).dataRegs := ⟨0, Nat.zero_lt_succ _⟩

/-- Rank scratch register for `root1` (and zero scratch for dispatch). -/
abbrev rk1 {extra regs : ℕ} : Fin (layout extra regs).dataRegs :=
  ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩

/-- Rank scratch register for `root2`. -/
abbrev rk2 {extra regs : ℕ} : Fin (layout extra regs).dataRegs :=
  ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩

/-- Client scalar register `j + 3` (`0 ≤ j < regs`), preserved untouched by all operations. -/
abbrev clientData {extra regs : ℕ} (j : Fin regs) : Fin (layout extra regs).dataRegs :=
  ⟨j.val + 3, Nat.add_lt_add_right j.isLt 3⟩

end DataReg

/-! ## Heap-forest representation -/

/-- A pointer-machine heap represents `uf : Batteries.UnionFind` of size `n` at injective heap
addresses `addr : Fin n → ℕ`: every element `i : Fin n` has an allocated record at `addr i` whose
`Field.parent` points to `some (addr ⟨uf.parent i, _⟩)` and whose `Field.rank` equals `uf.rank i`.
External records at addresses outside `Set.range addr` and extra payload fields `j + 1` are
unconstrained. -/
structure RepresentsForest {extra regs : ℕ} (heap : List (Record model (layout extra regs)))
    {n : ℕ} (addr : Fin n → ℕ) (uf : Batteries.UnionFind) : Prop where
  /-- The underlying `Batteries.UnionFind` has exactly `n` elements. -/
  size_eq : uf.size = n
  /-- Distinct elements occupy distinct heap addresses. -/
  injective : Function.Injective addr
  /-- Every element `i : Fin n` is stored at `addr i` with exact parent pointer and rank. -/
  node : ∀ i : Fin n, ∃ r, heap[addr i]? = some r ∧
    r.ptr Field.parent = some (addr ⟨uf.parent i.val, by
      have := (uf.parent_lt i.val).mpr (size_eq.symm ▸ i.isLt); omega⟩) ∧
    r.data Field.rank = uf.rank i.val

namespace RepresentsForest

variable {extra regs n : ℕ} {heap : List (Record model (layout extra regs))}
  {addr : Fin n → ℕ} {uf : Batteries.UnionFind}

/-- Every represented element's heap address is strictly below `heap.length`. -/
theorem addr_lt (h : RepresentsForest heap addr uf) (i : Fin n) : addr i < heap.length := by
  obtain ⟨r, hr, -, -⟩ := h.node i
  exact (List.getElem?_eq_some_iff.mp hr).1

/-- A represented `n`-element forest occupies at least `n` distinct heap records. -/
theorem size_le_length (h : RepresentsForest heap addr uf) : n ≤ heap.length := by
  have hsub : Finset.univ.image addr ⊆ Finset.range heap.length := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (h.addr_lt i)
  have hcard : (Finset.univ.image addr).card = n := by
    rw [Finset.card_image_of_injective _ h.injective, Finset.card_univ, Fintype.card_fin]
  exact hcard ▸ (Finset.card_le_card hsub).trans (by simp only [Finset.card_range, le_refl])

/-- Any heap represents the empty `0`-element `Batteries.UnionFind.empty` forest for any
`addr : Fin 0 → ℕ`. -/
theorem empty (heap : List (Record model (layout extra regs))) (addr : Fin 0 → ℕ) :
    RepresentsForest heap addr .empty where
  size_eq := rfl
  injective := fun i => Fin.elim0 i
  node := fun i => Fin.elim0 i

/-- Appending a self-parented rank-`0` singleton record at `heap.length` extends
`RepresentsForest heap addr uf` to `uf.push` with address map `Fin.snoc addr heap.length`. -/
theorem push (h : RepresentsForest heap addr uf)
    {rNew : Record model (layout extra regs)}
    (hpar : rNew.ptr Field.parent = some heap.length)
    (hrk : rNew.data Field.rank = 0) :
    RepresentsForest (heap ++ [rNew]) (Fin.snoc addr heap.length) uf.push where
  size_eq := by simp only [UnionFind.size_push, h.size_eq]
  injective := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j' hj => ?_) j
      rw [Fin.snoc_last, Fin.snoc_castSucc] at hj
      exact absurd hj.symm (Nat.ne_of_lt (h.addr_lt j'))
    · refine Fin.lastCases (fun hj => ?_) (fun j' hj => ?_) j
      · rw [Fin.snoc_castSucc, Fin.snoc_last] at hj
        exact absurd hj (Nat.ne_of_lt (h.addr_lt i'))
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hj
        exact congrArg Fin.castSucc (h.injective hj)
  node := by
    have hsz : uf.size = n := h.size_eq
    have hszp : uf.push.size = n + 1 := by simp only [UnionFind.size_push, hsz]
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine ⟨rNew, ?_, ?_, ?_⟩
      · rw [Fin.snoc_last, List.getElem?_append_right (le_refl _), Nat.sub_self]
        rfl
      · have hp : uf.push.parent n = n := by
          rw [Batteries.UnionFind.parent_push]
          simp [Batteries.UnionFind.parent, Batteries.UnionFind.parentD,
            show uf.arr.size = n from hsz]
        have hfin : (⟨uf.push.parent (Fin.last n).val, by
            have := (uf.push.parent_lt (Fin.last n).val).mpr (by rw [hszp]; exact (Fin.last n).isLt)
            omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hp
        rw [hfin, Fin.snoc_last]
        exact hpar
      · rw [Fin.val_last, Batteries.UnionFind.rank_push]
        simpa [Batteries.UnionFind.rank, Batteries.UnionFind.rankD, show uf.arr.size = n from hsz]
          using hrk
    · obtain ⟨r, hr, hrp, hrr⟩ := h.node i'
      have hlt : addr i' < heap.length := h.addr_lt i'
      refine ⟨r, ?_, ?_, ?_⟩
      · rw [Fin.snoc_castSucc, List.getElem?_append_left hlt]
        exact hr
      · have hp : uf.push.parent i'.val = uf.parent i'.val := Batteries.UnionFind.parent_push
        have hplt : uf.parent i'.val < n := by
          have := (uf.parent_lt i'.val).mpr (hsz.symm ▸ i'.isLt)
          omega
        have hfin : (⟨uf.push.parent i'.castSucc.val, by
            have := (uf.push.parent_lt i'.castSucc.val).mpr (by
              rw [hszp]; exact i'.castSucc.isLt)
            omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨uf.parent i'.val, hplt⟩ := Fin.ext hp
        rw [hfin, Fin.snoc_castSucc]
        exact hrp
      · rw [Fin.val_castSucc, Batteries.UnionFind.rank_push]
        exact hrr

/-- Rewrite a `Fin.snoc` contiguous offset map on `(UnionFind.ofSize m).push` to
`fun i : Fin (m + 1) => base + i.val` on `UnionFind.ofSize (m + 1)`. -/
theorem snoc_ofSize_add {base m : ℕ}
    (hr : RepresentsForest heap (Fin.snoc (fun i : Fin m => base + i.val) (base + m))
      (UnionFind.ofSize m).push) :
    RepresentsForest heap (fun i : Fin (m + 1) => base + i.val) (UnionFind.ofSize (m + 1)) := by
  have hsnoc : Fin.snoc (fun i : Fin m => base + i.val) (base + m) =
      fun i : Fin (m + 1) => base + i.val := by
    funext i; exact Fin.lastCases (by simp) (fun _ => by simp) i
  change RepresentsForest heap (fun i : Fin (m + 1) => base + i.val) (UnionFind.ofSize m).push
  simpa only [hsnoc] using hr

/-- Transport `RepresentsForest` across an equality of universe sizes for a contiguous offset map
on `UnionFind.ofSize`. -/
theorem cast_ofSize_add {base a b : ℕ} (hab : a = b)
    (hr : RepresentsForest heap (fun i : Fin a => base + i.val) (UnionFind.ofSize a)) :
    RepresentsForest heap (fun i : Fin b => base + i.val) (UnionFind.ofSize b) := by
  subst hab; exact hr

end RepresentsForest

end Cslib.DataStructure.DisjointSet.PointerMachine
