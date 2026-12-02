/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PointerMachine.Assemble
public import CslibFrontier.Computability.PointerMachine.SymbolicExec
public import CslibFrontier.DataStructure.DisjointSet.PointerMachine.Model

/-!
# Structured Pointer-Machine Programs for Union–Find

This module defines the concrete structured pointer-machine programs implementing dynamic
`makeSet`, two-pass full path-compressing `find`, `same`, union-by-rank `union`, and the unified
allocation-free binary operation dispatcher `disjointSetCode` over
`Cslib.PointerMachine.WordRAM.Natural.model` and `layout extra regs`.

* `makeSetCode`: allocates one fresh singleton record in `PtrReg.argX`, sets `parent` to itself,
  and explicitly initializes `rank := 0` (`4` instructions).
* `findCode src dst`: pass 1 (`findRootLoop`) follows `Field.parent` pointers until a self-loop
  root is reached (`dst ← cur`); pass 2 (`compressLoop dst`) walks the same path from `src` to
  `dst`, rewriting every traversed node's `Field.parent` directly to `dst`. Uses zero allocations
  and zero scalar instructions.
* `sameCode`: runs `findCode argX root1`, `findCode argY root2`, and writes `1` (resp. `0`) to
  `DataReg.tagAns` iff `root1 = root2`.
* `linkCode` / `unionCode`: runs `findCode argX root1`, `findCode argY root2`, and when
  `root1 ≠ root2` links the roots by rank matching `Batteries.UnionFind.link`'s exact tie-breaking
  (attaching `root2` under `root1` iff `rank[root2] < rank[root1]`, otherwise attaching `root1`
  under `root2` and incrementing `rank[root2]` via `Natural.Operation.maxSucc` on rank ties),
  writing `1` (effective merge) or `0` (already equivalent) to `DataReg.tagAns`.
* `disjointSetCode`: single fixed allocation-free program dispatching `DataReg.tagAns = 0` to
  `sameCode` and `DataReg.tagAns = 1` (any positive tag) to `unionCode`.

## Main definitions

* `Cslib.DataStructure.DisjointSet.PointerMachine.makeSetCode`: `O(1)` dynamic singleton creation.
* `Cslib.DataStructure.DisjointSet.PointerMachine.findRootLoop`, `compressLoop`, `findCode`:
  two-pass full path-compressing `find`.
* `Cslib.DataStructure.DisjointSet.PointerMachine.sameCode`, `linkCode`, `unionCode`,
  `disjointSetCode`: connectivity test, rank linking, union, and unified binary dispatcher.

## Main results

* `findCode_keepsSize`, `findCode_dataDests`, `findCode_fieldDests`: syntactic zero-allocation and
  data/payload frame guarantees for `findCode`.
* `disjointSetCode_keepsSize`, `disjointSetCode_dataDests`, `disjointSetCode_fieldDests`:
  syntactic zero-allocation, client-register preservation, and extra-payload preservation for
  `disjointSetCode`.
* `mem_disjointSetCode_program`, `mem_makeSetCode_program`: instruction-cleanliness guarantees
  enabling `Natural.overhead_le_of_no_create` (`≤ 7`) and scalar safety during word-RAM compilation.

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
open Cslib.PointerMachine.WordRAM.Natural.Operation (zero maxSucc)
open Cslib.PointerMachine.WordRAM.Natural.Test (lt)
open DisjointSet.PointerMachine.Field PtrReg DataReg

variable {extra regs : ℕ}

/-! ## Structured programs -/

/-- Allocate a fresh singleton disjoint-set node in `PtrReg.argX` with `parent = self` and
explicitly initialized `rank = 0` (`4` pointer-machine instructions). -/
@[expose] def makeSetCode : Code model (layout extra regs) := pm[
  argX ← new;
  argX[parent] ← argX;
  rk1 := zero rk1 rk1;
  argX[rank] := rk1
]

/-- Pass 1 of `find`: follow `Field.parent` pointers until reaching a self-loop root
(`cur = next`). -/
@[expose] def findRootLoop : Code model (layout extra regs) := pm[
  while cur ≠ next do [
    cur ← next;
    next ← cur[parent]
  ]
]

/-- Pass 2 of `find`: traverse from `cur` to `dst`, redirecting every visited node's `Field.parent`
directly to `dst`. -/
@[expose] def compressLoop (dst : Fin (layout extra regs).ptrRegs) :
    Code model (layout extra regs) := pm[
  while cur ≠ dst do [
    next ← cur[parent];
    cur[parent] ← dst;
    cur ← next
  ]
]

/-- Two-pass full path-compressing `find` starting at `src` and writing the root handle to `dst`.
Uses zero allocations and zero scalar operations. -/
@[expose] def findCode (src dst : Fin (layout extra regs).ptrRegs) :
    Code model (layout extra regs) := pm[
  cur ← src;
  next ← cur[parent];
  ⟪findRootLoop⟫;
  dst ← cur;
  cur ← src;
  ⟪compressLoop dst⟫
]

/-- Connectivity test `same`: compress paths from `argX` and `argY`, writing `1` to `tagAns` iff
their roots coincide and `0` otherwise. -/
@[expose] def sameCode : Code model (layout extra regs) := pm[
  ⟪findCode argX root1⟫;
  ⟪findCode argY root2⟫;
  tagAns := zero tagAns tagAns;
  if root1 = root2 then [
    tagAns := maxSucc tagAns tagAns
  ]
]

/-- Union-by-rank link of roots `root1` and `root2`, matching `Batteries.UnionFind.link`'s exact
tie-breaking and setting `tagAns := 1` iff `root1 ≠ root2`. -/
@[expose] def linkCode : Code model (layout extra regs) := pm[
  tagAns := zero tagAns tagAns;
  if root1 ≠ root2 then [
    rk1 := root1[rank];
    rk2 := root2[rank];
    if lt rk2 rk1 then [
      root2[parent] ← root1
    ] else [
      root1[parent] ← root2;
      if ¬lt rk1 rk2 then [
        rk2 := maxSucc rk2 rk2;
        root2[rank] := rk2
      ]
    ];
    tagAns := maxSucc tagAns tagAns
  ]
]

/-- Full union-by-rank with two-pass path compression on `argX` and `argY`, returning `1` in
`tagAns` iff two distinct sets merged and `0` otherwise. -/
@[expose] def unionCode : Code model (layout extra regs) := pm[
  ⟪findCode argX root1⟫;
  ⟪findCode argY root2⟫;
  ⟪linkCode⟫
]

/-- Unified allocation-free disjoint-set program: `tagAns = 0` runs `sameCode`, while `tagAns = 1`
(any positive value) runs `unionCode`, writing the Boolean answer (`0` or `1`) back to `tagAns`. -/
@[expose] def disjointSetCode : Code model (layout extra regs) := pm[
  rk1 := zero rk1 rk1;
  if lt rk1 tagAns then [
    ⟪unionCode⟫
  ] else [
    ⟪sameCode⟫
  ]
]

/-! ## Syntactic frame and cleanliness properties -/

@[simp] theorem findCode_keepsSize (src dst : Fin (layout extra regs).ptrRegs) :
    (findCode (extra := extra) (regs := regs) src dst).KeepsSize := by
  simp [findCode, findRootLoop, compressLoop, Op.creates]

@[simp] theorem findCode_dataDests (src dst : Fin (layout extra regs).ptrRegs) :
    (findCode (extra := extra) (regs := regs) src dst).dataDests = [] := by
  simp [findCode, findRootLoop, compressLoop, Op.dataDest]

@[simp] theorem findCode_fieldDests (src dst : Fin (layout extra regs).ptrRegs) :
    (findCode (extra := extra) (regs := regs) src dst).fieldDests = [] := by
  simp [findCode, findRootLoop, compressLoop, Op.fieldDest]

@[simp] theorem disjointSetCode_keepsSize :
    (disjointSetCode (extra := extra) (regs := regs)).KeepsSize := by
  simp [disjointSetCode, unionCode, sameCode, linkCode, findCode, findRootLoop, compressLoop,
    Op.creates]

@[simp] theorem disjointSetCode_dataDests :
    (disjointSetCode (extra := extra) (regs := regs)).dataDests =
      [rk1, tagAns, rk1, rk2, rk2, tagAns, tagAns, tagAns] := by
  simp [disjointSetCode, unionCode, sameCode, linkCode, findCode, findRootLoop, compressLoop,
    Op.dataDest]

@[simp] theorem disjointSetCode_fieldDests :
    (disjointSetCode (extra := extra) (regs := regs)).fieldDests = [Field.rank] := by
  simp [disjointSetCode, unionCode, sameCode, linkCode, findCode, findRootLoop, compressLoop,
    Op.fieldDest]

private def CleanInstr (i : Instr model (layout extra regs)) : Prop :=
  (∀ r, i ≠ .create r) ∧ (∀ p a b l, i = .ifTest p a b l → p = .lt)

private def CleanCode : Code model (layout extra regs) → Prop
  | .skip => True
  | .op o => CleanInstr o.instr
  | .seq c₁ c₂ => CleanCode c₁ ∧ CleanCode c₂
  | .branch t c₁ c₂ => (∀ l, CleanInstr (t.instr l)) ∧ CleanCode c₁ ∧ CleanCode c₂
  | .loop t body | .loopUntil t body => (∀ l, CleanInstr (t.instr l)) ∧ CleanCode body

private theorem cleanCode_assemble {c : Code model (layout extra regs)}
    (hc : CleanCode c) (pc : ℕ) : ∀ i ∈ c.assemble pc, CleanInstr i := by
  have hgoto : ∀ l, CleanInstr (.goto l : Instr model (layout extra regs)) := fun _ => by
    simp [CleanInstr]
  induction c generalizing pc <;>
    simp_all [Code.assemble, Program.Code.assemble, flatMachine, CleanCode, List.mem_append,
      or_imp, forall_and] <;>
    grind

/-- Every instruction in `disjointSetCode.program` allocates zero records and uses only
`Natural.Test.lt` as a scalar test (never `.heavy`). -/
theorem mem_disjointSetCode_program {i : Instr model (layout extra regs)}
    (hi : i ∈ (disjointSetCode (extra := extra) (regs := regs)).program) :
    (∀ r, i ≠ .create r) ∧ (∀ p a b l, i = .ifTest p a b l → p = .lt) := by
  have hclean : CleanCode (disjointSetCode (extra := extra) (regs := regs)) := by
    simp [disjointSetCode, unionCode, sameCode, linkCode, findCode, findRootLoop, compressLoop,
      CleanCode, CleanInstr, Op.instr, Test.instr]
    grind
  simp only [Code.program, List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact cleanCode_assemble hclean 0 i hi
  · simp

/-- Every instruction in `makeSetCode.program` uses no scalar tests and only
`Natural.Operation.zero` as a scalar operation. -/
theorem mem_makeSetCode_program {i : Instr model (layout extra regs)}
    (hi : i ∈ (makeSetCode (extra := extra) (regs := regs)).program) :
    (∀ p a b l, i ≠ .ifTest p a b l) ∧ (∀ o d a b, i = .op o d a b → o = .zero) := by
  simp only [makeSetCode, Code.program, Code.assemble, Program.Code.assemble, flatMachine,
    Op.instr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> grind

end Cslib.DataStructure.DisjointSet.PointerMachine
