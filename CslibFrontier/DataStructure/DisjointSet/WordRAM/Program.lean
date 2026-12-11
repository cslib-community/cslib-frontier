/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.DisjointSet.WordRAM.Model
public import CslibFrontier.Computability.WordRAM.ExactNotation

/-!
# Word-RAM Disjoint-Set machine programs over `Basis.exact`

This module defines the fixed 17-register Word-RAM subroutine over `Cslib.WordRAM.Basis.exact`
implementing disjoint-set forests with union by rank and two-pass full path compression:

* `allocSpanCode`: reserves `[base, base + 2 * n + 1)` by advancing `rFrontier` by `2 * n + 1`.
* `initSetupCode`: writes `mem[base] := n` and `mem[base + 1 + i] := i` for `0 ≤ i < n` (using
  zeroed memory for `rank[i] = 0`).
* `findCode`: two-pass full path compression matching `Batteries.UnionFind.find` exactly. Pass 1
  walks parent pointers from `rStart` until `parent[cur] = cur`, storing the root in `rRoot`;
  pass 2 walks the same path setting `parent[u] := rRoot`.
* `linkCode`: union by rank with the exact tie-breaking rule of `Batteries.UnionFind.link`
  (`rank[r₂] < rank[r₁]` attaches `r₂` under `r₁`; otherwise `r₁` under `r₂`, incrementing
  `rank[r₂]` on ties), decrementing `mem[base]` on an effective merge.
* `opCode`, `subroutineCode`: unified operation dispatcher (`rTag1 = 1` for `numComponents`,
  `rTag1 = 0 ∧ rTag0 = 0` for `same`, `rTag1 = 0 ∧ rTag0 = 1` for `union`) and relocatable
  `SubroutineCode .exact 17 1` with only `rBase` and `rLen` persistent (`persistentRegCount = 2`).
* `encodeOp`, `argMatch`, `decodeOp`, `resultType`: register calling convention and canonical
  native result format (`ResultType.bool` for `same` / `union`, `ResultType.nat` for
  `numComponents`).

Every constant in the program is `#0` or `#1`, so no word-width requirement beyond
`Fits w (base + 2 * n + 1)` is needed.

## Main definitions

* `Cslib.DataStructure.DisjointSet.WordRAM.allocSpanCode`, `initSetupCode`: `O(n)` initialization
  code over `Basis.exact`.
* `Cslib.DataStructure.DisjointSet.WordRAM.findCode`, `linkCode`, `opCode`, `subroutineCode`:
  two-pass path-compressing `find`, union-by-rank `link`, unified dispatcher, and relocatable
  `SubroutineCode .exact 17 1`.
* `Cslib.DataStructure.DisjointSet.WordRAM.encodeOp`, `argMatch`, `decodeOp`, `resultType`:
  operation calling convention and canonical native result decoding.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms* (3rd
  ed.), MIT Press, 2009, Chapter 21][CLRS2009].
* [R. E. Tarjan, *Efficiency of a Good But Not Linear Set Union Algorithm*, JACM 22(2),
  pp. 215–225, 1975][Tarjan1975].
-/

@[expose] public section

namespace Cslib.DataStructure.DisjointSet.WordRAM

open Cslib.WordRAM Cslib.DataStructure.DisjointSet Reg

/-! ## Initialization programs -/

/-- Reserve `[rFrontier, rFrontier + 2 * rLen + 1)` in 5 instructions without writing memory. -/
def allocSpanCode : Code .exact 17 := ram_exact[
  rBase ← rFrontier;
  rOne ← #1;
  rFrontier ← rFrontier + rLen;
  rFrontier ← rFrontier + rLen;
  rFrontier ← rFrontier + rOne ]

/-- Single initialization step writing `parent[rCur] := rCur` and advancing `rCur` and `rPar`. -/
def initLoopBody : Code .exact 17 := ram_exact[
  *rPar ← rCur;
  rCur ← rCur + rOne;
  rPar ← rPar + rOne ]

/-- Post-zeroed initialization: store `numComponents := n` at `mem[rBase]` and initialize
`parent[i] := i` for `0 ≤ i < n` (leaving `rank[i] = 0` untouched). -/
def initSetupCode : Code .exact 17 := ram_exact[
  *rBase ← rLen;
  rOne ← #1;
  rCur ← #0;
  rPar ← rBase + rOne;
  while rCur < rLen do [⟪initLoopBody⟫] ]

/-! ## Two-pass path-compressing `find` and union-by-rank `link` -/

/-- Pass-1 body of `findCode`: follow `parent[rCur]`; clear `rFlag` upon reaching a root. -/
def findRootBody : Code .exact 17 := ram_exact[
  rTmp1 ← rPBase + rCur;
  rPar ← *rTmp1;
  if rPar = rCur then [
    rFlag ← #0
  ] else [
    rCur ← rPar
  ] ]

/-- Pass-2 body of `findCode`: redirect `parent[rCur] := rRoot` along the path until `rCur = rRoot`.
-/
def compressBody : Code .exact 17 := ram_exact[
  if rCur = rRoot then [
    rFlag ← #0
  ] else [
    rTmp1 ← rPBase + rCur;
    rPar ← *rTmp1;
    *rTmp1 ← rRoot;
    rCur ← rPar
  ] ]

/-- Two-pass full path-compressing `find` starting at `rStart` with `rPBase = base + 1` and
`rOne = 1`: writes the canonical root into `rRoot` and compresses every traversed edge to `rRoot`.
-/
def findCode : Code .exact 17 := ram_exact[
  rCur ← rStart;
  rFlag ← #1;
  while rFlag = rOne do [⟪findRootBody⟫];
  rRoot ← rCur;
  rCur ← rStart;
  rFlag ← #1;
  while rFlag = rOne do [⟪compressBody⟫] ]

/-- Union-by-rank link body taking roots `r₁` in `rAns` and `r₂` in `rRoot` (with `rPBase = b + 1`,
`rOne = 1`): if `r₁ = r₂` returns `0`; otherwise links by rank matching `Batteries.UnionFind.link`,
decrements `mem[rBase]`, and returns `1` in `rAns`. -/
def linkCode : Code .exact 17 := ram_exact[
  if rAns = rRoot then [
    rAns ← #0
  ] else [
    rStart ← rPBase + rLen;
    rCur ← rStart + rAns;
    rCur ← *rCur;
    rTmp1 ← rStart + rRoot;
    rPar ← *rTmp1;
    if rPar < rCur then [
      rFlag ← rPBase + rRoot;
      *rFlag ← rAns
    ] else [
      rFlag ← rPBase + rAns;
      *rFlag ← rRoot;
      if rCur = rPar then [
        rPar ← rPar + rOne;
        *rTmp1 ← rPar
      ] else [
        rZero ← #0
      ]
    ];
    rPar ← *rBase;
    rPar ← rPar - rOne;
    *rBase ← rPar;
    rAns ← #1
  ] ]

/-- Run two successive path-compressing `find` calls on `rArgX` and `rArgY`, leaving the root of
`rArgX` in `rAns` and the root of `rArgY` in `rRoot`. -/
def twoFindsCode : Code .exact 17 := ram_exact[
  rStart ← rArgX;
  ⟪findCode⟫;
  rAns ← rRoot;
  rStart ← rArgY;
  ⟪findCode⟫ ]

/-- Unified operation dispatcher over `Basis.exact`:
* `rTag1 = 1`: `Op.numComponents`, loading `mem[rBase]` into `rAns`;
* `rTag1 = 0, rTag0 = 0`: `Op.same x y`, running `findCode` on `x` and `y` and comparing roots;
* `rTag1 = 0, rTag0 = 1`: `Op.union x y`, running `findCode` on `x` and `y` then `linkCode`. -/
def opCode : Code .exact 17 := ram_exact[
  rZero ← #0;
  rOne ← #1;
  if rTag1 = rOne then [
    rAns ← *rBase
  ] else [
    rPBase ← rBase + rOne;
    ⟪twoFindsCode⟫;
    if rTag0 = rZero then [
      if rAns = rRoot then [rAns ← #1] else [rAns ← #0]
    ] else [
      ⟪linkCode⟫
    ]
  ] ]

/-- Relocatable `SubroutineCode .exact 17 1` for Word-RAM disjoint-set forests. Only `rBase` and
`rLen` are persistent (`input i = false`). -/
def subroutineCode : SubroutineCode .exact 17 1 where
  allocSpan := allocSpanCode
  initSetup := initSetupCode
  code := opCode
  frontierReg := rFrontier
  baseReg := rBase
  initParams := ![rLen]
  curReg := rAns
  zeroReg := rZero
  oneReg := rOne
  incCur := .exactBin .add rAns rAns rOne
  input i := !(i == rBase || i == rLen)
  output := rAns

/-! ## Calling convention and canonical native result format -/

/-- Encode `DisjointSet.Op n` into caller input registers (`rTag0`, `rTag1`, `rArgX`, `rArgY`). -/
def encodeOp {n : ℕ} (o : Op n) (i : Fin 17) : ℕ :=
  match o with
  | .same x y =>
      if i = rArgX then x.val
      else if i = rArgY then y.val
      else 0
  | .union x y =>
      if i = rTag0 then 1
      else if i = rArgX then x.val
      else if i = rArgY then y.val
      else 0
  | .numComponents =>
      if i = rTag1 then 1
      else 0

/-- Register calling convention refined by `encodeOp`. -/
def argMatch {n : ℕ} (o : Op n) (regs : Fin 17 → ℕ) : Prop :=
  match o with
  | .same x y => regs rTag1 ≠ 1 ∧ regs rTag0 = 0 ∧ regs rArgX = x.val ∧ regs rArgY = y.val
  | .union x y => regs rTag1 ≠ 1 ∧ regs rTag0 ≠ 0 ∧ regs rArgX = x.val ∧ regs rArgY = y.val
  | .numComponents => regs rTag1 = 1

/-- Decode canonical results from `rAns`: `0`/`1` for `Bool` (`same`, `union`), raw word for
`numComponents`. -/
def decodeOp {n : ℕ} : (o : Op n) → (Fin 17 → ℕ) → Option (Op.Result o)
  | .same _ _, regs =>
      if regs rAns = 0 then some false else if regs rAns = 1 then some true else none
  | .union _ _, regs =>
      if regs rAns = 0 then some false else if regs rAns = 1 then some true else none
  | .numComponents, regs => some (regs rAns)

/-- Canonical native `ResultType` for `DisjointSet.Op n`. -/
def resultType {n : ℕ} : Op n → ResultType
  | .same _ _ => .bool
  | .union _ _ => .bool
  | .numComponents => .nat

/-- `Op.Result o` coincides definitionally with `(resultType o).Value`. -/
theorem resultType_eq {n : ℕ} (o : Op n) : Op.Result o = (resultType o).Value := by
  cases o <;> rfl

end Cslib.DataStructure.DisjointSet.WordRAM
