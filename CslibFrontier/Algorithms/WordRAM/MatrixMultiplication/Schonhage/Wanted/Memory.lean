/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.QueryDigits
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandProgram
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Pruned.Codes
public import Mathlib.Data.Nat.Digits.Defs
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.Foundations.Data.Nat.OfDigits
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Native wanted-query programs, routing and memory layout

The initialized input contains only `L,m,N,Q` and `Q` ordinary row/column pairs. The code
computes the valid-mask tables, band parameters, tile counts, prefix offsets and scatter
positions. Each scatter writes the unchanged pruned-query code and its original position.
No sorted request list, layout certificate or dispatch decision is supplied as input.

## Main definitions

* `Wanted.packCode`: fixed unsigned code for a binary mask and compressed row/column offsets.
* `Wanted.routeCode`: compute one tile and one query code using the computed table.
* `Wanted.program`: computed tables followed by counting, prefix and stable scatter passes.
* `Wanted.tableAddress`: computed selected-mask table after the readonly query input.
* `Wanted.Parameters`: scalar register equalities used by all three grouping passes.
* `Wanted.wordBudget`: an original-input-derived sufficient bound for unsigned words.

## Main results

* `Wanted.exec_pack`: actual unsigned packing with an explicit linear instruction bound
  and unchanged memory, for arbitrary initial scratch-register contents.
* `Wanted.pack_output_list`: packing the inner mask and compressed outer digits recovers
  the existing pruned evaluator's output numbering, including repeated zero digits.
* `Wanted.pack_outStrOfPos`: the computed mask and the ordinary row/column offsets give
  exactly the original thin-product query, without a caller-supplied output string.
* `Wanted.exec_route`: actual divisions, selected-mask lookup and digit packing return
  exactly the tile and `outStrOfPos` code for an original matrix position.

These programs use only the existing standard unsigned instructions. Supporting `exec_*` lemmas
are internal implementation APIs exported across proof modules; consumers use `runs` or the
generic-memory `exec_program` when composing a caller.

## References

The routing goal comes from [AlmanWilliams2026, Section 2.4.4] and Anthropic's pinned
[Wanted/Codes.lean](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec2/Theorem5/Wanted/Codes.lean) at revision
`16a5ce41304fcdaea4e0be7c132e1c361dc26da5`. This is original native code with its own charged
proofs, using the existing finite output-string definitions. It does not import the source
Light machine, its sorting procedure or its instruction counts.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted

open Cslib.WordRAM

/-! ### Native output-digit packing -/

section

/-- Register containing the original depth. -/
abbrev depth : Fin 16 := 0
/-- Remaining binary subset mask. -/
abbrev mask : Fin 16 := 1
/-- Remaining compressed row offset. -/
abbrev row : Fin 16 := 2
/-- Remaining compressed column offset. -/
abbrev col : Fin 16 := 3
/-- Accumulated output code. -/
abbrev code : Fin 16 := 4
/-- Number of consumed coordinates. -/
abbrev level : Fin 16 := 5
/-- Next base-ten place. -/
abbrev power : Fin 16 := 6
/-- Current binary mask digit. -/
abbrev bit : Fin 16 := 7
/-- Current output digit. -/
abbrev digit : Fin 16 := 8
/-- Arithmetic scratch register. -/
abbrev temporary : Fin 16 := 9
/-- Constant one. -/
abbrev one : Fin 16 := 10
/-- Constant two. -/
abbrev two : Fin 16 := 11
/-- Constant three. -/
abbrev three : Fin 16 := 12
/-- Constant ten. -/
abbrev ten : Fin 16 := 13
/-- Constant nine. -/
abbrev nine : Fin 16 := 14

/-- Initialize loop counters and ordinary unsigned constants. -/
def packHead : Code .standard 16 := ram[
  one ← #1; two ← #2; three ← #3; ten ← #10; nine ← #9;
  code ← #0; level ← #0; power ← #1
]

/-- One actual digit decision, with row-major outer digits and inner digit nine. -/
def packBody : Code .standard 16 := ram[
  bit ← mask % two; mask ← mask / two;
  if bit < one then [
    digit ← row % three; digit ← digit * three;
    temporary ← col % three; digit ← digit + temporary;
    row ← row / three; col ← col / three
  ] else [ digit ← nine ];
  temporary ← digit * power; code ← code + temporary;
  power ← power * ten; level ← level + one
]

/-- A single finite program handles every runtime depth and both compressed offsets. -/
def packCode : Code .standard 16 :=
  .seq packHead (.loop (.lt level depth) packBody)

open Cslib.Algorithms.MatrixMultiplication.Schonhage.QueryDigits

/-- Scalar contents retained throughout packing. These are only register equalities. -/
structure PackParameters (L : ℕ) (x : Data 16) : Prop where
  /-- Original depth. -/
  depth : x.regs depth = L
  /-- Initialized unit. -/
  one : x.regs one = 1
  /-- Binary radix. -/
  two : x.regs two = 2
  /-- Compressed offset radix. -/
  three : x.regs three = 3
  /-- Output radix. -/
  ten : x.regs ten = 10
  /-- Inner output digit. -/
  nine : x.regs nine = 9

/-- A consumed prefix and the remaining arithmetic recurrence give the original output. -/
structure PackProgress (L M R C : ℕ) (x : Data 16) : Prop where
  /-- Persistent constants and depth. -/
  fixed : PackParameters L x
  /-- A coordinate is visited at most once. -/
  level_le : x.regs level ≤ L
  /-- Binary division decreases the mask. -/
  mask_le : x.regs mask ≤ M
  /-- Ternary division decreases the row offset. -/
  row_le : x.regs row ≤ R
  /-- Ternary division decreases the column offset. -/
  col_le : x.regs col ≤ C
  /-- Actual next output place. -/
  power_eq : x.regs power = 10 ^ x.regs level
  /-- Already emitted digits fit below the next place. -/
  code_lt : x.regs code < x.regs power
  /-- Prefix and residual recurrence have the desired complete value. -/
  value : x.regs code + x.regs power *
    pack (L - x.regs level) (x.regs mask) (x.regs row) (x.regs col) = pack L M R C

/-- One coordinate's actual test, arithmetic and register updates. The numeric budget is
derived from original inputs, rather than an assumed bound on intermediate states. -/
theorem exec_packBody {w L M R C : ℕ} (x : Data 16) (hx : PackProgress L M R C x)
    (hc : (Cond.lt level depth).Holds x)
    (hfit : Fits w (M + R + C + L + 32 * 10 ^ L + 32)) :
    ∃ y, ExecWithin w packBody x y 13 ∧ PackProgress L M R C y ∧ y.mem = x.mem ∧
      L - y.regs level < L - x.regs level := by
  have hj : x.regs level < L := by simpa only [Cond.holds_lt, hx.fixed.depth] using hc
  clear hc
  have hr := Nat.mod_lt (x.regs row) (by decide : 0 < 3)
  have hcol := Nat.mod_lt (x.regs col) (by decide : 0 < 3)
  have hbit : x.regs mask % 2 < 2 := Nat.mod_lt _ (by decide)
  have hdivM : x.regs mask / 2 ≤ M := (Nat.div_le_self _ _).trans hx.mask_le
  have hdivR : x.regs row / 3 ≤ R := (Nat.div_le_self _ _).trans hx.row_le
  have hdivC : x.regs col / 3 ≤ C := (Nat.div_le_self _ _).trans hx.col_le
  have hp : x.regs power ≤ 10 ^ L := hx.power_eq ▸ Nat.pow_le_pow_right (by decide) hx.level_le
  have hcode := hx.code_lt
  have hdm : ((x.regs row % 3) * 3 + x.regs col % 3) * x.regs power ≤ 9 * 10 ^ L :=
    Nat.mul_le_mul (by omega) hp
  have hrest : L - x.regs level = L - (x.regs level + 1) + 1 := by omega
  wram_exec [packBody, hx.fixed.one, hx.fixed.two, hx.fixed.three, hx.fixed.nine, hx.fixed.ten]
  · have hb : x.regs mask % 2 = 0 := Nat.lt_one_iff.mp hc
    have hv := hx.value
    rw [hrest, pack, ite_eq_left hb] at hv
    refine ⟨⟨by regs_frame, by wram_simp; omega, by wram_simp; exact hdivM,
      by wram_simp; exact hdivR, by wram_simp; exact hdivC, by wram_simp [hx.power_eq, pow_succ],
      by wram_simp; nlinarith, by wram_simp; nlinarith only [hv]⟩, rfl, by wram_simp; omega⟩
  · have hb : x.regs mask % 2 ≠ 0 := fun h => hc (by omega)
    have hv := hx.value
    rw [hrest, pack, ite_eq_right hb] at hv
    refine ⟨⟨by regs_frame, by wram_simp; omega, by wram_simp; exact hdivM,
      by wram_simp; exact hx.row_le, by wram_simp; exact hx.col_le,
      by wram_simp [hx.power_eq, pow_succ], by wram_simp; omega,
      by wram_simp; nlinarith only [hv]⟩, rfl, by wram_simp; omega⟩

/-- Execute the entire fixed packer from ordinary register inputs. Every branch, division,
remainder, index update and loop control is charged; memory and the depth are preserved. -/
theorem exec_pack {w : ℕ} (L M R C : ℕ) (x : Data 16)
    (hL : x.regs depth = L) (hM : x.regs mask = M) (hR : x.regs row = R)
    (hC : x.regs col = C) (hfit : Fits w (M + R + C + L + 32 * 10 ^ L + 32)) :
    ∃ y, ExecWithin w packCode x y (15 * L + 10) ∧
      y.regs code = pack L M R C ∧ y.regs depth = L ∧ y.mem = x.mem := by
  let I (z : Data 16) : Prop := PackProgress L M R C z ∧ z.mem = x.mem
  have hb (z : Data 16) (hz : I z) (hc : (Cond.lt level depth).Holds z) :
      ∃ u, ExecWithin w packBody z u 13 ∧ I u ∧ L - u.regs level < L - z.regs level := by
    obtain ⟨u, he, hu, hm, ht⟩ := exec_packBody z hz.1 hc hfit
    exact ⟨u, he, ⟨hu, hm.trans hz.2⟩, ht⟩
  wram_exec [packCode, packHead]
  wram_call (ExecWithin.loop_invariant I (fun z => L - z.regs level) hb
    ⟨⟨by constructor <;> wram_simp [hL], by wram_simp; omega, by wram_simp [hM]; exact le_rfl,
      by wram_simp [hR]; exact le_rfl, by wram_simp [hC]; exact le_rfl, by wram_simp [pow_zero],
      by wram_simp, by wram_simp [hM, hR, hC]; simp⟩, rfl⟩) with y ⟨hy, hc⟩
  have hend : y.regs level = L := by
    simp only [Cond.holds_lt, hy.1.fixed.depth] at hc; have := hy.1.level_le; omega
  refine ⟨by wram_simp; omega, ?_, hy.1.fixed.depth, hy.2⟩
  simpa only [hend, Nat.sub_self, pack, Nat.mul_zero, Nat.add_zero] using hy.1.value

end

/-! ### Wanted query codes and existing output strings -/

section

open Cslib.Algorithms.MatrixMultiplication.Schonhage
open QueryDigits PrunedQuery

/-- The pruned evaluator uses row-major digits for ordinary outer outputs. -/
theorem outputDigits_outer (i j : Fin 3) :
    (outputDigits.symm (.z i j)).val = 3 * i.val + j.val := by decide +revert

/-- Its inner output is the existing private term numbered nine. -/
theorem outputDigits_inner : (outputDigits.symm .z0).val = 9 := by decide

/-- The arithmetic recurrence reconstructs every output list from its inner flags and
the two outer-coordinate lists. It does not need a supplied cardinality certificate. -/
theorem pack_output_list (zs : List OutVar) :
    pack zs.length (Nat.ofDigits 2 (zs.map fun z => if z.IsInner then 1 else 0))
      (Nat.ofDigits 3 ((zs.filter fun z => ¬z.IsInner).map fun z => z.rowIndex.val))
      (Nat.ofDigits 3 ((zs.filter fun z => ¬z.IsInner).map fun z => z.colIndex.val)) =
      Nat.ofDigits 10 (zs.map fun z => (outputDigits.symm z).val) := by
  induction zs with
  | nil => simp [pack]
  | cons z zs ih =>
    cases z with
    | z i j =>
      have hi : i.val < 3 := i.isLt
      have hj : j.val < 3 := j.isLt
      simpa [pack, OutVar.IsInner, OutVar.rowIndex, OutVar.colIndex, Nat.ofDigits,
        Nat.add_mul_mod_self_left, Nat.add_mul_div_left, Nat.mod_eq_of_lt hi,
        Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj,
        outputDigits_outer] using congrArg (fun t => 3 * i.val + j.val + 10 * t) ih
    | z0 =>
      simpa [pack, OutVar.IsInner, Nat.ofDigits, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left, outputDigits_inner] using ih

private theorem outer_list {L m : ℕ} (w : OutStr L) (h : (innerSetO w).card = m)
    (f : OutVar → Fin 3) :
    ((List.ofFn w).filter fun z => ¬z.IsInner).map (fun z => (f z).val) =
      List.ofFn (fun k => (f (w ((innerSetO w)ᶜ.orderEmbOfFin
        (Finset.card_compl_of_card_eq _ h) k))).val) := by
  rw [Finset.ofFn_orderEmbOfFin (innerSetO w)ᶜ
    (Finset.card_compl_of_card_eq _ h) (fun i => (f (w i)).val),
    Finset.sort_eq_filter_finRange,
    List.ofFn_eq_map, List.filter_map, List.map_map]
  simp only [Function.comp_def, innerSetO, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- A packed mask and the ordered outer coordinates recover every original output code. -/
theorem pack_queryIndex {L m : ℕ} (w : OutStr L) (h : (innerSetO w).card = m) :
    pack L (MaskTable.maskCode (innerSetO w)).val
      (finFunctionFinEquiv (rowO w h)).val (finFunctionFinEquiv (colO w h)).val =
      (queryIndex w).val := by
  have hm : Nat.ofDigits 2 ((List.ofFn w).map fun z => if z.IsInner then 1 else 0) =
      (MaskTable.maskCode (innerSetO w)).val := by
    rw [List.map_ofFn]
    calc
      _ = Nat.ofDigits 2 (List.ofFn fun i =>
          ((if i ∈ innerSetO w then 1 else 0) : Fin 2).val) := by
        congr 2 with i : 1
        by_cases hi : (w i).IsInner <;> simp [innerSetO, hi]
      _ = _ := Nat.ofDigits_finFunctionFinEquiv _
  have hr : Nat.ofDigits 3 (((List.ofFn w).filter fun z => ¬z.IsInner).map
      fun z => z.rowIndex.val) = (finFunctionFinEquiv (rowO w h)).val :=
    outer_list w h OutVar.rowIndex ▸ Nat.ofDigits_finFunctionFinEquiv (rowO w h)
  have hc : Nat.ofDigits 3 (((List.ofFn w).filter fun z => ¬z.IsInner).map
      fun z => z.colIndex.val) = (finFunctionFinEquiv (colO w h)).val :=
    outer_list w h OutVar.colIndex ▸ Nat.ofDigits_finFunctionFinEquiv (colO w h)
  have ho : Nat.ofDigits 10 ((List.ofFn w).map fun z => (outputDigits.symm z).val) =
      (queryIndex w).val := by
    rw [List.map_ofFn]
    exact Nat.ofDigits_finFunctionFinEquiv (fun i => outputDigits.symm (w i))
  simpa only [List.length_ofFn, hm, hr, hc, ho] using pack_output_list (List.ofFn w)

/-- The actual deterministic table mask and the original offsets compute precisely
`outStrOfPos`, in the unchanged pruned evaluator's least-significant-first numbering. -/
theorem pack_outStrOfPos {L m : ℕ} (hm : m ≤ L) (I J : ℕ) :
    pack L (MaskTable.selectedMask
      (blockOf (MaskTable.layout hm) I, blockOf (MaskTable.layout hm) J)).val
      (I % N0 L m) (J % N0 L m) =
      (queryIndex (outStrOfPos (MaskTable.layout hm) I J)).val := by
  let lay := MaskTable.layout hm
  have h := pack_queryIndex (outStrOfPos lay I J)
    (by simpa only [outStrOfPos, innerSetO_outStrOf] using lay.table_card _)
  unfold outStrOfPos at h
  rw [rowO_outStrOf, colO_outStrOf, innerSetO_outStrOf] at h
  change pack L (MaskTable.maskCode (MaskTable.maskSet
    (MaskTable.selectedMask (blockOf lay I, blockOf lay J)))).val
    (finFunctionFinEquiv (finFunctionFinEquiv.symm (offsetOf L m I))).val
    (finFunctionFinEquiv (finFunctionFinEquiv.symm (offsetOf L m J))).val = _ at h
  simpa only [MaskTable.maskCode_maskSet, Equiv.apply_symm_apply, offsetOf, N0,
    outStrOfPos, lay] using h

end

/-! ### Native routing and grouping programs -/

open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Register embedding for the unchanged sixteen-register digit packer. -/
def packRegisters (i : Fin 16) : Fin 96 := ⟨i.val, by omega⟩

/-- Original row of the current query. -/
abbrev queryRow : Fin 96 := 16
/-- Original column of the current query. -/
abbrev queryCol : Fin 96 := 17
/-- Computed row band. -/
abbrev rowBand : Fin 96 := 18
/-- Computed column band. -/
abbrev colBand : Fin 96 := 19
/-- Row-major tile key. -/
abbrev tile : Fin 96 := 20
/-- Address of the first original row/column pair. -/
abbrev queries : Fin 96 := 21
/-- Number of original query positions, including duplicates. -/
abbrev queryCount : Fin 96 := 22
/-- Current original query position or tile position. -/
abbrev index : Fin 96 := 23
/-- Tile-count array base. -/
abbrev counts : Fin 96 := 24
/-- Prefix-offset array base, with one additional terminal cell. -/
abbrev offsets : Fin 96 := 25
/-- Current stable-scatter cursor array base. -/
abbrev cursors : Fin 96 := 26
/-- Grouped query-code array base. -/
abbrev codes : Fin 96 := 27
/-- Grouped original-position array base. -/
abbrev originals : Fin 96 := 28
/-- Current tile's query count. -/
abbrev count : Fin 96 := 29
/-- Running prefix sum. -/
abbrev total : Fin 96 := 30
/-- Number of tiles. -/
abbrev tileCount : Fin 96 := 31
/-- Number of original positions in one band. -/
abbrev bandWidth : Fin 96 := 85
/-- One past the readonly initialized query input. -/
abbrev inputEnd : Fin 96 := 86
/-- One past the grouping arrays. -/
abbrev memoryEnd : Fin 96 := 87
/-- Address scratch. -/
abbrev pointer : Fin 96 := 88
/-- Saved address of the current scatter cursor. -/
abbrev cursorAddress : Fin 96 := 89
/-- Current grouped output position. -/
abbrev position : Fin 96 := 90

/-- Compute just the row-major tile key. No memory is touched. -/
def tileCode : Code .standard 96 := ram[
  rowBand ← queryRow / bandWidth; colBand ← queryCol / bandWidth;
  tile ← rowBand * BandPreparation.bands; tile ← tile + colBand
]

/-- Compute the selected subset rank and load its actual mask from the computed table. -/
def routeHead : Code .standard 96 := ram[
  ⟪tileCode⟫;
  ⟪.op (.copy (packRegisters depth) BandPreparation.levels)⟫;
  ⟪.op (.bin .mod (packRegisters row) queryRow BandPreparation.outerSize)⟫;
  ⟪.op (.bin .mod (packRegisters col) queryCol BandPreparation.outerSize)⟫;
  ⟪.op (.bin .div (packRegisters mask) queryRow BandPreparation.outerSize)⟫;
  ⟪.op (.bin .mod (packRegisters mask) (packRegisters mask) BandPreparation.root)⟫;
  ⟪.op (.bin .mul (packRegisters mask) (packRegisters mask) BandPreparation.root)⟫;
  ⟪.op (.bin .div (packRegisters temporary) queryCol BandPreparation.outerSize)⟫;
  ⟪.op (.bin .mod (packRegisters temporary) (packRegisters temporary) BandPreparation.root)⟫;
  ⟪.op (.bin .add (packRegisters mask) (packRegisters mask) (packRegisters temporary))⟫;
  ⟪.op (.bin .add (packRegisters temporary) BandPreparation.table (packRegisters mask))⟫;
  ⟪.op (.load (packRegisters mask) (packRegisters temporary))⟫
]

/-- Compute a tile key and its output code, with actual digit decisions and table load. -/
def routeCode : Code .standard 96 := .seq routeHead (packCode.rename packRegisters)

/-- Relocate the computed tables and every grouping array after the initialized input. -/
def setup : Code .standard 96 := ram[
  pointer ← #4; queryCount ← *pointer; queries ← #5;
  inputEnd ← queryCount * BandPreparation.two; inputEnd ← inputEnd + queries;
  BandPreparation.inverse ← inputEnd;
  BandPreparation.table ← BandPreparation.inverse + BandPreparation.masks;
  counts ← BandPreparation.table + BandPreparation.masks;
  bandWidth ← BandPreparation.root * BandPreparation.outerSize;
  tileCount ← BandPreparation.bands * BandPreparation.bands;
  offsets ← counts + tileCount; cursors ← offsets + tileCount;
  cursors ← cursors + BandPreparation.one; codes ← cursors + tileCount;
  originals ← codes + queryCount; memoryEnd ← originals + queryCount
]

/-- Zero each tile count once. -/
def clearCounts : Code .standard 96 := ram[
  index ← #0;
  while index < tileCount do [
    pointer ← counts + index; *pointer ← BandPreparation.zero;
    index ← index + BandPreparation.one
  ]
]

/-- Load one original pair without changing its input words. -/
def loadQuery : Code .standard 96 := ram[
  pointer ← index * BandPreparation.two; pointer ← pointer + queries;
  queryRow ← *pointer; pointer ← pointer + BandPreparation.one; queryCol ← *pointer
]

/-- Count one input position in its actual tile, retaining duplicates. -/
def countStep : Code .standard 96 := ram[
  ⟪loadQuery⟫; ⟪tileCode⟫; pointer ← counts + tile; count ← *pointer;
  count ← count + BandPreparation.one; *pointer ← count;
  index ← index + BandPreparation.one
]

/-- Scan the original list once to obtain tile counts. -/
def countQueries : Code .standard 96 :=
  .seq (ram[index ← #0]) (.loop (.lt index queryCount) countStep)

/-- Store both the immutable prefix offset and the initial scatter cursor of one tile. -/
def prefixStep : Code .standard 96 := ram[
  pointer ← counts + index; count ← *pointer;
  pointer ← offsets + index; *pointer ← total;
  pointer ← cursors + index; *pointer ← total;
  total ← total + count; index ← index + BandPreparation.one
]

/-- Compute exact tile spans, including the terminal offset after the last tile. -/
def prefixCode : Code .standard 96 := ram[
  index ← #0; total ← #0;
  while index < tileCount do [ ⟪prefixStep⟫ ];
  pointer ← offsets + tileCount; *pointer ← total
]

/-- Append one code and original position to its tile, advancing the actual cursor. -/
def scatterWrite : Code .standard 96 := ram[
  cursorAddress ← cursors + tile; position ← *cursorAddress;
  pointer ← codes + position; ⟪.op (.store pointer (packRegisters code))⟫;
  pointer ← originals + position; *pointer ← index;
  position ← position + BandPreparation.one; *cursorAddress ← position;
  index ← index + BandPreparation.one
]

/-- Recompute one query's code and scatter it stably into its counted tile. -/
def scatterStep : Code .standard 96 :=
  .seq loadQuery (.seq routeCode scatterWrite)

/-- The second original-order scan retains every occurrence and its original position. -/
def scatter : Code .standard 96 :=
  .seq (ram[index ← #0]) (.loop (.lt index queryCount) scatterStep)

/-- Complete initialized native routing; no mathematical layout is an input word. -/
def program : Code .standard 96 :=
  .seq (.seq BandPreparation.header (.seq BandPreparation.countCode
    (.seq setup BandPreparation.tablesCode)))
    (.seq clearCounts (.seq countQueries (.seq prefixCode scatter)))

/-! ### Native routing of one wanted position -/

/-- Scalar values read by the one-query router. The table may be relocated by its caller. -/
structure RouteParameters (L m N tab : ℕ) (x : Data 96) : Prop where
  /-- Original depth. -/
  levels : x.regs BandPreparation.levels = L
  /-- Compressed outer dimension. -/
  outerSize : x.regs BandPreparation.outerSize = N0 L m
  /-- Computed root of the valid-subset count. -/
  root : x.regs BandPreparation.root = K0 L m
  /-- Computed band width. -/
  bandWidth : x.regs bandWidth = bandSize L m
  /-- Computed band count. -/
  bands : x.regs BandPreparation.bands = numBands L m N
  /-- Actual forward-table base. -/
  table : x.regs BandPreparation.table = tab

/-- Numeric bound for all arithmetic performed by one router and its digit kernel. -/
def routeBudget (L m N tab : ℕ) : ℕ :=
  64 * (L + N + tab + numBands L m N ^ 2 + 10 ^ L + 2 ^ L + 1)

/-- Only the packer bank and three computed routing registers are written. -/
def RouteLocal (i : Fin 96) : Prop := i.val < 16 ∨ i = rowBand ∨ i = colBand ∨ i = tile

instance (i : Fin 96) : Decidable (RouteLocal i) :=
  inferInstanceAs (Decidable (i.val < 16 ∨ i = rowBand ∨ i = colBand ∨ i = tile))

/-- The register map embeds the packer without identifying any pair of registers. -/
theorem packRegisters_injective : Function.Injective packRegisters := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 96 => i.val) h)

/-- Actual routing on one admitted original position. Original row/column words, all
persistent parameters and all memory survive; only the declared local registers change. -/
theorem exec_route {w L m N tab : ℕ} (hm : m ≤ L) (I J : Fin N) (x : Data 96)
    (hx : RouteParameters L m N tab x)
    (hI : x.regs queryRow = I.val) (hJ : x.regs queryCol = J.val)
    (htable : ∀ gh : Fin (K0 L m) × Fin (K0 L m),
      x.mem (tab + (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val)
    (hfit : Fits w (routeBudget L m N tab)) :
    ∃ y, ExecWithin w routeCode x y (15 * L + 25) ∧
      y.regs rowBand = bandOf L m I.val ∧ y.regs colBand = bandOf L m J.val ∧
      y.regs tile = bandOf L m I.val * numBands L m N + bandOf L m J.val ∧
      y.regs (packRegisters code) =
        (PrunedQuery.queryIndex (outStrOfPos (MaskTable.layout hm) I J)).val ∧
      y.mem = x.mem ∧ (∀ i, ¬RouteLocal i → y.regs i = x.regs i) := by
  let lay := MaskTable.layout hm
  let g := blockOf lay I
  let h := blockOf lay J
  let a := (MaskTable.selectedMask (g, h)).val
  let r := I.val % N0 L m
  let c := J.val % N0 L m
  let β := bandOf L m I.val
  let γ := bandOf L m J.val
  let b := numBands L m N
  let k := β * b + γ
  let u := I.val / N0 L m
  let v := J.val / N0 L m
  let rank := g.val * K0 L m + h.val
  have hβ : β < b := bandOf_lt_numBands hm N I I.isLt
  have hγ : γ < b := bandOf_lt_numBands hm N J J.isLt
  have hk : k < b ^ 2 := by
    dsimp only [k]; nlinarith only [Nat.mul_le_mul_right b (Nat.succ_le_of_lt hβ), hγ]
  have hbb : b ≤ b ^ 2 := by nlinarith only [hβ]
  have h2 : 2 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _
  have hu : u ≤ N := (Nat.div_le_self _ _).trans I.isLt.le
  have hv : v ≤ N := (Nat.div_le_self _ _).trans J.isLt.le
  have hg : g.val < K0 L m := g.isLt
  have hh : h.val < K0 L m := h.isLt
  have hp : rank = (MaskTable.pairRank (g, h)).val := by
    change g.val * K0 L m + h.val = h.val + K0 L m * g.val; ring
  have hrank : rank < 2 ^ L :=
    hp ▸ (MaskTable.pairRank (g, h)).isLt.trans_le (Nat.choose_le_two_pow L m)
  have ha : a < 2 ^ L := (MaskTable.selectedMask (g, h)).isLt
  have hr : r ≤ N := (Nat.mod_le _ _).trans I.isLt.le
  have hc : c ≤ N := (Nat.mod_le _ _).trans J.isLt.le
  have hbfit (v : ℕ)
      (hv : v ≤ 64 * (L + N + tab + b ^ 2 + 10 ^ L + 2 ^ L + 1)) : Fits w v := hfit.of_le hv
  have hfβ : Fits w β := hbfit _ (by omega)
  have hfγ : Fits w γ := hbfit _ (by omega)
  have hfprod : Fits w (β * b) := hbfit _ (by dsimp [k] at hk; omega)
  have hfk : Fits w k := hbfit _ (by omega)
  have hfr : Fits w r := hbfit _ (by omega)
  have hfc : Fits w c := hbfit _ (by omega)
  have hfu : Fits w u := hbfit _ (by omega)
  have hfv : Fits w v := hbfit _ (by omega)
  have hfg : Fits w g.val := hbfit _ (by have hle : g.val ≤ u := Nat.mod_le _ _; omega)
  have hfh : Fits w h.val := hbfit _ (by have hle : h.val ≤ v := Nat.mod_le _ _; omega)
  have hfgmul : Fits w (g.val * K0 L m) := hbfit _ (by dsimp [rank] at hrank; omega)
  have hfrank : Fits w rank := hbfit _ (by omega)
  have hfaddr : Fits w (tab + rank) := hbfit _ (by omega)
  have hload : x.mem (tab + rank) = a := by rw [hp]; exact htable (g, h)
  have hpackfit : Fits w (a + r + c + L + 32 * 10 ^ L + 32) := hbfit _ (by omega)
  dsimp only [β, γ, b, k, bandOf, r, c, u, v, rank, g, h, blockOf, lay]
    at hfβ hfγ hfprod hfk hfr hfc hfu hfv hfg hfh hfgmul hfrank hfaddr hload
  refine WP.exists_execWithin ?_
  unfold routeCode
  conv in routeHead => unfold routeHead tileCode packRegisters
  wram_exec * [hfβ, hfγ, hfprod, hfk, hfr, hfc, hfu, hfv, hfg, hfh, hfgmul, hfrank, hfaddr,
    hload]
  wram_call (exec_pack L a r c _
    (by simp only [Data.comap_regs, packRegisters]; wram_simp)
    (by simp only [Data.comap_regs, packRegisters]; wram_simp)
    (by simp only [Data.comap_regs, packRegisters]; wram_simp; rfl)
    (by simp only [Data.comap_regs, packRegisters]; wram_simp; rfl)
    hpackfit) canonical packRegisters_injective with z ⟨hcode, _, hmem⟩
  have hinj := packRegisters_injective
  refine ⟨by omega, by wram_simp; rfl, by wram_simp; rfl, by wram_simp; rfl, ?_, hmem,
    fun i hi => ?_⟩
  · wram_simp [hcode]
    exact pack_outStrOfPos hm I J
  · simp only [RouteLocal, not_or, not_lt] at hi
    rcases hi with ⟨hi16, hrb, hcb, ht⟩
    have hout : ∀ k, packRegisters k ≠ i := fun k hk => by
      have hv := congrArg Fin.val hk; dsimp [packRegisters] at hv; omega
    have h0 := hout depth; have h1 := hout mask; have h2 := hout row
    have h3 := hout col; have h4 := hout temporary
    dsimp only [packRegisters] at h0 h1 h2 h3 h4
    wram_simp

/-! ### Concrete memory layout -/

/-- The original length word, four headers and two words per wanted position. -/
def inputLimit (Q : ℕ) : ℕ := Q * 2 + 5

/-- The forward table follows a complete `2^L`-word inverse table. -/
def tableAddress (L Q : ℕ) : ℕ := inputLimit Q + 2 ^ L

/-- Tile counts follow both computed tables. -/
def countAddress (L Q : ℕ) : ℕ := tableAddress L Q + 2 ^ L

/-- One immutable prefix offset per tile, followed by one terminal offset. -/
def offsetAddress (L m N Q : ℕ) : ℕ := countAddress L Q + numBands L m N ^ 2

/-- Mutable stable-scatter cursors follow the immutable prefix offsets. -/
def cursorAddressBase (L m N Q : ℕ) : ℕ := offsetAddress L m N Q + numBands L m N ^ 2 + 1

/-- One actual query code per original occurrence. -/
def codeAddress (L m N Q : ℕ) : ℕ := cursorAddressBase L m N Q + numBands L m N ^ 2

/-- Every code retains its original input position in the adjacent array. -/
def originalAddress (L m N Q : ℕ) : ℕ := codeAddress L m N Q + Q

/-- One past both grouped output arrays. -/
def memoryLimit (L m N Q : ℕ) : ℕ := originalAddress L m N Q + Q

/-- This sufficient budget covers the reused parameter kernels as well as all routing
and grouping arithmetic. It depends only on the original four scalar parameters. -/
def wordBudget (L m N Q : ℕ) : ℕ :=
  256 * (BandPreparation.wordBudget L m N + routeBudget L m N (tableAddress L Q) +
    memoryLimit L m N Q + L + N + Q + numBands L m N ^ 2 + 10 ^ L + 2 ^ L + 16)

/-- Persistent scalar register values after actual table relocation and allocation. -/
structure Parameters (L m N Q : ℕ) (x : Data 96) : Prop where
  /-- The reused table kernel's actual scalar contents. -/
  tables : BandPreparation.TableParameters L m (inputLimit Q) (tableAddress L Q) x
  /-- The one-query router's actual scalar contents. -/
  route : RouteParameters L m N (tableAddress L Q) x
  /-- Original query input starts after its four scalar headers. -/
  queries : x.regs queries = 5
  /-- Number of positions, retaining repetitions. -/
  queryCount : x.regs queryCount = Q
  /-- Allocated tile counts. -/
  counts : x.regs counts = countAddress L Q
  /-- Immutable prefix offsets. -/
  offsets : x.regs offsets = offsetAddress L m N Q
  /-- Mutable cursor addresses. -/
  cursors : x.regs cursors = cursorAddressBase L m N Q
  /-- Grouped query codes. -/
  codes : x.regs codes = codeAddress L m N Q
  /-- Original-position permutation. -/
  originals : x.regs originals = originalAddress L m N Q
  /-- Actual tile count. -/
  tileCount : x.regs tileCount = numBands L m N ^ 2
  /-- The entire readonly original prefix. -/
  inputEnd : x.regs inputEnd = inputLimit Q
  /-- One past the allocated arrays. -/
  memoryEnd : x.regs memoryEnd = memoryLimit L m N Q

/-- The exact scalar register footprint shared by the grouping passes. -/
def parameterRegisters : Finset (Fin 96) :=
  {queries, queryCount, counts, offsets, cursors, codes, originals, tileCount,
    bandWidth, inputEnd, memoryEnd, BandPreparation.levels, BandPreparation.inner,
    BandPreparation.outerSize, BandPreparation.masks, BandPreparation.inverse,
    BandPreparation.table, BandPreparation.root, BandPreparation.square,
    BandPreparation.bands, BandPreparation.zero, BandPreparation.one, BandPreparation.two}

/-- Persistent scalar contracts survive preservation of their concrete registers. -/
theorem Parameters.reframe {L m N Q : ℕ} {x y : Data 96} (hx : Parameters L m N Q x)
    (h : ∀ i ∈ parameterRegisters, y.regs i = x.regs i) : Parameters L m N Q y := by
  regs_frame

/-- Persistent scalar contracts survive any bounded execution that syntactically preserves
`parameterRegisters`. -/
theorem Parameters.of_exec {w T L m N Q : ℕ} {c : Code .standard 96} {x y : Data 96}
    (hx : Parameters L m N Q x) (he : ExecWithin w c x y T)
    (hc : ∀ i ∈ parameterRegisters, c.Preserves i) : Parameters L m N Q y :=
  hx.reframe fun i hi => he.regs_eq (hc i hi)

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted
