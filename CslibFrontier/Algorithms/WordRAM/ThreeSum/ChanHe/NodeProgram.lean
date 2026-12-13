/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.CountPlace
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Padding
import CslibFrontier.Tactic.WramOmega

/-!
# Disjoint memory layout and fixed native program for one Chan–He node

Three supplied signed input arrays precede `base`. The allocated block consists of three
count-prefixed heavy arrays (capacities `n₀`, `n₁`, `n₂`), the `4 * N` packed cells, a reusable
residue array of capacity `n₀ + n₁ + n₂`, and `M` histogram cells. Empty arrays still have a
count cell.

The source comparator is
[NodeArray.lean](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem21a/ChanHe/NodeArray.lean)
at `anthropics/formal-math@16a5ce41304fcdaea4e0be7c132e1c361dc26da5`.
The layout, native code, and proofs are original. The source's `Light` machine is not imported.

## Main definitions

* `NodePacking.Layout`: concrete bases and a polynomial resource envelope.
* `NodePacking.program`: computes the layout and tags, pads every output cell, then performs
  three actual residue/histogram/extraction/placement calls, including all three count stores.

## Main results

* `NodePacking.Layout.bounds`, `NodePacking.Layout.count_budget_le`: polynomial fit envelopes
  for all addresses, padding/tag constants, and counting/placement intermediates.
* `NodePacking.preserves_parameters`: caller arguments in registers 46–55 survive execution.
* `NodePacking.size_program_le`, `NodePacking.not_readsWidth`, `NodePacking.isRandFree`:
  fixed program size, width-independence, and determinism.

## References

* [T. M. Chan and Q. He, *Reducing 3SUM to Convolution-3SUM*][ChanHe2020]
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- Runtime sizes and the fresh allocation base for one complete node. -/
structure Layout where
  /-- The input arrays end no later than this address. -/
  base : ℕ
  /-- The three supplied input lengths. -/
  n : Fin 3 → ℕ
  /-- Common number of groups; the packed output has `4N` cells. -/
  N : ℕ
  /-- Positive modulus, supplied by the parent prime search. -/
  M : ℕ
  /-- Bound on the magnitudes of this node's inputs. -/
  U : ℕ

/-- Total input capacity, shared by the reusable residue workspace. -/
def Layout.total (L : Layout) : ℕ := L.n 0 + L.n 1 + L.n 2

/-- Count cell immediately preceding a compact heavy array. -/
@[local wram_arith] def Layout.descriptor (L : Layout) (j : Fin 3) : ℕ :=
  L.base + j.val + if j = 0 then 0 else if j = 1 then L.n 0 else L.n 0 + L.n 1

/-- Compact heavy output data starts one cell after its count. -/
@[local wram_arith] def Layout.heavy (L : Layout) (j : Fin 3) : ℕ := L.descriptor j + 1

/-- All three compact output capacities precede the packed array. -/
@[local wram_arith] def Layout.packed (L : Layout) : ℕ := L.base + 3 + L.total

/-- A reusable residue array, after every permanent output. -/
@[local wram_arith] def Layout.scratch (L : Layout) : ℕ := L.packed + 4 * L.N

/-- A reusable histogram, after the full residue capacity. -/
@[local wram_arith] def Layout.hist (L : Layout) : ℕ := L.scratch + L.total

/-- One-past-end address of the complete allocated block. -/
@[local wram_arith] def Layout.endpoint (L : Layout) : ℕ := L.hist + L.M

/-- The ordinary one-array tag, `3(2U+1)+1`. -/
def Layout.gap (L : Layout) : ℕ := 6 * L.U + 4

/-- Positive tag for the selected packed column. -/
def Layout.tag (L : Layout) (j : Fin 3) : ℕ :=
  if j = 0 then L.gap else if j = 1 then 3 * L.gap else 4 * L.gap

/-- Polynomial envelope for all addresses, signed values, encodings and histogram counters.
Its fixed constant also covers code labels and all setup constants. -/
def Layout.budget (L : Layout) : ℕ :=
  4096 * (L.base + L.total + L.M + L.N + L.U + 1) ^ 2

/-- Each input fits the reusable residue capacity. -/
theorem Layout.n_le_total (L : Layout) (j : Fin 3) : L.n j ≤ L.total := by
  fin_cases j <;> simp +decide [Layout.total] <;> omega

/-- All three compact arrays and their count cells are disjoint, with the packed array next. -/
theorem Layout.heavy_end_le_packed (L : Layout) (j : Fin 3) :
    L.heavy j + L.n j ≤ L.packed := by
  fin_cases j <;> simp +decide [Layout.heavy, Layout.descriptor, Layout.packed, Layout.total] <;>
    omega

/-- Every descriptor is inside its allocated output prefix. -/
theorem Layout.base_le_descriptor (L : Layout) (j : Fin 3) : L.base ≤ L.descriptor j := by
  wram_omega

/-- Every descriptor precedes the packed array, including for empty inputs. -/
theorem Layout.descriptor_lt_packed (L : Layout) (j : Fin 3) : L.descriptor j < L.packed := by
  have := L.heavy_end_le_packed j
  wram_omega

/-- The allocated endpoint has a linear size formula. -/
theorem Layout.endpoint_eq (L : Layout) :
    L.endpoint = L.base + 3 + 2 * L.total + 4 * L.N + L.M := by
  wram_omega

/-- Descriptor/capacity blocks end where the next one begins. -/
theorem Layout.next_descriptor (L : Layout) :
    L.heavy 0 + L.n 0 = L.descriptor 1 ∧
      L.heavy 1 + L.n 1 = L.descriptor 2 ∧ L.heavy 2 + L.n 2 = L.packed := by
  norm_num [Layout.heavy, Layout.descriptor, Layout.packed, Layout.total]
  omega

/-- Every address and padding/tag value is covered by one polynomial envelope. -/
theorem Layout.bounds (L : Layout) :
    L.endpoint ≤ L.budget ∧ 120 * L.U + 80 ≤ L.budget ∧
      L.base + L.total + L.M + L.N + L.U + 16 ≤ L.budget := by
  rw [Layout.endpoint_eq]
  dsimp only [Layout.budget]
  rw [sq]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The complete counting/placement call's budget is derived from the concrete node layout. -/
theorem Layout.count_budget_le (L : Layout) (j : Fin 3) (src t : ℕ)
    (hs : src ≤ L.base) (ht : t ≤ 4 * L.gap) :
    src + L.scratch + L.hist + L.heavy j + L.packed + L.n j * L.n j +
        2 * L.n j + L.M + 4 * L.N + 2 * t + 2 * L.U + 64 ≤ L.budget := by
  have hj := L.n_le_total j
  have ho := L.heavy_end_le_packed j
  dsimp only [Layout.gap, Layout.hist, Layout.scratch, Layout.packed, Layout.budget] at ht ho ⊢
  nlinarith

/-- All three tags are positive, dominate the input magnitude, and fit the common tag bound. -/
theorem Layout.tag_bounds (L : Layout) (j : Fin 3) :
    L.U ≤ L.tag j ∧ L.tag j ≤ 4 * L.gap := by
  fin_cases j <;> simp +decide [Layout.tag, Layout.gap] <;> omega

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

open Cslib.WordRAM

/-- The three supplied signed input bases. -/
def source (j : Fin 3) : Fin 64 := ⟨46 + 2 * j.val, by omega⟩
/-- The three supplied input lengths. -/
def length (j : Fin 3) : Fin 64 := ⟨47 + 2 * j.val, by omega⟩
/-- Fresh allocation base after all input arrays. -/
abbrev base : Fin 64 := 52
/-- Common number of four-cell groups. -/
abbrev groups : Fin 64 := 53
/-- Node input magnitude bound. -/
abbrev magnitude : Fin 64 := 54
/-- Positive modulus. -/
abbrev modulus : Fin 64 := 55
/-- Computed residue workspace base. -/
abbrev scratch : Fin 64 := 56
/-- Computed histogram workspace base. -/
abbrev histogram : Fin 64 := 57
/-- Computed packed output base. -/
abbrev packed : Fin 64 := 58
/-- Twice the gap `G=6U+4`, ready for sign-and-magnitude tagging. -/
abbrev gap : Fin 64 := 59
/-- Twice the padding magnitude `W=2U+1`. -/
abbrev padding : Fin 64 := 60
/-- Setup scratch. -/
abbrev temporary : Fin 64 := 61
/-- Constant one, retained across the complete calls. -/
abbrev one : Fin 64 := 62
/-- Constant four, retained across the complete calls. -/
abbrev four : Fin 64 := 63

/-- The mathematical layout determined by the runtime parameters. -/
def layout (x : Data 64) : Layout :=
  ⟨x.regs base, fun j => x.regs (length j), x.regs groups, x.regs modulus, x.regs magnitude⟩

/-- Padding workspace embedded below all persistent node parameters. -/
def paddingRegisters (i : Fin 10) : Fin 64 := ⟨i.val, by omega⟩

@[inherit_doc Padding.dst]
abbrev pdst : Fin 64 := paddingRegisters Padding.dst
@[inherit_doc Padding.len]
abbrev plen : Fin 64 := paddingRegisters Padding.len
@[inherit_doc Padding.pad0]
abbrev pad0 : Fin 64 := paddingRegisters Padding.pad0
@[inherit_doc Padding.pad1]
abbrev pad1 : Fin 64 := paddingRegisters Padding.pad1
@[inherit_doc Padding.pad2]
abbrev pad2 : Fin 64 := paddingRegisters Padding.pad2
@[inherit_doc Padding.pad3]
abbrev pad3 : Fin 64 := paddingRegisters Padding.pad3

/-- Compute every permanent and scratch block address in twelve native instructions. -/
def layoutCode : Code .standard 64 :=
  let n₀ := length 0
  let n₁ := length 1
  let n₂ := length 2
  ram[ one ← #1; four ← #4; temporary ← #3;
    packed ← base + temporary; packed ← packed + n₀; packed ← packed + n₁;
    packed ← packed + n₂; scratch ← four * groups; scratch ← packed + scratch;
    histogram ← scratch + n₀; histogram ← histogram + n₁; histogram ← histogram + n₂ ]

/-- Compute the exact positive encoded padding pattern, including all signed-negation/tag work.
The third padding word uses subtraction because its integer contribution is `-W`. -/
def constantsCode : Code .standard 64 := ram[
  padding ← magnitude + magnitude; padding ← padding + one; padding ← padding + padding;
  gap ← temporary * padding; temporary ← #2; gap ← gap + temporary;
  pad0 ← #10; pad0 ← pad0 * gap; pad1 ← padding + gap;
  temporary ← #3; pad2 ← temporary * gap; pad2 ← pad2 + padding;
  pad3 ← four * gap; pad3 ← pad3 - padding; pdst ← packed; plen ← groups ]

/-- Compute the selected heavy-array descriptor address. The choice is one of three fixed
pieces of code, never a program whose size depends on an input length. -/
def descriptorCode (j : Fin 3) : Code .standard 64 :=
  let d := CountPlace.descriptor
  let n₀ := length 0
  let n₁ := length 1
  if j = 0 then ram[ d ← base ] else if j = 1 then ram[ d ← base + one; d ← d + n₀ ]
  else ram[ d ← base + one; d ← d + n₀; d ← d + one; d ← d + n₁ ]

/-- Deliver the exact encoded tag for one fixed column. -/
def tagCode (j : Fin 3) : Code .standard 64 :=
  let t := CountPlace.tag
  if j = 0 then ram[ t ← gap ] else if j = 1 then ram[ temporary ← #3; t ← temporary * gap ]
  else ram[ t ← four * gap ]

/-- Deliver the duplicated-Z distance; the other columns perform two coincident stores. -/
def distanceCode (j : Fin 3) : Code .standard 64 :=
  let d := CountPlace.distance
  if j = 2 then ram[ d ← four * modulus ] else ram[ d ← #0 ]

/-- Every runtime input and output parameter is explicitly delivered to the complete call. -/
def prepare (j : Fin 3) : Code .standard 64 :=
  let n := length j
  let s := source j
  let l := CountPlace.len
  let a := CountPlace.src
  let k := CountPlace.scratch
  let h := CountPlace.hist
  let d := CountPlace.descriptor
  let o := CountPlace.heavy
  let p := CountPlace.packed
  let m := CountPlace.modulus
  let c := CountPlace.column
  let neg := CountPlace.negative
  .seq (ram[ l ← n; a ← s; k ← scratch; h ← histogram ])
    (.seq (descriptorCode j) (.seq (ram[ o ← d + one; p ← packed; m ← modulus ])
      (.seq (tagCode j) (.seq (.op (.const c (j.val + 1)))
        (.seq (distanceCode j) (.op (.const neg (if j = 2 then 1 else 0))))))))

/-- Complete one-set native round with charged setup and a written heavy count. -/
def round (j : Fin 3) : Code .standard 64 := .seq (prepare j) CountPlace.program

/-- Complete charged address/tag/padding initialization. -/
def initializeCode : Code .standard 64 :=
  .seq layoutCode (.seq constantsCode (Padding.program.rename paddingRegisters))

/-- Complete one-node preprocessing. This code is independent of `n,w,M,N,U`. -/
def program : Code .standard 64 :=
  .seq initializeCode (.seq (round 0) (.seq (round 1) (round 2)))

/-- The original three input bases/lengths and base, length, magnitude and modulus parameters
are preserved by the complete program. -/
theorem preserves_parameters (i : Fin 64) (hi : 46 ≤ i.val ∧ i.val ≤ 55) :
    program.Preserves i := by
  fin_cases i <;> norm_num at hi <;> decide

/-- The assembled code length has a fixed bound, independent of every runtime parameter. -/
theorem size_program_le : program.size ≤ 4096 := by decide

/-- The complete program is deterministic and never reads the word width. -/
theorem not_readsWidth : ¬program.ReadsWidth := by decide

/-- No instruction samples randomness or invokes an oracle. -/
theorem isRandFree : program.IsRandFree := by decide

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking
