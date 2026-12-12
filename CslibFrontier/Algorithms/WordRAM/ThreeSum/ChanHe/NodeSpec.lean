/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.ChanHe.FromNumbers
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.NodeProgram
public import CslibFrontier.Computability.WordRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Exact memory semantics, execution, and output contract for Chan–He node construction

This module verifies `NodePacking.program` end to end: exact memory composition across
padding and all three counting/placement rounds (`NodePacking.memory`,
`NodePacking.memory_oneArray`, `NodePacking.memory_heavy`, `NodePacking.memory_outside`),
charged layout/tag setup and initialization (`NodePacking.exec_layout`,
`NodePacking.exec_constants`, `NodePacking.exec_initialize`), charged per-set rounds
(`NodePacking.exec_round`), full node execution (`NodePacking.exec`,
`NodePacking.time_le_linear`), and exact semantic output readback (`NodePacking.Output`,
`NodePacking.exec_spec`).

Prime selection, the frontend, recursion, global `State.init` composition, and the global width
and preprocessing asymptotics remain the responsibility of the parent construction.

## Main definitions

* `NodePacking.paddingMemory`, `NodePacking.roundMemory`, `NodePacking.memory`: exact
  instruction-level write specifications.
* `NodePacking.node`: the existing mathematical node for the three supplied enumerations.
* `NodePacking.Prepared`, `NodePacking.CallArgs`: computed layout/tags and per-round call inputs.
* `NodePacking.Output`: exact semantic readback from the concrete native allocation.

## Main results

* `NodePacking.memory_oneArray`, `NodePacking.memory_heavy`, `NodePacking.memory_outside`:
  exact packed `Node.oneArray` cells, heavy outputs, and allocation frame.
* `NodePacking.exec_initialize`, `NodePacking.exec_round`, `NodePacking.exec`: charged native
  execution of initialization, each round, and the complete node program.
* `NodePacking.time_le_linear`: uniform linear instruction bound.
* `NodePacking.exec_spec`: complete native execution and exact semantic readback.
* `NodePacking.Output.packed_square`: exact native readback at the common `8 * m ^ 2` length.
* `NodePacking.abs_oneArray_le`: the node magnitude bound is `60 * U + 40`.

## References

* [T. M. Chan and Q. He, *Reducing 3SUM to Convolution-3SUM*][ChanHe2020]
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

open Cslib.WordRAM.Signed

attribute [local wram_arith] Layout.heavy Layout.packed Layout.scratch Layout.hist Layout.endpoint

/-- Every output cell is initialized, even when the three input arrays are empty. -/
def paddingMemory (L : Layout) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Padding.memory mem L.packed (120 * L.U + 80) (16 * L.U + 10)
    (40 * L.U + 26) (44 * L.U + 30) L.N

/-- Exact complete count/place call for the selected supplied input array. -/
def roundMemory (L : Layout) (values : Fin 3 → ℕ → ℤ) (j : Fin 3) (mem : ℕ → ℕ) : ℕ → ℕ :=
  CountPlace.memory mem (values j) (L.n j) L.M (L.heavy j) L.packed (j.val + 1)
    (if j = 2 then 4 * L.M else 0) (L.tag j) L.scratch L.hist (L.descriptor j)
    (decide (j = 2))

/-- Exact memory after padding and all three complete native calls. -/
def memory (L : Layout) (values : Fin 3 → ℕ → ℤ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  roundMemory L values 2 (roundMemory L values 1 (roundMemory L values 0 (paddingMemory L mem)))

/-- The existing mathematical Chan–He node, with no alternative 3SUM semantics. -/
def node (L : Layout) (values : Fin 3 → ℕ → ℤ) :
    Cslib.Algorithms.ThreeSum.ChanHe.Node :=
  ⟨(Finset.range (L.n 0)).image (values 0), (Finset.range (L.n 1)).image (values 1),
    (Finset.range (L.n 2)).image (values 2), L.M⟩

/-- The native unsigned pattern encodes exactly the signed padding and tags of `oneArray`. -/
theorem padding_values (L : Layout) :
    120 * L.U + 80 = encode (10 * (L.gap : ℤ)) ∧
      16 * L.U + 10 = encode (Cslib.Algorithms.ThreeSum.ChanHe.pad L.U + L.gap) ∧
      40 * L.U + 26 = encode (Cslib.Algorithms.ThreeSum.ChanHe.pad L.U + 3 * L.gap) ∧
      44 * L.U + 30 = encode (-Cslib.Algorithms.ThreeSum.ChanHe.pad L.U + 4 * L.gap) := by
  dsimp only [Cslib.Algorithms.ThreeSum.ChanHe.pad, Layout.gap]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [encode] <;> split_ifs <;> omega

/-- Reading initialized packed memory at any fitting index. -/
theorem paddingMemory_read (L : Layout) (mem : ℕ → ℕ) {u : ℕ} (hu : u < 4 * L.N) :
    paddingMemory L mem (L.packed + u) =
      Padding.pattern (120 * L.U + 80) (16 * L.U + 10) (40 * L.U + 26) (44 * L.U + 30) u := by
  simp [paddingMemory, Padding.memory, hu]

/-- Later rounds preserve every earlier count/capacity block. -/
theorem roundMemory_before (L : Layout) (values : Fin 3 → ℕ → ℤ) (j : Fin 3)
    (mem : ℕ → ℕ) (hM : 0 < L.M) (hN : 2 * L.M ≤ L.N)
    {a : ℕ} (ha : a < L.descriptor j) : roundMemory L values j mem a = mem a := by
  have ho := L.descriptor_lt_packed j
  apply CountPlace.memory_outside _ _ _ _ _ _ _ _ _ _ _ _ L.N _ hM hN
    (by omega) (by split_ifs <;> omega)
  all_goals first | omega | wram_omega

/-- Every complete call preserves every other packed column, including column zero. -/
theorem roundMemory_other (L : Layout) (values : Fin 3 → ℕ → ℤ) (j : Fin 3)
    (mem : ℕ → ℕ) {u : ℕ} (hu : u < 4 * L.N) (hc : u % 4 ≠ j.val + 1) :
    roundMemory L values j mem (L.packed + u) = mem (L.packed + u) := by
  have hn := L.n_le_total j
  apply CountPlace.memory_other_column _ _ _ _ _ _ _ _ _ _ _ _ L.N _
    (L.heavy_end_le_packed j) (by omega)
    (by by_cases hj : j = 2 <;> simp [hj])
    le_rfl (Nat.add_le_add_left hn L.scratch) (L.descriptor_lt_packed j) hu hc

/-- The first two complete rounds produce the existing mathematical light array. -/
theorem roundMemory_arrXY (L : Layout) (values : Fin 3 → ℕ → ℤ) (j : Fin 3)
    (mem : ℕ → ℕ) (hj : j ≠ 2) (hM : 0 < L.M)
    (hinj : Set.InjOn (values j) (↑(Finset.range (L.n j)) : Set ℕ))
    {i : ℕ} (hi : i < L.N)
    (hpad : mem (L.packed + 4 * i + (j.val + 1)) =
      encode (Cslib.Algorithms.ThreeSum.ChanHe.pad L.U + L.tag j)) :
    roundMemory L values j mem (L.packed + 4 * i + (j.val + 1)) =
      encode (Cslib.Algorithms.ThreeSum.ChanHe.arrXY
        ((Finset.range (L.n j)).image (values j)) L.M L.U i + L.tag j) := by
  have hn := L.n_le_total j
  simpa only [roundMemory, hj, ↓reduceIte, decide_false] using
    CountPlace.memory_arrXY mem (values j) (L.n j) L.M (L.heavy j) L.packed (j.val + 1)
      (L.tag j) L.U L.scratch L.hist (L.descriptor j) L.N hM (L.heavy_end_le_packed j)
      le_rfl (Nat.add_le_add_left hn L.scratch) (L.descriptor_lt_packed j) hinj
      (by omega) hpad

/-- The third complete round produces the existing duplicated, negated mathematical array. -/
theorem roundMemory_arrZ (L : Layout) (values : Fin 3 → ℕ → ℤ)
    (mem : ℕ → ℕ) (hM : 0 < L.M)
    (hinj : Set.InjOn (values 2) (↑(Finset.range (L.n 2)) : Set ℕ))
    {i : ℕ} (hi : i < L.N)
    (hpad : mem (L.packed + 4 * i + 3) =
      encode (-Cslib.Algorithms.ThreeSum.ChanHe.pad L.U + 4 * L.gap)) :
    roundMemory L values 2 mem (L.packed + 4 * i + 3) =
      encode (Cslib.Algorithms.ThreeSum.ChanHe.arrZ
        ((Finset.range (L.n 2)).image (values 2)) L.M L.U i + 4 * L.gap) := by
  have hn := L.n_le_total 2
  simpa +decide only [roundMemory, Layout.tag, Nat.reduceAdd, ↓reduceIte,
    decide_true, Fin.val_two, Nat.cast_mul, Nat.cast_ofNat] using
    CountPlace.memory_arrZ mem (values 2) (L.n 2) L.M (L.heavy 2) L.packed 3
      (4 * L.gap) L.U L.scratch L.hist (L.descriptor 2) L.N hM (L.heavy_end_le_packed 2)
      le_rfl (Nat.add_le_add_left hn L.scratch) (L.descriptor_lt_packed 2) hinj
      (by omega) hpad

/-- All four packed columns have exactly the existing node's required values. -/
theorem memory_cells (L : Layout) (values : Fin 3 → ℕ → ℤ) (mem : ℕ → ℕ)
    (hM : 0 < L.M) (hinj : ∀ j, Set.InjOn (values j) (↑(Finset.range (L.n j)) : Set ℕ))
    {i : ℕ} (hi : i < L.N) :
    memory L values mem (L.packed + 4 * i) = encode (10 * (L.gap : ℤ)) ∧
      memory L values mem (L.packed + 4 * i + 1) = encode
        (Cslib.Algorithms.ThreeSum.ChanHe.arrXY (node L values).S₁ L.M L.U i + L.gap) ∧
      memory L values mem (L.packed + 4 * i + 2) = encode
        (Cslib.Algorithms.ThreeSum.ChanHe.arrXY (node L values).S₂ L.M L.U i + 3 * L.gap) ∧
      memory L values mem (L.packed + 4 * i + 3) = encode
        (Cslib.Algorithms.ThreeSum.ChanHe.arrZ (node L values).S₃ L.M L.U i + 4 * L.gap) := by
  have hp (c : ℕ) (hc : c < 4) :
      paddingMemory L mem (L.packed + 4 * i + c) =
        Padding.pattern (120 * L.U + 80) (16 * L.U + 10)
          (40 * L.U + 26) (44 * L.U + 30) (4 * i + c) := by
    rw [Nat.add_assoc]
    exact paddingMemory_read L mem (by omega)
  obtain ⟨e₀, e₁, e₂, e₃⟩ := padding_values L
  have other (j : Fin 3) (μ : ℕ → ℕ) (c : ℕ) (hc : c < 4) (hne : c ≠ j.val + 1) :
      roundMemory L values j μ (L.packed + 4 * i + c) = μ (L.packed + 4 * i + c) := by
    simpa only [Nat.add_assoc] using roundMemory_other L values j μ
      (u := 4 * i + c) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change roundMemory L values 2 _ _ = _
    rw [← Nat.add_zero (L.packed + 4 * i),
      other 2 _ 0 (by decide) (by decide), other 1 _ 0 (by decide) (by decide),
      other 0 _ 0 (by decide) (by decide)]
    simpa [Padding.pattern, e₀] using hp 0 (by decide)
  · change roundMemory L values 2 _ _ = _
    rw [other 2 _ 1 (by decide) (by decide), other 1 _ 1 (by decide) (by decide)]
    simpa +decide [Layout.tag, node] using roundMemory_arrXY L values 0 (paddingMemory L mem)
      (by decide) hM (hinj 0) hi (by simpa [Layout.tag, Padding.pattern, e₁] using hp 1 (by decide))
  · change roundMemory L values 2 _ _ = _
    rw [other 2 _ 2 (by decide) (by decide)]
    simpa +decide [Layout.tag, node, Nat.cast_mul] using roundMemory_arrXY L values 1
      (roundMemory L values 0 (paddingMemory L mem)) (by decide) hM (hinj 1) hi (by
        change roundMemory L values 0 (paddingMemory L mem) (L.packed + 4 * i + 2) = _
        rw [other 0 _ 2 (by decide) (by decide)]
        simpa [Layout.tag, Nat.cast_mul, Padding.pattern, e₂] using hp 2 (by decide))
  · change roundMemory L values 2 _ _ = _
    apply roundMemory_arrZ L values _ hM (hinj 2) hi
    rw [other 1 _ 3 (by decide) (by decide), other 0 _ 3 (by decide) (by decide)]
    simpa [Padding.pattern, e₃] using hp 3 (by decide)

/-- Every one of the `4N` native output cells equals the existing mathematical `Node.oneArray`.
This includes column-zero sentinels, empty and heavy buckets, and the entire padded tail. -/
theorem memory_oneArray (L : Layout) (values : Fin 3 → ℕ → ℤ) (mem : ℕ → ℕ)
    (hM : 0 < L.M) (hinj : ∀ j, Set.InjOn (values j) (↑(Finset.range (L.n j)) : Set ℕ))
    {u : ℕ} (hu : u < 4 * L.N) :
    memory L values mem (L.packed + u) = encode ((node L values).oneArray L.U u) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := memory_cells L values mem hM hinj (i := u / 4) (by omega)
  have hgap : 3 * (((2 * L.U + 1 : ℕ) : ℤ)) + 1 = (L.gap : ℤ) := by
    dsimp only [Layout.gap]
    push_cast
    ring
  have hu_div : L.packed + u = L.packed + 4 * (u / 4) + u % 4 := by omega
  have hmod : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
  rw [hu_div]
  rcases hmod with h | h | h | h <;>
    simp only [Cslib.Algorithms.ThreeSum.ChanHe.Node.oneArray,
      Cslib.Algorithms.ThreeSum.oneArray, h, Nat.add_zero, ↓reduceIte, Nat.reduceEqDiff,
      h₀, h₁, h₂, h₃, hgap, node]

/-- Every count cell and every used heavy cell survives subsequent rounds. -/
theorem memory_heavy (L : Layout) (values : Fin 3 → ℕ → ℤ) (mem : ℕ → ℕ)
    (hM : 0 < L.M) (hN : 2 * L.M ≤ L.N) (j : Fin 3) :
    memory L values mem (L.descriptor j) = (Place.heavyList (values j) (L.n j) L.M (L.n j)).length ∧
      ∀ k (hk : k < (Place.heavyList (values j) (L.n j) L.M (L.n j)).length),
        memory L values mem (L.heavy j + k) =
          encode ((Place.heavyList (values j) (L.n j) L.M (L.n j))[k]) := by
  have hround (j : Fin 3) (μ : ℕ → ℕ) :
      roundMemory L values j μ (L.descriptor j) =
          (Place.heavyList (values j) (L.n j) L.M (L.n j)).length ∧
        ∀ k (hk : k < (Place.heavyList (values j) (L.n j) L.M (L.n j)).length),
          roundMemory L values j μ (L.heavy j + k) =
            encode ((Place.heavyList (values j) (L.n j) L.M (L.n j))[k]) :=
    ⟨CountPlace.memory_descriptor .., fun _ hk => CountPlace.memory_heavy _ _ _ _ _ _ _ _ _ _ _ _ _
      (L.heavy_end_le_packed j) (by wram_omega) hk⟩
  have hnext := L.next_descriptor
  have : L.heavy 0 = L.descriptor 0 + 1 ∧ L.heavy 1 = L.descriptor 1 + 1 := ⟨rfl, rfl⟩
  have hlen := Place.length_heavyList_le (values j) (L.n j) L.M (L.n j)
  unfold memory
  fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one] at hlen ⊢
  · refine ⟨?_, fun k hk => ?_⟩ <;> rw [roundMemory_before L values 2 _ hM hN (by omega),
      roundMemory_before L values 1 _ hM hN (by omega)]
    exacts [(hround 0 _).1, (hround 0 _).2 k hk]
  · refine ⟨?_, fun k hk => ?_⟩ <;> rw [roundMemory_before L values 2 _ hM hN (by omega)]
    exacts [(hround 1 _).1, (hround 1 _).2 k hk]
  · exact hround 2 _

/-- Each complete round preserves all memory outside the concrete allocation. -/
theorem roundMemory_outside (L : Layout) (values : Fin 3 → ℕ → ℤ) (j : Fin 3)
    (mem : ℕ → ℕ) (hM : 0 < L.M) (hN : 2 * L.M ≤ L.N)
    {a : ℕ} (ha : a < L.base ∨ L.endpoint ≤ a) : roundMemory L values j mem a = mem a := by
  have ho := L.heavy_end_le_packed j
  have hb := L.base_le_descriptor j
  have hd := L.descriptor_lt_packed j
  have hn := L.n_le_total j
  apply CountPlace.memory_outside _ _ _ _ _ _ _ _ _ _ _ _ L.N _ hM hN
    (by omega) (by split_ifs <;> omega)
  all_goals rcases ha with ha | ha <;> first | omega | wram_omega

/-- Inputs, caller memory before the allocation, and memory beyond its endpoint are preserved. -/
theorem memory_outside (L : Layout) (values : Fin 3 → ℕ → ℤ) (mem : ℕ → ℕ)
    (hM : 0 < L.M) (hN : 2 * L.M ≤ L.N) {a : ℕ} (ha : a < L.base ∨ L.endpoint ≤ a) :
    memory L values mem a = mem a := by
  rw [memory, roundMemory_outside L values 2 _ hM hN ha,
    roundMemory_outside L values 1 _ hM hN ha, roundMemory_outside L values 0 _ hM hN ha]
  have hp : L.packed + 4 * L.N ≤ L.endpoint := by wram_omega
  have hb : L.base ≤ L.packed := by wram_omega
  have hnot : ¬(L.packed ≤ a ∧ a < L.packed + 4 * L.N) := by rcases ha with ha | ha <;> omega
  simp only [paddingMemory, Padding.memory, hnot, ↓reduceIte]

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

end

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

open Cslib.WordRAM

/-- The immutable caller arguments survive every phase of the node program. -/
def Parameters (x y : Data 64) : Prop :=
  ∀ i, 46 ≤ i.val ∧ i.val ≤ 55 → y.regs i = x.regs i

/-- Runtime arguments, computed bases, encoded tags and constants retained by every round.
Register 61 is the sole setup scratch register in this range. -/
def Frame (x y : Data 64) : Prop :=
  ∀ i, 46 ≤ i.val → i ≠ temporary → y.regs i = x.regs i

/-- The computed runtime layout and encoded tag constants. -/
def Prepared (L : Layout) (y : Data 64) : Prop :=
  y.regs scratch = L.scratch ∧ y.regs histogram = L.hist ∧ y.regs packed = L.packed ∧
    y.regs gap = 2 * L.gap ∧ y.regs padding = 4 * L.U + 2 ∧
    y.regs one = 1 ∧ y.regs four = 4

/-- A caller frame transports the prepared address/tag interface. -/
theorem Prepared.of_frame {L : Layout} {x y : Data 64} (hx : Prepared L x) (hr : Frame x y) :
    Prepared L y := by
  obtain ⟨hk, hh, hp, hg, hpad, h1, h4⟩ := hx
  exact ⟨(hr scratch (by decide) (by decide)).trans hk,
    (hr histogram (by decide) (by decide)).trans hh,
    (hr packed (by decide) (by decide)).trans hp,
    (hr gap (by decide) (by decide)).trans hg,
    (hr padding (by decide) (by decide)).trans hpad,
    (hr one (by decide) (by decide)).trans h1, (hr four (by decide) (by decide)).trans h4⟩

/-- A caller frame transports the immutable input/size interface. -/
theorem Parameters.of_frame {x y z : Data 64} (hy : Parameters x y) (hr : Frame y z) :
    Parameters x z := by
  intro i hi
  have hne : i ≠ temporary := by intro h; subst i; norm_num [temporary] at hi
  exact (hr i hi.1 hne).trans (hy i hi)

/-- Exact native arguments for writing the four-column padding pattern. -/
def PaddingReady (L : Layout) (y : Data 64) : Prop :=
  y.regs pdst = L.packed ∧ y.regs plen = L.N ∧
    y.regs pad0 = 120 * L.U + 80 ∧ y.regs pad1 = 16 * L.U + 10 ∧
    y.regs pad2 = 40 * L.U + 26 ∧ y.regs pad3 = 44 * L.U + 30

/-- Compute the disjoint addresses from the supplied runtime lengths and fresh base. -/
theorem exec_layout {w : ℕ} (x : Data 64) (hfit : Fits w (layout x).budget) :
    ∃ y, ExecWithin w layoutCode x y 12 ∧ Parameters x y ∧ y.mem = x.mem ∧
      y.regs packed = (layout x).packed ∧ y.regs scratch = (layout x).scratch ∧
      y.regs histogram = (layout x).hist ∧ y.regs one = 1 ∧ y.regs four = 4 ∧
      y.regs temporary = 3 := by
  have hpres : ∀ i : Fin 64, 46 ≤ i.val ∧ i.val ≤ 55 → layoutCode.Preserves i :=
    by decide +kernel
  obtain ⟨hbd1, _, hbd3⟩ := (layout x).bounds
  dsimp only [layout, Layout.endpoint, Layout.hist, Layout.scratch, Layout.packed,
    Layout.total] at hfit hbd1 hbd3
  obtain ⟨y, he, hm, hp, hs, hh, h1, h4, h3⟩ :
      ∃ y, ExecWithin w layoutCode x y 12 ∧ y.mem = x.mem ∧
        y.regs packed = (layout x).packed ∧ y.regs scratch = (layout x).scratch ∧
        y.regs histogram = (layout x).hist ∧ y.regs one = 1 ∧ y.regs four = 4 ∧
        y.regs temporary = 3 := by
    refine WP.exists_execWithin ?_
    wram_exec * [layoutCode]
    refine ⟨by wram_simp, ?_, ?_, ?_, by wram_simp, by wram_simp, by wram_simp⟩ <;>
    · wram_simp [layout, Layout.packed, Layout.scratch, Layout.hist, Layout.total]
      omega
  exact ⟨y, he, fun i hi => he.regs_eq (hpres i hi), hm, hp, hs, hh, h1, h4, h3⟩

/-- Compute encoded tags and signed padding through native arithmetic in sixteen instructions.
The single envelope supplies every intermediate fit, including the third-column subtraction. -/
theorem exec_constants {w : ℕ} (L : Layout) (x : Data 64)
    (hfit : Fits w L.budget) (hU : x.regs magnitude = L.U) (hN : x.regs groups = L.N)
    (hk : x.regs scratch = L.scratch) (hh : x.regs histogram = L.hist)
    (hp : x.regs packed = L.packed) (h1 : x.regs one = 1) (h4 : x.regs four = 4)
    (h3 : x.regs temporary = 3) :
    ∃ y, ExecWithin w constantsCode x y 16 ∧ Parameters x y ∧ y.mem = x.mem ∧
      Prepared L y ∧ PaddingReady L y := by
  have hpres : ∀ i : Fin 64, 46 ≤ i.val ∧ i.val ≤ 55 → constantsCode.Preserves i :=
    by decide +kernel
  have hbd2 := L.bounds.2.1
  obtain ⟨y, he, hm, hprep, hpad⟩ :
      ∃ y, ExecWithin w constantsCode x y 16 ∧ y.mem = x.mem ∧
        Prepared L y ∧ PaddingReady L y := by
    refine WP.exists_execWithin ?_
    wram_exec * [constantsCode, hU, hN, hp, h1, h4, h3]
    refine ⟨by wram_simp,
      ⟨by wram_simp [hk], by wram_simp [hh], by wram_simp [hp],
        by wram_simp [Layout.gap]; omega, by wram_simp; omega,
        by wram_simp [h1], by wram_simp [h4]⟩,
      ⟨by wram_simp, by wram_simp, by wram_simp; omega, by wram_simp; omega,
        by wram_simp; omega, by wram_simp; omega⟩⟩
  exact ⟨y, he, fun i hi => he.regs_eq (hpres i hi), hm, hprep, hpad⟩

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

end

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

open Cslib.WordRAM

/-- All setup and padding are real instructions, starting from arbitrary old output memory. -/
theorem exec_initialize {w : ℕ} (x : Data 64) (hfit : Fits w (layout x).budget) :
    ∃ y, ExecWithin w initializeCode x y (12 * (layout x).N + 33) ∧ Parameters x y ∧
      Prepared (layout x) y ∧ y.mem = paddingMemory (layout x) x.mem := by
  set L := layout x
  obtain ⟨a, ha, har, ham, hap, hak, hah, ha1, ha4, ha3⟩ := exec_layout x hfit
  obtain ⟨b, hb, hbr, hbm, hready, hbd, hbn, hbp₀, hbp₁, hbp₂, hbp₃⟩ :=
    exec_constants L a hfit (har magnitude (by decide)) (har groups (by decide))
      hak hah hap ha1 ha4 ha3
  have hargs : Parameters x b := fun i hi => (hbr i hi).trans (har i hi)
  have hpend : Fits w ((b.comap paddingRegisters).regs Padding.dst +
      4 * (b.comap paddingRegisters).regs Padding.len) := by
    change Fits w (b.regs pdst + 4 * b.regs plen)
    have hb1 := L.bounds.1
    dsimp only [Layout.endpoint, Layout.hist, Layout.scratch] at hb1
    fits [hbd, hbn, hb1]
  obtain ⟨y, hy, ⟨hcm, _⟩, hregs⟩ := ExecWithin.rename_post (f := paddingRegisters)
    (fun _ _ he => Fin.ext (congrArg (fun k : Fin 64 => k.val) he))
    (Padding.exec (b.comap paddingRegisters) (by fits [L.bounds.2.2]) hpend)
  have hframe : Frame b y := fun i _ _ => hregs i fun j he => by
    have := congrArg Fin.val he
    dsimp only [paddingRegisters] at this
    omega
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by
    change 12 + (16 + (12 * b.regs plen + 5)) ≤ _
    omega), hargs.of_frame hframe, hready.of_frame hframe, ?_⟩
  simp only [Data.comap_mem, hbm, ham] at hcm
  rw [hcm]
  change Padding.memory x.mem (b.regs pdst) (b.regs pad0) (b.regs pad1) (b.regs pad2)
    (b.regs pad3) (b.regs plen) = _
  rw [hbd, hbn, hbp₀, hbp₁, hbp₂, hbp₃]
  rfl

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

end

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

open Cslib.WordRAM

/-- Exact runtime parameters delivered to one complete counting/placement call. -/
structure CallArgs (L : Layout) (s : Fin 3 → ℕ) (j : Fin 3) (x : Data 64) : Prop where
  /-- Actual input length. -/
  len : x.regs CountPlace.len = L.n j
  /-- Actual signed input base. -/
  src : x.regs CountPlace.src = s j
  /-- Computed residue workspace. -/
  scratch : x.regs CountPlace.scratch = L.scratch
  /-- Computed histogram workspace. -/
  hist : x.regs CountPlace.hist = L.hist
  /-- Computed compact heavy data base. -/
  heavy : x.regs CountPlace.heavy = L.heavy j
  /-- Computed packed array base. -/
  packed : x.regs CountPlace.packed = L.packed
  /-- Actual positive modulus. -/
  modulus : x.regs CountPlace.modulus = L.M
  /-- Exact encoded positive tag. -/
  tag : x.regs CountPlace.tag = 2 * L.tag j
  /-- Packed column. -/
  column : x.regs CountPlace.column = j.val + 1
  /-- Duplicate-store offset. -/
  distance : x.regs CountPlace.distance = if j = 2 then 4 * L.M else 0
  /-- Sign multiplier flag. -/
  negative : x.regs CountPlace.negative = if j = 2 then 1 else 0
  /-- Computed descriptor/count cell. -/
  descriptor : x.regs CountPlace.descriptor = L.descriptor j

/-- Runtime argument delivery keeps all persistent caller registers. -/
theorem prepare_preserves (j : Fin 3) (i : Fin 64) (hi : 46 ≤ i.val) (hne : i ≠ temporary) :
    (prepare j).Preserves i := by
  have h : ∀ (j : Fin 3) (i : Fin 64), 46 ≤ i.val → i ≠ temporary → (prepare j).Preserves i :=
    by decide +kernel
  exact h j i hi hne

/-- Every complete native round retains the caller arguments and prepared layout/constants. -/
theorem round_preserves (j : Fin 3) (i : Fin 64) (hi : 46 ≤ i.val) (hne : i ≠ temporary) :
    (round j).Preserves i := by
  change (prepare j).Preserves i ∧ CountPlace.program.Preserves i
  exact ⟨prepare_preserves j i hi hne, CountPlace.preserves i (by omega)
    (by intro he; subst i; norm_num [CountCall.modulus] at hi)
    (by intro he; subst i; norm_num [CountCall.result] at hi)⟩

/-- All count/place arguments are computed from actual retained caller values in at most
twenty instructions. In particular no output pointer or encoded tag is supplied for free. -/
theorem exec_prepare {w : ℕ} (x y : Data 64) (j : Fin 3)
    (hparams : Parameters x y) (hready : Prepared (layout x) y)
    (hfit : Fits w (layout x).budget) (hN : 2 * (layout x).M ≤ (layout x).N) :
    ∃ q, ExecWithin w (prepare j) y q 20 ∧
      CallArgs (layout x) (fun j => x.regs (source j)) j q ∧ q.mem = y.mem := by
  obtain ⟨hk, hh, hp, hg, _, h1, h4⟩ := hready
  have hl (k : Fin 3) : y.regs (length k) = (layout x).n k :=
    hparams _ (by dsimp only [length]; omega)
  have hs (k : Fin 3) : y.regs (source k) = x.regs (source k) :=
    hparams _ (by dsimp only [source]; omega)
  have hb : y.regs base = (layout x).base := hparams _ (by decide)
  have hm : y.regs modulus = (layout x).M := hparams _ (by decide)
  obtain ⟨hbd1, hbd2, hbd3⟩ := (layout x).bounds
  dsimp only [layout, Layout.endpoint, Layout.hist, Layout.scratch, Layout.packed,
    Layout.total, Layout.gap] at hfit hbd1 hbd2 hbd3 hg hN hl hb hm
  fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one]
  all_goals
    unfold prepare descriptorCode tagCode distanceCode
    simp +decide only [↓reduceIte]
    wram_exec (disch := first | fits | omega) [hk, hh, hp, hg, h1, h4, hl, hs, hb, hm]
    refine ⟨?_, by wram_simp⟩
    constructor <;> wram_simp [Layout.heavy, Layout.descriptor, Layout.tag, Layout.gap, layout] <;>
      simp +decide <;> omega

/-- A complete native round, with all actual counting calls discharged and all pointer,
tag, duplicate-store and count-descriptor work charged. -/
theorem exec_round {w : ℕ} (x y : Data 64) (values : Fin 3 → ℕ → ℤ) (j : Fin 3)
    (hparams : Parameters x y) (hready : Prepared (layout x) y)
    (hfit : Fits (w + 2) (layout x).budget)
    (hM : 0 < (layout x).M) (hN : 2 * (layout x).M ≤ (layout x).N)
    (hmod : GenericRAM.Signed.Fits w ((layout x).M : ℤ))
    (hsrc : x.regs (source j) + (layout x).n j ≤ (layout x).base)
    (hbdd : ∀ i < (layout x).n j, (values j i).natAbs ≤ (layout x).U)
    (hsigned : ∀ i < (layout x).n j, GenericRAM.Signed.Fits w (values j i))
    (hinput : ∀ i < (layout x).n j, y.mem (x.regs (source j) + i) =
      Signed.encode (values j i))
    (hinj : Set.InjOn (values j) (↑(Finset.range ((layout x).n j)) : Set ℕ)) :
    ∃ z, ExecWithin (w + 2) (round j) y z (66 * (layout x).n j + 5 * (layout x).M + 65) ∧
      z.mem = roundMemory (layout x) values j y.mem ∧ Frame y z ∧
      Parameters x z ∧ Prepared (layout x) z := by
  let L := layout x
  have hsrc' : x.regs (source j) + L.n j ≤ L.base := hsrc
  obtain ⟨q, hp, hq, hqm⟩ := exec_prepare x y j hparams hready hfit hN
  have hf : Fits (w + 2) (CountPlace.budget q L.M L.N L.U (L.tag j)) := by
    rw [CountPlace.budget, hq.src, hq.scratch, hq.hist, hq.heavy, hq.packed, hq.len]
    exact hfit.of_le (L.count_budget_le j _ _ (by omega) (L.tag_bounds j).2)
  have hn := L.n_le_total j
  obtain ⟨z, hz, hzm, _⟩ := CountPlace.exec q (values j) (decide (j = 2)) hM hmod
    hq.modulus hN (L.tag_bounds j).1 hq.tag
    (by by_cases hj : j = 2 <;> simpa [hj] using hq.negative)
    (by rw [hq.column]; omega) (by rw [hq.distance]; split_ifs <;> omega)
    (by simpa only [hq.len] using hbdd) (by simpa only [hq.len] using hsigned) hf
    (by
      rw [hq.src, hq.len, hq.heavy]
      have hd : (layout x).base ≤ (layout x).descriptor j := L.base_le_descriptor j
      dsimp only [Layout.heavy]
      omega)
    (by rw [hq.heavy, hq.len, hq.packed]; exact L.heavy_end_le_packed j)
    (by rw [hq.packed, hq.scratch]; rfl)
    (by rw [hq.scratch, hq.len, hq.hist]; exact Nat.add_le_add_left hn _)
    (by simpa only [hq.len, hq.src, hqm] using hinput)
    (by simpa only [hq.len] using hinj)
  have he : ExecWithin (w + 2) (round j) y z (66 * L.n j + 5 * L.M + 65) := by
    have hz' : ExecWithin (w + 2) CountPlace.program q z (66 * L.n j + 5 * L.M + 45) :=
      by simpa only [hq.len] using hz
    exact (hp.seq hz').mono (by omega)
  have hframe : Frame y z := fun i hi hne => ExecWithin.regs_eq he (round_preserves j i hi hne)
  refine ⟨z, he, ?_, hframe, hparams.of_frame hframe, hready.of_frame hframe⟩
  rw [hzm, hqm, hq.len, hq.heavy, hq.packed, hq.column, hq.distance,
    hq.scratch, hq.hist, hq.descriptor]
  rfl

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

end

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- Complete node work, with only actual supplied array contents and one explicit polynomial
width envelope as premises. The instruction bound excludes the final halt. -/
theorem exec {w : ℕ} (x : Data 64) (values : Fin 3 → ℕ → ℤ)
    (hM : 0 < (layout x).M) (hN : 2 * (layout x).M ≤ (layout x).N)
    (hwidth : GenericRAM.Signed.Fits w ((layout x).budget : ℤ))
    (hsrc : ∀ j, x.regs (source j) + (layout x).n j ≤ (layout x).base)
    (hbdd : ∀ j i, i < (layout x).n j → (values j i).natAbs ≤ (layout x).U)
    (hinput : ∀ j i, i < (layout x).n j →
      x.mem (x.regs (source j) + i) = encode (values j i))
    (hinj : ∀ j, Set.InjOn (values j) (↑(Finset.range ((layout x).n j)) : Set ℕ)) :
    ∃ y, ExecWithin (w + 2) program x y
        (66 * (layout x).total + 15 * (layout x).M + 12 * (layout x).N + 228) ∧
      y.mem = memory (layout x) values x.mem ∧ Parameters x y := by
  let L := layout x
  have hfit : Fits (w + 2) L.budget := unsigned_fits_of_signed hwidth
  have hmod : GenericRAM.Signed.Fits w (L.M : ℤ) := hwidth.of_natAbs_le
    (by simpa only [Int.natAbs_natCast] using
      (show L.M ≤ L.budget by have := L.bounds.2.2; omega))
  have hu : L.U ≤ L.budget := by have := L.bounds.2.2; omega
  have hsigned (j : Fin 3) (i : ℕ) (hi : i < L.n j) :
      GenericRAM.Signed.Fits w (values j i) :=
    hwidth.of_natAbs_le ((hbdd j i hi).trans hu)
  let R (y : Data 64) : Prop := Parameters x y ∧ Prepared L y ∧
    ∀ a < L.base, y.mem a = x.mem a
  obtain ⟨a, ha, hap, har, ham⟩ := exec_initialize x hfit
  have hRa : R a := by
    refine ⟨hap, har, fun b hb => ?_⟩
    have hnot : ¬(L.packed ≤ b ∧ b < L.packed + 4 * L.N) := by dsimp only [Layout.packed]; omega
    rw [ham]
    change paddingMemory L x.mem b = x.mem b
    simp only [paddingMemory, Padding.memory, hnot, ↓reduceIte]
  have hcall (j : Fin 3) (y : Data 64) (hy : R y) :
      ∃ z, ExecWithin (w + 2) (round j) y z (66 * L.n j + 5 * L.M + 65) ∧
        R z ∧ z.mem = roundMemory L values j y.mem := by
    obtain ⟨hp, hr, hm⟩ := hy
    obtain ⟨z, hz, hzm, _, hzp, hzr⟩ := exec_round x y values j hp hr hfit hM hN hmod
      (hsrc j) (hbdd j) (hsigned j)
      (fun i hi =>
        (hm _ (lt_of_lt_of_le (Nat.add_lt_add_left hi _) (hsrc j))).trans (hinput j i hi))
      (hinj j)
    refine ⟨z, hz, ⟨hzp, hzr, fun b hb => ?_⟩, hzm⟩
    rw [hzm, roundMemory_before L values j y.mem hM hN
      (lt_of_lt_of_le hb (L.base_le_descriptor j)), hm b hb]
  obtain ⟨b, hb, hRb, hbm⟩ := hcall 0 a hRa
  obtain ⟨c, hc, hRc, hcm⟩ := hcall 1 b hRb
  obtain ⟨d, hd, hRd, hdm⟩ := hcall 2 c hRc
  refine ⟨d, (ha.seq (hb.seq (hc.seq hd))).mono (by dsimp only [L, Layout.total]; omega),
    ?_, hRd.1⟩
  rw [hdm, hcm, hbm, ham]; rfl

/-- The complete charged bound is uniformly linear in input lengths, modulus and output length. -/
theorem time_le_linear (L : Layout) :
    66 * L.total + 15 * L.M + 12 * L.N + 228 ≤ 256 * (L.total + L.M + L.N + 1) := by
  omega

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

end

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- Exact semantic readback from the concrete native allocation. -/
structure Output (L : Layout) (values : Fin 3 → ℕ → ℤ) (before after : ℕ → ℕ) : Prop where
  /-- Each compact list enumerates precisely the existing heavy set, without duplicates. -/
  heavy : ∀ j, ∃ zs : List ℤ, zs.Nodup ∧
    zs.toFinset = Cslib.Algorithms.ThreeSum.ChanHe.heavy
      ((Finset.range (L.n j)).image (values j)) L.M ∧
    after (L.descriptor j) = zs.length ∧
    ∀ k (hk : k < zs.length), after (L.heavy j + k) = encode zs[k]
  /-- Every packed cell equals the existing mathematical node array. -/
  packed : ∀ u < 4 * L.N, after (L.packed + u) = encode ((node L values).oneArray L.U u)
  /-- All memory outside the fresh allocation retains its old contents. -/
  frame : ∀ a, a < L.base ∨ L.endpoint ≤ a → after a = before a

/-- Exact readback of the fully composed memory theorem. -/
theorem memory_output (L : Layout) (values : Fin 3 → ℕ → ℤ) (mem : ℕ → ℕ)
    (hM : 0 < L.M) (hN : 2 * L.M ≤ L.N)
    (hinj : ∀ j, Set.InjOn (values j) (↑(Finset.range (L.n j)) : Set ℕ)) :
    Output L values mem (memory L values mem) := by
  refine ⟨?_, fun _ hu => memory_oneArray L values mem hM hinj hu,
    fun _ ha => memory_outside L values mem hM hN ha⟩
  intro j
  obtain ⟨hc, hd⟩ := memory_heavy L values mem hM hN j
  exact ⟨Place.heavyList (values j) (L.n j) L.M (L.n j),
    Place.heavyList_nodup _ _ _ (hinj j), Place.heavyList_toFinset _ _ hM (hinj j), hc, hd⟩

/-- The native descriptor is the cardinality of the existing heavy set. -/
theorem Output.heavy_card {L : Layout} {values : Fin 3 → ℕ → ℤ}
    {before after : ℕ → ℕ} (h : Output L values before after) (j : Fin 3) :
    after (L.descriptor j) = (Cslib.Algorithms.ThreeSum.ChanHe.heavy
      ((Finset.range (L.n j)).image (values j)) L.M).card := by
  obtain ⟨zs, hnd, hs, hc, _⟩ := h.heavy j
  rw [hc, ← hs]
  exact (List.toFinset_card_of_nodup hnd).symm

/-- The complete fixed native program constructs all three exact heavy outputs and the exact
packed node array, charging setup, clearing, padding, signed tags, every address and count store,
and every actual residue/histogram call. Initial output and scratch contents are arbitrary. -/
theorem exec_spec {w : ℕ} (x : Data 64) (values : Fin 3 → ℕ → ℤ)
    (hM : 0 < (layout x).M) (hN : 2 * (layout x).M ≤ (layout x).N)
    (hwidth : GenericRAM.Signed.Fits w ((layout x).budget : ℤ))
    (hsrc : ∀ j, x.regs (source j) + (layout x).n j ≤ (layout x).base)
    (hbdd : ∀ j i, i < (layout x).n j → (values j i).natAbs ≤ (layout x).U)
    (hinput : ∀ j i, i < (layout x).n j →
      x.mem (x.regs (source j) + i) = encode (values j i))
    (hinj : ∀ j, Set.InjOn (values j) (↑(Finset.range ((layout x).n j)) : Set ℕ)) :
    ∃ y, ExecWithin (w + 2) program x y
        (256 * ((layout x).total + (layout x).M + (layout x).N + 1)) ∧
      Output (layout x) values x.mem y.mem ∧ Parameters x y := by
  obtain ⟨y, hy, hm, hp⟩ := exec x values hM hN hwidth hsrc hbdd hinput hinj
  refine ⟨y, hy.mono (time_le_linear _), ?_, hp⟩
  rw [hm]
  exact memory_output _ _ _ hM hN hinj

/-- The supplied magnitude bound transfers to the existing finite-set notion. -/
theorem bdd_image (L : Layout) (values : Fin 3 → ℕ → ℤ)
    (hbdd : ∀ j i, i < L.n j → (values j i).natAbs ≤ L.U) (j : Fin 3) :
    Cslib.Algorithms.ThreeSum.Bdd L.U ((Finset.range (L.n j)).image (values j)) := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  have h := hbdd j i (Finset.mem_range.mp hi)
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

/-- The existing mathematical output bound applies to every native packed value. -/
theorem abs_oneArray_le (L : Layout) (values : Fin 3 → ℕ → ℤ)
    (hbdd : ∀ j i, i < L.n j → (values j i).natAbs ≤ L.U) (u : ℕ) :
    |(node L values).oneArray L.U u| ≤ 60 * (L.U : ℤ) + 40 :=
  Cslib.Algorithms.ThreeSum.ChanHe.Node.abs_oneArray_le
    (bdd_image L values hbdd 0) (bdd_image L values hbdd 1) (bdd_image L values hbdd 2) u

/-- Exact readback at the full preprocessing's common length, with no extra padding assumption. -/
theorem Output.packed_square {L : Layout} {values : Fin 3 → ℕ → ℤ}
    {before after : ℕ → ℕ} (h : Output L values before after)
    {m : ℕ} (hN : L.N = 2 * m ^ 2) {u : ℕ} (hu : u < 8 * m ^ 2) :
    after (L.packed + u) = encode ((node L values).oneArray L.U u) :=
  h.packed u (by rw [hN]; omega)

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.NodePacking
