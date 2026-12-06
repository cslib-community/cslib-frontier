/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
public import CslibFrontier.Computability.WordRAM.Realization.Loop
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Linarith

/-!
# Fixed-Page Bit-Packed Slab Pool on Word-RAM

This module implements a multi-class paged slab pool (`PagedSlabPool`) backed by bit-packed
Word-RAM arrays (`freeNext`, `clsCount`, `clsPage`, `owner`, `arena`) and a bump-plus-freelist
page allocator (`PoolInv`), supporting O(1) page-quota check, owner lookup, cell read/write,
slab allocation, and O(`sc`) swap-remove compaction with automatic empty tail-page reclamation.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabEntry`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.classPages`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.swapRemove`: pure slab entries,
  page-count arithmetic, and list swap-removal.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolConfig`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.GeomValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolRep`: layout configuration,
  environment bounds, class geometry validity, and representation invariant.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.hasPageQuotaProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.readOwnerProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.readCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.writeCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.allocSlabProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.swapRemoveSlabProg`: `Memory.Prog`
  operations with defensive bounds guards.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_hasPageQuotaProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_readOwnerProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_readCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_writeCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_allocSlabProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_swapRemoveSlabProg`: framed
  correctness-and-cost specifications.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_hasPageQuotaProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_readOwnerProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_readCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_writeCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_allocSlabProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_swapRemoveSlabProg`: uniform
  parameter-free `Realizes .exact` certificates with zero local work.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Finset

/-! ## Section 1: Pure Slab Entries, Page Counts, and Swap-Remove -/

/-- Logical contents of a single allocated slab: owner identifier and `sc`-length cell list. -/
structure SlabEntry where
  /-- Owner handle stored alongside the slab. -/
  owner : ℕ
  /-- Cell payload values stored in the slab. -/
  cells : List ℕ
  deriving DecidableEq, Repr

/-- Pure update setting cell `j` of slab entry `e` to `v`. -/
@[expose] def SlabEntry.setCell (e : SlabEntry) (j v : ℕ) : SlabEntry :=
  ⟨e.owner, e.cells.set j v⟩

/-- Number of pages occupied by `cnt` slabs when each page holds `spp` slabs. -/
@[expose] def classPages (cnt spp : ℕ) : ℕ :=
  if cnt = 0 then 0 else (cnt - 1) / spp + 1

/-- Remove element `k` from `xs` in O(1) slots by moving the last element into slot `k`. -/
@[expose] def swapRemove {α : Type} (xs : List α) (k : ℕ) : List α :=
  if h : k + 1 < xs.length then
    (xs.set k (xs[xs.length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos))).dropLast
  else xs.dropLast

theorem classPages_zero (spp : ℕ) : classPages 0 spp = 0 := rfl

private theorem div_pred_of_mod_eq_zero {cnt spp : ℕ} (hspp : 0 < spp) (h0 : cnt ≠ 0)
    (hm : cnt % spp = 0) : (cnt - 1) / spp = cnt / spp - 1 := by
  have hq : cnt = spp * (cnt / spp) := by
    have hmod := Nat.div_add_mod cnt spp
    omega
  have hpos : 0 < cnt / spp := by
    rcases Nat.eq_zero_or_pos (cnt / spp) with hd | hd
    · rw [hd, Nat.mul_zero] at hq
      exact absurd hq h0
    · exact hd
  have hsub : cnt - 1 = spp * (cnt / spp - 1) + (spp - 1) := by
    calc cnt - 1 = spp * (cnt / spp) - 1 := congrArg (· - 1) hq
      _ = spp * (cnt / spp - 1 + 1) - 1 := by rw [Nat.sub_add_cancel hpos]
      _ = spp * (cnt / spp - 1) + spp - 1 := by rw [Nat.mul_add, Nat.mul_one]
      _ = spp * (cnt / spp - 1) + (spp - 1) := by omega
  rw [hsub, Nat.mul_add_div hspp, Nat.div_eq_of_lt (Nat.sub_lt hspp Nat.one_pos), Nat.add_zero]

theorem classPages_succ {cnt spp : ℕ} (hspp : 0 < spp) :
    classPages (cnt + 1) spp =
      if cnt % spp = 0 then classPages cnt spp + 1 else classPages cnt spp := by
  by_cases h0 : cnt = 0
  · subst h0
    simp [classPages]
  · simp only [classPages, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, ite_eq_right h0]
    have hdiv_pred : (cnt - 1) / spp = if cnt % spp = 0 then cnt / spp - 1 else cnt / spp := by
      split_ifs with hm
      · exact div_pred_of_mod_eq_zero hspp h0 hm
      · have hmod := Nat.div_add_mod cnt spp
        have hm_pos : 0 < cnt % spp := Nat.pos_of_ne_zero hm
        have hsub : cnt - 1 = spp * (cnt / spp) + (cnt % spp - 1) := by omega
        rw [hsub, Nat.mul_add_div hspp,
          Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.mod_lt cnt hspp)),
          Nat.add_zero]
    rw [hdiv_pred]
    split_ifs with hm
    · have hpos : 0 < cnt / spp := by
        rcases Nat.eq_zero_or_pos (cnt / spp) with hd | hd
        · have hdm := Nat.div_add_mod cnt spp
          rw [hd, hm, Nat.mul_zero, Nat.zero_add] at hdm
          exact absurd hdm.symm h0
        · exact hd
      omega
    · rfl

theorem classPages_pred {cnt spp : ℕ} (hspp : 0 < spp) (hcnt : 0 < cnt) :
    classPages cnt spp =
      if (cnt - 1) % spp = 0 then classPages (cnt - 1) spp + 1
      else classPages (cnt - 1) spp := by
  have h := classPages_succ (cnt := cnt - 1) hspp
  rwa [Nat.sub_add_cancel hcnt] at h

theorem swapRemove_length {α : Type} {xs : List α} {k : ℕ} :
    (swapRemove xs k).length = xs.length - 1 := by
  dsimp only [swapRemove]
  split_ifs with h <;> simp only [List.length_dropLast, List.length_set]

theorem swapRemove_getElem_self {α : Type} {xs : List α} {k : ℕ}
    (h : k + 1 < xs.length) (hi : k < (swapRemove xs k).length) :
    (swapRemove xs k)[k] = xs[xs.length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos) := by
  revert hi
  dsimp only [swapRemove]
  rw [dite_eq_left h]
  intro hi
  rw [List.getElem_dropLast hi, List.getElem_set_self (by
    rw [List.length_dropLast, List.length_set] at hi
    rw [List.length_set]
    omega)]

theorem swapRemove_getElem_ne {α : Type} {xs : List α} {k i : ℕ}
    (hi : i < (swapRemove xs k).length) (hne : i ≠ k) :
    (swapRemove xs k)[i] = xs[i]'(hi.trans_le (swapRemove_length.trans_le (Nat.sub_le _ _))) := by
  revert hi
  dsimp only [swapRemove]
  split_ifs with h
  · intro hi
    rw [List.getElem_dropLast hi, List.getElem_set_ne (Ne.symm hne)]
  · intro hi
    exact List.getElem_dropLast hi

/-! ## Section 2: Slab Pool Configuration, Environment, and Representation -/

/-- Memory layout and dimensions for a multi-class paged slab pool. -/
structure SlabPoolConfig where
  /-- Base address of the slab pool in Word-RAM memory. -/
  base : ℕ
  /-- Machine word width in bits. -/
  w : ℕ
  /-- Bit-width of page indices, 1-based pointers, and slab counts. -/
  ptrBits : ℕ
  /-- Bit-width of per-slab owner fields. -/
  ownerBits : ℕ
  /-- Bit-width of arena cells. -/
  cellBits : ℕ
  /-- Number of slab size classes. -/
  numClasses : ℕ
  /-- Maximum number of simultaneously active pages. -/
  maxPages : ℕ
  /-- Total number of `cellBits`-bit cells per page. -/
  pageCells : ℕ
  /-- Maximum slabs per page across all size classes. -/
  maxSlabsPerPage : ℕ
  /-- Word offset of the free-page list head pointer. -/
  freeHeadOff : ℕ
  /-- Word offset of the page bump allocator pointer. -/
  bumpOff : ℕ
  /-- Word offset of the packed free-page successor array (`maxPages` entries). -/
  freeNextOff : ℕ
  /-- Word offset of the packed per-class slab count array (`numClasses` entries). -/
  clsCountOff : ℕ
  /-- Word offset of the packed class-to-page table (`numClasses * maxPages` entries). -/
  clsPageOff : ℕ
  /-- Word offset of the packed per-slab owner array (`maxPages * maxSlabsPerPage` entries). -/
  ownerOff : ℕ
  /-- Word offset of the packed cell arena (`maxPages * pageCells` entries). -/
  arenaOff : ℕ
  deriving DecidableEq, Repr

/-- Explicit 16-word encoding of `SlabPoolConfig`. -/
word_enc_structure slabPoolConfigWords : SlabPoolConfig where
  base : wordWords,
  w : wordWords,
  ptrBits : wordWords,
  ownerBits : wordWords,
  cellBits : wordWords,
  numClasses : wordWords,
  maxPages : wordWords,
  pageCells : wordWords,
  maxSlabsPerPage : wordWords,
  freeHeadOff : wordWords,
  bumpOff : wordWords,
  freeNextOff : wordWords,
  clsCountOff : wordWords,
  clsPageOff : wordWords,
  ownerOff : wordWords,
  arenaOff : wordWords

local macro "slabCfgVec%" : term =>
  `((⟨fun c : SlabPoolConfig => ![c.base, c.w, c.ptrBits, c.ownerBits, c.cellBits, c.numClasses,
      c.maxPages, c.pageCells, c.maxSlabsPerPage, c.freeHeadOff, c.bumpOff, c.freeNextOff,
      c.clsCountOff, c.clsPageOff, c.ownerOff, c.arenaOff], fun c₁ c₂ h => by
      cases c₁
      cases c₂
      simp only [SlabPoolConfig.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using congrFun h 0
      · simpa using congrFun h 1
      · simpa using congrFun h 2
      · simpa using congrFun h 3
      · simpa using congrFun h 4
      · simpa using congrFun h 5
      · simpa using congrFun h 6
      · simpa using congrFun h 7
      · simpa using congrFun h 8
      · simpa using congrFun h 9
      · simpa using congrFun h 10
      · simpa using congrFun h 11
      · simpa using congrFun h 12
      · simpa using congrFun h 13
      · simpa using congrFun h 14
      · simpa using congrFun h 15⟩ : SlabPoolConfig ↪ (Fin 16 → ℕ)))

/-- Arguments for slab owner lookup (`readOwnerProg`). -/
structure SlabSlotArgs where
  /-- Pool configuration. -/
  cfg : SlabPoolConfig
  /-- Size class index. -/
  cl : ℕ
  /-- Slabs per page for class `cl`. -/
  spp : ℕ
  /-- Slab index within class `cl`. -/
  k : ℕ
  deriving DecidableEq, Repr

/-- Explicit 19-word encoding of `SlabSlotArgs`. -/
word_enc_structure slabSlotArgsWords : SlabSlotArgs where
  cfg : slabCfgVec%,
  cl : wordWords,
  spp : wordWords,
  k : wordWords

/-- Arguments for reading a cell inside a slab (`readCellProg`). -/
structure SlabCellArgs where
  /-- Pool configuration. -/
  cfg : SlabPoolConfig
  /-- Size class index. -/
  cl : ℕ
  /-- Slabs per page for class `cl`. -/
  spp : ℕ
  /-- Cells per slab for class `cl`. -/
  sc : ℕ
  /-- Slab index within class `cl`. -/
  k : ℕ
  /-- Cell index within slab `k`. -/
  j : ℕ
  deriving DecidableEq, Repr

/-- Explicit 21-word encoding of `SlabCellArgs`. -/
word_enc_structure slabCellArgsWords : SlabCellArgs where
  cfg : slabCfgVec%,
  cl : wordWords,
  spp : wordWords,
  sc : wordWords,
  k : wordWords,
  j : wordWords

/-- Arguments for writing a cell inside a slab (`writeCellProg`). -/
structure SlabWriteArgs where
  /-- Pool configuration. -/
  cfg : SlabPoolConfig
  /-- Size class index. -/
  cl : ℕ
  /-- Slabs per page for class `cl`. -/
  spp : ℕ
  /-- Cells per slab for class `cl`. -/
  sc : ℕ
  /-- Slab index within class `cl`. -/
  k : ℕ
  /-- Cell index within slab `k`. -/
  j : ℕ
  /-- Value to write (`< 2 ^ cfg.cellBits`). -/
  v : ℕ
  deriving DecidableEq, Repr

/-- Explicit 22-word encoding of `SlabWriteArgs`. -/
word_enc_structure slabWriteArgsWords : SlabWriteArgs where
  cfg : slabCfgVec%,
  cl : wordWords,
  spp : wordWords,
  sc : wordWords,
  k : wordWords,
  j : wordWords,
  v : wordWords

/-- Arguments for allocating a slab (`allocSlabProg`). -/
structure SlabAllocArgs where
  /-- Pool configuration. -/
  cfg : SlabPoolConfig
  /-- Size class index. -/
  cl : ℕ
  /-- Slabs per page for class `cl`. -/
  spp : ℕ
  /-- Owner handle to record in the newly allocated slab. -/
  owner : ℕ
  deriving DecidableEq, Repr

/-- Explicit 19-word encoding of `SlabAllocArgs`. -/
word_enc_structure slabAllocArgsWords : SlabAllocArgs where
  cfg : slabCfgVec%,
  cl : wordWords,
  spp : wordWords,
  owner : wordWords

/-- Arguments for swap-removing a slab (`swapRemoveSlabProg`). -/
structure SlabRemoveArgs where
  /-- Pool configuration. -/
  cfg : SlabPoolConfig
  /-- Size class index. -/
  cl : ℕ
  /-- Slabs per page for class `cl`. -/
  spp : ℕ
  /-- Cells per slab for class `cl`. -/
  sc : ℕ
  /-- Slab index within class `cl` to remove. -/
  k : ℕ
  deriving DecidableEq, Repr

/-- Explicit 20-word encoding of `SlabRemoveArgs`. -/
word_enc_structure slabRemoveArgsWords : SlabRemoveArgs where
  cfg : slabCfgVec%,
  cl : wordWords,
  spp : wordWords,
  sc : wordWords,
  k : wordWords

/-- Half-open word interval `[lo, hi)` for each of the 7 arrays/scalars of `SlabPoolConfig`. -/
@[expose] def SlabPoolConfig.region (c : SlabPoolConfig) (i : Fin 7) : ℕ × ℕ :=
  let p := match i with
    | 0 => (c.freeHeadOff, 1)
    | 1 => (c.bumpOff, 1)
    | 2 => (c.freeNextOff, packedWords c.maxPages c.ptrBits c.w)
    | 3 => (c.clsCountOff, packedWords c.numClasses c.ptrBits c.w)
    | 4 => (c.clsPageOff, packedWords (c.numClasses * c.maxPages) c.ptrBits c.w)
    | 5 => (c.ownerOff, packedWords (c.maxPages * c.maxSlabsPerPage) c.ownerBits c.w)
    | 6 => (c.arenaOff, packedWords (c.maxPages * c.pageCells) c.cellBits c.w)
  (c.base + p.1, c.base + p.1 + p.2)

/-- Union of all word intervals owned by `c`. -/
@[expose] def SlabPoolConfig.footprint (c : SlabPoolConfig) : Set ℕ :=
  regionsFootprint c.region

/-- Every slab-pool region lies below `s.frontier`. -/
@[expose] def SlabPoolConfig.Allocated (c : SlabPoolConfig) (s : Memory.State) : Prop :=
  RegionsAllocated c.region s

/-- Total word footprint of a contiguous packed `SlabPoolConfig`. -/
@[expose] def SlabPoolConfig.packedWordsTotal (nc mp pc mspp pb ob cb w : ℕ) : ℕ :=
  2 + packedWords mp pb w + packedWords nc pb w + packedWords (nc * mp) pb w +
    packedWords (mp * mspp) ob w + packedWords (mp * pc) cb w

/-- Standard contiguous packed layout for `SlabPoolConfig` starting at `b`. -/
@[expose] def SlabPoolConfig.packed (b w pb ob cb nc mp pc mspp : ℕ) : SlabPoolConfig :=
  let o2 := 2
  let o3 := o2 + packedWords mp pb w
  let o4 := o3 + packedWords nc pb w
  let o5 := o4 + packedWords (nc * mp) pb w
  let o6 := o5 + packedWords (mp * mspp) ob w
  ⟨b, w, pb, ob, cb, nc, mp, pc, mspp, 0, 1, o2, o3, o4, o5, o6⟩

/-- Well-formedness and fit environment for executing `PagedSlabPool` operations at width `w`. -/
structure SlabPoolEnv (w : ℕ) (c : SlabPoolConfig) : Prop where
  /-- Config width matches the machine width `w`. -/
  w_eq : c.w = w
  /-- Machine width is positive. -/
  w_pos : 0 < w
  /-- Pointer bit-width fits in a machine word. -/
  ptrBits_le : c.ptrBits ≤ w
  /-- Owner bit-width fits in a machine word. -/
  ownerBits_le : c.ownerBits ≤ w
  /-- Cell bit-width fits in a machine word. -/
  cellBits_le : c.cellBits ≤ w
  /-- Maximum page count fits in `c.ptrBits` bits (`c.maxPages < 2 ^ c.ptrBits`). -/
  maxPages_lt : c.maxPages < 2 ^ c.ptrBits
  /-- Maximum total slabs fits in `c.ptrBits` bits. -/
  maxSlabs_lt : c.maxPages * c.maxSlabsPerPage < 2 ^ c.ptrBits
  /-- Class-page table capacity fits in `w` bits. -/
  clsPageCap_fits : Fits w (c.numClasses * c.maxPages)
  /-- Total arena cell capacity fits in `w` bits. -/
  arenaCap_fits : Fits w (c.maxPages * c.pageCells)
  /-- The 7 pool regions are pairwise disjoint. -/
  disjoint : RegionsDisjoint c.region
  /-- Upper bounds of all 7 pool regions fit in `w` bits. -/
  fits : RegionsFit w c.region

theorem SlabPoolConfig.packed_env {w b pb ob cb nc mp pc mspp : ℕ}
    (hw : 0 < w) (hpb : pb ≤ w) (hob : ob ≤ w) (hcb : cb ≤ w)
    (hmp : mp < 2 ^ pb) (hms : mp * mspp < 2 ^ pb)
    (hcp : Fits w (nc * mp)) (har : Fits w (mp * pc))
    (hfit : Fits w (b + SlabPoolConfig.packedWordsTotal nc mp pc mspp pb ob cb w)) :
    SlabPoolEnv w (SlabPoolConfig.packed b w pb ob cb nc mp pc mspp) := by
  refine ⟨rfl, hw, hpb, hob, hcb, hmp, hms, hcp, har, ?_, fun i => ?_⟩
  · refine RegionsDisjoint.abutting
      (SlabPoolConfig.packed b w pb ob cb nc mp pc mspp).region fun i j hij => ?_
    fin_cases i <;> fin_cases j <;>
      simp [SlabPoolConfig.packed, SlabPoolConfig.region] at hij ⊢ <;> omega
  · refine hfit.of_le ?_
    fin_cases i <;>
      simp [SlabPoolConfig.packed, SlabPoolConfig.region, SlabPoolConfig.packedWordsTotal] <;>
      omega

theorem SlabPoolConfig.packed_footprint_subset (b w pb ob cb nc mp pc mspp : ℕ) :
    (SlabPoolConfig.packed b w pb ob cb nc mp pc mspp).footprint ⊆
      Set.Ico b (b + SlabPoolConfig.packedWordsTotal nc mp pc mspp pb ob cb w) := by
  intro a ha
  rcases Set.mem_iUnion.mp ha with ⟨i, ha⟩
  simp only [Set.mem_Ico] at ha ⊢
  fin_cases i <;>
    simp [SlabPoolConfig.packed, SlabPoolConfig.region,
      SlabPoolConfig.packedWordsTotal] at ha ⊢ <;>
    omega

/-- Per-class geometry `(spp, sc)` validity: positive `spp ≤ c.maxSlabsPerPage` and
`spp * sc ≤ c.pageCells`. -/
@[expose] def GeomValid (c : SlabPoolConfig) (g : ℕ → ℕ × ℕ) : Prop :=
  ∀ cl < c.numClasses, 0 < (g cl).1 ∧ (g cl).1 ≤ c.maxSlabsPerPage ∧
    (g cl).1 * (g cl).2 ≤ c.pageCells

/-- Total pages allocated across size classes `0 .. n - 1`. -/
@[expose] def totalPages (n : ℕ) (g : ℕ → ℕ × ℕ) (sl : ℕ → List SlabEntry) : ℕ :=
  ∑ cl ∈ Finset.range n, classPages (sl cl).length (g cl).1

/-- Finset of physical page indices currently owned by active classes. -/
@[expose] def activePages (c : SlabPoolConfig) (g : ℕ → ℕ × ℕ) (sl : ℕ → List SlabEntry)
    (m : ℕ → ℕ) : Finset ℕ :=
  (Finset.range c.numClasses).biUnion fun cl =>
    (Finset.range (classPages (sl cl).length (g cl).1)).image fun p =>
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl * c.maxPages + p)

/-- Representation invariant relating logical per-class slab lists `sl` to Word-RAM memory `m`. -/
@[expose] def SlabPoolRep (c : SlabPoolConfig) (g : ℕ → ℕ × ℕ) (sl : ℕ → List SlabEntry)
    (m : ℕ → ℕ) : Prop :=
  let rp (o k : ℕ) := readPacked (c.base + o) k c.w m
  let pgOf (cl p : ℕ) := rp c.clsPageOff c.ptrBits (cl * c.maxPages + p)
  let cp (cl : ℕ) := classPages (sl cl).length (g cl).1
  PoolInv c.maxPages (activePages c g sl m) (m (c.base + c.freeHeadOff))
      (m (c.base + c.bumpOff)) (rp c.freeNextOff c.ptrBits) ∧
    (∀ cl < c.numClasses, rp c.clsCountOff c.ptrBits cl = (sl cl).length) ∧
    (∀ cl₁ < c.numClasses, ∀ cl₂ < c.numClasses, ∀ p₁ < cp cl₁, ∀ p₂ < cp cl₂,
      pgOf cl₁ p₁ = pgOf cl₂ p₂ → cl₁ = cl₂ ∧ p₁ = p₂) ∧
    (∀ cl < c.numClasses, ∀ (k : ℕ) (hk : k < (sl cl).length),
      let spp := (g cl).1
      let sc := (g cl).2
      let pg := pgOf cl (k / spp)
      let s := k % spp
      let e := (sl cl)[k]
      e.owner < 2 ^ c.ownerBits ∧
      e.cells.length = sc ∧
      rp c.ownerOff c.ownerBits (pg * c.maxSlabsPerPage + s) = e.owner ∧
      ∀ (j : ℕ) (hj : j < e.cells.length),
        e.cells[j] < 2 ^ c.cellBits ∧
        rp c.arenaOff c.cellBits (pg * c.pageCells + s * sc + j) = e.cells[j])

theorem SlabPoolRep.card_activePages_eq_totalPages {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {m : ℕ → ℕ} (hrep : SlabPoolRep c g sl m) :
    #(activePages c g sl m) = totalPages c.numClasses g sl := by
  have hinj := hrep.2.2.1
  dsimp only [activePages, totalPages]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun cl hcl => ?_
    simp only [Finset.mem_range] at hcl
    have hinj_cl : Set.InjOn (fun p => readPacked (c.base + c.clsPageOff) c.ptrBits c.w m
        (cl * c.maxPages + p)) (Finset.range (classPages (sl cl).length (g cl).1)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.coe_range, Set.mem_Iio] at hp₁ hp₂
      exact (hinj cl hcl cl hcl p₁ hp₁ p₂ hp₂ heq).2
    rw [Finset.card_image_of_injOn hinj_cl]
    rw [Finset.card_range]
  · intro cl₁ hcl₁ cl₂ hcl₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pg hp1 hp2
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_coe] at hp1 hp2 hcl₁ hcl₂
    rcases hp1 with ⟨p₁, hp₁, rfl⟩
    rcases hp2 with ⟨p₂, hp₂, heq⟩
    exact hne (hinj cl₂ hcl₂ cl₁ hcl₁ p₂ hp₂ p₁ hp₁ heq).1.symm

private theorem SlabPoolRep.activePages_congr {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {m₁ m₂ : ℕ → ℕ}
    (hcp : ∀ cl < c.numClasses, ∀ p < classPages (sl cl).length (g cl).1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁ (cl * c.maxPages + p) =
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₂ (cl * c.maxPages + p)) :
    activePages c g sl m₁ = activePages c g sl m₂ := by
  ext pg
  simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor <;> rintro ⟨cl, hcl, p, hp, rfl⟩ <;> exact ⟨cl, hcl, p, hp, by
    first | exact (hcp cl hcl p hp).symm | exact hcp cl hcl p hp⟩

private theorem SlabPoolRep.read_eq_of_footprint {c : SlabPoolConfig} {m₁ m₂ : ℕ → ℕ}
    (hw : 0 < c.w) (hmem : ∀ a ∈ c.footprint, m₁ a = m₂ a) :
    m₁ (c.base + c.freeHeadOff) = m₂ (c.base + c.freeHeadOff) ∧
    m₁ (c.base + c.bumpOff) = m₂ (c.base + c.bumpOff) ∧
    (∀ x < c.maxPages, readPacked (c.base + c.freeNextOff) c.ptrBits c.w m₁ x =
      readPacked (c.base + c.freeNextOff) c.ptrBits c.w m₂ x) ∧
    (∀ cl < c.numClasses, readPacked (c.base + c.clsCountOff) c.ptrBits c.w m₁ cl =
      readPacked (c.base + c.clsCountOff) c.ptrBits c.w m₂ cl) ∧
    (∀ i < c.numClasses * c.maxPages, readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁ i =
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₂ i) ∧
    (∀ i < c.maxPages * c.maxSlabsPerPage, readPacked (c.base + c.ownerOff) c.ownerBits c.w m₁ i =
      readPacked (c.base + c.ownerOff) c.ownerBits c.w m₂ i) ∧
    (∀ i < c.maxPages * c.pageCells, readPacked (c.base + c.arenaOff) c.cellBits c.w m₁ i =
      readPacked (c.base + c.arenaOff) c.cellBits c.w m₂ i) := by
  have hr (i : Fin 7) {a : ℕ} (ha : (c.region i).1 ≤ a ∧ a < (c.region i).2) : m₁ a = m₂ a :=
    hmem a (region_subset_regionsFootprint c.region i ha)
  refine ⟨hr 0 ⟨le_rfl, Nat.lt_succ_self _⟩, hr 1 ⟨le_rfl, Nat.lt_succ_self _⟩,
    fun x hx => readPacked_congr hw (fun _ ha => hr 2 ha) hx,
    fun cl hcl => readPacked_congr hw (fun _ ha => hr 3 ha) hcl,
    fun i hi => readPacked_congr hw (fun _ ha => hr 4 ha) hi,
    fun i hi => readPacked_congr hw (fun _ ha => hr 5 ha) hi,
    fun i hi => readPacked_congr hw (fun _ ha => hr 6 ha) hi⟩

private theorem div_lt_classPages {k cnt spp : ℕ} (_hspp : 0 < spp) (hk : k < cnt) :
    k / spp < classPages cnt spp := by
  have hcnt : cnt ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k) hk)
  simp only [classPages, ite_eq_right hcnt]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_pred_of_lt hk))

private theorem classPages_le_maxPages {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {m : ℕ → ℕ} (hrep : SlabPoolRep c g sl m)
    {cl : ℕ} (hcl : cl < c.numClasses) :
    classPages (sl cl).length (g cl).1 ≤ c.maxPages := by
  have hcard : #(activePages c g sl m) ≤ c.maxPages := by
    rcases hrep.1 with ⟨_, _, _, _, hbp, _⟩
    exact hrep.1.card_le.trans hbp
  rw [hrep.card_activePages_eq_totalPages] at hcard
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcl)).trans hcard

theorem SlabPoolRep.congr_mem {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ} {sl : ℕ → List SlabEntry}
    {m₁ m₂ : ℕ → ℕ} (hw : 0 < c.w) (hgeom : GeomValid c g)
    (hmem : ∀ a ∈ c.footprint, m₁ a = m₂ a) (hrep : SlabPoolRep c g sl m₁) :
    SlabPoolRep c g sl m₂ := by
  obtain ⟨hfh, hbp, hfn, hcc, hcp, hown, har⟩ := SlabPoolRep.read_eq_of_footprint hw hmem
  have hcp_eq : ∀ cl < c.numClasses, ∀ p < classPages (sl cl).length (g cl).1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁ (cl * c.maxPages + p) =
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₂ (cl * c.maxPages + p) := by
    intro cl hcl p hp
    have hpm : p < c.maxPages := lt_of_lt_of_le hp (classPages_le_maxPages hrep hcl)
    exact hcp (cl * c.maxPages + p) (by nlinarith)
  have hact_eq := SlabPoolRep.activePages_congr hcp_eq
  dsimp only [SlabPoolRep] at hrep
  rcases hrep with ⟨hpool, hcnt, hinj, hslots⟩
  refine ⟨?_, fun cl hcl => (hcc cl hcl).symm.trans (hcnt cl hcl),
    fun cl₁ h1 cl₂ h2 p₁ hp1 p₂ hp2 heq =>
      hinj cl₁ h1 cl₂ h2 p₁ hp1 p₂ hp2 (by
        dsimp only at heq
        rw [hcp_eq cl₁ h1 p₁ hp1, hcp_eq cl₂ h2 p₂ hp2, heq]),
    fun cl hcl k hk => ?_⟩
  · have hbp_le : m₁ (c.base + c.bumpOff) ≤ c.maxPages := by
      rcases hpool with ⟨_, _, _, _, hle, _⟩
      exact hle
    rw [← hact_eq, ← hfh, ← hbp]
    exact hpool.congr_next (fun x hx _ => hfn x (lt_of_lt_of_le hx hbp_le))
  · obtain ⟨ho, hlen, hown_k, hcells⟩ := hslots cl hcl k hk
    obtain ⟨hspp_pos, hspp_le, hmul_le⟩ := hgeom cl hcl
    have hcp_le := classPages_le_maxPages ⟨hpool, hcnt, hinj, hslots⟩ hcl
    have hp_lt : k / (g cl).1 < c.maxPages :=
      lt_of_lt_of_le (div_lt_classPages hspp_pos hk) hcp_le
    have hpg_lt : readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁
        (cl * c.maxPages + k / (g cl).1) < c.maxPages := by
      have hm : readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁
          (cl * c.maxPages + k / (g cl).1) ∈ activePages c g sl m₁ := by
        simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        exact ⟨cl, hcl, k / (g cl).1, div_lt_classPages hspp_pos hk, rfl⟩
      rcases hpool with ⟨_, _, _, hact, hbp_le, _⟩
      exact lt_of_lt_of_le (hact _ hm) hbp_le
    have hs_lt : k % (g cl).1 < (g cl).1 := Nat.mod_lt k hspp_pos
    have hown_idx : readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁
        (cl * c.maxPages + k / (g cl).1) * c.maxSlabsPerPage + k % (g cl).1 <
        c.maxPages * c.maxSlabsPerPage := by nlinarith
    dsimp only
    rw [← hcp_eq cl hcl (k / (g cl).1) (div_lt_classPages hspp_pos hk)]
    refine ⟨ho, hlen, (hown _ hown_idx).symm.trans hown_k, fun j hj => ?_⟩
    have hj_sc : j < (g cl).2 := hlen ▸ hj
    have hsc_le : (k % (g cl).1 + 1) * (g cl).2 ≤ (g cl).1 * (g cl).2 :=
      Nat.mul_le_mul_right _ hs_lt
    have har_idx : readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁
        (cl * c.maxPages + k / (g cl).1) * c.pageCells + k % (g cl).1 * (g cl).2 + j <
        c.maxPages * c.pageCells := by nlinarith
    exact ⟨(hcells j hj).1, (har _ har_idx).symm.trans (hcells j hj).2⟩

theorem SlabPoolRep.of_zero {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ} {m : ℕ → ℕ}
    (hw : 0 < c.w) (hz : ∀ a ∈ c.footprint, m a = 0) :
    SlabPoolRep c g (fun _ => []) m := by
  have hact : activePages c g (fun _ => []) m = ∅ := by
    ext
    simp [activePages, classPages_zero]
  refine ⟨?_, fun cl hcl => region_packed_eq_zero hw hz 3 rfl hcl,
    fun cl₁ _ cl₂ _ p₁ hp1 _ _ => ?_, fun _ _ _ hk => nomatch hk⟩
  · rw [hact, region_word_eq_zero hz 0 rfl, region_word_eq_zero hz 1 rfl]
    exact PoolInv.empty c.maxPages _
  · simp only [List.length_nil, classPages_zero] at hp1
    exact nomatch hp1

/-! ## Section 3: Helper Infrastructure for `PagedSlabPool` Operations -/

private structure SlabView where
  fh : ℕ
  bp : ℕ
  fn : ℕ → ℕ
  cc : ℕ → ℕ
  cp : ℕ → ℕ
  ow : ℕ → ℕ
  ar : ℕ → ℕ

private def SlabView.ofMem (c : SlabPoolConfig) (m : ℕ → ℕ) : SlabView :=
  ⟨m (c.base + c.freeHeadOff), m (c.base + c.bumpOff),
    readPacked (c.base + c.freeNextOff) c.ptrBits c.w m,
    readPacked (c.base + c.clsCountOff) c.ptrBits c.w m,
    readPacked (c.base + c.clsPageOff) c.ptrBits c.w m,
    readPacked (c.base + c.ownerOff) c.ownerBits c.w m,
    readPacked (c.base + c.arenaOff) c.cellBits c.w m⟩

private def SlabView.Matches (c : SlabPoolConfig) (v : SlabView) (m : ℕ → ℕ) : Prop :=
  m (c.base + c.freeHeadOff) = v.fh ∧
  m (c.base + c.bumpOff) = v.bp ∧
  (∀ x < c.maxPages, readPacked (c.base + c.freeNextOff) c.ptrBits c.w m x = v.fn x) ∧
  (∀ cl < c.numClasses, readPacked (c.base + c.clsCountOff) c.ptrBits c.w m cl = v.cc cl) ∧
  (∀ i < c.numClasses * c.maxPages,
    readPacked (c.base + c.clsPageOff) c.ptrBits c.w m i = v.cp i) ∧
  (∀ i < c.maxPages * c.maxSlabsPerPage,
    readPacked (c.base + c.ownerOff) c.ownerBits c.w m i = v.ow i) ∧
  (∀ i < c.maxPages * c.pageCells,
    readPacked (c.base + c.arenaOff) c.cellBits c.w m i = v.ar i)

private theorem SlabView.ofMem_matches (c : SlabPoolConfig) (m : ℕ → ℕ) :
    SlabView.Matches c (SlabView.ofMem c m) m :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem SlabPoolRep.pg_lt {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {m : ℕ → ℕ} (hrep : SlabPoolRep c g sl m)
    (hgeom : GeomValid c g) {cl k : ℕ} (hcl : cl < c.numClasses) (hk : k < (sl cl).length) :
    k / (g cl).1 < c.maxPages ∧ cl * c.maxPages + k / (g cl).1 < c.numClasses * c.maxPages ∧
    readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl * c.maxPages + k / (g cl).1) <
      c.maxPages := by
  have hp_lt := lt_of_lt_of_le (div_lt_classPages (hgeom cl hcl).1 hk)
    (classPages_le_maxPages hrep hcl)
  refine ⟨hp_lt, by nlinarith, ?_⟩
  rcases hrep.1 with ⟨_, _, _, hact, hbp, _⟩
  refine lt_of_lt_of_le (hact _ ?_) hbp
  simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  exact ⟨cl, hcl, k / (g cl).1, div_lt_classPages (hgeom cl hcl).1 hk, rfl⟩

private theorem SlabView.cp_le_maxPages {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView}
    (hpool : PoolInv c.maxPages ((Finset.range c.numClasses).biUnion fun cl =>
      (Finset.range (classPages (sl cl).length (g cl).1)).image fun p =>
        v.cp (cl * c.maxPages + p)) v.fh v.bp v.fn)
    (hinj : ∀ cl₁ < c.numClasses, ∀ cl₂ < c.numClasses,
      ∀ p₁ < classPages (sl cl₁).length (g cl₁).1,
      ∀ p₂ < classPages (sl cl₂).length (g cl₂).1,
      v.cp (cl₁ * c.maxPages + p₁) = v.cp (cl₂ * c.maxPages + p₂) → cl₁ = cl₂ ∧ p₁ = p₂) :
    ∀ cl < c.numClasses, classPages (sl cl).length (g cl).1 ≤ c.maxPages := by
  intro cl hcl
  have hbp_le : v.bp ≤ c.maxPages := by
    rcases hpool with ⟨_, _, _, _, hle, _⟩
    exact hle
  have hcard : #((Finset.range c.numClasses).biUnion fun cl =>
      (Finset.range (classPages (sl cl).length (g cl).1)).image fun p =>
        v.cp (cl * c.maxPages + p)) ≤ c.maxPages := hpool.card_le.trans hbp_le
  have hid : #(Finset.range (classPages (sl cl).length (g cl).1)) =
      classPages (sl cl).length (g cl).1 := Finset.card_range _
  have hinj_cl : Set.InjOn (fun p => v.cp (cl * c.maxPages + p))
      (Finset.range (classPages (sl cl).length (g cl).1)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hp₁ hp₂
    exact (hinj cl hcl cl hcl p₁ hp₁ p₂ hp₂ heq).2
  rw [Finset.card_biUnion] at hcard
  · rw [← hid, ← Finset.card_image_of_injOn hinj_cl]
    exact (Finset.single_le_sum (f := fun cl =>
        #((Finset.range (classPages (sl cl).length (g cl).1)).image fun p =>
          v.cp (cl * c.maxPages + p)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcl)).trans hcard
  · intro cl₁ hc1 cl₂ hc2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pg hp1 hp2
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_coe] at hp1 hp2 hc1 hc2
    rcases hp1 with ⟨p₁, hp₁, rfl⟩
    rcases hp2 with ⟨p₂, hp₂, heq⟩
    exact hne (hinj cl₂ hc2 cl₁ hc1 p₂ hp₂ p₁ hp₁ heq).1.symm

private theorem SlabPoolRep.congr_view {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ}
    (hgeom : GeomValid c g) (hm : SlabView.Matches c v m)
    (hpool : PoolInv c.maxPages ((Finset.range c.numClasses).biUnion fun cl =>
      (Finset.range (classPages (sl cl).length (g cl).1)).image fun p =>
        v.cp (cl * c.maxPages + p)) v.fh v.bp v.fn)
    (hcnt : ∀ cl < c.numClasses, v.cc cl = (sl cl).length)
    (hinj : ∀ cl₁ < c.numClasses, ∀ cl₂ < c.numClasses,
      ∀ p₁ < classPages (sl cl₁).length (g cl₁).1,
      ∀ p₂ < classPages (sl cl₂).length (g cl₂).1,
      v.cp (cl₁ * c.maxPages + p₁) = v.cp (cl₂ * c.maxPages + p₂) → cl₁ = cl₂ ∧ p₁ = p₂)
    (hslots : ∀ cl < c.numClasses, ∀ (k : ℕ) (hk : k < (sl cl).length),
      let spp := (g cl).1
      let sc := (g cl).2
      let pg := v.cp (cl * c.maxPages + k / spp)
      let s := k % spp
      let e := (sl cl)[k]
      e.owner < 2 ^ c.ownerBits ∧ e.cells.length = sc ∧
      v.ow (pg * c.maxSlabsPerPage + s) = e.owner ∧
      ∀ (j : ℕ) (hj : j < e.cells.length),
        e.cells[j] < 2 ^ c.cellBits ∧ v.ar (pg * c.pageCells + s * sc + j) = e.cells[j]) :
    SlabPoolRep c g sl m := by
  rcases hm with ⟨hfh, hbp, hfn, hcc, hcp, hown, har⟩
  have hbp_le : v.bp ≤ c.maxPages := by
    rcases hpool with ⟨_, _, _, _, hle, _⟩
    exact hle
  have hcp_le := SlabView.cp_le_maxPages hpool hinj
  have hcp_eq : ∀ cl < c.numClasses, ∀ p < classPages (sl cl).length (g cl).1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl * c.maxPages + p) =
      v.cp (cl * c.maxPages + p) := fun cl hcl p hp =>
    hcp (cl * c.maxPages + p) (by
      have := hcp_le cl hcl
      nlinarith)
  have hact : activePages c g sl m = (Finset.range c.numClasses).biUnion fun cl =>
      (Finset.range (classPages (sl cl).length (g cl).1)).image fun p =>
        v.cp (cl * c.maxPages + p) := by
    ext pg
    simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor <;> rintro ⟨cl, hcl, p, hp, rfl⟩ <;>
      exact ⟨cl, hcl, p, hp, by first | exact (hcp_eq cl hcl p hp).symm | exact hcp_eq cl hcl p hp⟩
  dsimp only [SlabPoolRep]
  refine ⟨?_, fun cl hcl => (hcc cl hcl).trans (hcnt cl hcl), fun cl₁ h1 cl₂ h2 p₁ hp1 p₂ hp2 heq =>
    hinj cl₁ h1 cl₂ h2 p₁ hp1 p₂ hp2 (by rw [← hcp_eq cl₁ h1 p₁ hp1, ← hcp_eq cl₂ h2 p₂ hp2, heq]),
    fun cl hcl k hk => ?_⟩
  · rw [hact, hfh, hbp]
    exact hpool.congr_next (fun x hx _ => (hfn x (lt_of_lt_of_le hx hbp_le)).symm)
  · obtain ⟨ho, hlen, hown_k, hcells⟩ := hslots cl hcl k hk
    obtain ⟨hspp_pos, hspp_le, hmul_le⟩ := hgeom cl hcl
    have hp_lt := div_lt_classPages hspp_pos hk
    have hpg_lt : v.cp (cl * c.maxPages + k / (g cl).1) < c.maxPages := by
      rcases hpool with ⟨_, _, _, hact_lt, _⟩
      refine lt_of_lt_of_le (hact_lt _ ?_) hbp_le
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      exact ⟨cl, hcl, k / (g cl).1, hp_lt, rfl⟩
    have hs_lt : k % (g cl).1 < (g cl).1 := Nat.mod_lt k hspp_pos
    rw [hcp_eq cl hcl (k / (g cl).1) hp_lt]
    refine ⟨ho, hlen, (hown _ (by nlinarith)).trans hown_k, fun j hj => ?_⟩
    have hj_sc : j < (g cl).2 := hlen ▸ hj
    have hsc_le : (k % (g cl).1 + 1) * (g cl).2 ≤ (g cl).1 * (g cl).2 :=
      Nat.mul_le_mul_right _ hs_lt
    exact ⟨(hcells j hj).1, (har _ (by nlinarith)).trans (hcells j hj).2⟩

private inductive SlabSlot
  | freeNext | clsCount | clsPage | owner | arena

private def SlabSlot.reg : SlabSlot → Fin 7
  | .freeNext => 2 | .clsCount => 3 | .clsPage => 4 | .owner => 5 | .arena => 6

private def SlabSlot.off (c : SlabPoolConfig) : SlabSlot → ℕ
  | .freeNext => c.freeNextOff | .clsCount => c.clsCountOff | .clsPage => c.clsPageOff
  | .owner => c.ownerOff | .arena => c.arenaOff

private def SlabSlot.len (c : SlabPoolConfig) : SlabSlot → ℕ
  | .freeNext => c.maxPages | .clsCount => c.numClasses
  | .clsPage => c.numClasses * c.maxPages | .owner => c.maxPages * c.maxSlabsPerPage
  | .arena => c.maxPages * c.pageCells

private def SlabSlot.bits (c : SlabPoolConfig) : SlabSlot → ℕ
  | .freeNext | .clsCount | .clsPage => c.ptrBits | .owner => c.ownerBits | .arena => c.cellBits

private def SlabSlot.upd (v : SlabView) (idx val : ℕ) : SlabSlot → SlabView
  | .freeNext => { v with fn := Function.update v.fn idx val }
  | .clsCount => { v with cc := Function.update v.cc idx val }
  | .clsPage => { v with cp := Function.update v.cp idx val }
  | .owner => { v with ow := Function.update v.ow idx val }
  | .arena => { v with ar := Function.update v.ar idx val }

private theorem SlabSlot.bits_le {w : ℕ} {c : SlabPoolConfig} (sl : SlabSlot)
    (henv : SlabPoolEnv w c) : sl.bits c ≤ w := by
  cases sl <;> first | exact henv.ptrBits_le | exact henv.ownerBits_le | exact henv.cellBits_le

private theorem SlabSlot.reg_eq (c : SlabPoolConfig) (sl : SlabSlot) :
    c.region sl.reg =
      (c.base + sl.off c, c.base + sl.off c + packedWords (sl.len c) (sl.bits c) c.w) := by
  cases sl <;> rfl

private theorem framedTriple_slabRead {w : ℕ} {c : SlabPoolConfig} {idx : ℕ}
    {s : Memory.State} (sl : SlabSlot) (henv : SlabPoolEnv w c) (hall : c.Allocated s)
    (hidx : idx < sl.len c) :
    Memory.FramedTriple w s
      (readPackedGenProg (((c.base, sl.off c), (sl.bits c, c.w)), idx)) 2 ∅ fun r s' =>
      r = readPacked (c.base + sl.off c) (sl.bits c) c.w s.mem idx ∧ s' = s :=
  framedTriple_regionReadPacked henv.w_eq henv.w_pos hall sl.reg (sl.reg_eq c) hidx

private theorem framedTriple_slabWrite {w : ℕ} {c : SlabPoolConfig} {v : SlabView}
    {idx val : ℕ} {s : Memory.State} (sl : SlabSlot) (henv : SlabPoolEnv w c)
    (hwf : Memory.WellFormed w s) (hall : c.Allocated s) (hv : SlabView.Matches c v s.mem)
    (hidx : idx < sl.len c) (hval : val < 2 ^ sl.bits c) :
    Memory.FramedTriple w s
      (writePackedGenProg ((((c.base, sl.off c), (sl.bits c, c.w)), idx), val))
      4 c.footprint fun _ s' => s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        SlabView.Matches c (sl.upd v idx val) s'.mem := by
  have hw_c : 0 < c.w := henv.w_eq ▸ henv.w_pos
  have hi := sl.reg_eq c
  refine (framedTriple_regionWritePacked henv.w_eq henv.w_pos (sl.bits_le henv) hwf hall
    sl.reg hi hidx).mono le_rfl fun _ s' ⟨hmem', hfr', hwf'⟩ => ?_
  have hother (j : Fin 7) (hne : j ≠ sl.reg) {a : ℕ}
      (ha1 : (c.region j).1 ≤ a) (ha2 : a < (c.region j).2) : s'.mem a = s.mem a :=
    hmem' ▸ region_writePacked_other hw_c hne.symm henv.disjoint hi s.mem hidx val ha1 ha2
  have hfh : s'.mem (c.base + c.freeHeadOff) = (sl.upd v idx val).fh := by
    rw [show (sl.upd v idx val).fh = v.fh by cases sl <;> rfl]
    exact (hother 0 (by cases sl <;> decide) le_rfl (Nat.lt_succ_self _)).trans hv.1
  have hbp : s'.mem (c.base + c.bumpOff) = (sl.upd v idx val).bp := by
    rw [show (sl.upd v idx val).bp = v.bp by cases sl <;> rfl]
    exact (hother 1 (by cases sl <;> decide) le_rfl (Nat.lt_succ_self _)).trans hv.2.1
  cases sl
  · exact ⟨hfr', hwf', hfh, hbp,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.fn s.mem (hv.2.2.1 x hx),
      region_writePacked_slot_ne hw_c _ 3 (by decide) hother rfl hv.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 4 (by decide) hother rfl hv.2.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 5 (by decide) hother rfl hv.2.2.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 6 (by decide) hother rfl hv.2.2.2.2.2.2⟩
  · exact ⟨hfr', hwf', hfh, hbp,
      region_writePacked_slot_ne hw_c _ 2 (by decide) hother rfl hv.2.2.1,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.cc s.mem (hv.2.2.2.1 x hx),
      region_writePacked_slot_ne hw_c _ 4 (by decide) hother rfl hv.2.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 5 (by decide) hother rfl hv.2.2.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 6 (by decide) hother rfl hv.2.2.2.2.2.2⟩
  · exact ⟨hfr', hwf', hfh, hbp,
      region_writePacked_slot_ne hw_c _ 2 (by decide) hother rfl hv.2.2.1,
      region_writePacked_slot_ne hw_c _ 3 (by decide) hother rfl hv.2.2.2.1,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.cp s.mem (hv.2.2.2.2.1 x hx),
      region_writePacked_slot_ne hw_c _ 5 (by decide) hother rfl hv.2.2.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 6 (by decide) hother rfl hv.2.2.2.2.2.2⟩
  · exact ⟨hfr', hwf', hfh, hbp,
      region_writePacked_slot_ne hw_c _ 2 (by decide) hother rfl hv.2.2.1,
      region_writePacked_slot_ne hw_c _ 3 (by decide) hother rfl hv.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 4 (by decide) hother rfl hv.2.2.2.2.1,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.ow s.mem (hv.2.2.2.2.2.1 x hx),
      region_writePacked_slot_ne hw_c _ 6 (by decide) hother rfl hv.2.2.2.2.2.2⟩
  · exact ⟨hfr', hwf', hfh, hbp,
      region_writePacked_slot_ne hw_c _ 2 (by decide) hother rfl hv.2.2.1,
      region_writePacked_slot_ne hw_c _ 3 (by decide) hother rfl hv.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 4 (by decide) hother rfl hv.2.2.2.2.1,
      region_writePacked_slot_ne hw_c _ 5 (by decide) hother rfl hv.2.2.2.2.2.1,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.ar s.mem (hv.2.2.2.2.2.2 x hx)⟩

/-! ## Section 4: `Memory.Prog` Operations -/

/-- Query whether the slab pool has remaining page quota (`1` if `totalPages < c.maxPages`,
`0` otherwise). -/
@[expose] def hasPageQuotaProg (c : SlabPoolConfig) : Memory.Prog ℕ := do
  let hd ← Memory.read (c.base + c.freeHeadOff)
  let bp ← Memory.read (c.base + c.bumpOff)
  if hd ≠ 0 ∨ bp < c.maxPages then pure 1 else pure 0

/-- Read the owner field of slab `a.k` in class `a.cl` (with slabs-per-page `a.spp`). -/
@[expose] def readOwnerProg (a : SlabSlotArgs) : Memory.Prog ℕ :=
  let c := a.cfg
  if a.cl < c.numClasses ∧ 0 < a.spp ∧ a.spp ≤ c.maxSlabsPerPage then
    let p := a.k / a.spp
    let s := a.k % a.spp
    if p < c.maxPages then do
      let pg ← readPackedGenProg
        (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + p)
      if pg < c.maxPages then
        readPackedGenProg
          (((c.base, c.ownerOff), (c.ownerBits, c.w)), pg * c.maxSlabsPerPage + s)
      else pure 0
    else pure 0
  else pure 0

/-- Read cell `a.j` of slab `a.k` in class `a.cl` (with geometry `(a.spp, a.sc)`). -/
@[expose] def readCellProg (a : SlabCellArgs) : Memory.Prog ℕ :=
  let c := a.cfg
  if a.cl < c.numClasses ∧ 0 < a.spp ∧ a.spp ≤ c.maxSlabsPerPage ∧
      a.sc ≤ c.pageCells / a.spp ∧ a.j < a.sc then
    let p := a.k / a.spp
    let s := a.k % a.spp
    if p < c.maxPages then do
      let pg ← readPackedGenProg
        (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + p)
      if pg < c.maxPages then
        readPackedGenProg
          (((c.base, c.arenaOff), (c.cellBits, c.w)), pg * c.pageCells + s * a.sc + a.j)
      else pure 0
    else pure 0
  else pure 0

/-- Write `a.v` into cell `a.j` of slab `a.k` in class `a.cl` (with geometry `(a.spp, a.sc)`). -/
@[expose] def writeCellProg (a : SlabWriteArgs) : Memory.Prog Unit :=
  let c := a.cfg
  if a.cl < c.numClasses ∧ 0 < a.spp ∧ a.spp ≤ c.maxSlabsPerPage ∧
      a.sc ≤ c.pageCells / a.spp ∧ a.j < a.sc then
    let p := a.k / a.spp
    let s := a.k % a.spp
    if p < c.maxPages then do
      let pg ← readPackedGenProg
        (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + p)
      if pg < c.maxPages then
        writePackedGenProg
          ((((c.base, c.arenaOff), (c.cellBits, c.w)), pg * c.pageCells + s * a.sc + a.j), a.v)
      else pure ()
    else pure ()
  else pure ()

/-- Allocate a new slab in class `a.cl` with owner `a.owner`, allocating a page if needed, and
return its new slab index. -/
def allocSlabProg (a : SlabAllocArgs) : Memory.Prog ℕ :=
  let c := a.cfg
  if a.cl < c.numClasses ∧ 0 < a.spp ∧ a.spp ≤ c.maxSlabsPerPage then do
    let cnt ← readPackedGenProg (((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl)
    if cnt < c.maxPages * c.maxSlabsPerPage then do
      let p := cnt / a.spp
      let s := cnt % a.spp
      if p < c.maxPages then do
        let pg ←
          if s = 0 then do
            let pgNew ← poolPopProg
              ⟨c.base, c.freeHeadOff, c.bumpOff, c.freeNextOff, c.ptrBits, c.w, c.maxPages⟩
            if pgNew < c.maxPages then do
              writePackedGenProg
                ((((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + p), pgNew)
              pure pgNew
            else pure 0
          else
            readPackedGenProg
              (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + p)
        if pg < c.maxPages then do
          writePackedGenProg
            ((((c.base, c.ownerOff), (c.ownerBits, c.w)), pg * c.maxSlabsPerPage + s), a.owner)
          writePackedGenProg
            ((((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl), cnt + 1)
          pure cnt
        else pure 0
      else pure 0
    else pure 0
  else pure 0

private def copyCellStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((((base, arenaOff), (cellBits, w)), srcBase), dstBase), j) => do
    let v ← readPackedGenProg (((base, arenaOff), (cellBits, w)), srcBase + j)
    writePackedGenProg ((((base, arenaOff), (cellBits, w)), dstBase + j), v)
    pure (j + 1)

private def copyCellLoop
    (d : (((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ :=
  Realization.iterate copyCellStep d.1.1 d.2 d.1.2

/-- Remove slab `a.k` from class `a.cl` by copying the last slab into slot `a.k` (when
`a.k + 1 < cnt`) and reclaiming the tail page when it becomes empty. -/
def swapRemoveSlabProg (a : SlabRemoveArgs) : Memory.Prog (ℕ × ℕ) :=
  let c := a.cfg
  if a.cl < c.numClasses ∧ 0 < a.spp ∧ a.spp ≤ c.maxSlabsPerPage ∧
      a.sc ≤ c.pageCells / a.spp then do
    let cnt ← readPackedGenProg (((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl)
    if 0 < cnt ∧ a.k < cnt then do
      let kLast := cnt - 1
      let pLast := kLast / a.spp
      let sLast := kLast % a.spp
      if pLast < c.maxPages then do
        let pgLast ← readPackedGenProg
          (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + pLast)
        if pgLast < c.maxPages then do
          let ret ←
            if a.k < kLast then do
              let pDst := a.k / a.spp
              let sDst := a.k % a.spp
              if pDst < c.maxPages then do
                let pgDst ← readPackedGenProg
                  (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + pDst)
                if pgDst < c.maxPages then do
                  let lastOwn ← readPackedGenProg
                    (((c.base, c.ownerOff), (c.ownerBits, c.w)),
                      pgLast * c.maxSlabsPerPage + sLast)
                  writePackedGenProg
                    ((((c.base, c.ownerOff), (c.ownerBits, c.w)),
                      pgDst * c.maxSlabsPerPage + sDst), lastOwn)
                  let _ ← copyCellLoop
                    ((((((c.base, c.arenaOff), (c.cellBits, c.w)),
                      pgLast * c.pageCells + sLast * a.sc),
                      pgDst * c.pageCells + sDst * a.sc), 0), a.sc)
                  pure (1, lastOwn)
                else pure (0, 0)
              else pure (0, 0)
            else pure (0, 0)
          writePackedGenProg ((((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl), kLast)
          if sLast = 0 then
            poolPushProg ⟨c.base, c.freeHeadOff, c.freeNextOff, c.ptrBits, c.w, pgLast⟩
          else pure ()
          pure ret
        else pure (0, 0)
      else pure (0, 0)
    else pure (0, 0)
  else pure (0, 0)

/-! ## Section 5: `FramedTriple` Specifications -/

/-- Framed specification for `hasPageQuotaProg`: reads `freeHead` and `bump` in cost `2` with no
writes and returns `1` iff `totalPages c.numClasses g sl < c.maxPages`. -/
theorem framedTriple_hasPageQuotaProg {w : ℕ} {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w c)
    (hall : c.Allocated s) (hrep : SlabPoolRep c g sl s.mem) :
    Memory.FramedTriple w s (hasPageQuotaProg c) 2 ∅ fun r s' =>
      r = (if totalPages c.numClasses g sl < c.maxPages then 1 else 0) ∧ s' = s := by
  have _ := henv.w_pos
  have ha0 : c.base + c.freeHeadOff < s.frontier := hall 0
  have ha1 : c.base + c.bumpOff < s.frontier := hall 1
  unfold hasPageQuotaProg
  framed_walk
  all_goals
    have hq := hrep.1.hasQuota_iff
    rw [hrep.card_activePages_eq_totalPages] at hq
    split_ifs <;> simp_all

/-- Framed specification for `readOwnerProg`: reads the owner of slab `a.k` in class `a.cl` in
cost `4` with no writes. -/
theorem framedTriple_readOwnerProg {w : ℕ} {a : SlabSlotArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w a.cfg)
    (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem) (hgeom : GeomValid a.cfg g)
    (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1)
    (hk : a.k < (sl a.cl).length) :
    Memory.FramedTriple w s (readOwnerProg a) 4 ∅ fun r s' =>
      r = (sl a.cl)[a.k].owner ∧ s' = s := by
  let c := a.cfg
  obtain ⟨hspp_pos, hspp_le, _⟩ := hgeom a.cl hcl
  obtain ⟨hp_lt, hcp_idx, hpg_lt⟩ := hrep.pg_lt hgeom hcl hk
  rw [← hspp] at hp_lt hcp_idx hpg_lt
  have hown_idx : readPacked (c.base + c.clsPageOff) c.ptrBits c.w s.mem
      (a.cl * c.maxPages + a.k / a.spp) * c.maxSlabsPerPage + a.k % a.spp <
      c.maxPages * c.maxSlabsPerPage := by
    have hmod : a.k % a.spp < a.spp := Nat.mod_lt _ (hspp ▸ hspp_pos)
    nlinarith
  dsimp only [readOwnerProg]
  rw [ite_eq_left ⟨hcl, hspp ▸ hspp_pos, hspp ▸ hspp_le⟩, ite_eq_left hp_lt]
  change Memory.FramedTriple w s _ (2 + 2) _ _
  refine FramedTriple.call_eq (framedTriple_slabRead .clsPage henv hall hcp_idx)
    (Set.empty_subset _) ?_
  dsimp only [SlabSlot.off, SlabSlot.bits]
  rw [ite_eq_left hpg_lt]
  refine FramedTriple.call_eq_tail (framedTriple_slabRead .owner henv hall hown_idx)
    (Set.empty_subset _) ⟨?_, rfl⟩
  have hslot := (hrep.2.2.2 a.cl hcl a.k hk).2.2.1
  rwa [← hspp] at hslot

private theorem slab_cell_indices {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {m : ℕ → ℕ} {cl spp sc k j : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hcl : cl < c.numClasses)
    (hspp : spp = (g cl).1) (hsc : sc = (g cl).2) (hk : k < (sl cl).length)
    (hj : j < (sl cl)[k].cells.length) :
    j < sc ∧ sc ≤ c.pageCells / spp ∧ k / spp < c.maxPages ∧
    cl * c.maxPages + k / spp < c.numClasses * c.maxPages ∧
    readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl * c.maxPages + k / spp) < c.maxPages ∧
    readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl * c.maxPages + k / spp) * c.pageCells +
      k % spp * sc + j < c.maxPages * c.pageCells := by
  obtain ⟨hspp_pos, _, hmul_le⟩ := hgeom cl hcl
  have hj_sc : j < sc := hsc ▸ (hrep.2.2.2 cl hcl k hk).2.1 ▸ hj
  have hsc_div : sc ≤ c.pageCells / spp :=
    (Nat.le_div_iff_mul_le (hspp ▸ hspp_pos)).mpr (by
      rw [hspp, hsc, Nat.mul_comm]
      exact hmul_le)
  obtain ⟨hp_lt, hcp_idx, hpg_lt⟩ := hrep.pg_lt hgeom hcl hk
  rw [← hspp] at hp_lt hcp_idx hpg_lt
  have har_idx : readPacked (c.base + c.clsPageOff) c.ptrBits c.w m
      (cl * c.maxPages + k / spp) * c.pageCells + k % spp * sc + j <
      c.maxPages * c.pageCells := by
    have h1 : (k % spp + 1) * sc ≤ spp * sc :=
      Nat.mul_le_mul_right _ (Nat.mod_lt _ (hspp ▸ hspp_pos))
    have h2 : spp * sc ≤ c.pageCells := by
      rw [hspp, hsc]
      exact hmul_le
    nlinarith
  exact ⟨hj_sc, hsc_div, hp_lt, hcp_idx, hpg_lt, har_idx⟩

/-- Framed specification for `readCellProg`: reads cell `a.j` of slab `a.k` in class `a.cl` in
cost `4` with no writes. -/
theorem framedTriple_readCellProg {w : ℕ} {a : SlabCellArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w a.cfg)
    (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem) (hgeom : GeomValid a.cfg g)
    (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1) (hsc : a.sc = (g a.cl).2)
    (hk : a.k < (sl a.cl).length)
    (hj : a.j < (sl a.cl)[a.k].cells.length) :
    Memory.FramedTriple w s (readCellProg a) 4 ∅ fun r s' =>
      r = (sl a.cl)[a.k].cells[a.j] ∧ s' = s := by
  let c := a.cfg
  obtain ⟨hspp_pos, hspp_le, _⟩ := hgeom a.cl hcl
  obtain ⟨hj_sc, hsc_div, hp_lt, hcp_idx, hpg_lt, har_idx⟩ :=
    slab_cell_indices hrep hgeom hcl hspp hsc hk hj
  dsimp only [readCellProg]
  rw [ite_eq_left ⟨hcl, hspp ▸ hspp_pos, hspp ▸ hspp_le, hsc_div, hj_sc⟩, ite_eq_left hp_lt]
  change Memory.FramedTriple w s _ (2 + 2) _ _
  refine FramedTriple.call_eq (framedTriple_slabRead .clsPage henv hall hcp_idx)
    (Set.empty_subset _) ?_
  dsimp only [SlabSlot.off, SlabSlot.bits]
  rw [ite_eq_left hpg_lt]
  refine FramedTriple.call_eq_tail (framedTriple_slabRead .arena henv hall har_idx)
    (Set.empty_subset _) ⟨?_, rfl⟩
  have hcell := ((hrep.2.2.2 a.cl hcl a.k hk).2.2.2 a.j hj).2
  rwa [← hspp, ← hsc] at hcell

private theorem slab_owner_idx_lt {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    (hgeom : GeomValid c g) {cl k pg : ℕ} (hcl : cl < c.numClasses) (hpg : pg < c.maxPages) :
    pg * c.maxSlabsPerPage + k % (g cl).1 < c.maxPages * c.maxSlabsPerPage := by
  have hm_lt : k % (g cl).1 < c.maxSlabsPerPage :=
    lt_of_lt_of_le (Nat.mod_lt _ (hgeom cl hcl).1) (hgeom cl hcl).2.1
  nlinarith

private theorem slab_arena_idx_lt {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    (hgeom : GeomValid c g) {cl k j pg : ℕ} (hcl : cl < c.numClasses) (hpg : pg < c.maxPages)
    (hj : j < (g cl).2) :
    pg * c.pageCells + k % (g cl).1 * (g cl).2 + j < c.maxPages * c.pageCells := by
  have h1 : (k % (g cl).1 + 1) * (g cl).2 ≤ (g cl).1 * (g cl).2 :=
    Nat.mul_le_mul_right _ (Nat.mod_lt _ (hgeom cl hcl).1)
  have h2 := (hgeom cl hcl).2.2
  nlinarith

private theorem slab_owner_slot_ne {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {cp : ℕ → ℕ} (hgeom : GeomValid c g)
    (hinj : ∀ cl₁ < c.numClasses, ∀ cl₂ < c.numClasses,
      ∀ p₁ < classPages (sl cl₁).length (g cl₁).1,
      ∀ p₂ < classPages (sl cl₂).length (g cl₂).1,
      cp (cl₁ * c.maxPages + p₁) = cp (cl₂ * c.maxPages + p₂) → cl₁ = cl₂ ∧ p₁ = p₂)
    {cl₁ cl₂ k₁ k₂ : ℕ} (hcl₁ : cl₁ < c.numClasses) (hcl₂ : cl₂ < c.numClasses)
    (hk₁ : k₁ < (sl cl₁).length) (hk₂ : k₂ < (sl cl₂).length) (hne : cl₁ ≠ cl₂ ∨ k₁ ≠ k₂) :
    cp (cl₁ * c.maxPages + k₁ / (g cl₁).1) * c.maxSlabsPerPage + k₁ % (g cl₁).1 ≠
      cp (cl₂ * c.maxPages + k₂ / (g cl₂).1) * c.maxSlabsPerPage + k₂ % (g cl₂).1 := by
  intro heq
  obtain ⟨hspp₁, hle₁, _⟩ := hgeom cl₁ hcl₁
  obtain ⟨hspp₂, hle₂, _⟩ := hgeom cl₂ hcl₂
  obtain ⟨hm, hq⟩ := Nat.eq_of_add_mul_eq
    (lt_of_lt_of_le (Nat.mod_lt _ hspp₁) hle₁) (lt_of_lt_of_le (Nat.mod_lt _ hspp₂) hle₂)
    ((Nat.add_comm _ _).trans (heq.trans (Nat.add_comm _ _)))
  obtain ⟨hcl_eq, hp_eq⟩ := hinj cl₁ hcl₁ cl₂ hcl₂ (k₁ / (g cl₁).1)
    (div_lt_classPages hspp₁ hk₁) (k₂ / (g cl₂).1) (div_lt_classPages hspp₂ hk₂) hq
  subst hcl_eq
  have hk_eq : k₁ = k₂ := by
    rw [← Nat.div_add_mod k₁ (g cl₁).1, ← Nat.div_add_mod k₂ (g cl₁).1, hp_eq, hm]
  rcases hne with h | h
  · exact h rfl
  · exact h hk_eq

private theorem slab_arena_slot_ne {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {cp : ℕ → ℕ} (hgeom : GeomValid c g)
    (hinj : ∀ cl₁ < c.numClasses, ∀ cl₂ < c.numClasses,
      ∀ p₁ < classPages (sl cl₁).length (g cl₁).1,
      ∀ p₂ < classPages (sl cl₂).length (g cl₂).1,
      cp (cl₁ * c.maxPages + p₁) = cp (cl₂ * c.maxPages + p₂) → cl₁ = cl₂ ∧ p₁ = p₂)
    {cl₁ cl₂ k₁ k₂ j₁ j₂ : ℕ} (hcl₁ : cl₁ < c.numClasses) (hcl₂ : cl₂ < c.numClasses)
    (hk₁ : k₁ < (sl cl₁).length) (hk₂ : k₂ < (sl cl₂).length)
    (hj₁ : j₁ < (g cl₁).2) (hj₂ : j₂ < (g cl₂).2)
    (hne : (cl₁ ≠ cl₂ ∨ k₁ ≠ k₂) ∨ j₁ ≠ j₂) :
    cp (cl₁ * c.maxPages + k₁ / (g cl₁).1) * c.pageCells + k₁ % (g cl₁).1 * (g cl₁).2 + j₁ ≠
      cp (cl₂ * c.maxPages + k₂ / (g cl₂).1) * c.pageCells + k₂ % (g cl₂).1 * (g cl₂).2 + j₂ := by
  intro heq
  obtain ⟨hspp₁, _, hmul₁⟩ := hgeom cl₁ hcl₁
  obtain ⟨hspp₂, _, hmul₂⟩ := hgeom cl₂ hcl₂
  have hb₁ : k₁ % (g cl₁).1 * (g cl₁).2 + j₁ < c.pageCells := by
    have := Nat.mul_le_mul_right (g cl₁).2 (Nat.mod_lt k₁ hspp₁)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this
    omega
  have hb₂ : k₂ % (g cl₂).1 * (g cl₂).2 + j₂ < c.pageCells := by
    have := Nat.mul_le_mul_right (g cl₂).2 (Nat.mod_lt k₂ hspp₂)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this
    omega
  rw [Nat.add_assoc _ (_ * _), Nat.add_assoc _ (_ * _)] at heq
  obtain ⟨hoff, hq⟩ := Nat.eq_of_add_mul_eq hb₁ hb₂
    ((Nat.add_comm _ _).trans (heq.trans (Nat.add_comm _ _)))
  obtain ⟨hcl_eq, hp_eq⟩ := hinj cl₁ hcl₁ cl₂ hcl₂ (k₁ / (g cl₁).1)
    (div_lt_classPages hspp₁ hk₁) (k₂ / (g cl₂).1) (div_lt_classPages hspp₂ hk₂) hq
  subst hcl_eq
  obtain ⟨hj_eq, hm⟩ := Nat.eq_of_add_mul_eq hj₁ hj₂
    ((Nat.add_comm _ _).trans (hoff.trans (Nat.add_comm _ _)))
  have hk_eq : k₁ = k₂ := by
    rw [← Nat.div_add_mod k₁ (g cl₁).1, ← Nat.div_add_mod k₂ (g cl₁).1, hp_eq, hm]
  rcases hne with (h | h) | h
  · exact h rfl
  · exact h hk_eq
  · exact h hj_eq

private theorem slabPoolRep_writeCell_unchanged_slot {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hv : SlabView.Matches c v m)
    (hinj_v : ∀ c1 < c.numClasses, ∀ c2 < c.numClasses,
      ∀ p1 < classPages (sl c1).length (g c1).1, ∀ p2 < classPages (sl c2).length (g c2).1,
      v.cp (c1 * c.maxPages + p1) = v.cp (c2 * c.maxPages + p2) → c1 = c2 ∧ p1 = p2)
    (hcp_eq : ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p))
    {cl k j val cl' k' : ℕ} (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hj_sc : j < (g cl).2) (hcl' : cl' < c.numClasses) (hk' : k' < (sl cl').length)
    (hne_slot : cl' ≠ cl ∨ k' ≠ k) :
    let e := (sl cl')[k']
    let pg := v.cp (cl' * c.maxPages + k' / (g cl').1)
    let s := k' % (g cl').1
    let sc := (g cl').2
    let idxW := v.cp (cl * c.maxPages + k / (g cl).1) * c.pageCells +
      k % (g cl).1 * (g cl).2 + j
    e.owner < 2 ^ c.ownerBits ∧ e.cells.length = sc ∧
      v.ow (pg * c.maxSlabsPerPage + s) = e.owner ∧
      ∀ (j' : ℕ) (hj' : j' < e.cells.length), e.cells[j'] < 2 ^ c.cellBits ∧
        Function.update v.ar idxW val (pg * c.pageCells + s * sc + j') = e.cells[j'] := by
  have hslot_old := hrep.2.2.2 cl' hcl' k' hk'
  have hpg_eq := hcp_eq cl' hcl' (k' / (g cl').1) (div_lt_classPages (hgeom cl' hcl').1 hk')
  have hpg_lt : v.cp (cl' * c.maxPages + k' / (g cl').1) < c.maxPages := by
    rw [← hpg_eq]
    rcases hrep.1 with ⟨_, _, _, hact, hbp, _⟩
    refine lt_of_lt_of_le (hact _ ?_) hbp
    simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨cl', hcl', k' / (g cl').1, div_lt_classPages (hgeom cl' hcl').1 hk', rfl⟩
  refine ⟨hslot_old.1, hslot_old.2.1,
    (hv.2.2.2.2.2.1 _ (slab_owner_idx_lt hgeom hcl' hpg_lt)).symm.trans (hpg_eq ▸ hslot_old.2.2.1),
    fun j' hj' => ?_⟩
  have hne := slab_arena_slot_ne hgeom hinj_v hcl' hcl hk' hk (hslot_old.2.1 ▸ hj') hj_sc
    (Or.inl hne_slot)
  rw [Function.update_of_ne hne]
  exact ⟨(hslot_old.2.2.2 j' hj').1,
    (hv.2.2.2.2.2.2 _ (slab_arena_idx_lt hgeom hcl' hpg_lt (hslot_old.2.1 ▸ hj'))).symm.trans
      (hpg_eq ▸ (hslot_old.2.2.2 j' hj').2)⟩

private theorem slabPoolRep_writeCell_self {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ} {cl k j val : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hv : SlabView.Matches c v m)
    (hcl : cl < c.numClasses) (hk : k < (sl cl).length) (hj : j < (sl cl)[k].cells.length)
    (hval : val < 2 ^ c.cellBits) :
    let e := ((sl cl).set k ((sl cl)[k].setCell j val))[k]'(by
      rw [List.length_set]
      exact hk)
    let pg := v.cp (cl * c.maxPages + k / (g cl).1)
    let s := k % (g cl).1
    let sc := (g cl).2
    let idxW := pg * c.pageCells + s * sc + j
    e.owner < 2 ^ c.ownerBits ∧ e.cells.length = sc ∧ v.ow (pg * c.maxSlabsPerPage + s) = e.owner ∧
      ∀ (j' : ℕ) (hj' : j' < e.cells.length), e.cells[j'] < 2 ^ c.cellBits ∧
        Function.update v.ar idxW val (pg * c.pageCells + s * sc + j') = e.cells[j'] := by
  have hslot_old := hrep.2.2.2 cl hcl k hk
  have hpg_lt : v.cp (cl * c.maxPages + k / (g cl).1) < c.maxPages := by
    have hcp_eq := hv.2.2.2.2.1 (cl * c.maxPages + k / (g cl).1) (by
      have := lt_of_lt_of_le (div_lt_classPages (hgeom cl hcl).1 hk)
        (classPages_le_maxPages hrep hcl)
      nlinarith)
    rw [← hcp_eq]
    rcases hrep.1 with ⟨_, _, _, hact, hbp, _⟩
    refine lt_of_lt_of_le (hact _ ?_) hbp
    simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨cl, hcl, k / (g cl).1, div_lt_classPages (hgeom cl hcl).1 hk, rfl⟩
  have hpg_eq := hv.2.2.2.2.1 (cl * c.maxPages + k / (g cl).1) (by
    have := lt_of_lt_of_le (div_lt_classPages (hgeom cl hcl).1 hk) (classPages_le_maxPages hrep hcl)
    nlinarith)
  dsimp only
  simp only [List.getElem_set_self (by simpa [List.length_set] using hk), SlabEntry.setCell]
  refine ⟨hslot_old.1, by rw [List.length_set, hslot_old.2.1], ?_, fun j' hj' => ?_⟩
  · rw [← hv.2.2.2.2.2.1 _ (slab_owner_idx_lt hgeom hcl hpg_lt), ← hpg_eq]
    exact hslot_old.2.2.1
  · by_cases hj_eq : j' = j
    · subst hj_eq
      rw [List.getElem_set_self (by simpa [List.length_set] using hj), Function.update_self]
      exact ⟨hval, rfl⟩
    · rw [List.getElem_set_ne (Ne.symm hj_eq), Function.update_of_ne (by omega)]
      have hj'_sc : j' < (g cl).2 := by
        rw [List.length_set] at hj'
        exact hslot_old.2.1 ▸ hj'
      refine ⟨(hslot_old.2.2.2 j' (by simpa [List.length_set] using hj')).1, ?_⟩
      rw [← hv.2.2.2.2.2.2 _ (slab_arena_idx_lt hgeom hcl hpg_lt hj'_sc), ← hpg_eq]
      exact (hslot_old.2.2.2 j' (by simpa [List.length_set] using hj')).2

private theorem SlabView.cp_eq_of_rep {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ} (hrep : SlabPoolRep c g sl m)
    (hv : SlabView.Matches c v m) :
    ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p) := fun cl' hcl' p hp =>
  hv.2.2.2.2.1 _ (by
    have := lt_of_lt_of_le hp (classPages_le_maxPages hrep hcl')
    nlinarith)

private theorem SlabView.cp_inj_of_rep {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ} (hrep : SlabPoolRep c g sl m)
    (hcp_eq : ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p)) :
    ∀ c1 < c.numClasses, ∀ c2 < c.numClasses,
      ∀ p1 < classPages (sl c1).length (g c1).1, ∀ p2 < classPages (sl c2).length (g c2).1,
      v.cp (c1 * c.maxPages + p1) = v.cp (c2 * c.maxPages + p2) → c1 = c2 ∧ p1 = p2 :=
  fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq => hrep.2.2.1 c1 hc1 c2 hc2 p1 hp1 p2 hp2
    ((hcp_eq c1 hc1 p1 hp1).trans (heq.trans (hcp_eq c2 hc2 p2 hp2).symm))

private theorem slabPoolRep_writeCell_view {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m m' : ℕ → ℕ} {cl spp sc k j val : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hv : SlabView.Matches c v m) (hcl : cl < c.numClasses)
    (hspp : spp = (g cl).1) (hsc : sc = (g cl).2) (hk : k < (sl cl).length)
    (hj : j < (sl cl)[k].cells.length) (hval : val < 2 ^ c.cellBits)
    (hm' : let idx := v.cp (cl * c.maxPages + k / spp) * c.pageCells + k % spp * sc + j
      SlabView.Matches c { v with ar := Function.update v.ar idx val } m') :
    SlabPoolRep c g (Function.update sl cl ((sl cl).set k ((sl cl)[k].setCell j val))) m' := by
  have hlen_fn : ∀ cl',
      (Function.update sl cl ((sl cl).set k ((sl cl)[k].setCell j val)) cl').length =
      (sl cl').length := by
    intro cl'
    by_cases h : cl' = cl
    · subst h
      rw [Function.update_self, List.length_set]
    · rw [Function.update_of_ne h]
  have hcp_eq := SlabView.cp_eq_of_rep hrep hv
  have hinj_v := SlabView.cp_inj_of_rep hrep hcp_eq
  refine SlabPoolRep.congr_view hgeom hm' ?_ (fun cl' hcl' => by
    rw [hlen_fn]
    exact (hv.2.2.2.1 cl' hcl').symm.trans (hrep.2.1 cl' hcl'))
    (fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq => by
      rw [hlen_fn] at hp1 hp2
      exact hinj_v c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq) fun cl' hcl' k' hk' => ?_
  · have hact_eq : ((Finset.range c.numClasses).biUnion fun cl' =>
        (Finset.range (classPages (Function.update sl cl
          ((sl cl).set k ((sl cl)[k].setCell j val)) cl').length (g cl').1)).image fun p =>
          v.cp (cl' * c.maxPages + p)) = activePages c g sl m := by
      ext pg
      simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨cl', hcl', p, hp, rfl⟩
        rw [hlen_fn] at hp
        exact ⟨cl', hcl', p, hp, hcp_eq cl' hcl' p hp⟩
      · rintro ⟨cl', hcl', p, hp, rfl⟩
        exact ⟨cl', hcl', p, hlen_fn cl' ▸ hp, (hcp_eq cl' hcl' p hp).symm⟩
    rcases hrep.1 with ⟨_, _, _, _, hle, _⟩
    rw [hact_eq, ← hv.1, ← hv.2.1]
    exact hrep.1.congr_next (fun x hx _ => hv.2.2.1 x (lt_of_lt_of_le hx (hv.2.1 ▸ hle)))
  · have hj_sc : j < (g cl).2 := (hrep.2.2.2 cl hcl k hk).2.1 ▸ hj
    by_cases hcl_eq : cl' = cl
    · subst hcl_eq
      simp only [Function.update_self] at hk' ⊢
      by_cases hk_eq : k' = k
      · subst hk_eq
        rw [hspp, hsc]
        exact slabPoolRep_writeCell_self hrep hgeom hv hcl hk hj hval
      · simp only [List.getElem_set_ne (Ne.symm hk_eq)]
        rw [hspp, hsc]
        exact slabPoolRep_writeCell_unchanged_slot hrep hgeom hv hinj_v hcp_eq hcl hk hj_sc
          hcl' (by simpa [List.length_set] using hk') (Or.inr hk_eq)
    · simp only [Function.update_of_ne hcl_eq] at hk' ⊢
      rw [hspp, hsc]
      exact slabPoolRep_writeCell_unchanged_slot hrep hgeom hv hinj_v hcp_eq hcl hk hj_sc
        hcl' hk' (Or.inl hcl_eq)

/-- Framed specification for `writeCellProg`: sets cell `a.j` of slab `a.k` in class `a.cl` to
`a.v`, preserves the frontier and `WellFormed w`, and runs in cost at most `6`. -/
theorem framedTriple_writeCellProg {w : ℕ} {a : SlabWriteArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w a.cfg)
    (hwf : Memory.WellFormed w s) (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem)
    (hgeom : GeomValid a.cfg g) (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1)
    (hsc : a.sc = (g a.cl).2) (hk : a.k < (sl a.cl).length)
    (hj : a.j < (sl a.cl)[a.k].cells.length) (hval : a.v < 2 ^ a.cfg.cellBits) :
    Memory.FramedTriple w s (writeCellProg a) 6 a.cfg.footprint fun _ s' =>
      SlabPoolRep a.cfg g
        (Function.update sl a.cl ((sl a.cl).set a.k ((sl a.cl)[a.k].setCell a.j a.v))) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  let c := a.cfg
  let v := SlabView.ofMem c s.mem
  have hv : SlabView.Matches c v s.mem := SlabView.ofMem_matches c s.mem
  obtain ⟨hspp_pos, hspp_le, _⟩ := hgeom a.cl hcl
  obtain ⟨hj_sc, hsc_div, hp_lt, hcp_idx, hpg_lt, har_idx⟩ :=
    slab_cell_indices hrep hgeom hcl hspp hsc hk hj
  rw [hv.2.2.2.2.1 _ hcp_idx] at hpg_lt har_idx
  dsimp only [writeCellProg]
  rw [ite_eq_left ⟨hcl, hspp ▸ hspp_pos, hspp ▸ hspp_le, hsc_div, hj_sc⟩, ite_eq_left hp_lt]
  change Memory.FramedTriple w s _ (2 + 4) _ _
  refine FramedTriple.call_eq (framedTriple_slabRead .clsPage henv hall hcp_idx)
    (Set.empty_subset _) ?_
  dsimp only [SlabSlot.off, SlabSlot.bits]
  rw [hv.2.2.2.2.1 _ hcp_idx, ite_eq_left hpg_lt]
  refine (framedTriple_slabWrite .arena henv hwf hall hv har_idx hval).mono le_rfl
    fun _ s' ⟨hfr', hwf', hv'⟩ => ?_
  exact ⟨slabPoolRep_writeCell_view hrep hgeom hv hcl hspp hsc hk hj hval hv', hfr', hwf'⟩

private theorem div_eq_classPages_of_mod_eq_zero {cnt spp : ℕ} (hspp : 0 < spp)
    (hmod : cnt % spp = 0) : cnt / spp = classPages cnt spp := by
  by_cases h0 : cnt = 0
  · subst h0
    simp [classPages]
  · have hq := Nat.div_add_mod cnt spp
    have hpos : 0 < cnt / spp := by
      rcases Nat.eq_zero_or_pos (cnt / spp) with hd | hd
      · rw [hd, hmod] at hq
        omega
      · exact hd
    simp only [classPages, ite_eq_right h0, div_pred_of_mod_eq_zero hspp h0 hmod]
    omega

private theorem classPages_lt_of_mod_ne_zero {cnt spp : ℕ} (hspp : 0 < spp)
    (hmod : cnt % spp ≠ 0) : cnt / spp < classPages cnt spp := by
  have h0 : cnt ≠ 0 := by
    intro h
    subst h
    exact hmod (Nat.zero_mod spp)
  have hq := Nat.div_add_mod cnt spp
  have hm_pos : 0 < cnt % spp := Nat.pos_of_ne_zero hmod
  have hsub : cnt - 1 = spp * (cnt / spp) + (cnt % spp - 1) := by omega
  simp only [classPages, ite_eq_right h0]
  rw [hsub, Nat.mul_add_div hspp,
    Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.mod_lt cnt hspp)), Nat.add_zero]
  exact Nat.lt_succ_self _

private theorem slab_alloc_activePages_eq {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {m : ℕ → ℕ} {v₁ v₂ : SlabView} {cl spp pg : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hcl : cl < c.numClasses)
    (hspp : spp = (g cl).1) (hmod : (sl cl).length % spp = 0)
    (hp_lt : (sl cl).length / spp < c.maxPages)
    (hcp₁ : ∀ i < c.numClasses * c.maxPages,
      v₁.cp i = readPacked (c.base + c.clsPageOff) c.ptrBits c.w m i)
    (hcp₂ : ∀ i < c.numClasses * c.maxPages,
      v₂.cp i = Function.update v₁.cp (cl * c.maxPages + (sl cl).length / spp) pg i) :
    ((Finset.range c.numClasses).biUnion fun cl' =>
      (Finset.range (if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
        else classPages (sl cl').length (g cl').1)).image fun q => v₂.cp (cl' * c.maxPages + q)) =
      insert pg (activePages c g sl m) := by
  have hp_eq : (sl cl).length / spp = classPages (sl cl).length (g cl).1 :=
    hspp ▸ div_eq_classPages_of_mod_eq_zero (hspp ▸ (hgeom cl hcl).1) hmod
  have hcp_idx : cl * c.maxPages + (sl cl).length / spp < c.numClasses * c.maxPages := by nlinarith
  ext x
  simp only [activePages, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨cl', hcl', q, hq, rfl⟩
    by_cases hc_eq : cl' = cl
    · rcases hc_eq with rfl
      simp only [ite_true, classPages_succ (hgeom cl' hcl').1, hspp ▸ hmod] at hq
      by_cases hq_eq : q = classPages (sl cl').length (g cl').1
      · subst hq_eq
        left
        rw [hcp₂ _ (by
          rw [← hp_eq]
          exact hcp_idx), ← hp_eq, Function.update_self]
      · right
        have hq_lt : q < classPages (sl cl').length (g cl').1 := by omega
        have hne : cl' * c.maxPages + q ≠ cl' * c.maxPages + (sl cl').length / spp := by
          rw [hp_eq]
          omega
        refine ⟨cl', hcl', q, hq_lt, ?_⟩
        have hcp_le := classPages_le_maxPages hrep hcl'
        rw [hcp₂ _ (by nlinarith), Function.update_of_ne hne]
        exact (hcp₁ _ (by nlinarith)).symm
    · simp only [ite_eq_right hc_eq] at hq
      right
      have hql := lt_of_lt_of_le hq (classPages_le_maxPages hrep hcl')
      have hne : cl' * c.maxPages + q ≠ cl * c.maxPages + (sl cl).length / spp := by
        intro heq
        obtain ⟨_, hc'⟩ := Nat.eq_of_add_mul_eq hql hp_lt
          ((Nat.add_comm _ _).trans (heq.trans (Nat.add_comm _ _)))
        exact hc_eq hc'
      refine ⟨cl', hcl', q, hq, ?_⟩
      rw [hcp₂ _ (by nlinarith), Function.update_of_ne hne]
      exact (hcp₁ _ (by nlinarith)).symm
  · rintro (rfl | ⟨cl', hcl', q, hq, rfl⟩)
    · refine ⟨cl, hcl, (sl cl).length / spp, ?_, ?_⟩
      · simp only [ite_true, classPages_succ (hgeom cl hcl).1, hspp ▸ hmod]
        omega
      · exact (hcp₂ _ hcp_idx).trans (Function.update_self _ _ _)
    · have hql := lt_of_lt_of_le hq (classPages_le_maxPages hrep hcl')
      refine ⟨cl', hcl', q, ?_, ?_⟩
      · split_ifs with hc_eq
        · subst hc_eq
          rw [classPages_succ (hgeom cl' hcl').1, ite_eq_left (hspp ▸ hmod)]
          omega
        · exact hq
      · have hne : cl' * c.maxPages + q ≠ cl * c.maxPages + (sl cl).length / spp := by
          intro heq
          obtain ⟨hq', hc'⟩ := Nat.eq_of_add_mul_eq hql hp_lt
            ((Nat.add_comm _ _).trans (heq.trans (Nat.add_comm _ _)))
          subst hc'
          rw [hp_eq] at hq'
          omega
        rw [hcp₂ _ (by nlinarith), Function.update_of_ne hne]
        exact hcp₁ _ (by nlinarith)

private theorem slab_alloc_cp_val_old {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {m : ℕ → ℕ} {v₁ v₂ : SlabView} {cl spp pg cl' q : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hcl : cl < c.numClasses)
    (hspp : spp = (g cl).1) (hmod : (sl cl).length % spp = 0)
    (hp_lt : (sl cl).length / spp < c.maxPages)
    (hcp₁ : ∀ i < c.numClasses * c.maxPages,
      v₁.cp i = readPacked (c.base + c.clsPageOff) c.ptrBits c.w m i)
    (hcp₂ : ∀ i < c.numClasses * c.maxPages,
      v₂.cp i = Function.update v₁.cp (cl * c.maxPages + (sl cl).length / spp) pg i)
    (hcl' : cl' < c.numClasses)
    (hq : q < (if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
      else classPages (sl cl').length (g cl').1))
    (hne : cl' ≠ cl ∨ q ≠ (sl cl).length / spp) :
    q < classPages (sl cl').length (g cl').1 ∧
      v₂.cp (cl' * c.maxPages + q) =
        readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + q) := by
  have hp_eq : (sl cl).length / spp = classPages (sl cl).length (g cl).1 :=
    hspp ▸ div_eq_classPages_of_mod_eq_zero (hspp ▸ (hgeom cl hcl).1) hmod
  have hq_old : q < classPages (sl cl').length (g cl').1 := by
    by_cases hc : cl' = cl
    · subst hc
      simp only [ite_true, classPages_succ (hgeom cl' hcl').1, hspp ▸ hmod] at hq
      have hqne : q ≠ classPages (sl cl').length (g cl').1 := by
        rcases hne with h | h
        · exact absurd rfl h
        · rw [← hp_eq]
          exact h
      omega
    · simpa only [ite_eq_right hc] using hq
  have hql := lt_of_lt_of_le hq_old (classPages_le_maxPages hrep hcl')
  have hidx_ne : cl' * c.maxPages + q ≠ cl * c.maxPages + (sl cl).length / spp := by
    intro heq
    obtain ⟨hq', hc'⟩ := Nat.eq_of_add_mul_eq hql hp_lt
      ((Nat.add_comm _ _).trans (heq.trans (Nat.add_comm _ _)))
    rcases hne with h | h
    · exact h hc'
    · exact h hq'
  refine ⟨hq_old, ?_⟩
  rw [hcp₂ _ (by nlinarith), Function.update_of_ne hidx_ne]
  exact hcp₁ _ (by nlinarith)

private theorem slab_alloc_cp_inj {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {m : ℕ → ℕ} {v₁ v₂ : SlabView} {cl spp pg : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hcl : cl < c.numClasses)
    (hspp : spp = (g cl).1) (hmod : (sl cl).length % spp = 0)
    (hp_lt : (sl cl).length / spp < c.maxPages) (hpg_act : pg ∉ activePages c g sl m)
    (hcp₁ : ∀ i < c.numClasses * c.maxPages,
      v₁.cp i = readPacked (c.base + c.clsPageOff) c.ptrBits c.w m i)
    (hcp₂ : ∀ i < c.numClasses * c.maxPages,
      v₂.cp i = Function.update v₁.cp (cl * c.maxPages + (sl cl).length / spp) pg i) :
    ∀ c1 < c.numClasses, ∀ c2 < c.numClasses,
      ∀ p1 < (if c1 = cl then classPages ((sl cl).length + 1) (g cl).1
        else classPages (sl c1).length (g c1).1),
      ∀ p2 < (if c2 = cl then classPages ((sl cl).length + 1) (g cl).1
        else classPages (sl c2).length (g c2).1),
      v₂.cp (c1 * c.maxPages + p1) = v₂.cp (c2 * c.maxPages + p2) → c1 = c2 ∧ p1 = p2 := by
  intro c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq
  have hcp_idx : cl * c.maxPages + (sl cl).length / spp < c.numClasses * c.maxPages := by nlinarith
  have hnew : v₂.cp (cl * c.maxPages + (sl cl).length / spp) = pg :=
    (hcp₂ _ hcp_idx).trans (Function.update_self _ _ _)
  by_cases h1 : c1 = cl ∧ p1 = (sl cl).length / spp
  · by_cases h2 : c2 = cl ∧ p2 = (sl cl).length / spp
    · exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · obtain ⟨hp2_old, hv2_eq⟩ := slab_alloc_cp_val_old hrep hgeom hcl hspp hmod hp_lt hcp₁ hcp₂
        hc2 hp2 (not_and_or.mp h2)
      exfalso
      apply hpg_act
      have h1' : v₂.cp (c1 * c.maxPages + p1) = pg := h1.1 ▸ h1.2 ▸ hnew
      rw [← h1', heq, hv2_eq]
      simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      exact ⟨c2, hc2, p2, hp2_old, rfl⟩
  · obtain ⟨hp1_old, hv1_eq⟩ := slab_alloc_cp_val_old hrep hgeom hcl hspp hmod hp_lt hcp₁ hcp₂
      hc1 hp1 (not_and_or.mp h1)
    by_cases h2 : c2 = cl ∧ p2 = (sl cl).length / spp
    · exfalso
      apply hpg_act
      have h2' : v₂.cp (c2 * c.maxPages + p2) = pg := h2.1 ▸ h2.2 ▸ hnew
      rw [← h2', ← heq, hv1_eq]
      simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      exact ⟨c1, hc1, p1, hp1_old, rfl⟩
    · obtain ⟨hp2_old, hv2_eq⟩ := slab_alloc_cp_val_old hrep hgeom hcl hspp hmod hp_lt hcp₁ hcp₂
        hc2 hp2 (not_and_or.mp h2)
      exact hrep.2.2.1 c1 hc1 c2 hc2 p1 hp1_old p2 hp2_old
        (hv1_eq.symm.trans (heq.trans hv2_eq))

private theorem div_lt_maxPages_of_total {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {cl spp : ℕ} (hcl : cl < c.numClasses) (hspp : spp = (g cl).1)
    (hspp_pos : 0 < (g cl).1) (hmod : (sl cl).length % spp = 0)
    (htp : totalPages c.numClasses g sl < c.maxPages) : (sl cl).length / spp < c.maxPages := by
  dsimp only [totalPages] at htp
  have hle : classPages (sl cl).length (g cl).1 ≤
      ∑ x ∈ Finset.range c.numClasses, classPages (sl x).length (g x).1 :=
    Finset.single_le_sum (f := fun x => classPages (sl x).length (g x).1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcl)
  have hp_eq : (sl cl).length / spp = classPages (sl cl).length (g cl).1 := by
    rw [hspp]
    exact div_eq_classPages_of_mod_eq_zero hspp_pos (hspp ▸ hmod)
  omega

private theorem slab_alloc_getPage_fresh {w : ℕ} {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} {cl spp : ℕ}
    (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hrep : SlabPoolRep c g sl s.mem) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hspp : spp = (g cl).1)
    (hmod : (sl cl).length % spp = 0) (htp : totalPages c.numClasses g sl < c.maxPages) :
    let p := (sl cl).length / spp
    Memory.FramedTriple w s (do
      let pgNew ← poolPopProg
        ⟨c.base, c.freeHeadOff, c.bumpOff, c.freeNextOff, c.ptrBits, c.w, c.maxPages⟩
      if pgNew < c.maxPages then do
        writePackedGenProg ((((c.base, c.clsPageOff), (c.ptrBits, c.w)), cl * c.maxPages + p),
          pgNew)
        pure pgNew
      else pure 0) 9 c.footprint fun pg s' =>
        pg < c.maxPages ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        let v' := SlabView.ofMem c s'.mem
        PoolInv c.maxPages ((Finset.range c.numClasses).biUnion fun cl' =>
          (Finset.range (if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
            else classPages (sl cl').length (g cl').1)).image fun q => v'.cp (cl' * c.maxPages + q))
          v'.fh v'.bp v'.fn ∧
        (∀ cl' < c.numClasses, v'.cc cl' = (sl cl').length) ∧
        (∀ c1 < c.numClasses, ∀ c2 < c.numClasses,
          ∀ p1 < (if c1 = cl then classPages ((sl cl).length + 1) (g cl).1
            else classPages (sl c1).length (g c1).1),
          ∀ p2 < (if c2 = cl then classPages ((sl cl).length + 1) (g cl).1
            else classPages (sl c2).length (g c2).1),
          v'.cp (c1 * c.maxPages + p1) = v'.cp (c2 * c.maxPages + p2) → c1 = c2 ∧ p1 = p2) ∧
        v'.cp (cl * c.maxPages + p) = pg ∧
        (∀ cl' < c.numClasses, ∀ k' < (sl cl').length,
          v'.cp (cl' * c.maxPages + k' / (g cl').1) =
            readPacked (c.base + c.clsPageOff) c.ptrBits c.w s.mem
              (cl' * c.maxPages + k' / (g cl').1)) ∧
        (∀ i < c.maxPages * c.pageCells, v'.ar i =
          readPacked (c.base + c.arenaOff) c.cellBits c.w s.mem i) ∧
        (∀ i < c.maxPages * c.maxSlabsPerPage, v'.ow i =
          readPacked (c.base + c.ownerOff) c.ownerBits c.w s.mem i) := by
  have hw_c : 0 < c.w := henv.w_eq ▸ henv.w_pos
  have hlt : #(activePages c g sl s.mem) < c.maxPages := by
    rwa [hrep.card_activePages_eq_totalPages]
  dsimp only
  change Memory.FramedTriple w s _ (5 + (4 + 0)) _ _
  refine FramedTriple.call (framedTriple_poolPopProg (R := c.region) 0 1 2 (by decide) (by decide)
    (by decide) henv.w_eq henv.w_pos henv.ptrBits_le henv.maxPages_lt hwf hall henv.disjoint
    rfl rfl rfl hrep.1 hlt)
    Set.Subset.rfl fun pg s₁ ⟨hpg_lt, hpg_act, hfr₁, hwf₁, hpool₁, hmem₁⟩ _ => ?_
  have hcongr : ∀ (s0 : SlabSlot), s0.reg ≠ 0 → s0.reg ≠ 1 → ∀ x < s0.len c,
      readPacked (c.base + s0.off c) (s0.bits c) c.w s₁.mem x =
      readPacked (c.base + s0.off c) (s0.bits c) c.w s.mem x := fun s0 h0 h1 _ hx =>
    region_readPacked_of_mem_eq hw_c (hmem₁ s0.reg h0 h1) (s0.reg_eq c) hx
  have hcc₁ := hcongr .clsCount (by decide) (by decide)
  have hcp₁ := hcongr .clsPage (by decide) (by decide)
  have hown₁ := hcongr .owner (by decide) (by decide)
  have har₁ := hcongr .arena (by decide) (by decide)
  dsimp only [SlabSlot.off, SlabSlot.bits, SlabSlot.len] at hcc₁ hcp₁ hown₁ har₁
  have hall₁ : c.Allocated s₁ := hall.mono (by rw [hfr₁])
  let v₁ := SlabView.ofMem c s₁.mem
  have hv₁ : SlabView.Matches c v₁ s₁.mem := SlabView.ofMem_matches c s₁.mem
  have hp_lt := div_lt_maxPages_of_total hcl hspp (hgeom cl hcl).1 hmod htp
  have hcp_idx : cl * c.maxPages + (sl cl).length / spp < c.numClasses * c.maxPages := by nlinarith
  rw [ite_eq_left hpg_lt]
  refine FramedTriple.call (framedTriple_slabWrite .clsPage henv hwf₁ hall₁ hv₁ hcp_idx
    (hpg_lt.trans henv.maxPages_lt)) Set.Subset.rfl
    fun _ s₂ ⟨hfr₂, hwf₂, hv₂⟩ _ => FramedTriple.pure ?_
  have hcp₂ : ∀ i < c.numClasses * c.maxPages, (SlabView.ofMem c s₂.mem).cp i =
      Function.update v₁.cp (cl * c.maxPages + (sl cl).length / spp) pg i :=
    fun i hi => hv₂.2.2.2.2.1 i hi
  refine ⟨hpg_lt, hfr₂.trans hfr₁, hwf₂, ?_,
    fun cl' hcl' => (hv₂.2.2.2.1 cl' hcl').trans ((hcc₁ cl' hcl').trans (hrep.2.1 cl' hcl')),
    slab_alloc_cp_inj hrep hgeom hcl hspp hmod hp_lt hpg_act hcp₁ hcp₂,
    (hcp₂ _ hcp_idx).trans (Function.update_self _ _ _), fun cl' hcl' k' hk' => ?_,
    fun i hi => (hv₂.2.2.2.2.2.2 i hi).trans (har₁ i hi),
    fun i hi => (hv₂.2.2.2.2.2.1 i hi).trans (hown₁ i hi)⟩
  · have hbp_le : v₁.bp ≤ c.maxPages := by
      rcases hpool₁ with ⟨_, _, _, _, hbp, _⟩
      exact hbp
    rw [slab_alloc_activePages_eq hrep hgeom hcl hspp hmod hp_lt hcp₁ hcp₂,
      ← (SlabView.ofMem_matches c s₂.mem).1, ← (SlabView.ofMem_matches c s₂.mem).2.1,
      hv₂.1, hv₂.2.1]
    exact hpool₁.congr_next (fun x hx _ => (hv₂.2.2.1 x (lt_of_lt_of_le hx hbp_le)).symm)
  · have hq_old := div_lt_classPages (hgeom cl' hcl').1 hk'
    have hne : cl' ≠ cl ∨ k' / (g cl').1 ≠ (sl cl).length / spp := by
      by_cases hc : cl' = cl
      · subst hc
        have := div_eq_classPages_of_mod_eq_zero (hgeom cl' hcl').1 (hspp ▸ hmod)
        refine Or.inr ?_
        rw [hspp]
        omega
      · exact Or.inl hc
    have hq_new : k' / (g cl').1 < (if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
        else classPages (sl cl').length (g cl').1) := by
      split_ifs with hc
      · subst hc
        rw [classPages_succ (hgeom cl' hcl').1, ite_eq_left (hspp ▸ hmod)]
        omega
      · exact hq_old
    exact (slab_alloc_cp_val_old hrep hgeom hcl hspp hmod hp_lt hcp₁ hcp₂ hcl' hq_new hne).2

private theorem slab_alloc_getPage_reuse {w : ℕ} {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} {cl spp : ℕ}
    (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hrep : SlabPoolRep c g sl s.mem) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hspp : spp = (g cl).1) (hmod : (sl cl).length % spp ≠ 0) :
    let p := (sl cl).length / spp
    Memory.FramedTriple w s (readPackedGenProg
      (((c.base, c.clsPageOff), (c.ptrBits, c.w)), cl * c.maxPages + p)) 9 c.footprint
      fun pg s' =>
        pg < c.maxPages ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        let v' := SlabView.ofMem c s'.mem
        PoolInv c.maxPages ((Finset.range c.numClasses).biUnion fun cl' =>
          (Finset.range (if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
            else classPages (sl cl').length (g cl').1)).image fun q => v'.cp (cl' * c.maxPages + q))
          v'.fh v'.bp v'.fn ∧
        (∀ cl' < c.numClasses, v'.cc cl' = (sl cl').length) ∧
        (∀ c1 < c.numClasses, ∀ c2 < c.numClasses,
          ∀ p1 < (if c1 = cl then classPages ((sl cl).length + 1) (g cl).1
            else classPages (sl c1).length (g c1).1),
          ∀ p2 < (if c2 = cl then classPages ((sl cl).length + 1) (g cl).1
            else classPages (sl c2).length (g c2).1),
          v'.cp (c1 * c.maxPages + p1) = v'.cp (c2 * c.maxPages + p2) → c1 = c2 ∧ p1 = p2) ∧
        v'.cp (cl * c.maxPages + p) = pg ∧
        (∀ cl' < c.numClasses, ∀ k' < (sl cl').length,
          v'.cp (cl' * c.maxPages + k' / (g cl').1) =
            readPacked (c.base + c.clsPageOff) c.ptrBits c.w s.mem
              (cl' * c.maxPages + k' / (g cl').1)) ∧
        (∀ i < c.maxPages * c.pageCells, v'.ar i =
          readPacked (c.base + c.arenaOff) c.cellBits c.w s.mem i) ∧
        (∀ i < c.maxPages * c.maxSlabsPerPage, v'.ow i =
          readPacked (c.base + c.ownerOff) c.ownerBits c.w s.mem i) := by
  have hp_lt_cp : (sl cl).length / (g cl).1 < classPages (sl cl).length (g cl).1 :=
    classPages_lt_of_mod_ne_zero (hgeom cl hcl).1 (hspp ▸ hmod)
  have hp_lt : (sl cl).length / spp < c.maxPages :=
    hspp ▸ lt_of_lt_of_le hp_lt_cp (classPages_le_maxPages hrep hcl)
  have hcp_idx : cl * c.maxPages + (sl cl).length / spp < c.numClasses * c.maxPages := by nlinarith
  have hpg_lt : readPacked (c.base + c.clsPageOff) c.ptrBits c.w s.mem
      (cl * c.maxPages + (sl cl).length / spp) < c.maxPages := by
    rcases hrep.1 with ⟨_, _, _, hact, hbp, _⟩
    refine lt_of_lt_of_le (hact _ ?_) hbp
    simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨cl, hcl, (sl cl).length / (g cl).1, hp_lt_cp, by rw [← hspp]⟩
  have hr := framedTriple_slabRead .clsPage henv hall hcp_idx
  refine (hr.mono (by omega) fun r s' ⟨hr_eq, hs'⟩ => ?_).frame_mono (Set.empty_subset _)
  rw [hs', hr_eq]
  have hcp_rng : ∀ cl', (if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
      else classPages (sl cl').length (g cl').1) = classPages (sl cl').length (g cl').1 := by
    intro cl'
    by_cases hc : cl' = cl
    · subst hc
      rw [ite_eq_left rfl, classPages_succ (hgeom cl' hcl).1, ite_eq_right (hspp ▸ hmod)]
    · rw [ite_eq_right hc]
  have hact : ((Finset.range c.numClasses).biUnion fun cl' =>
      (Finset.range (if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
        else classPages (sl cl').length (g cl').1)).image fun q =>
        (SlabView.ofMem c s.mem).cp (cl' * c.maxPages + q)) = activePages c g sl s.mem := by
    ext x
    simp only [activePages, SlabView.ofMem, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨cl', hcl', q, hq, rfl⟩
      exact ⟨cl', hcl', q, (hcp_rng cl') ▸ hq, rfl⟩
    · rintro ⟨cl', hcl', q, hq, rfl⟩
      exact ⟨cl', hcl', q, (hcp_rng cl').symm ▸ hq, rfl⟩
  refine ⟨hpg_lt, rfl, hwf, hact ▸ hrep.1, hrep.2.1, fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq => ?_,
    rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [hcp_rng c1] at hp1
  rw [hcp_rng c2] at hp2
  exact hrep.2.2.1 c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq

private theorem slab_alloc_getPage {w : ℕ} {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} {cl spp : ℕ}
    (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hrep : SlabPoolRep c g sl s.mem) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hspp : spp = (g cl).1)
    (hquota : (sl cl).length % spp = 0 → totalPages c.numClasses g sl < c.maxPages) :
    let p := (sl cl).length / spp
    Memory.FramedTriple w s (if (sl cl).length % spp = 0 then do
        let pgNew ← poolPopProg
          ⟨c.base, c.freeHeadOff, c.bumpOff, c.freeNextOff, c.ptrBits, c.w, c.maxPages⟩
        if pgNew < c.maxPages then do
          writePackedGenProg ((((c.base, c.clsPageOff), (c.ptrBits, c.w)), cl * c.maxPages + p),
            pgNew)
          pure pgNew
        else pure 0
      else readPackedGenProg
        (((c.base, c.clsPageOff), (c.ptrBits, c.w)), cl * c.maxPages + p)) 9 c.footprint
      fun pg s' =>
        pg < c.maxPages ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        let v' := SlabView.ofMem c s'.mem
        PoolInv c.maxPages ((Finset.range c.numClasses).biUnion fun cl' =>
          (Finset.range (if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
            else classPages (sl cl').length (g cl').1)).image fun q => v'.cp (cl' * c.maxPages + q))
          v'.fh v'.bp v'.fn ∧
        (∀ cl' < c.numClasses, v'.cc cl' = (sl cl').length) ∧
        (∀ c1 < c.numClasses, ∀ c2 < c.numClasses,
          ∀ p1 < (if c1 = cl then classPages ((sl cl).length + 1) (g cl).1
            else classPages (sl c1).length (g c1).1),
          ∀ p2 < (if c2 = cl then classPages ((sl cl).length + 1) (g cl).1
            else classPages (sl c2).length (g c2).1),
          v'.cp (c1 * c.maxPages + p1) = v'.cp (c2 * c.maxPages + p2) → c1 = c2 ∧ p1 = p2) ∧
        v'.cp (cl * c.maxPages + p) = pg ∧
        (∀ cl' < c.numClasses, ∀ k' < (sl cl').length,
          v'.cp (cl' * c.maxPages + k' / (g cl').1) =
            readPacked (c.base + c.clsPageOff) c.ptrBits c.w s.mem
              (cl' * c.maxPages + k' / (g cl').1)) ∧
        (∀ i < c.maxPages * c.pageCells, v'.ar i =
          readPacked (c.base + c.arenaOff) c.cellBits c.w s.mem i) ∧
        (∀ i < c.maxPages * c.maxSlabsPerPage, v'.ow i =
          readPacked (c.base + c.ownerOff) c.ownerBits c.w s.mem i) := by
  dsimp only
  by_cases hm : (sl cl).length % spp = 0
  · rw [ite_eq_left hm]
    exact slab_alloc_getPage_fresh henv hwf hall hrep hgeom hcl hspp hm (hquota hm)
  · rw [ite_eq_right hm]
    exact slab_alloc_getPage_reuse henv hwf hall hrep hgeom hcl hspp hm

private theorem slabPoolRep_alloc_slot_old {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ} {cl pg own : ℕ} {cs : List ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hcp_pg : v.cp (cl * c.maxPages + (sl cl).length / (g cl).1) = pg)
    (hcp_len : ∀ cl', classPages ((Function.update sl cl (sl cl ++ [⟨own, cs⟩])) cl').length
      (g cl').1 = if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
      else classPages (sl cl').length (g cl').1)
    (hpool : PoolInv c.maxPages ((Finset.range c.numClasses).biUnion fun cl' =>
      (Finset.range (if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
        else classPages (sl cl').length (g cl').1)).image fun q => v.cp (cl' * c.maxPages + q))
      v.fh v.bp v.fn)
    (hinj : ∀ c1 < c.numClasses, ∀ c2 < c.numClasses,
      ∀ p1 < (if c1 = cl then classPages ((sl cl).length + 1) (g cl).1
        else classPages (sl c1).length (g c1).1),
      ∀ p2 < (if c2 = cl then classPages ((sl cl).length + 1) (g cl).1
        else classPages (sl c2).length (g c2).1),
      v.cp (c1 * c.maxPages + p1) = v.cp (c2 * c.maxPages + p2) → c1 = c2 ∧ p1 = p2)
    (hcp_old : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length,
      v.cp (cl' * c.maxPages + k' / (g cl').1) =
        readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + k' / (g cl').1))
    (har_old : ∀ i < c.maxPages * c.pageCells,
      v.ar i = readPacked (c.base + c.arenaOff) c.cellBits c.w m i)
    (how_old : ∀ i < c.maxPages * c.maxSlabsPerPage,
      v.ow i = readPacked (c.base + c.ownerOff) c.ownerBits c.w m i)
    {cl' k' : ℕ} (hcl' : cl' < c.numClasses) (hk_old : k' < (sl cl').length)
    (hne : cl' ≠ cl ∨ k' ≠ (sl cl).length) :
    let e := (sl cl')[k']
    let pg' := v.cp (cl' * c.maxPages + k' / (g cl').1)
    let s' := k' % (g cl').1
    let sc' := (g cl').2
    e.owner < 2 ^ c.ownerBits ∧ e.cells.length = sc' ∧
      Function.update v.ow (pg * c.maxSlabsPerPage + (sl cl).length % (g cl).1) own
        (pg' * c.maxSlabsPerPage + s') = e.owner ∧
      ∀ (j : ℕ) (hj : j < e.cells.length), e.cells[j] < 2 ^ c.cellBits ∧
        v.ar (pg' * c.pageCells + s' * sc' + j) = e.cells[j] := by
  let sl' := Function.update sl cl (sl cl ++ [⟨own, cs⟩])
  have hpg_lt : v.cp (cl' * c.maxPages + k' / (g cl').1) < c.maxPages := by
    rcases hpool with ⟨_, _, _, hact, hbp, _⟩
    refine lt_of_lt_of_le (hact _ ?_) hbp
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    have hk' : k' < (sl' cl').length := by
      by_cases hc : cl' = cl
      · subst hc
        simp [sl', Nat.lt_succ_of_lt hk_old]
      · simp [sl', Function.update_of_ne hc, hk_old]
    exact ⟨cl', hcl', k' / (g cl').1,
      (hcp_len cl') ▸ div_lt_classPages (hgeom cl' hcl').1 hk', rfl⟩
  have hinj_sl' : ∀ c1 < c.numClasses, ∀ c2 < c.numClasses,
      ∀ p1 < classPages (sl' c1).length (g c1).1,
      ∀ p2 < classPages (sl' c2).length (g c2).1,
      v.cp (c1 * c.maxPages + p1) = v.cp (c2 * c.maxPages + p2) → c1 = c2 ∧ p1 = p2 :=
    fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 => hinj c1 hc1 c2 hc2 p1 (hcp_len c1 ▸ hp1)
      p2 (hcp_len c2 ▸ hp2)
  have hk'_sl : k' < (sl' cl').length := by
    by_cases hc : cl' = cl
    · subst hc
      simp [sl', Nat.lt_succ_of_lt hk_old]
    · simp [sl', Function.update_of_ne hc, hk_old]
  have hk_new_lt : (sl cl).length < (sl' cl).length := by simp [sl']
  have hne_ow := slab_owner_slot_ne hgeom hinj_sl' hcl' hcl hk'_sl hk_new_lt hne
  rw [hcp_pg] at hne_ow
  have hslot := hrep.2.2.2 cl' hcl' k' hk_old
  refine ⟨hslot.1, hslot.2.1, ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne hne_ow, how_old _ (slab_owner_idx_lt hgeom hcl' hpg_lt),
      hcp_old cl' hcl' k' hk_old]
    exact hslot.2.2.1
  · rw [har_old _ (slab_arena_idx_lt hgeom hcl' hpg_lt (hslot.2.1 ▸ hj)),
      hcp_old cl' hcl' k' hk_old]
    exact hslot.2.2.2 j hj

private theorem slabPoolRep_alloc_act_eq (numC maxP : ℕ) (cp' : ℕ → ℕ) (lenA lenB : ℕ → ℕ)
    (hlen : ∀ cl', lenA cl' = lenB cl') :
    ((Finset.range numC).biUnion fun cl' =>
      (Finset.range (lenA cl')).image fun q => cp' (cl' * maxP + q)) =
    ((Finset.range numC).biUnion fun cl' =>
      (Finset.range (lenB cl')).image fun q => cp' (cl' * maxP + q)) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor <;> rintro ⟨a, ha, q, hq, rfl⟩ <;> refine ⟨a, ha, q, ?_, rfl⟩
  · rwa [← hlen a]
  · rwa [hlen a]

private theorem slabPoolRep_alloc_view {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m m' : ℕ → ℕ} {cl pg own : ℕ} {cs : List ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hown_lt : own < 2 ^ c.ownerBits)
    (hcs_len : cs.length = (g cl).2) (hcs_lt : ∀ x ∈ cs, x < 2 ^ c.cellBits)
    (hcs_mem : ∀ (j : ℕ) (hj : j < cs.length),
      v.ar (pg * c.pageCells + (sl cl).length % (g cl).1 * (g cl).2 + j) = cs[j])
    (hcp_pg : v.cp (cl * c.maxPages + (sl cl).length / (g cl).1) = pg)
    (hm' : SlabView.Matches c
      { v with
        cc := Function.update v.cc cl ((sl cl).length + 1),
        ow := Function.update v.ow (pg * c.maxSlabsPerPage + (sl cl).length % (g cl).1) own } m')
    (hpool : PoolInv c.maxPages ((Finset.range c.numClasses).biUnion fun cl' =>
      (Finset.range (if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
        else classPages (sl cl').length (g cl').1)).image fun q => v.cp (cl' * c.maxPages + q))
      v.fh v.bp v.fn)
    (hcc : ∀ cl' < c.numClasses, v.cc cl' = (sl cl').length)
    (hinj : ∀ c1 < c.numClasses, ∀ c2 < c.numClasses,
      ∀ p1 < (if c1 = cl then classPages ((sl cl).length + 1) (g cl).1
        else classPages (sl c1).length (g c1).1),
      ∀ p2 < (if c2 = cl then classPages ((sl cl).length + 1) (g cl).1
        else classPages (sl c2).length (g c2).1),
      v.cp (c1 * c.maxPages + p1) = v.cp (c2 * c.maxPages + p2) → c1 = c2 ∧ p1 = p2)
    (hcp_old : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length,
      v.cp (cl' * c.maxPages + k' / (g cl').1) =
        readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + k' / (g cl').1))
    (har_old : ∀ i < c.maxPages * c.pageCells,
      v.ar i = readPacked (c.base + c.arenaOff) c.cellBits c.w m i)
    (how_old : ∀ i < c.maxPages * c.maxSlabsPerPage,
      v.ow i = readPacked (c.base + c.ownerOff) c.ownerBits c.w m i) :
    SlabPoolRep c g (Function.update sl cl (sl cl ++ [⟨own, cs⟩])) m' := by
  let sl' := Function.update sl cl (sl cl ++ [⟨own, cs⟩])
  have hlen : ∀ cl', (sl' cl').length =
      if cl' = cl then (sl cl).length + 1 else (sl cl').length := by
    intro cl'
    by_cases h : cl' = cl
    · subst h
      simp only [sl', Function.update_self, List.length_append, List.length_singleton]
      rfl
    · simp only [sl', Function.update_of_ne h, ite_eq_right h]
  have hcp_len : ∀ cl', classPages (sl' cl').length (g cl').1 =
      if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
      else classPages (sl cl').length (g cl').1 := fun cl' => by
    rw [hlen]
    by_cases hc : cl' = cl
    · simp only [hc, ↓reduceIte]
    · simp only [ite_eq_right hc]
  let v' : SlabView := { v with
    cc := Function.update v.cc cl ((sl cl).length + 1),
    ow := Function.update v.ow (pg * c.maxSlabsPerPage + (sl cl).length % (g cl).1) own }
  change SlabView.Matches c v' m' at hm'
  refine SlabPoolRep.congr_view hgeom hm' ?_ (fun cl' hcl' => ?_)
    (fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 =>
      hinj c1 hc1 c2 hc2 p1 (hcp_len c1 ▸ hp1) p2 (hcp_len c2 ▸ hp2))
    fun cl' hcl' k' hk' => ?_
  · rwa [slabPoolRep_alloc_act_eq c.numClasses c.maxPages v'.cp _ _ hcp_len]
  · by_cases h : cl' = cl
    · subst h
      simp only [v', Function.update_self, List.length_append, List.length_singleton]
    · simp only [v', Function.update_of_ne h, hcc cl' hcl']
  · by_cases hnew : cl' = cl ∧ k' = (sl cl).length
    · rcases hnew with ⟨rfl, hk_len⟩
      have hel : (sl' cl')[k'] = ⟨own, cs⟩ := by
        subst hk_len
        simp [sl', Function.update_self]
      rw [hel, hk_len]
      dsimp only [v']
      rw [hcp_pg]
      exact ⟨hown_lt, hcs_len, Function.update_self _ _ _,
        fun j hj => ⟨hcs_lt _ (List.getElem_mem hj), hcs_mem j hj⟩⟩
    · have hk_old : k' < (sl cl').length := by
        rw [hlen] at hk'
        by_cases hc : cl' = cl
        · subst hc
          have hne_k : k' ≠ (sl cl').length := fun h => hnew ⟨rfl, h⟩
          simp only [ite_true] at hk'
          omega
        · simpa only [ite_eq_right hc] using hk'
      have hel : (sl' cl')[k'] = (sl cl')[k'] := by
        by_cases hc : cl' = cl
        · subst hc
          simp [sl', Function.update_self, List.getElem_append_left hk_old]
        · simp [sl', Function.update_of_ne hc]
      rw [hel]
      exact slabPoolRep_alloc_slot_old hrep hgeom hcl hcp_pg hcp_len hpool hinj hcp_old har_old
        how_old hcl' hk_old (not_and_or.mp hnew)

private theorem slab_cnt_lt_of_div {cnt spp maxP maxS : ℕ} (hspp_pos : 0 < spp)
    (hspp_le : spp ≤ maxS) (hp : cnt / spp < maxP) : cnt < maxP * maxS := by
  have hd := Nat.div_add_mod cnt spp
  have hm := Nat.mod_lt cnt hspp_pos
  have h1 : spp * (cnt / spp + 1) ≤ maxP * maxS := by
    rw [Nat.mul_comm maxP maxS]
    exact Nat.mul_le_mul hspp_le hp
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

private theorem prog_ite_bind {α β : Type} (c : Prop) [Decidable c] (t e : Memory.Prog α)
    (k : α → Memory.Prog β) :
    (if c then t else e) >>= k = if c then t >>= k else e >>= k := by
  split_ifs <;> rfl

private theorem framedTriple_allocSlabProg_tail {w : ℕ} {a : SlabAllocArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s₀ s₂ : Memory.State} {pg : ℕ}
    (henv : SlabPoolEnv w a.cfg) (hwf₂ : Memory.WellFormed w s₂) (hall₂ : a.cfg.Allocated s₂)
    (hrep : SlabPoolRep a.cfg g sl s₀.mem) (hgeom : GeomValid a.cfg g)
    (hcl : a.cl < a.cfg.numClasses)
    (hspp : a.spp = (g a.cl).1) (hown : a.owner < 2 ^ a.cfg.ownerBits)
    (hcnt_lt : (sl a.cl).length < a.cfg.maxPages * a.cfg.maxSlabsPerPage)
    (hpg_lt : pg < a.cfg.maxPages) (hfr₂ : s₂.frontier = s₀.frontier)
    (hpool₂ : PoolInv a.cfg.maxPages ((Finset.range a.cfg.numClasses).biUnion fun cl' =>
      (Finset.range (if cl' = a.cl then classPages ((sl a.cl).length + 1) (g a.cl).1
        else classPages (sl cl').length (g cl').1)).image fun q =>
        (SlabView.ofMem a.cfg s₂.mem).cp (cl' * a.cfg.maxPages + q))
      (SlabView.ofMem a.cfg s₂.mem).fh (SlabView.ofMem a.cfg s₂.mem).bp
      (SlabView.ofMem a.cfg s₂.mem).fn)
    (hcc₂ : ∀ cl' < a.cfg.numClasses, (SlabView.ofMem a.cfg s₂.mem).cc cl' = (sl cl').length)
    (hinj₂ : ∀ c1 < a.cfg.numClasses, ∀ c2 < a.cfg.numClasses,
      ∀ p1 < (if c1 = a.cl then classPages ((sl a.cl).length + 1) (g a.cl).1
        else classPages (sl c1).length (g c1).1),
      ∀ p2 < (if c2 = a.cl then classPages ((sl a.cl).length + 1) (g a.cl).1
        else classPages (sl c2).length (g c2).1),
      (SlabView.ofMem a.cfg s₂.mem).cp (c1 * a.cfg.maxPages + p1) =
        (SlabView.ofMem a.cfg s₂.mem).cp (c2 * a.cfg.maxPages + p2) → c1 = c2 ∧ p1 = p2)
    (hcp_pg : (SlabView.ofMem a.cfg s₂.mem).cp
      (a.cl * a.cfg.maxPages + (sl a.cl).length / a.spp) = pg)
    (hcp_old : ∀ cl' < a.cfg.numClasses, ∀ k' < (sl cl').length,
      (SlabView.ofMem a.cfg s₂.mem).cp (cl' * a.cfg.maxPages + k' / (g cl').1) =
        readPacked (a.cfg.base + a.cfg.clsPageOff) a.cfg.ptrBits a.cfg.w s₀.mem
          (cl' * a.cfg.maxPages + k' / (g cl').1))
    (har₂ : ∀ i < a.cfg.maxPages * a.cfg.pageCells, (SlabView.ofMem a.cfg s₂.mem).ar i =
      readPacked (a.cfg.base + a.cfg.arenaOff) a.cfg.cellBits a.cfg.w s₀.mem i)
    (how₂ : ∀ i < a.cfg.maxPages * a.cfg.maxSlabsPerPage, (SlabView.ofMem a.cfg s₂.mem).ow i =
      readPacked (a.cfg.base + a.cfg.ownerOff) a.cfg.ownerBits a.cfg.w s₀.mem i) :
    Memory.FramedTriple w s₂ (if pg < a.cfg.maxPages then do
        writePackedGenProg
          ((((a.cfg.base, a.cfg.ownerOff), (a.cfg.ownerBits, a.cfg.w)),
            pg * a.cfg.maxSlabsPerPage + (sl a.cl).length % a.spp), a.owner)
        writePackedGenProg
          ((((a.cfg.base, a.cfg.clsCountOff), (a.cfg.ptrBits, a.cfg.w)), a.cl),
            (sl a.cl).length + 1)
        pure (sl a.cl).length
      else pure 0) (4 + (4 + 0)) a.cfg.footprint fun kNew s' =>
        kNew = (sl a.cl).length ∧ ∃ cs : List ℕ, cs.length = (g a.cl).2 ∧
        (∀ v ∈ cs, v < 2 ^ a.cfg.cellBits) ∧
        SlabPoolRep a.cfg g (Function.update sl a.cl (sl a.cl ++ [⟨a.owner, cs⟩])) s'.mem ∧
        s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' := by
  let v₂ := SlabView.ofMem a.cfg s₂.mem
  have hv₂ : SlabView.Matches a.cfg v₂ s₂.mem := SlabView.ofMem_matches a.cfg s₂.mem
  rw [ite_eq_left hpg_lt]
  have how_idx : pg * a.cfg.maxSlabsPerPage + (sl a.cl).length % a.spp <
      a.cfg.maxPages * a.cfg.maxSlabsPerPage := hspp ▸ slab_owner_idx_lt hgeom hcl hpg_lt
  refine FramedTriple.call (framedTriple_slabWrite .owner henv hwf₂ hall₂ hv₂ how_idx hown)
    Set.Subset.rfl fun _ s₃ ⟨hfr₃, hwf₃, hv₃⟩ _ => ?_
  have hall₃ : a.cfg.Allocated s₃ := hall₂.mono (by rw [hfr₃])
  have hcnt1_lt : (sl a.cl).length + 1 < 2 ^ a.cfg.ptrBits :=
    lt_of_le_of_lt hcnt_lt henv.maxSlabs_lt
  refine FramedTriple.call (framedTriple_slabWrite .clsCount henv hwf₃ hall₃ hv₃ hcl hcnt1_lt)
    Set.Subset.rfl fun _ s₄ ⟨hfr₄, hwf₄, hv₄⟩ _ => ?_
  let cs : List ℕ := List.ofFn fun (j : Fin (g a.cl).2) =>
    v₂.ar (pg * a.cfg.pageCells + (sl a.cl).length % (g a.cl).1 * (g a.cl).2 + j.val)
  have hcs_len : cs.length = (g a.cl).2 := List.length_ofFn
  have hcs_lt : ∀ v ∈ cs, v < 2 ^ a.cfg.cellBits := by
    intro v hv
    rcases List.mem_ofFn.mp hv with ⟨j, rfl⟩
    exact readPacked_lt _ _ _ _ _
  have hcs_mem : ∀ (j : ℕ) (hj : j < cs.length),
      v₂.ar (pg * a.cfg.pageCells + (sl a.cl).length % (g a.cl).1 * (g a.cl).2 + j) = cs[j] :=
    fun j hj => by simp [cs, List.getElem_ofFn]
  exact FramedTriple.pure ⟨rfl, cs, hcs_len, hcs_lt,
    slabPoolRep_alloc_view hrep hgeom hcl hown hcs_len hcs_lt hcs_mem (hspp ▸ hcp_pg)
      (by simpa [← hspp, SlabSlot.upd] using hv₄) hpool₂ hcc₂ hinj₂ hcp_old har₂ how₂,
    hfr₄.trans (hfr₃.trans hfr₂), hwf₄⟩

/-- Framed specification for `allocSlabProg`: allocates a slab in class `a.cl` with owner
`a.owner` (allocating a page iff `(sl a.cl).length % a.spp = 0`), preserves the frontier and
`WellFormed w`, and runs in cost at most `19`. -/
theorem framedTriple_allocSlabProg {w : ℕ} {a : SlabAllocArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w a.cfg)
    (hwf : Memory.WellFormed w s) (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem)
    (hgeom : GeomValid a.cfg g) (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1)
    (hown : a.owner < 2 ^ a.cfg.ownerBits)
    (hquota : (sl a.cl).length % a.spp = 0 → totalPages a.cfg.numClasses g sl < a.cfg.maxPages) :
    Memory.FramedTriple w s (allocSlabProg a) 19 a.cfg.footprint fun kNew s' =>
      kNew = (sl a.cl).length ∧ ∃ cs : List ℕ, cs.length = (g a.cl).2 ∧
      (∀ v ∈ cs, v < 2 ^ a.cfg.cellBits) ∧
      SlabPoolRep a.cfg g (Function.update sl a.cl (sl a.cl ++ [⟨a.owner, cs⟩])) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  obtain ⟨hspp_pos, hspp_le, _⟩ := hgeom a.cl hcl
  have hp_lt : (sl a.cl).length / a.spp < a.cfg.maxPages := by
    by_cases hm : (sl a.cl).length % a.spp = 0
    · exact div_lt_maxPages_of_total hcl hspp hspp_pos hm (hquota hm)
    · exact hspp ▸ lt_of_lt_of_le (classPages_lt_of_mod_ne_zero hspp_pos (hspp ▸ hm))
        (classPages_le_maxPages hrep hcl)
  have hcnt_lt : (sl a.cl).length < a.cfg.maxPages * a.cfg.maxSlabsPerPage :=
    slab_cnt_lt_of_div (hspp ▸ hspp_pos) (hspp ▸ hspp_le) hp_lt
  dsimp only [allocSlabProg]
  rw [ite_eq_left ⟨hcl, hspp ▸ hspp_pos, hspp ▸ hspp_le⟩]
  have hr1 := framedTriple_slabRead .clsCount henv hall hcl
  change Memory.FramedTriple w s _ (2 + (9 + (4 + (4 + 0)))) _ _
  refine FramedTriple.call_eq hr1 (Set.empty_subset _) ?_
  dsimp only [SlabSlot.off, SlabSlot.bits]
  dsimp only [SlabPoolRep] at hrep
  rw [hrep.2.1 a.cl hcl, ite_eq_left hcnt_lt, ite_eq_left hp_lt]
  let k : ℕ → Memory.Prog ℕ := fun pg =>
    if pg < a.cfg.maxPages then do
      writePackedGenProg
        ((((a.cfg.base, a.cfg.ownerOff), (a.cfg.ownerBits, a.cfg.w)),
          pg * a.cfg.maxSlabsPerPage + (sl a.cl).length % a.spp), a.owner)
      writePackedGenProg
        ((((a.cfg.base, a.cfg.clsCountOff), (a.cfg.ptrBits, a.cfg.w)), a.cl),
          (sl a.cl).length + 1)
      pure (sl a.cl).length
    else pure 0
  have hcall : Memory.FramedTriple w s (_ >>= k) (9 + (4 + (4 + 0))) a.cfg.footprint
      fun kNew s' => kNew = (sl a.cl).length ∧ ∃ cs : List ℕ, cs.length = (g a.cl).2 ∧
        (∀ v ∈ cs, v < 2 ^ a.cfg.cellBits) ∧
        SlabPoolRep a.cfg g (Function.update sl a.cl (sl a.cl ++ [⟨a.owner, cs⟩])) s'.mem ∧
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' :=
    FramedTriple.call (slab_alloc_getPage henv hwf hall hrep hgeom hcl hspp hquota)
      Set.Subset.rfl
      fun pg s₂ ⟨hpg_lt, hfr₂, hwf₂, hpool₂, hcc₂, hinj₂, hcp_pg, hcp_old, har₂, how₂⟩ _ =>
        framedTriple_allocSlabProg_tail henv hwf₂ (hall.mono (by rw [hfr₂])) hrep hgeom hcl hspp
          hown hcnt_lt hpg_lt hfr₂ hpool₂ hcc₂ hinj₂ hcp_pg hcp_old har₂ how₂
  simpa only [k, prog_ite_bind, bind_assoc, pure_bind] using hcall

private theorem framedTriple_copyCellStep {w : ℕ} {c : SlabPoolConfig}
    {v : SlabView} {srcBase dstBase j : ℕ} {s : Memory.State}
    (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hv : SlabView.Matches c v s.mem)
    (hsrc : srcBase + j < c.maxPages * c.pageCells)
    (hdst : dstBase + j < c.maxPages * c.pageCells) :
    Memory.FramedTriple w s
      (copyCellStep (((((c.base, c.arenaOff), (c.cellBits, c.w)), srcBase), dstBase), j))
      6 c.footprint fun r s' =>
        r = j + 1 ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        SlabView.Matches c { v with ar := Function.update v.ar (dstBase + j) (v.ar (srcBase + j)) }
          s'.mem := by
  dsimp only [copyCellStep]
  have hr := framedTriple_slabRead .arena henv hall hsrc
  change Memory.FramedTriple w s _ (2 + (4 + 0)) _ _
  refine FramedTriple.call_eq hr (Set.empty_subset _) ?_
  dsimp only [SlabSlot.off, SlabSlot.bits]
  rw [hv.2.2.2.2.2.2 _ hsrc]
  have hlt : v.ar (srcBase + j) < 2 ^ c.cellBits := by
    rw [← hv.2.2.2.2.2.2 _ hsrc]
    exact readPacked_lt _ _ _ _ _
  refine FramedTriple.call (framedTriple_slabWrite .arena henv hwf hall hv hdst hlt)
    Set.Subset.rfl fun _ s' ⟨hfr, hwf', hv'⟩ _ => FramedTriple.pure ⟨rfl, hfr, hwf', hv'⟩

private theorem framedTriple_copyCellLoop {w : ℕ} {c : SlabPoolConfig}
    {v : SlabView} {srcBase dstBase sc : ℕ} {s : Memory.State}
    (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hv : SlabView.Matches c v s.mem)
    (hsrc_lt : ∀ j < sc, srcBase + j < c.maxPages * c.pageCells)
    (hdst_lt : ∀ j < sc, dstBase + j < c.maxPages * c.pageCells)
    (hdisj : ∀ j₁ < sc, ∀ j₂ < sc, srcBase + j₁ ≠ dstBase + j₂) :
    Memory.FramedTriple w s (Realization.iterate copyCellStep
      ((((c.base, c.arenaOff), (c.cellBits, c.w)), srcBase), dstBase) sc 0)
      (6 * sc) c.footprint fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧ ∃ ar',
          SlabView.Matches c { v with ar := ar' } s'.mem ∧
          (∀ idx < c.maxPages * c.pageCells, (∀ j < sc, idx ≠ dstBase + j) → ar' idx = v.ar idx) ∧
          (∀ j < sc, ar' (dstBase + j) = v.ar (srcBase + j)) := by
  let inv : ℕ → ℕ → Memory.State → Prop := fun i j t =>
    j = i ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧ ∃ ar',
      SlabView.Matches c { v with ar := ar' } t.mem ∧
      (∀ idx < c.maxPages * c.pageCells, (∀ j' < i, idx ≠ dstBase + j') → ar' idx = v.ar idx) ∧
      (∀ j' < i, ar' (dstBase + j') = v.ar (srcBase + j'))
  refine (FramedTriple.iterate (safe := fun _ _ _ => True) inv ⟨rfl, rfl, hwf, v.ar, hv,
    fun _ _ _ => rfl, fun _ h => nomatch h⟩
    (fun i hi j t ⟨hj_eq, hfr_t, hwf_t, ar', hvt, hkeep, hcopy⟩ _ => ?_)
    (fun _ _ ⟨_, hfr, hwf', ar', hv', hkeep, hcopy⟩ _ =>
      ⟨hfr, hwf', ar', hv', hkeep, hcopy⟩)).2.mono (by rw [Nat.mul_comm]) fun _ _ => id
  rcases hj_eq with rfl
  have hall_t : c.Allocated t := hall.mono (by rw [hfr_t])
  refine ⟨trivial, (framedTriple_copyCellStep henv hwf_t hall_t hvt (hsrc_lt j hi)
    (hdst_lt j hi)).mono le_rfl fun _ t' ⟨hr', hfr', hwf', hv'⟩ => ?_⟩
  refine ⟨hr', hfr'.trans hfr_t, hwf', Function.update ar' (dstBase + j) (ar' (srcBase + j)),
    hv', fun idx hidx hne => ?_, fun j' hj' => ?_⟩
  · rw [Function.update_of_ne (hne j (Nat.lt_succ_self j))]
    exact hkeep idx hidx (fun j' hj' => hne j' (Nat.lt_succ_of_lt hj'))
  · by_cases hji : j' = j
    · subst hji
      rw [Function.update_self, hkeep _ (hsrc_lt j' hi) (fun k hk => hdisj j' hi k (hk.trans hi))]
    · rw [Function.update_of_ne (by omega)]
      exact hcopy j' (by omega)

private theorem slabPoolRep_swapRemove_act_zero {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ} {cl k : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hs0 : ((sl cl).length - 1) % (g cl).1 = 0)
    (hcp_eq : ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p)) :
    ((Finset.range c.numClasses).biUnion fun cl' =>
      (Finset.range (classPages (Function.update sl cl (swapRemove (sl cl) k) cl').length
        (g cl').1)).image fun p => v.cp (cl' * c.maxPages + p)) =
      (activePages c g sl m).erase (v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1)) := by
  have hspp_pos := (hgeom cl hcl).1
  have hpred := classPages_pred hspp_pos (Nat.zero_lt_of_lt hk)
  have hpLast_eq : ((sl cl).length - 1) / (g cl).1 = classPages ((sl cl).length - 1) (g cl).1 :=
    div_eq_classPages_of_mod_eq_zero hspp_pos hs0
  ext pg
  simp only [activePages, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨cl', hcl', p, hp, rfl⟩
    have hinj : ∀ c1 < c.numClasses, ∀ c2 < c.numClasses,
        ∀ p1 < classPages (sl c1).length (g c1).1, ∀ p2 < classPages (sl c2).length (g c2).1,
        v.cp (c1 * c.maxPages + p1) = v.cp (c2 * c.maxPages + p2) → c1 = c2 ∧ p1 = p2 :=
      fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq => hrep.2.2.1 c1 hc1 c2 hc2 p1 hp1 p2 hp2
        ((hcp_eq c1 hc1 p1 hp1).trans (heq.trans (hcp_eq c2 hc2 p2 hp2).symm))
    have hp_old : p < classPages (sl cl').length (g cl').1 := by
      by_cases hc : cl' = cl
      · subst hc
        rw [Function.update_self, swapRemove_length] at hp
        rw [hpred, ite_eq_left hs0]
        omega
      · simpa [Function.update_of_ne hc] using hp
    refine ⟨fun heq => ?_, cl', hcl', p, hp_old, hcp_eq cl' hcl' p hp_old⟩
    obtain ⟨hc, hp_eq⟩ := hinj cl' hcl' cl hcl p hp_old _
      (div_lt_classPages hspp_pos (Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos)) heq
    subst hc
    rw [Function.update_self, swapRemove_length, ← hpLast_eq] at hp
    omega
  · rintro ⟨hne, cl', hcl', p, hp, rfl⟩
    refine ⟨cl', hcl', p, ?_, (hcp_eq cl' hcl' p hp).symm⟩
    by_cases hc : cl' = cl
    · subst hc
      rw [Function.update_self, swapRemove_length]
      rw [hpred, ite_eq_left hs0] at hp
      have hne_p : p ≠ ((sl cl').length - 1) / (g cl').1 := fun h => hne (by
        rw [h]
        exact hcp_eq cl' hcl' _ (div_lt_classPages hspp_pos
          (Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos)))
      omega
    · simpa [Function.update_of_ne hc] using hp

private theorem slabPoolRep_swapRemove_pool {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ} {cl k : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hv : SlabView.Matches c v m)
    (hcl : cl < c.numClasses) (hk : k < (sl cl).length) :
    let spp := (g cl).1
    let kLast := (sl cl).length - 1
    let pLast := kLast / spp
    let sLast := kLast % spp
    let pgLast := v.cp (cl * c.maxPages + pLast)
    let sl' := Function.update sl cl (swapRemove (sl cl) k)
    let v' := { v with
      fh := if sLast = 0 then pgLast + 1 else v.fh,
      fn := if sLast = 0 then Function.update v.fn pgLast v.fh else v.fn,
      cc := Function.update v.cc cl kLast }
    PoolInv c.maxPages ((Finset.range c.numClasses).biUnion fun cl' =>
      (Finset.range (classPages (sl' cl').length (g cl').1)).image fun p =>
        v'.cp (cl' * c.maxPages + p)) v'.fh v'.bp v'.fn := by
  have hspp_pos := (hgeom cl hcl).1
  have hcp_eq : ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p) := fun cl' hcl' p hp =>
    hv.2.2.2.2.1 _ (by
      have := lt_of_lt_of_le hp (classPages_le_maxPages hrep hcl')
      nlinarith)
  have hbp_le : v.bp ≤ c.maxPages := by
    rcases hrep.1 with ⟨_, _, _, _, hle, _⟩
    exact hv.2.1 ▸ hle
  have hpool_v : PoolInv c.maxPages (activePages c g sl m) v.fh v.bp v.fn := by
    rw [← hv.1, ← hv.2.1]
    exact hrep.1.congr_next (fun x hx _ => hv.2.2.1 x (lt_of_lt_of_le hx (hv.2.1 ▸ hbp_le)))
  have hpred := classPages_pred hspp_pos (Nat.zero_lt_of_lt hk)
  by_cases hs0 : ((sl cl).length - 1) % (g cl).1 = 0
  · have hpg_mem : v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) ∈
        activePages c g sl m := by
      rw [← hcp_eq cl hcl _ (div_lt_classPages hspp_pos (Nat.sub_lt (Nat.zero_lt_of_lt hk)
        Nat.one_pos))]
      simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      exact ⟨cl, hcl, ((sl cl).length - 1) / (g cl).1,
        div_lt_classPages hspp_pos (Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos), rfl⟩
    simp only [hs0, ↓reduceIte]
    rw [slabPoolRep_swapRemove_act_zero hrep hgeom hcl hk hs0 hcp_eq]
    exact (hpool_v.free hpg_mem).2
  · simp only [hs0, ↓reduceIte]
    have hact : ((Finset.range c.numClasses).biUnion fun cl' =>
        (Finset.range (classPages (Function.update sl cl (swapRemove (sl cl) k) cl').length
          (g cl').1)).image fun p => v.cp (cl' * c.maxPages + p)) = activePages c g sl m := by
      ext pg
      simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨cl', hcl', p, hp, rfl⟩
        have hp_old : p < classPages (sl cl').length (g cl').1 := by
          by_cases hc : cl' = cl
          · subst hc
            rw [Function.update_self, swapRemove_length] at hp
            rwa [hpred, ite_eq_right hs0]
          · simpa [Function.update_of_ne hc] using hp
        exact ⟨cl', hcl', p, hp_old, hcp_eq cl' hcl' p hp_old⟩
      · rintro ⟨cl', hcl', p, hp, rfl⟩
        refine ⟨cl', hcl', p, ?_, (hcp_eq cl' hcl' p hp).symm⟩
        by_cases hc : cl' = cl
        · subst hc
          rw [Function.update_self, swapRemove_length]
          rwa [hpred, ite_eq_right hs0] at hp
        · simpa [Function.update_of_ne hc] using hp
    rwa [hact]

private theorem slabPoolRep_swapRemove_slots {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ} {cl k : ℕ}
    {ow' ar' : ℕ → ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hv : SlabView.Matches c v m)
    (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hcp_eq : ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p))
    (_hinj : ∀ c1 < c.numClasses, ∀ c2 < c.numClasses,
      ∀ p1 < classPages (sl c1).length (g c1).1, ∀ p2 < classPages (sl c2).length (g c2).1,
      v.cp (c1 * c.maxPages + p1) = v.cp (c2 * c.maxPages + p2) → c1 = c2 ∧ p1 = p2)
    (hslot_reloc : k + 1 < (sl cl).length →
      let kLast := (sl cl).length - 1
      let pgDst := v.cp (cl * c.maxPages + k / (g cl).1)
      let sDst := k % (g cl).1
      let pgLast := v.cp (cl * c.maxPages + kLast / (g cl).1)
      let sLast := kLast % (g cl).1
      let sc := (g cl).2
      ow' (pgDst * c.maxSlabsPerPage + sDst) = v.ow (pgLast * c.maxSlabsPerPage + sLast) ∧
      ∀ j < sc, ar' (pgDst * c.pageCells + sDst * sc + j) =
        v.ar (pgLast * c.pageCells + sLast * sc + j))
    (how_keep : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length,
      (cl' ≠ cl ∨ k' ≠ k) → k' < (Function.update sl cl (swapRemove (sl cl) k) cl').length →
      ow' (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.maxSlabsPerPage + k' % (g cl').1) =
        v.ow (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.maxSlabsPerPage + k' % (g cl').1))
    (har_keep : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length,
      (cl' ≠ cl ∨ k' ≠ k) → k' < (Function.update sl cl (swapRemove (sl cl) k) cl').length →
      ∀ j < (g cl').2,
        ar' (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.pageCells +
          k' % (g cl').1 * (g cl').2 + j) =
        v.ar (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.pageCells +
          k' % (g cl').1 * (g cl').2 + j)) :
    let sl' := Function.update sl cl (swapRemove (sl cl) k)
    ∀ cl' < c.numClasses, ∀ (k' : ℕ) (hk' : k' < (sl' cl').length),
      let spp' := (g cl').1
      let sc' := (g cl').2
      let pg' := v.cp (cl' * c.maxPages + k' / spp')
      let s' := k' % spp'
      let e := (sl' cl')[k']
      e.owner < 2 ^ c.ownerBits ∧ e.cells.length = sc' ∧
      ow' (pg' * c.maxSlabsPerPage + s') = e.owner ∧
      ∀ (j : ℕ) (hj : j < e.cells.length),
        e.cells[j] < 2 ^ c.cellBits ∧ ar' (pg' * c.pageCells + s' * sc' + j) = e.cells[j] := by
  intro sl' cl' hcl' k' hk'
  have hk'_old : k' < (sl cl').length := by
    by_cases hc : cl' = cl
    · subst hc
      simp only [sl', Function.update_self, swapRemove_length] at hk'
      omega
    · simpa [sl', Function.update_of_ne hc] using hk'
  have hpg_lt : ∀ {c₀ k₀ : ℕ} (hc₀ : c₀ < c.numClasses) (hk₀ : k₀ < (sl c₀).length),
      v.cp (c₀ * c.maxPages + k₀ / (g c₀).1) < c.maxPages := by
    intro c₀ k₀ hc₀ hk₀
    rw [← hcp_eq c₀ hc₀ _ (div_lt_classPages (hgeom c₀ hc₀).1 hk₀)]
    rcases hrep.1 with ⟨_, _, _, hact, hbp, _⟩
    refine lt_of_lt_of_le (hact _ ?_) hbp
    simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨c₀, hc₀, k₀ / (g c₀).1, div_lt_classPages (hgeom c₀ hc₀).1 hk₀, rfl⟩
  by_cases hreloc : cl' = cl ∧ k' = k
  · rcases hreloc with ⟨rfl, rfl⟩
    have hlt1 : k' + 1 < (sl cl').length := by
      simp only [sl', Function.update_self, swapRemove_length] at hk'
      omega
    have hel : (sl' cl')[k'] = (sl cl')[(sl cl').length - 1]'
        (Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos) := by
      simp only [sl', Function.update_self]
      exact swapRemove_getElem_self hlt1
        (by rwa [← Function.update_self cl' (swapRemove (sl cl') k') sl])
    rw [hel]
    have hkl_lt : (sl cl').length - 1 < (sl cl').length :=
      Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos
    have hslot := hrep.2.2.2 cl' hcl' ((sl cl').length - 1) hkl_lt
    have hcpL := hcp_eq cl' hcl' _ (div_lt_classPages (hgeom cl' hcl').1 hkl_lt)
    have hrel := hslot_reloc hlt1
    refine ⟨hslot.1, hslot.2.1, ?_, fun j hj => ?_⟩
    · rw [hrel.1, ← hv.2.2.2.2.2.1 _ (slab_owner_idx_lt hgeom hcl' (hpg_lt hcl' hkl_lt)), ← hcpL]
      exact hslot.2.2.1
    · have hj_sc : j < (g cl').2 := hslot.2.1 ▸ hj
      rw [hrel.2 j hj_sc, ← hv.2.2.2.2.2.2 _ (slab_arena_idx_lt hgeom hcl' (hpg_lt hcl' hkl_lt)
        hj_sc), ← hcpL]
      exact hslot.2.2.2 j hj
  · have hel : (sl' cl')[k'] = (sl cl')[k'] := by
      by_cases hc : cl' = cl
      · subst hc
        have hne_k : k' ≠ k := fun h => hreloc ⟨rfl, h⟩
        simp only [sl', Function.update_self]
        exact swapRemove_getElem_ne (by rwa [← Function.update_self cl' (swapRemove (sl cl') k) sl])
          hne_k
      · simp [sl', Function.update_of_ne hc]
    rw [hel]
    have hslot := hrep.2.2.2 cl' hcl' k' hk'_old
    have hcp_k' := hcp_eq cl' hcl' _ (div_lt_classPages (hgeom cl' hcl').1 hk'_old)
    refine ⟨hslot.1, hslot.2.1, ?_, fun j hj => ?_⟩
    · rw [how_keep cl' hcl' k' hk'_old (not_and_or.mp hreloc) hk',
        ← hv.2.2.2.2.2.1 _ (slab_owner_idx_lt hgeom hcl' (hpg_lt hcl' hk'_old)), ← hcp_k']
      exact hslot.2.2.1
    · have hj_sc : j < (g cl').2 := hslot.2.1 ▸ hj
      rw [har_keep cl' hcl' k' hk'_old (not_and_or.mp hreloc) hk' j hj_sc,
        ← hv.2.2.2.2.2.2 _ (slab_arena_idx_lt hgeom hcl' (hpg_lt hcl' hk'_old) hj_sc), ← hcp_k']
      exact hslot.2.2.2 j hj

private theorem slabPoolRep_swapRemove_view {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m m' : ℕ → ℕ} {cl k : ℕ}
    {ow' ar' : ℕ → ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hv : SlabView.Matches c v m)
    (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hslot_reloc : k + 1 < (sl cl).length →
      let kLast := (sl cl).length - 1
      let pgDst := v.cp (cl * c.maxPages + k / (g cl).1)
      let sDst := k % (g cl).1
      let pgLast := v.cp (cl * c.maxPages + kLast / (g cl).1)
      let sLast := kLast % (g cl).1
      let sc := (g cl).2
      ow' (pgDst * c.maxSlabsPerPage + sDst) = v.ow (pgLast * c.maxSlabsPerPage + sLast) ∧
      ∀ j < sc, ar' (pgDst * c.pageCells + sDst * sc + j) =
        v.ar (pgLast * c.pageCells + sLast * sc + j))
    (how_keep : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length,
      (cl' ≠ cl ∨ k' ≠ k) → k' < (Function.update sl cl (swapRemove (sl cl) k) cl').length →
      ow' (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.maxSlabsPerPage + k' % (g cl').1) =
        v.ow (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.maxSlabsPerPage + k' % (g cl').1))
    (har_keep : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length,
      (cl' ≠ cl ∨ k' ≠ k) → k' < (Function.update sl cl (swapRemove (sl cl) k) cl').length →
      ∀ j < (g cl').2,
        ar' (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.pageCells +
          k' % (g cl').1 * (g cl').2 + j) =
        v.ar (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.pageCells +
          k' % (g cl').1 * (g cl').2 + j))
    (hm' : SlabView.Matches c { v with
      fh := if ((sl cl).length - 1) % (g cl).1 = 0 then
        v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) + 1 else v.fh,
      fn := if ((sl cl).length - 1) % (g cl).1 = 0 then
        Function.update v.fn (v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1)) v.fh
        else v.fn,
      cc := Function.update v.cc cl ((sl cl).length - 1),
      ow := ow',
      ar := ar' } m') :
    SlabPoolRep c g (Function.update sl cl (swapRemove (sl cl) k)) m' := by
  have hcp_eq := SlabView.cp_eq_of_rep hrep hv
  have hinj := SlabView.cp_inj_of_rep hrep hcp_eq
  have hpred := classPages_pred (hgeom cl hcl).1 (Nat.zero_lt_of_lt hk)
  refine SlabPoolRep.congr_view hgeom hm'
    (slabPoolRep_swapRemove_pool hrep hgeom hv hcl hk) (fun cl' hcl' => ?_)
    (fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 => hinj c1 hc1 c2 hc2 p1 ?_ p2 ?_)
    (slabPoolRep_swapRemove_slots (v := v) hrep hgeom hv hcl hk hcp_eq hinj
      hslot_reloc how_keep har_keep)
  · by_cases h : cl' = cl
    · subst h
      simp [Function.update_self, swapRemove_length]
    · simp [Function.update_of_ne h, (hv.2.2.2.1 cl' hcl').symm.trans (hrep.2.1 cl' hcl')]
  · by_cases h : c1 = cl
    · subst h
      rw [Function.update_self, swapRemove_length] at hp1
      rw [hpred]
      split_ifs at * <;> omega
    · simpa [Function.update_of_ne h] using hp1
  · by_cases h : c2 = cl
    · subst h
      rw [Function.update_self, swapRemove_length] at hp2
      rw [hpred]
      split_ifs at * <;> omega
    · simpa [Function.update_of_ne h] using hp2

private theorem slab_view_pg_lt {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hv : SlabView.Matches c v m)
    {cl k : ℕ} (hcl : cl < c.numClasses) (hk : k < (sl cl).length) :
    cl * c.maxPages + k / (g cl).1 < c.numClasses * c.maxPages ∧
    v.cp (cl * c.maxPages + k / (g cl).1) < c.maxPages := by
  have hp_lt := lt_of_lt_of_le (div_lt_classPages (hgeom cl hcl).1 hk)
    (classPages_le_maxPages hrep hcl)
  have hcp_idx : cl * c.maxPages + k / (g cl).1 < c.numClasses * c.maxPages := by nlinarith
  refine ⟨hcp_idx, ?_⟩
  rw [← hv.2.2.2.2.1 _ hcp_idx]
  rcases hrep.1 with ⟨_, _, _, hact, hbp, _⟩
  refine lt_of_lt_of_le (hact _ ?_) hbp
  simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  exact ⟨cl, hcl, k / (g cl).1, div_lt_classPages (hgeom cl hcl).1 hk, rfl⟩

private theorem swapRemove_copy_preserves {a : SlabRemoveArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ} {ar' : ℕ → ℕ}
    (hrep : SlabPoolRep a.cfg g sl m) (hgeom : GeomValid a.cfg g)
    (hv : SlabView.Matches a.cfg v m)
    (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1) (hsc : a.sc = (g a.cl).2)
    (hk : a.k < (sl a.cl).length)
    (hkeep : ∀ idx < a.cfg.maxPages * a.cfg.pageCells,
      (∀ j < a.sc,
        v.cp (a.cl * a.cfg.maxPages + a.k / a.spp) * a.cfg.pageCells +
          a.k % a.spp * a.sc + j ≠ idx) →
      ar' idx = v.ar idx)
    {cl' k' : ℕ} (hcl' : cl' < a.cfg.numClasses) (hk' : k' < (sl cl').length)
    (hne : cl' ≠ a.cl ∨ k' ≠ a.k) :
    let c := a.cfg
    let pgDst := v.cp (a.cl * c.maxPages + a.k / a.spp)
    let kLast := (sl a.cl).length - 1
    let pgLast := v.cp (a.cl * c.maxPages + kLast / a.spp)
    let own' := Function.update v.ow (pgDst * c.maxSlabsPerPage + a.k % a.spp)
      (v.ow (pgLast * c.maxSlabsPerPage + kLast % a.spp))
    own' (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.maxSlabsPerPage + k' % (g cl').1) =
      v.ow (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.maxSlabsPerPage + k' % (g cl').1) ∧
    ∀ j < (g cl').2,
      ar' (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.pageCells +
          k' % (g cl').1 * (g cl').2 + j) =
        v.ar (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.pageCells +
          k' % (g cl').1 * (g cl').2 + j) := by
  have hcp_dst := (slab_view_pg_lt hrep hgeom hv hcl hk).1
  have hcp_k' := (slab_view_pg_lt hrep hgeom hv hcl' hk').1
  have hpg_k' := (slab_view_pg_lt hrep hgeom hv hcl' hk').2
  have h1 := hv.2.2.2.2.1 _ hcp_k'
  have h2 := hv.2.2.2.2.1 _ hcp_dst
  have hne_ow : v.cp (cl' * a.cfg.maxPages + k' / (g cl').1) * a.cfg.maxSlabsPerPage +
      k' % (g cl').1 ≠
      v.cp (a.cl * a.cfg.maxPages + a.k / a.spp) * a.cfg.maxSlabsPerPage + a.k % a.spp := by
    rw [hspp, ← h1, ← h2]
    exact slab_owner_slot_ne hgeom hrep.2.2.1 hcl' hcl hk' hk hne
  refine ⟨Function.update_of_ne hne_ow _ _, fun j hj =>
    hkeep _ (slab_arena_idx_lt hgeom hcl' hpg_k' hj) fun j' hj' => by
      rw [hspp, hsc, ← h1, ← h2]
      exact slab_arena_slot_ne hgeom hrep.2.2.1 hcl hcl' hk hk' (hsc ▸ hj') hj
        (Or.inl (hne.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)))⟩

private theorem swapRemove_copy_disj {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ} {sl : ℕ → List SlabEntry}
    {m : ℕ → ℕ} {v : SlabView} {cl k spp sc : ℕ} (hrep : SlabPoolRep c g sl m)
    (hgeom : GeomValid c g) (hv : SlabView.Matches c v m) (hcl : cl < c.numClasses)
    (hspp : spp = (g cl).1) (hsc : sc = (g cl).2) (hk : k < (sl cl).length)
    (hk_last_ne : k < (sl cl).length - 1)
    (hcp_dst : cl * c.maxPages + k / spp < c.numClasses * c.maxPages) :
    let kLast := (sl cl).length - 1
    let pgLast := v.cp (cl * c.maxPages + kLast / spp)
    ∀ j₁ < sc, ∀ j₂ < sc,
      pgLast * c.pageCells + kLast % spp * sc + j₁ ≠
        v.cp (cl * c.maxPages + k / spp) * c.pageCells + k % spp * sc + j₂ := by
  intro kLast pgLast j₁ hj₁ j₂ hj₂
  have hcp_last : cl * c.maxPages + kLast / (g cl).1 < c.numClasses * c.maxPages :=
    (slab_view_pg_lt hrep hgeom hv hcl (by omega : kLast < (sl cl).length)).1
  have h1 := hv.2.2.2.2.1 _ hcp_last
  rw [← hspp] at h1
  have h2 := hv.2.2.2.2.1 _ hcp_dst
  dsimp only [pgLast]
  rw [← h1, ← h2]
  simpa [← hspp, ← hsc] using slab_arena_slot_ne hgeom hrep.2.2.1 hcl hcl
    (by omega : kLast < (sl cl).length) hk (hsc ▸ hj₁) (hsc ▸ hj₂)
    (Or.inl (Or.inr (by omega)))

private theorem framedTriple_swapRemoveSlabProg_copy {w : ℕ} {a : SlabRemoveArgs}
    {g : ℕ → ℕ × ℕ} {sl : ℕ → List SlabEntry} {v : SlabView} {s : Memory.State}
    (henv : SlabPoolEnv w a.cfg) (hwf : Memory.WellFormed w s) (hall : a.cfg.Allocated s)
    (hrep : SlabPoolRep a.cfg g sl s.mem) (hgeom : GeomValid a.cfg g)
    (hv : SlabView.Matches a.cfg v s.mem) (hcl : a.cl < a.cfg.numClasses)
    (hspp : a.spp = (g a.cl).1) (hsc : a.sc = (g a.cl).2) (hk : a.k < (sl a.cl).length) :
    let c := a.cfg
    let kLast := (sl a.cl).length - 1
    let pgLast := v.cp (a.cl * c.maxPages + kLast / a.spp)
    let sLast := kLast % a.spp
    Memory.FramedTriple w s (if a.k < kLast then do
        let pDst := a.k / a.spp
        let sDst := a.k % a.spp
        if pDst < c.maxPages then do
          let pgDst ← readPackedGenProg
            (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + pDst)
          if pgDst < c.maxPages then do
            let lastOwn ← readPackedGenProg
              (((c.base, c.ownerOff), (c.ownerBits, c.w)),
                pgLast * c.maxSlabsPerPage + sLast)
            writePackedGenProg
              ((((c.base, c.ownerOff), (c.ownerBits, c.w)),
                pgDst * c.maxSlabsPerPage + sDst), lastOwn)
            let _ ← Realization.iterate copyCellStep
              ((((c.base, c.arenaOff), (c.cellBits, c.w)),
                pgLast * c.pageCells + sLast * a.sc),
                pgDst * c.pageCells + sDst * a.sc) a.sc 0
            pure (1, lastOwn)
          else pure (0, 0)
        else pure (0, 0)
      else pure (0, 0)) (6 * a.sc + 8) c.footprint fun ret s' =>
        ret = (if h : a.k + 1 < (sl a.cl).length then
          (1, ((sl a.cl)[(sl a.cl).length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h)
            Nat.one_pos)).owner) else (0, 0)) ∧
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧ ∃ ow' ar',
          SlabView.Matches c { v with ow := ow', ar := ar' } s'.mem ∧
          (a.k + 1 < (sl a.cl).length →
            let pgDst := v.cp (a.cl * c.maxPages + a.k / (g a.cl).1)
            let sDst := a.k % (g a.cl).1
            ow' (pgDst * c.maxSlabsPerPage + sDst) =
              v.ow (pgLast * c.maxSlabsPerPage + kLast % (g a.cl).1) ∧
            ∀ j < (g a.cl).2, ar' (pgDst * c.pageCells + sDst * (g a.cl).2 + j) =
              v.ar (pgLast * c.pageCells + kLast % (g a.cl).1 * (g a.cl).2 + j)) ∧
          (∀ cl' < c.numClasses, ∀ k' < (sl cl').length, (cl' ≠ a.cl ∨ k' ≠ a.k) →
            k' < (Function.update sl a.cl (swapRemove (sl a.cl) a.k) cl').length →
            ow' (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.maxSlabsPerPage +
              k' % (g cl').1) =
              v.ow (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.maxSlabsPerPage +
                k' % (g cl').1) ∧
            ∀ j < (g cl').2, ar' (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.pageCells +
                k' % (g cl').1 * (g cl').2 + j) =
              v.ar (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.pageCells +
                k' % (g cl').1 * (g cl').2 + j)) := by
  obtain ⟨hspp_pos, _, _⟩ := hgeom a.cl hcl
  let kLast := (sl a.cl).length - 1
  let pgLast := v.cp (a.cl * a.cfg.maxPages + kLast / a.spp)
  dsimp only [copyCellLoop]
  by_cases hlt : a.k < kLast
  · have hlt1 : a.k + 1 < (sl a.cl).length := by omega
    rw [ite_eq_left hlt, dite_eq_left hlt1]
    have hpDst_lt : a.k / a.spp < a.cfg.maxPages := hspp ▸ lt_of_lt_of_le
      (div_lt_classPages hspp_pos hk) (classPages_le_maxPages hrep hcl)
    have hcp_dst : a.cl * a.cfg.maxPages + a.k / a.spp <
        a.cfg.numClasses * a.cfg.maxPages := by nlinarith
    have hpgDst_lt : v.cp (a.cl * a.cfg.maxPages + a.k / a.spp) < a.cfg.maxPages :=
      hspp ▸ (slab_view_pg_lt hrep hgeom hv hcl hk).2
    have hpgLast_lt : pgLast < a.cfg.maxPages := by
      dsimp only [pgLast]
      exact hspp ▸ (slab_view_pg_lt hrep hgeom hv hcl (by omega : kLast < (sl a.cl).length)).2
    have hlast_ow_idx : pgLast * a.cfg.maxSlabsPerPage + kLast % a.spp <
        a.cfg.maxPages * a.cfg.maxSlabsPerPage :=
      hspp ▸ (slab_owner_idx_lt hgeom hcl hpgLast_lt :
        pgLast * a.cfg.maxSlabsPerPage + kLast % (g a.cl).1 <
          a.cfg.maxPages * a.cfg.maxSlabsPerPage)
    have hdst_ow_idx : v.cp (a.cl * a.cfg.maxPages + a.k / a.spp) * a.cfg.maxSlabsPerPage +
        a.k % a.spp < a.cfg.maxPages * a.cfg.maxSlabsPerPage :=
      hspp ▸ slab_owner_idx_lt hgeom hcl (hspp ▸ hpgDst_lt)
    rw [ite_eq_left hpDst_lt, show 6 * a.sc + 8 = 2 + (2 + (4 + (6 * a.sc + 0))) by omega]
    refine FramedTriple.call_eq (framedTriple_slabRead .clsPage henv hall hcp_dst)
      (Set.empty_subset _) ?_
    dsimp only [SlabSlot.off, SlabSlot.bits]
    rw [hv.2.2.2.2.1 _ hcp_dst, ite_eq_left hpgDst_lt]
    refine FramedTriple.call_eq (framedTriple_slabRead .owner henv hall hlast_ow_idx)
      (Set.empty_subset _) ?_
    dsimp only [SlabSlot.off, SlabSlot.bits]
    rw [hv.2.2.2.2.2.1 _ hlast_ow_idx]
    have hlast_own_eq : v.ow (pgLast * a.cfg.maxSlabsPerPage + kLast % a.spp) =
        (sl a.cl)[kLast].owner := by
      have hcpL := hv.2.2.2.2.1 _ (hspp ▸ (slab_view_pg_lt hrep hgeom hv hcl
        (by omega : kLast < (sl a.cl).length)).1)
      rw [← hv.2.2.2.2.2.1 _ hlast_ow_idx]
      dsimp only [pgLast]
      rw [← hcpL, hspp]
      exact (hrep.2.2.2 a.cl hcl kLast (by omega)).2.2.1
    refine FramedTriple.call (framedTriple_slabWrite .owner henv hwf hall hv hdst_ow_idx
      ((hv.2.2.2.2.2.1 _ hlast_ow_idx) ▸ readPacked_lt _ _ _ _ _))
      Set.Subset.rfl fun _ s₁ ⟨hfr₁, hwf₁, hv₁⟩ _ => ?_
    dsimp only [SlabSlot.upd] at hv₁
    refine FramedTriple.call (framedTriple_copyCellLoop henv hwf₁ (hall.mono (by rw [hfr₁])) hv₁
      (fun j hj => hspp ▸ hsc ▸ slab_arena_idx_lt hgeom hcl (hspp ▸ hpgLast_lt) (hsc ▸ hj))
      (fun j hj => hspp ▸ hsc ▸ slab_arena_idx_lt hgeom hcl (hspp ▸ hpgDst_lt) (hsc ▸ hj))
      (swapRemove_copy_disj hrep hgeom hv hcl hspp hsc hk hlt hcp_dst))
      Set.Subset.rfl fun _ s₂ ⟨hfr₂, hwf₂, ar', hv₂, hkeep, hcopy⟩ _ => ?_
    refine FramedTriple.pure ⟨by rw [hlast_own_eq], hfr₂.trans hfr₁, hwf₂, _, ar', hv₂,
      fun _ => ⟨by simp [pgLast, kLast, hspp, Function.update_self], fun j hj =>
        by simpa [hspp, hsc] using hcopy j (hsc ▸ hj)⟩,
      fun cl' hcl' k' hk' hne _ => swapRemove_copy_preserves hrep hgeom hv hcl hspp hsc hk
        (fun idx hidx hne' => hkeep idx hidx fun j hj => (hne' j hj).symm) hcl' hk' hne⟩
  · have hlt1 : ¬(a.k + 1 < (sl a.cl).length) := by omega
    rw [ite_eq_right hlt, dite_eq_right hlt1]
    exact (FramedTriple.pure ⟨rfl, rfl, hwf, v.ow, v.ar, hv, fun h => absurd h hlt1,
      fun _ _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩ : Memory.FramedTriple _ _ _ 0 _ _).mono
      (Nat.zero_le _) fun _ _ => id

private theorem framedTriple_swapRemoveSlabProg_reclaim {w : ℕ} {c : SlabPoolConfig}
    {v : SlabView} {sLast pgLast : ℕ} {s : Memory.State}
    (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hv : SlabView.Matches c v s.mem) (hpg_lt : pgLast < c.maxPages)
    (hfh_lt : v.fh < 2 ^ c.ptrBits) :
    Memory.FramedTriple w s (if sLast = 0 then
        poolPushProg ⟨c.base, c.freeHeadOff, c.freeNextOff, c.ptrBits, c.w, pgLast⟩
      else pure ()) 6 c.footprint fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧ SlabView.Matches c { v with
          fh := if sLast = 0 then pgLast + 1 else v.fh,
          fn := if sLast = 0 then Function.update v.fn pgLast v.fh else v.fn } s'.mem := by
  have hw_c : 0 < c.w := henv.w_eq ▸ henv.w_pos
  by_cases hs0 : sLast = 0
  · simp only [hs0, ↓reduceIte]
    exact (framedTriple_poolPushProg (R := c.region) 0 2 (by decide) henv.w_eq henv.w_pos
      henv.ptrBits_le henv.maxPages_lt hwf hall henv.disjoint (base := c.base)
      (fhOff := c.freeHeadOff) (nextOff := c.freeNextOff) rfl rfl hpg_lt
      (hv.1 ▸ hfh_lt)).mono le_rfl fun _ s' ⟨hfr', hwf', hfh', hfn', hother⟩ => ⟨hfr', hwf', hfh',
      (hother 1 (by decide) (by decide) _ le_rfl (Nat.lt_succ_self _)).trans hv.2.1,
      fun x hx => (hfn' x hx).trans (by
        by_cases hxp : x = pgLast
        · subst hxp
          simp [hv.1]
        · simp [Function.update_of_ne hxp, hv.2.2.1 x hx]),
      fun _ h => (region_readPacked_of_mem_eq hw_c (hother 3 (by decide) (by decide)) rfl h).trans
        (hv.2.2.2.1 _ h),
      fun _ h => (region_readPacked_of_mem_eq hw_c (hother 4 (by decide) (by decide)) rfl h).trans
        (hv.2.2.2.2.1 _ h),
      fun _ h => (region_readPacked_of_mem_eq hw_c (hother 5 (by decide) (by decide)) rfl h).trans
        (hv.2.2.2.2.2.1 _ h),
      fun _ h => (region_readPacked_of_mem_eq hw_c (hother 6 (by decide) (by decide)) rfl h).trans
        (hv.2.2.2.2.2.2 _ h)⟩
  · simp only [hs0, ↓reduceIte]
    exact FramedTriple.pure ⟨rfl, hwf, hv⟩

private theorem framedTriple_swapRemoveSlabProg_tail {w : ℕ} {a : SlabRemoveArgs}
    {g : ℕ → ℕ × ℕ} {sl : ℕ → List SlabEntry} {v : SlabView} {s s₁ : Memory.State}
    {ret : ℕ × ℕ} {ow' ar' : ℕ → ℕ}
    (henv : SlabPoolEnv w a.cfg) (hwf₁ : Memory.WellFormed w s₁) (hall₁ : a.cfg.Allocated s₁)
    (hrep : SlabPoolRep a.cfg g sl s.mem) (hgeom : GeomValid a.cfg g)
    (hv : SlabView.Matches a.cfg v s.mem) (hcl : a.cl < a.cfg.numClasses)
    (hspp : a.spp = (g a.cl).1) (hk : a.k < (sl a.cl).length)
    (hspp_pos : 0 < (g a.cl).1) (hspp_le : (g a.cl).1 ≤ a.cfg.maxSlabsPerPage)
    (hpLast_lt : ((sl a.cl).length - 1) / a.spp < a.cfg.maxPages)
    (hpgLast_lt : v.cp (a.cl * a.cfg.maxPages + ((sl a.cl).length - 1) / a.spp) < a.cfg.maxPages)
    (hret : ret = (if h : a.k + 1 < (sl a.cl).length then
      (1, ((sl a.cl)[(sl a.cl).length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos)).owner)
      else (0, 0)))
    (hfr₁ : s₁.frontier = s.frontier)
    (hv₁ : SlabView.Matches a.cfg { v with ow := ow', ar := ar' } s₁.mem)
    (hreloc : a.k + 1 < (sl a.cl).length →
      let kLast := (sl a.cl).length - 1
      let pgDst := v.cp (a.cl * a.cfg.maxPages + a.k / (g a.cl).1)
      let sDst := a.k % (g a.cl).1
      let pgLast := v.cp (a.cl * a.cfg.maxPages + kLast / a.spp)
      ow' (pgDst * a.cfg.maxSlabsPerPage + sDst) =
        v.ow (pgLast * a.cfg.maxSlabsPerPage + kLast % (g a.cl).1) ∧
      ∀ j < (g a.cl).2, ar' (pgDst * a.cfg.pageCells + sDst * (g a.cl).2 + j) =
        v.ar (pgLast * a.cfg.pageCells + kLast % (g a.cl).1 * (g a.cl).2 + j))
    (hkeep_all : ∀ cl' < a.cfg.numClasses, ∀ k' < (sl cl').length, (cl' ≠ a.cl ∨ k' ≠ a.k) →
      k' < (Function.update sl a.cl (swapRemove (sl a.cl) a.k) cl').length →
      ow' (v.cp (cl' * a.cfg.maxPages + k' / (g cl').1) * a.cfg.maxSlabsPerPage +
        k' % (g cl').1) =
        v.ow (v.cp (cl' * a.cfg.maxPages + k' / (g cl').1) * a.cfg.maxSlabsPerPage +
          k' % (g cl').1) ∧
      ∀ j < (g cl').2, ar' (v.cp (cl' * a.cfg.maxPages + k' / (g cl').1) * a.cfg.pageCells +
          k' % (g cl').1 * (g cl').2 + j) =
        v.ar (v.cp (cl' * a.cfg.maxPages + k' / (g cl').1) * a.cfg.pageCells +
          k' % (g cl').1 * (g cl').2 + j)) :
    let c := a.cfg
    let kLast := (sl a.cl).length - 1
    Memory.FramedTriple w s₁ (writePackedGenProg
        ((((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl), kLast) >>= fun _ =>
      (if kLast % a.spp = 0 then
          poolPushProg ⟨c.base, c.freeHeadOff, c.freeNextOff, c.ptrBits, c.w,
            v.cp (a.cl * c.maxPages + kLast / a.spp)⟩
        else pure ()) >>= fun _ => pure ret) (4 + (6 + 0)) a.cfg.footprint fun res s' =>
      (if h : a.k + 1 < (sl a.cl).length then
        res = (1, ((sl a.cl)[(sl a.cl).length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h)
          Nat.one_pos)).owner)
      else res = (0, 0)) ∧
      SlabPoolRep a.cfg g (Function.update sl a.cl (swapRemove (sl a.cl) a.k)) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  let c := a.cfg
  let kLast := (sl a.cl).length - 1
  have hkLast_lt_pb : kLast < 2 ^ c.ptrBits := by
    have := slab_cnt_lt_of_div (hspp ▸ hspp_pos) (hspp ▸ hspp_le) hpLast_lt
    exact lt_of_lt_of_le (by omega) (le_of_lt henv.maxSlabs_lt)
  refine FramedTriple.call (framedTriple_slabWrite .clsCount henv hwf₁ hall₁ hv₁ hcl hkLast_lt_pb)
    Set.Subset.rfl fun _ s₂ ⟨hfr₂, hwf₂, hv₂⟩ _ => ?_
  have hall₂ : c.Allocated s₂ := hall₁.mono (by rw [hfr₂])
  have hfh_lt : v.fh < 2 ^ c.ptrBits := by
    rcases hrep.1 with ⟨_, _, _, _, hbp, _⟩
    exact lt_of_le_of_lt (hv.1 ▸ (PoolInv.freeHead_le hrep.1).trans hbp) henv.maxPages_lt
  refine FramedTriple.call (framedTriple_swapRemoveSlabProg_reclaim henv hwf₂ hall₂ hv₂
    hpgLast_lt hfh_lt) Set.Subset.rfl fun _ s₃ ⟨hfr₃, hwf₃, hv₃⟩ _ => ?_
  refine FramedTriple.pure ⟨?_, slabPoolRep_swapRemove_view hrep hgeom hv hcl hk
    (fun h => by simpa [← hspp] using hreloc h)
    (fun c' hc' k' hk' hne hk'' => (hkeep_all c' hc' k' hk' hne hk'').1)
    (fun c' hc' k' hk' hne hk'' => (hkeep_all c' hc' k' hk' hne hk'').2)
    (by simpa [← hspp, SlabSlot.upd] using hv₃),
    hfr₃.trans (hfr₂.trans hfr₁), hwf₃⟩
  split_ifs at hret ⊢
  · exact hret
  · exact hret

/-- Framed specification for `swapRemoveSlabProg`: removes slab `a.k` from class `a.cl` by
copying the last slab into slot `a.k` (when `a.k + 1 < (sl a.cl).length`) and reclaiming the tail
page when it becomes empty, preserves the frontier and `WellFormed w`, and runs in cost at most
`6 * a.sc + 22`. -/
theorem framedTriple_swapRemoveSlabProg {w : ℕ} {a : SlabRemoveArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w a.cfg)
    (hwf : Memory.WellFormed w s) (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem)
    (hgeom : GeomValid a.cfg g) (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1)
    (hsc : a.sc = (g a.cl).2) (hk : a.k < (sl a.cl).length) :
    Memory.FramedTriple w s (swapRemoveSlabProg a) (6 * a.sc + 22) a.cfg.footprint fun res s' =>
      (if h : a.k + 1 < (sl a.cl).length then
        res = (1, ((sl a.cl)[(sl a.cl).length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h)
          Nat.one_pos)).owner)
      else res = (0, 0)) ∧
      SlabPoolRep a.cfg g (Function.update sl a.cl (swapRemove (sl a.cl) a.k)) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  let c := a.cfg
  let v := SlabView.ofMem c s.mem
  have hv : SlabView.Matches c v s.mem := SlabView.ofMem_matches c s.mem
  obtain ⟨hspp_pos, hspp_le, hmul_le⟩ := hgeom a.cl hcl
  have hsc_div : a.sc ≤ c.pageCells / a.spp :=
    (Nat.le_div_iff_mul_le (hspp ▸ hspp_pos)).mpr (by
      rw [hspp, hsc, Nat.mul_comm]
      exact hmul_le)
  let kLast := (sl a.cl).length - 1
  have hkLast_lt : kLast < (sl a.cl).length := Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos
  have hpLast_lt : kLast / a.spp < c.maxPages :=
    hspp ▸ lt_of_lt_of_le (div_lt_classPages hspp_pos hkLast_lt) (classPages_le_maxPages hrep hcl)
  have hcp_last : a.cl * c.maxPages + kLast / a.spp < c.numClasses * c.maxPages := by nlinarith
  have hpgLast_lt : v.cp (a.cl * c.maxPages + kLast / a.spp) < c.maxPages :=
    hspp ▸ (slab_view_pg_lt hrep hgeom hv hcl hkLast_lt).2
  dsimp only [swapRemoveSlabProg]
  rw [ite_eq_left ⟨hcl, hspp ▸ hspp_pos, hspp ▸ hspp_le, hsc_div⟩]
  have hr1 := framedTriple_slabRead .clsCount henv hall hcl
  rw [show 6 * a.sc + 22 = 2 + (2 + ((6 * a.sc + 8) + (4 + (6 + 0)))) by omega]
  refine FramedTriple.call_eq hr1 (Set.empty_subset _) ?_
  dsimp only [SlabSlot.off, SlabSlot.bits]
  dsimp only [SlabPoolRep] at hrep
  rw [show readPacked (a.cfg.base + c.clsCountOff) c.ptrBits a.cfg.w s.mem a.cl =
      (sl a.cl).length from hrep.2.1 a.cl hcl,
    ite_eq_left ⟨Nat.zero_lt_of_lt hk, hk⟩, ite_eq_left hpLast_lt]
  have hr2 := framedTriple_slabRead .clsPage henv hall hcp_last
  refine FramedTriple.call_eq hr2 (Set.empty_subset _) ?_
  dsimp only [SlabSlot.off, SlabSlot.bits]
  rw [hv.2.2.2.2.1 _ hcp_last, ite_eq_left hpgLast_lt]
  let k : ℕ × ℕ → Memory.Prog (ℕ × ℕ) := fun ret =>
    writePackedGenProg ((((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl), kLast) >>=
      fun _ => (if kLast % a.spp = 0 then
          poolPushProg ⟨c.base, c.freeHeadOff, c.freeNextOff, c.ptrBits, c.w,
            v.cp (a.cl * c.maxPages + kLast / a.spp)⟩
        else pure ()) >>= fun _ => pure ret
  have hcall : Memory.FramedTriple w s (_ >>= k) (6 * a.sc + 8 + (4 + (6 + 0))) c.footprint
      fun res s' => (if h : a.k + 1 < (sl a.cl).length then
          res = (1, ((sl a.cl)[(sl a.cl).length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h)
            Nat.one_pos)).owner) else res = (0, 0)) ∧
        SlabPoolRep a.cfg g (Function.update sl a.cl (swapRemove (sl a.cl) a.k)) s'.mem ∧
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' :=
    FramedTriple.call (framedTriple_swapRemoveSlabProg_copy henv hwf hall hrep hgeom hv hcl
      hspp hsc hk) Set.Subset.rfl
      fun ret s₁ ⟨hret, hfr₁, hwf₁, ow', ar', hv₁, hreloc, hkeep_all⟩ _ =>
        framedTriple_swapRemoveSlabProg_tail henv hwf₁ (hall.mono (by rw [hfr₁])) hrep hgeom hv hcl
          hspp hk hspp_pos hspp_le hpLast_lt hpgLast_lt hret hfr₁ hv₁ hreloc hkeep_all
  simpa only [copyCellLoop, k, prog_ite_bind, bind_assoc, pure_bind] using hcall

/-! ## Section 6: Uniform Parameter-Free `Realizes .exact` Certificates -/

private theorem mul_add_lt_mul_of_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) :
    a * B + b < A * B := by
  have : a + 1 ≤ A := ha
  calc a * B + b < a * B + B := Nat.add_lt_add_left hb _
    _ = (a + 1) * B := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ A * B := Nat.mul_le_mul_right B this

private theorem slab_arena_idx_lt_total {pg s spp sc pageCells maxPages j : ℕ}
    (hpg : pg < maxPages) (hspp : 0 < spp) (hsc : sc ≤ pageCells / spp) (hj : j < sc) :
    pg * pageCells + s % spp * sc + j < maxPages * pageCells := by
  have hm : s % spp < spp := Nat.mod_lt _ hspp
  have hmul : spp * sc ≤ pageCells := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hspp).mp hsc
  have h1 : (s % spp + 1) * sc ≤ spp * sc := Nat.mul_le_mul_right sc hm
  have h2 : s % spp * sc + j < pageCells := by
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  rw [Nat.add_assoc]
  exact mul_add_lt_mul_of_lt hpg h2

private theorem slab_arena_base_fits {w pg s spp sc pageCells maxPages : ℕ}
    (_hw : 0 < w) (hpg : pg < maxPages) (hspp : 0 < spp) (hsc : sc ≤ pageCells / spp)
    (hcap : Fits w (maxPages * pageCells)) :
    Fits w (pg * pageCells + s % spp * sc) := by
  by_cases hpc : pageCells = 0
  · have : sc = 0 := by
      rw [hpc, Nat.zero_div] at hsc
      exact Nat.eq_zero_of_le_zero hsc
    simp only [hpc, this, Nat.mul_zero, Nat.add_zero]
    exact Nat.two_pow_pos w
  · by_cases hsc0 : sc = 0
    · simp only [hsc0, Nat.mul_zero, Nat.add_zero]
      exact lt_trans (mul_add_lt_mul_of_lt hpg (Nat.pos_of_ne_zero hpc)) hcap
    · have hm : s % spp < spp := Nat.mod_lt _ hspp
      have hmul : spp * sc ≤ pageCells := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hspp).mp hsc
      have h1 : (s % spp + 1) * sc ≤ spp * sc := Nat.mul_le_mul_right sc hm
      have h2 : s % spp * sc < pageCells := by
        rw [Nat.add_mul, Nat.one_mul] at h1
        have : 0 < sc := Nat.pos_of_ne_zero hsc0
        omega
      exact lt_trans (mul_add_lt_mul_of_lt hpg h2) hcap

/-- Uniform parameter-free `Realizes .exact` certificate for `hasPageQuotaProg`. -/
theorem realizes_hasPageQuotaProg :
    Realizes .exact hasPageQuotaProg slabPoolConfigWords WordEncoding.encode
      (fun w c _ => SlabPoolEnv w c) (fun _ _ => 0) := by
  realize
  all_goals first
    | exact Nat.one_lt_two_pow h.w_pos.ne'
    | exact h.fits.wordFits 0 rfl
    | exact h.fits.wordFits 1 rfl

/-- Uniform parameter-free `Realizes .exact` certificate for `readOwnerProg`. -/
theorem realizes_readOwnerProg :
    Realizes .exact readOwnerProg slabSlotArgsWords WordEncoding.encode
      (fun w a _ => SlabPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals first
    | exact h.fits.packedSafe h.w_eq.symm h.w_pos h.ptrBits_le 4 rfl
        (mul_add_lt_mul_of_lt (by omega) (by omega))
    | exact h.fits.packedSafe h.w_eq.symm h.w_pos h.ownerBits_le 5 rfl
        (mul_add_lt_mul_of_lt (by omega) (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)))
    | exact lt_trans (mul_add_lt_mul_of_lt (by omega) (by omega)) h.clsPageCap_fits
    | exact lt_trans
        (mul_add_lt_mul_of_lt (by omega) (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)))
        (h.maxSlabs_lt.trans_le (Nat.pow_le_pow_right two_pos h.ptrBits_le))
    | omega

/-- Uniform parameter-free `Realizes .exact` certificate for `readCellProg`. -/
theorem realizes_readCellProg :
    Realizes .exact readCellProg slabCellArgsWords WordEncoding.encode
      (fun w a _ => SlabPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals first
    | exact h.fits.packedSafe h.w_eq.symm h.w_pos h.ptrBits_le 4 rfl
        (mul_add_lt_mul_of_lt (by omega) (by omega))
    | exact h.fits.packedSafe h.w_eq.symm h.w_pos h.cellBits_le 6 rfl
        (slab_arena_idx_lt_total (by omega) (by omega) (by omega) (by omega))
    | exact lt_trans (mul_add_lt_mul_of_lt (by omega) (by omega)) h.clsPageCap_fits
    | exact lt_trans (slab_arena_idx_lt_total (by omega) (by omega) (by omega) (by omega))
        h.arenaCap_fits
    | omega

/-- Uniform parameter-free `Realizes .exact` certificate for `writeCellProg`. -/
theorem realizes_writeCellProg :
    Realizes .exact writeCellProg slabWriteArgsWords WordEncoding.encode
      (fun w a _ => SlabPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals first
    | exact h.fits.packedSafe h.w_eq.symm h.w_pos h.ptrBits_le 4 rfl
        (mul_add_lt_mul_of_lt (by omega) (by omega))
    | exact h.fits.packedSafe h.w_eq.symm h.w_pos h.cellBits_le 6 rfl
        (slab_arena_idx_lt_total (by omega) (by omega) (by omega) (by omega))
    | exact lt_trans (mul_add_lt_mul_of_lt (by omega) (by omega)) h.clsPageCap_fits
    | exact lt_trans (slab_arena_idx_lt_total (by omega) (by omega) (by omega) (by omega))
        h.arenaCap_fits
    | omega

/-- Uniform parameter-free `Realizes .exact` certificate for `allocSlabProg`. -/
theorem realizes_allocSlabProg :
    Realizes .exact allocSlabProg slabAllocArgsWords WordEncoding.encode
      (fun w a _ => SlabPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_poolPopProg, realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    have hmpw : d.cfg.maxPages < 2 ^ w :=
      h.maxPages_lt.trans_le (Nat.pow_le_pow_right two_pos h.ptrBits_le)
    have hmsw : d.cfg.maxPages * d.cfg.maxSlabsPerPage < 2 ^ w :=
      h.maxSlabs_lt.trans_le (Nat.pow_le_pow_right two_pos h.ptrBits_le)
    first
    | exact h.w_eq
    | exact h.w_pos
    | exact h.ptrBits_le
    | exact h.maxPages_lt
    | exact h.fits.wordFits 0 rfl
    | exact h.fits.wordFits 1 rfl
    | exact by simpa only [h.w_eq, SlabPoolConfig.region] using h.fits 2
    | exact h.fits.packedSafe h.w_eq.symm h.w_pos h.ptrBits_le 3 rfl (by omega)
    | exact h.fits.packedSafe h.w_eq.symm h.w_pos h.ptrBits_le 4 rfl
        (mul_add_lt_mul_of_lt (by omega) (by omega))
    | exact h.fits.packedSafe h.w_eq.symm h.w_pos h.ownerBits_le 5 rfl
        (mul_add_lt_mul_of_lt (by omega) (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)))
    | exact lt_trans (mul_add_lt_mul_of_lt (by omega) (by omega)) h.clsPageCap_fits
    | exact lt_trans
        (mul_add_lt_mul_of_lt (by omega) (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)))
        hmsw
    | fits
    | omega

private def copyCellStepSafe (w : ℕ)
    (q : (((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ)) (_s : Memory.State) : Prop :=
  let (((((base, arenaOff), (cellBits, cw)), srcBase), dstBase), j) := q
  ∃ N : ℕ, cw = w ∧ 0 < w ∧ cellBits ≤ w ∧ srcBase + j < N ∧ dstBase + j < N ∧
    Fits w (j + 1) ∧ Fits w base ∧ Fits w arenaOff ∧ Fits w cellBits ∧ Fits w cw ∧
    Fits w srcBase ∧ Fits w dstBase ∧ Fits w j ∧ Fits w (srcBase + j) ∧ Fits w (dstBase + j) ∧
    Fits w N ∧ Fits w (base + arenaOff + packedWords N cellBits w)

private theorem realizes_copyCellStep :
    Realizes .exact copyCellStep WordEncoding.encode WordEncoding.encode
      copyCellStepSafe (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    rcases h with ⟨N, rfl, hw, hcb, hsrc, hdst, hj1, hb, ho, hcb_f, hcw, hsb, hdb, hj, hsj,
      hdj, hN, hfit⟩
    first
    | exact ⟨N, rfl, hw, hcb, hsrc, hfit⟩
    | exact ⟨N, rfl, hw, hcb, hdst, hfit⟩
    | exact hsj | exact hdj | exact hj1

private theorem copyCell_iterationSafe {w : ℕ} {c : SlabPoolConfig} {srcBase dstBase sc : ℕ}
    {s : Memory.State} (henv : SlabPoolEnv w c)
    (hsrc_lt : ∀ j < sc, srcBase + j < c.maxPages * c.pageCells)
    (hdst_lt : ∀ j < sc, dstBase + j < c.maxPages * c.pageCells)
    (hsrc_fit : Fits w srcBase) (hdst_fit : Fits w dstBase) (hsc_fit : Fits w sc) :
    Realization.iterationSafe copyCellStep copyCellStepSafe w
      ((((c.base, c.arenaOff), (c.cellBits, c.w)), srcBase), dstBase) sc 0 s := by
  refine Realization.iterationSafe_of_stepInv copyCellStep copyCellStepSafe w
    ((((c.base, c.arenaOff), (c.cellBits, c.w)), srcBase), dstBase)
    (fun rem j _ => j + rem = sc)
    (fun rem j _ hsum => ?_) (Nat.zero_add sc)
  have hcb_fit : Fits w c.cellBits := henv.cellBits_le.trans_lt Nat.lt_two_pow_self
  have hcw_fit : Fits w c.w := by
    rw [henv.w_eq]
    exact Nat.lt_two_pow_self
  have hbase_fit : Fits w c.base :=
    (henv.fits 0).of_le (by
      dsimp only [SlabPoolConfig.region]
      omega)
  have hoff_fit : Fits w c.arenaOff :=
    (henv.fits 6).of_le (by
      dsimp only [SlabPoolConfig.region]
      omega)
  have hj_lt : j < sc := by omega
  have harw : c.maxPages * c.pageCells < 2 ^ w := henv.arenaCap_fits
  have hj1_fit : Fits w (j + 1) := lt_of_le_of_lt (by omega) hsc_fit
  have hj_fit : Fits w j := hj_lt.trans hsc_fit
  have hfit6 : Fits w (c.base + c.arenaOff +
      packedWords (c.maxPages * c.pageCells) c.cellBits w) := by
    simpa only [← henv.w_eq, SlabPoolConfig.region] using henv.fits 6
  refine ⟨⟨c.maxPages * c.pageCells, henv.w_eq, henv.w_pos, henv.cellBits_le, hsrc_lt j hj_lt,
    hdst_lt j hj_lt, hj1_fit, hbase_fit, hoff_fit, hcb_fit, hcw_fit, hsrc_fit, hdst_fit, hj_fit,
    (hsrc_lt j hj_lt).trans harw, (hdst_lt j hj_lt).trans harw, henv.arenaCap_fits, hfit6⟩, ?_⟩
  simp only [copyCellStep, StateTransitionSpec.clientResult_bind, readPackedGenProg,
    writePackedGenProg, clientResult_readPackedProg, StateTransitionSpec.clientResult_pure]
  omega

private theorem slab_sc_fits {w spp sc pageCells maxPages : ℕ}
    (_hspp : 0 < spp) (hsc : sc ≤ pageCells / spp) (hmp : 0 < maxPages)
    (hcap : Fits w (maxPages * pageCells)) :
    Fits w sc := by
  refine lt_of_le_of_lt ?_ hcap
  have : sc ≤ pageCells := Nat.le_trans hsc (Nat.div_le_self _ _)
  exact this.trans (Nat.le_mul_of_pos_left _ hmp)

private theorem realizes_copyCellLoop :
    Realizes .exact copyCellLoop WordEncoding.encode WordEncoding.encode
      (fun w d s => Realization.iterationSafe copyCellStep copyCellStepSafe w d.1.1 d.2 d.1.2 s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_copyCellStep
    (fun _ _ => by
      dsimp only [copyCellStep, memoryCost, StateTransitionSpec.totalCost,
        StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
        readPackedGenProg, readPackedProg]
      simp [Memory.spec, Memory.charge])

/-- Uniform parameter-free `Realizes .exact` certificate for `swapRemoveSlabProg`. -/
theorem realizes_swapRemoveSlabProg :
    Realizes .exact swapRemoveSlabProg slabRemoveArgsWords WordEncoding.encode
      (fun w a _ => SlabPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_poolPushProg, realizes_readPackedGen, realizes_writePackedGen,
    realizes_copyCellLoop]
  all_goals
    have hmpw : d.cfg.maxPages < 2 ^ w :=
      h.maxPages_lt.trans_le (Nat.pow_le_pow_right two_pos h.ptrBits_le)
    have hmsw : d.cfg.maxPages * d.cfg.maxSlabsPerPage < 2 ^ w :=
      h.maxSlabs_lt.trans_le (Nat.pow_le_pow_right two_pos h.ptrBits_le)
    first
    | exact h.w_eq
    | exact h.w_pos
    | exact h.ptrBits_le
    | exact ⟨d.cfg.maxPages, h.maxPages_lt, by omega,
        by simpa only [h.w_eq, SlabPoolConfig.region] using h.fits 2⟩
    | exact h.fits.wordFits 0 rfl
    | exact h.fits.packedSafe h.w_eq.symm h.w_pos h.ptrBits_le 3 rfl (by omega)
    | exact h.fits.packedSafe h.w_eq.symm h.w_pos h.ptrBits_le 4 rfl
        (mul_add_lt_mul_of_lt (by omega) (by omega))
    | exact h.fits.packedSafe h.w_eq.symm h.w_pos h.ownerBits_le 5 rfl
        (mul_add_lt_mul_of_lt (by omega) (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)))
    | exact copyCell_iterationSafe h
        (fun j hj => slab_arena_idx_lt_total (by omega) (by omega) (by omega) hj)
        (fun j hj => slab_arena_idx_lt_total (by omega) (by omega) (by omega) hj)
        (slab_arena_base_fits h.w_pos (by omega) (by omega) (by omega) h.arenaCap_fits)
        (slab_arena_base_fits h.w_pos (by omega) (by omega) (by omega) h.arenaCap_fits)
        (slab_sc_fits (spp := d.spp) (by omega) (by omega) (by omega) h.arenaCap_fits)
    | exact lt_trans (mul_add_lt_mul_of_lt (by omega) (by omega)) h.clsPageCap_fits
    | exact lt_trans
        (mul_add_lt_mul_of_lt (by omega) (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)))
        hmsw
    | exact slab_arena_base_fits h.w_pos (by omega) (by omega) (by omega) h.arenaCap_fits
    | fits
    | omega

end Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

end
