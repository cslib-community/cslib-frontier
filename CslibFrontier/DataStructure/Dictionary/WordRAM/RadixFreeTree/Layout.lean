/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Accessors
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Memory Layout, Pure Tree Extraction, and `nodeFirstZeroProg` for `RadixFreeTree`

This module defines the 13-word `FreeTreeParams` layout descriptor, pure height-`5`
`FreeSlotTree p.B 5` bitmap extraction (`extractFreeTreeAt`, `extractFreeTree`), and the
shared least-`0`-bit chunk scanner (`nodeFirstZeroProg`) and power literal helper (`powLitProg`)
used by height-`5` `B`-ary free-slot radix tree operations.

## Main definitions

* `FreeTreeParams`, `freeTreeParamsWords`, `FreeTreeParams.Valid`: 13-word tree descriptor and
  disjointness/fit validity predicate with explicit `nodeChunks` bound (`B ≤ nodeChunks * frp.b`).
* `extractFreeTreeAt`, `extractFreeTree`: pure `FreeSlotTree p.B h` view of complement occupancy
  bitmaps (`memBit = false` indicates a free slot).
* `nodeFirstZeroProg`, `powLitProg`: shared `Memory.Prog` building blocks for scanning a node's
  `B`-bit bitmap via `FourRussiansProg` and computing `p.B ^ k`.

## Main results

* `extractFreeTreeAt_congr`, `extractFreeTree_congr`, `isFree_extractFreeTree`,
  `valid_extractFreeTree_of_zero`: pure tree extraction and frame bridges.
* `realizesBounded_nodeFirstZero`, `nodeFirstZero_framedTriple`: `RealizesBounded .exact` and
  `Memory.FramedTriple` specifications for `nodeFirstZeroProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: Pure `FreeSlotTree` Extraction and Bitmap Bridges -/

/-- Read bit `idx` from a contiguous `w`-bit word array starting at `base`. -/
@[expose] def memBit (base w : ℕ) (mem : ℕ → ℕ) (idx : ℕ) : Bool :=
  (mem (base + idx / w)).testBit (idx % w)

/-- 13-word runtime descriptor for a height-5 (6-level) `B`-ary free-slot radix tree stored in
six strided `regWords`-word regions starting at `frp.base + offTree`. -/
structure FreeTreeParams where
  /-- Four-Russians table parameters (`frp.b` chunk width). -/
  frp : FRTablesParams
  /-- Branching factor `B` per node (`1 ≤ B ≤ nodeChunks * frp.b`). -/
  B : ℕ
  /-- Number of `frp.b`-bit chunks covering `B` (`B ≤ nodeChunks * frp.b`). -/
  nodeChunks : ℕ
  /-- Word offset of the level-`0` (leaf) bitmap region relative to `frp.base`. -/
  offTree : ℕ
  /-- Word stride between consecutive levels `0 .. 5`. -/
  regWords : ℕ
  /-- Maximum level-`0` node index (`numCubbies * B ^ 5 - 1`). -/
  maxNodeIdx : ℕ
  deriving DecidableEq, Repr

/-- Explicit 13-word encoding of `FreeTreeParams`. -/
word_enc_structure freeTreeParamsWords : FreeTreeParams where
  frp : frTablesParamsWords,
  B : wordWords,
  nodeChunks : wordWords,
  offTree : wordWords,
  regWords : wordWords,
  maxNodeIdx : wordWords

/-- Memory region `[frp.base + offTree + lvl * regWords, + regWords)` for level `lvl`. -/
@[expose, region_simps] def FreeTreeParams.levelRegion (p : FreeTreeParams)
    (lvl : ℕ) : Set ℕ :=
  Set.Ico (p.frp.base + p.offTree + lvl * p.regWords)
    (p.frp.base + p.offTree + (lvl + 1) * p.regWords)

/-- Full 6-level memory region `[frp.base + offTree, + 6 * regWords)`. -/
@[expose, region_simps] def FreeTreeParams.treeRegion (p : FreeTreeParams) : Set ℕ :=
  Set.Ico (p.frp.base + p.offTree) (p.frp.base + p.offTree + 6 * p.regWords)

/-- Validity of `FreeTreeParams` against `frontier`: valid Four-Russians tables, positive branching
factor `B ≤ nodeChunks * frp.b` with `nodeChunks * frp.b < 2 ^ w`, capacity/stride fit bounds,
frontier containment, and disjointness from `frp.allRegion`. -/
structure FreeTreeParams.Valid (p : FreeTreeParams) (frontier : ℕ) : Prop where
  /-- Underlying Four-Russians tables are valid. -/
  frp_valid : p.frp.Valid frontier
  /-- Branching factor is positive. -/
  B_pos : 0 < p.B
  /-- Branching factor fits inside `nodeChunks` chunks of width `frp.b`. -/
  B_le_chunks : p.B ≤ p.nodeChunks * p.frp.b
  /-- Chunk scan bit offset fits in a machine word. -/
  chunks_fit : p.nodeChunks * p.frp.b < 2 ^ p.frp.w
  /-- Single tree slot count `B ^ 6` fits in a machine word. -/
  B6_lt : p.B ^ 6 < 2 ^ p.frp.w
  /-- Total leaf index range `(maxNodeIdx + 1) * B` fits in a machine word. -/
  maxNode_fit : (p.maxNodeIdx + 1) * p.B < 2 ^ p.frp.w
  /-- Level stride covers `(maxNodeIdx + 1) * B` bits with 2-word slice padding. -/
  regWords_ge : ((p.maxNodeIdx + 1) * p.B) / p.frp.w + 2 ≤ p.regWords
  /-- All 6 level regions lie below `frontier`. -/
  tree_in_bounds : p.frp.base + p.offTree + 6 * p.regWords ≤ frontier
  /-- Tree regions are disjoint from the Four-Russians table regions. -/
  disj_tree_fr : Disjoint p.treeRegion p.frp.allRegion

/-- Extract the height-`h` `FreeSlotTree p.B h` rooted at `nodeIdx` (`memBit = false` = free). -/
@[expose] def extractFreeTreeAt (p : FreeTreeParams) (mem : ℕ → ℕ) :
    (h : ℕ) → ℕ → FreeSlotTree p.B h
  | 0, nodeIdx =>
    .leaf (fun i : Fin p.B => !memBit (p.frp.base + p.offTree) p.frp.w mem (nodeIdx * p.B + i.val))
  | h + 1, nodeIdx =>
    .node h
      (fun i : Fin p.B =>
        !memBit (p.frp.base + p.offTree + (h + 1) * p.regWords) p.frp.w mem
          (nodeIdx * p.B + i.val))
      (fun i : Fin p.B => extractFreeTreeAt p mem h (nodeIdx * p.B + i.val))

/-- Height-`5` `FreeSlotTree p.B 5` view rooted at `treeIdx`. -/
@[expose] def extractFreeTree (p : FreeTreeParams) (mem : ℕ → ℕ) (treeIdx : ℕ) :
    FreeSlotTree p.B 5 :=
  extractFreeTreeAt p mem 5 treeIdx

/-- Upper frontier bound for any level `lvl < 6`. -/
theorem level_bound_of_valid {p : FreeTreeParams} {frontier lvl : ℕ}
    (hv : p.Valid frontier) (hlvl : lvl < 6) :
    p.frp.base + p.offTree + (lvl + 1) * p.regWords ≤ frontier := by
  have h1 : (lvl + 1) * p.regWords ≤ 6 * p.regWords := Nat.mul_le_mul_right _ hlvl
  have h2 := hv.tree_in_bounds
  omega

/-- Strict upper bound `nodeIdx * p.B + off < (p.maxNodeIdx + 1) * p.B`. -/
theorem node_bit_lt_total {p : FreeTreeParams} {nodeIdx off : ℕ}
    (hbd : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B) (hoff : off < p.B) :
    nodeIdx * p.B + off < (p.maxNodeIdx + 1) * p.B := by
  calc nodeIdx * p.B + off < nodeIdx * p.B + p.B := Nat.add_lt_add_left hoff _
    _ = (nodeIdx + 1) * p.B := by ring
    _ ≤ (p.maxNodeIdx + 1) * p.B := hbd

private theorem memBit_idx_in_level {p : FreeTreeParams} {frontier h nodeIdx off : ℕ}
    (hv : p.Valid frontier)
    (hbd : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B) (hoff : off < p.B) :
    p.frp.base + p.offTree + h * p.regWords + (nodeIdx * p.B + off) / p.frp.w <
      p.frp.base + p.offTree + (h + 1) * p.regWords := by
  have hlt := node_bit_lt_total hbd hoff
  have hdiv : (nodeIdx * p.B + off) / p.frp.w < p.regWords := by
    have := Nat.div_le_div_right (c := p.frp.w) hlt.le
    have := hv.regWords_ge
    omega
  rw [Nat.succ_mul]
  omega

/-- Any in-bounds node bit word address lies in `p.levelRegion h`. -/
theorem mem_level_of_in_bounds {p : FreeTreeParams} {frontier h nodeIdx off : ℕ}
    (hv : p.Valid frontier)
    (hbd : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B) (hoff : off < p.B) :
    p.frp.base + p.offTree + h * p.regWords + (nodeIdx * p.B + off) / p.frp.w ∈
      p.levelRegion h :=
  ⟨Nat.le_add_right _ _, memBit_idx_in_level hv hbd hoff⟩

private theorem levelRegion_subset_treeRegion (p : FreeTreeParams) {lvl : ℕ} (hlvl : lvl < 6) :
    p.levelRegion lvl ⊆ p.treeRegion := fun addr ha => by
  simp only [FreeTreeParams.levelRegion, FreeTreeParams.treeRegion, Set.mem_Ico] at ha ⊢
  have hmul : (lvl + 1) * p.regWords ≤ 6 * p.regWords := Nat.mul_le_mul_right _ hlvl
  exact ⟨by omega, by omega⟩

/-- Child subtree node index bound inherited from a parent node bound. -/
theorem child_bd_le {p : FreeTreeParams} {h nd : ℕ} (i : Fin p.B)
    (hnd : (nd + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) :
    (nd * p.B + i.val + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B := by
  have hi := i.isLt
  calc (nd * p.B + i.val + 1) * p.B ^ (h + 1)
      ≤ (nd * p.B + p.B) * p.B ^ (h + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = (nd + 1) * p.B ^ (h + 2) := by
        rw [Nat.pow_succ]
        ring
    _ ≤ (p.maxNodeIdx + 1) * p.B := hnd

/-- `extractFreeTreeAt` depends only on words inside levels `0 .. h`. -/
theorem extractFreeTreeAt_congr_levels {p : FreeTreeParams} {frontier : ℕ}
    (hv : p.Valid frontier) {m₁ m₂ : ℕ → ℕ} :
    ∀ {h nodeIdx : ℕ}, h < 6 → (∀ l ≤ h, ∀ a ∈ p.levelRegion l, m₁ a = m₂ a) →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p m₁ h nodeIdx = extractFreeTreeAt p m₂ h nodeIdx
  | 0, nodeIdx, hh, heq, hbd => by
    dsimp only [extractFreeTreeAt]
    congr 1
    funext i
    rw [Nat.pow_one] at hbd
    have heqi := heq 0 le_rfl _ (mem_level_of_in_bounds hv (h := 0) hbd i.isLt)
    simp only [Nat.zero_mul, Nat.add_zero] at heqi
    dsimp only [memBit]
    rw [heqi]
  | h + 1, nodeIdx, hh, heq, hbd => by
    dsimp only [extractFreeTreeAt]
    have h1pow : 1 ≤ p.B ^ (h + 1) := Nat.one_le_pow _ _ hv.B_pos
    have hnode : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B := by
      calc (nodeIdx + 1) * p.B ≤ (nodeIdx + 1) * p.B * p.B ^ (h + 1) :=
            Nat.le_mul_of_pos_right _ h1pow
        _ = (nodeIdx + 1) * p.B ^ (h + 2) := by
            rw [Nat.pow_succ]
            ring
        _ ≤ (p.maxNodeIdx + 1) * p.B := hbd
    congr 1
    · funext i
      dsimp only [memBit]
      rw [heq (h + 1) le_rfl _ (mem_level_of_in_bounds hv hnode i.isLt)]
    · funext i
      exact extractFreeTreeAt_congr_levels hv (by omega)
        (fun l hl => heq l (by omega)) (child_bd_le i hbd)

/-- `extractFreeTreeAt` depends only on words inside `p.treeRegion`. -/
theorem extractFreeTreeAt_congr {p : FreeTreeParams} {frontier : ℕ} (hv : p.Valid frontier)
    {m₁ m₂ : ℕ → ℕ} (heq : ∀ a ∈ p.treeRegion, m₁ a = m₂ a) :
    ∀ {h nodeIdx : ℕ}, h < 6 →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p m₁ h nodeIdx = extractFreeTreeAt p m₂ h nodeIdx :=
  fun hh hbd => extractFreeTreeAt_congr_levels hv hh
    (fun _ hl a ha => heq a (levelRegion_subset_treeRegion p (by omega) ha)) hbd

/-- `extractFreeTree` depends only on words inside `p.treeRegion`. -/
theorem extractFreeTree_congr {p : FreeTreeParams} {frontier : ℕ} (hv : p.Valid frontier)
    {m₁ m₂ : ℕ → ℕ} {treeIdx : ℕ}
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (heq : ∀ a ∈ p.treeRegion, m₁ a = m₂ a) :
    extractFreeTree p m₁ treeIdx = extractFreeTree p m₂ treeIdx :=
  extractFreeTreeAt_congr hv heq (by decide) htree

/-- Leaf occupancy equivalence for `extractFreeTreeAt`. -/
theorem isFree_extractFreeTreeAt (p : FreeTreeParams) (hB : 0 < p.B) (mem : ℕ → ℕ) :
    ∀ (h nodeIdx idx : ℕ),
      (extractFreeTreeAt p mem h nodeIdx).isFree idx =
        (decide (idx < p.B ^ (h + 1)) &&
          !memBit (p.frp.base + p.offTree) p.frp.w mem (nodeIdx * p.B ^ (h + 1) + idx))
  | 0, nodeIdx, idx => by
    simp only [extractFreeTreeAt, FreeSlotTree.isFree]
    split_ifs with hlt <;> simp [hlt]
  | h + 1, nodeIdx, idx => by
    have hpow : 0 < p.B ^ (h + 1) := Nat.pow_pos hB
    rw [extractFreeTreeAt, FreeSlotTree.isFree]
    dsimp only
    simp only [hpow.ne', ↓reduceIte]
    have hlt_iff : idx / p.B ^ (h + 1) < p.B ↔ idx < p.B ^ (h + 2) := by
      rw [Nat.pow_succ p.B (h + 1), Nat.mul_comm, Nat.div_lt_iff_lt_mul hpow]
    by_cases hc : idx / p.B ^ (h + 1) < p.B
    · have hidx_lt := hlt_iff.mp hc
      have hrem_lt : idx % p.B ^ (h + 1) < p.B ^ (h + 1) := Nat.mod_lt _ hpow
      simp only [hc, ↓reduceDIte, hidx_lt, decide_true, Bool.true_and]
      rw [isFree_extractFreeTreeAt p hB mem h (nodeIdx * p.B + idx / p.B ^ (h + 1))
        (idx % p.B ^ (h + 1))]
      simp only [hrem_lt, decide_true, Bool.true_and]
      congr 2
      have hdiv := Nat.div_add_mod idx (p.B ^ (h + 1))
      calc (nodeIdx * p.B + idx / p.B ^ (h + 1)) * p.B ^ (h + 1) + idx % p.B ^ (h + 1)
          = nodeIdx * (p.B * p.B ^ (h + 1)) +
              (p.B ^ (h + 1) * (idx / p.B ^ (h + 1)) + idx % p.B ^ (h + 1)) := by ring
        _ = nodeIdx * p.B ^ (h + 2) + idx := by
            rw [hdiv, show p.B * p.B ^ (h + 1) = p.B ^ (h + 2) by
              rw [Nat.pow_succ]
              ring]
    · have hnlt : ¬(idx < p.B ^ (h + 2)) := fun hlt => hc (hlt_iff.mpr hlt)
      simp [hc, hnlt]

/-- Leaf occupancy equivalence for `extractFreeTree`. -/
theorem isFree_extractFreeTree {p : FreeTreeParams} (hB : 0 < p.B) (mem : ℕ → ℕ)
    (treeIdx slot : ℕ) :
    (extractFreeTree p mem treeIdx).isFree slot =
      (decide (slot < p.B ^ 6) &&
        !memBit (p.frp.base + p.offTree) p.frp.w mem (treeIdx * p.B ^ 6 + slot)) :=
  isFree_extractFreeTreeAt p hB mem 5 treeIdx slot

/-- Zeroed `p.treeRegion` yields valid, completely free `extractFreeTreeAt` subtrees. -/
theorem valid_extractFreeTreeAt_of_zero {p : FreeTreeParams} (hB : 0 < p.B)
    {mem : ℕ → ℕ} (hz : ∀ a ∈ p.treeRegion, mem a = 0) {frontier : ℕ} (hv : p.Valid frontier) :
    ∀ {h nodeIdx : ℕ}, h < 6 →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      (extractFreeTreeAt p mem h nodeIdx).Valid ∧
        (extractFreeTreeAt p mem h nodeIdx).hasFree = true
  | 0, nodeIdx, hh, hbd => by
    refine ⟨trivial, ?_⟩
    change (List.ofFn fun i : Fin p.B =>
      !memBit (p.frp.base + p.offTree) p.frp.w mem (nodeIdx * p.B + i.val)).any id = true
    rw [List.any_eq_true]
    refine ⟨true, List.mem_ofFn.mpr ⟨⟨0, hB⟩, ?_⟩, rfl⟩
    rw [Nat.pow_one] at hbd
    have hmem := levelRegion_subset_treeRegion p hh (mem_level_of_in_bounds hv hbd hB)
    simp only [Nat.zero_mul, Nat.add_zero] at hmem
    simp only [memBit, Nat.add_zero, hz _ hmem, Nat.zero_testBit, Bool.not_false]
  | h + 1, nodeIdx, hh, hbd => by
    have hchild : ∀ i : Fin p.B,
        ((nodeIdx * p.B + i.val) + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B := fun i =>
      child_bd_le i hbd
    have hch := fun i : Fin p.B => valid_extractFreeTreeAt_of_zero hB hz hv (by omega) (hchild i)
    have hnode : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B := by
      calc (nodeIdx + 1) * p.B ≤ (nodeIdx + 1) * p.B * p.B ^ (h + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.one_le_pow (h + 1) p.B hB)
        _ = (nodeIdx + 1) * p.B ^ (h + 2) := by
            rw [Nat.pow_succ p.B (h + 1)]
            ring
        _ ≤ (p.maxNodeIdx + 1) * p.B := hbd
    have hall : ∀ i : Fin p.B,
        !memBit (p.frp.base + p.offTree + (h + 1) * p.regWords) p.frp.w mem
          (nodeIdx * p.B + i.val) = true := fun i => by
      have hmem := levelRegion_subset_treeRegion p hh (mem_level_of_in_bounds hv hnode i.isLt)
      simp only [memBit, hz _ hmem, Nat.zero_testBit]
      rfl
    refine ⟨⟨fun i => (hch i).1, fun i => (hall i).trans (hch i).2.symm⟩, ?_⟩
    change (List.ofFn fun i : Fin p.B =>
      !memBit (p.frp.base + p.offTree + (h + 1) * p.regWords) p.frp.w mem
        (nodeIdx * p.B + i.val)).any id = true
    rw [List.any_eq_true]
    exact ⟨true, List.mem_ofFn.mpr ⟨⟨0, hB⟩, hall ⟨0, hB⟩⟩, rfl⟩

/-- Zeroed `p.treeRegion` yields a valid, completely free `extractFreeTree p mem treeIdx`. -/
theorem valid_extractFreeTree_of_zero {p : FreeTreeParams} {mem : ℕ → ℕ} {frontier treeIdx : ℕ}
    (hv : p.Valid frontier) (hz : ∀ a ∈ p.treeRegion, mem a = 0)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B) :
    (extractFreeTree p mem treeIdx).Valid ∧ (extractFreeTree p mem treeIdx).hasFree = true :=
  valid_extractFreeTreeAt_of_zero hv.B_pos hz hv (by decide) htree

/-! ## Section 2: Least `0`-Bit Chunk Scan (`nodeFirstZeroProg`) and Shared Tree Helpers -/

/-- Single chunk-scan step for `nodeFirstZeroProg`. -/
@[expose] def nodeFirstZeroStepProg (d : ((FreeTreeParams × ℕ) × ℕ) × (ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ) := do
  let (((p, lvl), nodeIdx), (c, best)) := d
  let _ ← Memory.read p.frp.base
  if c < p.nodeChunks then
    if best < p.B then
      pure (c + 1, best)
    else if lvl < 6 then
      if nodeIdx ≤ p.maxNodeIdx then
        let bitOff ← pure (c * p.frp.b)
        if bitOff < p.B then
          let rem ← pure (p.B - bitOff)
          let len ← pure (if p.frp.b ≤ rem then p.frp.b else rem)
          let regBase ← pure (p.frp.base + p.offTree + lvl * p.regWords)
          let bitIdx ← pure (nodeIdx * p.B + bitOff)
          let slice ← readBitSliceGenProg
            ((regBase, (bitIdx / p.frp.w, bitIdx % p.frp.w)), (len, p.frp.w))
          let pos ← lookupFirstZeroSliceProg (p.frp, (slice, len))
          if pos < len then
            pure (c + 1, bitOff + pos)
          else
            pure (c + 1, best)
        else pure (c + 1, best)
      else pure (c + 1, best)
    else pure (c + 1, best)
  else pure (c, best)

private theorem one_le_memoryCost_nodeFirstZeroStep (d : ((FreeTreeParams × ℕ) × ℕ) × (ℕ × ℕ))
    (s : Memory.State) :
    1 ≤ memoryCost (nodeFirstZeroStepProg d) s :=
  one_le_memoryCost_liftBind _ _ s

/-- Core Word-RAM word/width arithmetic facts implied by `FreeTreeParams.Valid`. -/
theorem valid_arith {p : FreeTreeParams} {frontier : ℕ} (hv : p.Valid frontier) :
    0 < p.frp.w ∧ p.frp.base < frontier ∧ p.frp.b ≤ p.frp.w ∧
      p.B < 2 ^ p.frp.w ∧ p.maxNodeIdx + 1 < 2 ^ p.frp.w ∧
      p.nodeChunks < 2 ^ p.frp.w := by
  have hbw : p.frp.b ≤ p.frp.w := by
    have := hv.frp_valid.four_b_lt_w
    omega
  have hw : 0 < p.frp.w := by
    have := hv.frp_valid.four_b_lt_w
    omega
  have hb : 0 < p.frp.b := by
    have := hv.frp_valid.two_le_b
    omega
  have hbase : p.frp.base < frontier := by
    have hp := hv.frp_valid.pop_in_bounds
    unfold packedWords at hp
    have hpow_pos : 0 < p.frp.powB := by
      rw [hv.frp_valid.powB_eq]
      exact Nat.two_pow_pos _
    have hdiv_pos : 0 < (p.frp.powB * p.frp.b + p.frp.w - 1) / p.frp.w :=
      Nat.div_pos (by
        have := Nat.mul_pos hpow_pos hb
        omega) hw
    omega
  have hB : p.B < 2 ^ p.frp.w := by
    calc p.B = p.B ^ 1 := (Nat.pow_one _).symm
      _ ≤ p.B ^ 6 := Nat.pow_le_pow_right hv.B_pos (by decide)
      _ < 2 ^ p.frp.w := hv.B6_lt
  have hmn : p.maxNodeIdx + 1 < 2 ^ p.frp.w :=
    (Nat.le_mul_of_pos_right _ hv.B_pos).trans_lt hv.maxNode_fit
  have hnc : p.nodeChunks < 2 ^ p.frp.w :=
    (Nat.le_mul_of_pos_right _ hb).trans_lt hv.chunks_fit
  exact ⟨hw, hbase, hbw, hB, hmn, hnc⟩

/-- `ReadBitSlicePre` validity for reading or writing a node bit slice `(nodeIdx * p.B + bitOff,
len)` at level `lvl`. -/
theorem nodeReadBitSlicePre {p : FreeTreeParams} {s : Memory.State}
    {lvl nodeIdx bitOff len : ℕ} (hv : p.Valid s.frontier) (hlvl : lvl < 6)
    (hnd : nodeIdx ≤ p.maxNodeIdx) (hbo : bitOff < p.B) (hlen : len ≤ p.frp.b) :
    ReadBitSlicePre p.frp.w
      ((p.frp.base + p.offTree + lvl * p.regWords,
        ((nodeIdx * p.B + bitOff) / p.frp.w, (nodeIdx * p.B + bitOff) % p.frp.w)),
       (len, p.frp.w)) s := by
  have ha := valid_arith hv
  have hlt_lt : nodeIdx * p.B + bitOff < (p.maxNodeIdx + 1) * p.B := by
    calc nodeIdx * p.B + bitOff < nodeIdx * p.B + p.B := Nat.add_lt_add_left hbo _
      _ = (nodeIdx + 1) * p.B := by ring
      _ ≤ (p.maxNodeIdx + 1) * p.B := Nat.mul_le_mul_right _ (by omega)
  have hdiv2 : (nodeIdx * p.B + bitOff) / p.frp.w + 2 ≤ p.regWords :=
    (Nat.add_le_add_right (Nat.div_le_div_right hlt_lt.le) 2).trans hv.regWords_ge
  have hlt := level_bound_of_valid hv hlvl
  rw [Nat.succ_mul] at hlt
  exact ⟨ha.1, rfl, hlen.trans ha.2.2.1, Nat.mod_lt _ ha.1, by omega⟩

private theorem firstZeroSliceEntry_eq_find? (b len x : ℕ) :
    firstZeroSliceEntry b len x = ((List.range len).find? (fun j => !x.testBit j)).getD b := by
  let wLen : Fin (2 ^ len) := ⟨x % 2 ^ len, Nat.mod_lt _ (Nat.two_pow_pos len)⟩
  unfold firstZeroSliceEntry
  cases hs0 : FourRussians.select0 len wLen 0 with
  | none =>
    have hlen0 :
        (BitString.positions (fun i => !((BitString.equivFin len).symm wLen i))).length = 0 :=
      Nat.eq_zero_of_le_zero (List.getElem?_eq_none_iff.mp hs0)
    have hall : ∀ j < len, (!x.testBit j) = false := fun j hj => by
      have hnm : (⟨j, hj⟩ : Fin len) ∉
          BitString.positions (fun i : Fin len => !((BitString.equivFin len).symm wLen i)) := by
        rw [List.length_eq_zero_iff.mp hlen0]
        exact List.not_mem_nil
      simpa [BitString.mem_positions, BitString.equivFin_symm_apply, wLen,
        Nat.testBit_mod_two_pow, hj] using hnm
    have hnone : (List.range len).find? (fun j => !x.testBit j) = none :=
      List.find?_eq_none.mpr fun j hj => by simp [hall j (List.mem_range.mp hj)]
    simp [hnone]
  | some j₀ =>
    have hj₀ : (!x.testBit j₀.val) = true := by
      simpa [wLen, Nat.testBit_mod_two_pow, j₀.isLt] using
        FourRussians.select0_sound len wLen 0 j₀ hs0
    have hrk0 := FourRussians.rank0_select0 len wLen 0 j₀ hs0
    have hlt0 : ∀ k < j₀.val, (!x.testBit k) = false := fun k hk => by
      have hnil0 : (List.range j₀.val).filter (fun j => !wLen.val.testBit j) = [] :=
        List.length_eq_zero_iff.mp hrk0
      have hni : k ∉ (List.range j₀.val).filter (fun j => !wLen.val.testBit j) :=
        hnil0 ▸ List.not_mem_nil
      simpa [List.mem_filter, List.mem_range, hk, wLen, Nat.testBit_mod_two_pow,
        hk.trans j₀.isLt] using hni
    have hsome : (List.range len).find? (fun j => !x.testBit j) = some j₀.val :=
      List.find?_eq_some_iff_getElem.mpr ⟨by simpa using hj₀, j₀.val, by simp [j₀.isLt],
        by simp, fun k hk => by simp [hlt0 k hk]⟩
    simp [hsome]

private theorem firstZeroSliceEntry_le {b len x : ℕ} (hlen : len ≤ b) :
    firstZeroSliceEntry b len x ≤ b :=
  (firstZeroSliceEntry_eq_select1 hlen).trans_le (select1Entry_le b _ 0)

private theorem clientResult_lookupFirstZero_le {p : FRTablesParams} {x len : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hlen : len ≤ p.b) :
    (Memory.spec 0).clientResult s (lookupFirstZeroSliceProg (p, (x, len))) ≤ p.b := by
  have hfz := framedTriple_lookupFirstZeroSlice (x := x) hv hrep hlen
  rw [← clientResult_width p.w, hfz.post.2]
  exact firstZeroSliceEntry_le hlen

private theorem realizesBounded_nodeFirstZeroStep :
    RealizesBounded .exact nodeFirstZeroStepProg
      (appendWords (appendWords (appendWords freeTreeParamsWords wordWords) wordWords)
        (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => d.1.1.1.frp.w = w ∧ d.1.1.1.Valid s.frontier ∧
        FRTablesRep d.1.1.1.frp s.mem)
      (fun _ _ => 0) := by
  realize [realizesBounded_readBitSliceGen, realizesBounded_lookupFirstZeroSlice]
  all_goals (
    rcases d with ⟨⟨⟨p, lvl⟩, nodeIdx⟩, c, best⟩
    dsimp only at *
    obtain ⟨hwEq, hv, hrep⟩ := h
    subst hwEq
    have ha := valid_arith hv
    have hfr : s.frontier < 2 ^ p.frp.w := hmem.frontier_fits
    have h2b := hv.frp_valid.two_le_b
    have h4b := hv.frp_valid.four_b_lt_w
    have h26 : 6 < 2 ^ p.frp.w := (show 6 < p.frp.w by omega).trans Nat.lt_two_pow_self
    try unfold Fits)
  all_goals first
    | omega
    | (split_ifs <;> omega)
    | (have hc : c < p.nodeChunks := by assumption
       exact (Nat.mul_le_mul_right _ hc.le).trans_lt hv.chunks_fit)
    | (have h1 := hv.tree_in_bounds
       have h6 : lvl * p.regWords ≤ 6 * p.regWords := Nat.mul_le_mul_right _ (by omega)
       omega)
    | (have hbo : c * p.frp.b < p.B := by assumption
       exact (node_bit_lt_total (Nat.mul_le_mul_right p.B
         (show nodeIdx + 1 ≤ p.maxNodeIdx + 1 by omega)) hbo).trans hv.maxNode_fit)
    | exact nodeReadBitSlicePre hv (by assumption) (by omega) (by assumption)
        (by split_ifs <;> omega)
    | (have hc : c < p.nodeChunks := by assumption
       rw [clientState_readBitSliceGenProg]
       have hmul : c * p.frp.b + p.frp.b ≤ p.nodeChunks * p.frp.b := by
         rw [← Nat.succ_mul]
         exact Nat.mul_le_mul_right _ hc
       have hle_b := clientResult_lookupFirstZero_le hv.frp_valid hrep
         (x := (Memory.spec 0).clientResult s (readBitSliceGenProg
           ((p.frp.base + p.offTree + lvl * p.regWords,
             ((nodeIdx * p.B + c * p.frp.b) / p.frp.w,
               (nodeIdx * p.B + c * p.frp.b) % p.frp.w)),
            ((if p.frp.b ≤ p.B - c * p.frp.b then p.frp.b else p.B - c * p.frp.b), p.frp.w))))
         (len := if p.frp.b ≤ p.B - c * p.frp.b then p.frp.b else p.B - c * p.frp.b)
         (by split_ifs <;> omega)
       exact ((Nat.add_le_add_left hle_b (c * p.frp.b)).trans hmul).trans_lt hv.chunks_fit)
    | (rw [clientState_readBitSliceGenProg]
       exact hv.frp_valid)

/-- Bounded `iterate` loop wrapper for `nodeFirstZeroStepProg`. -/
@[expose] def nodeFirstZeroIterProg :
    (((FreeTreeParams × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((d, st), fuel) => iterate nodeFirstZeroStepProg d fuel st

/-- Loop-body safety predicate for `nodeFirstZeroStepProg`. -/
@[expose] def NodeFirstZeroSafe (w : ℕ) :
    ((FreeTreeParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | (((p, _), _), _), s => p.frp.w = w ∧ p.Valid s.frontier ∧ FRTablesRep p.frp s.mem

private theorem realizesBounded_nodeFirstZeroIter :
    RealizesBounded .exact nodeFirstZeroIterProg
      (appendWords (appendWords (appendWords (appendWords freeTreeParamsWords wordWords) wordWords)
        (WordEncoding.encode (α := ℕ × ℕ))) wordWords)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe nodeFirstZeroStepProg NodeFirstZeroSafe w d.1.1 d.2 d.1.2 s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀
    (appendWords (appendWords freeTreeParamsWords wordWords) wordWords)
    (WordEncoding.encode (α := ℕ × ℕ))
    realizesBounded_nodeFirstZeroStep one_le_memoryCost_nodeFirstZeroStep

/-- Scan up to `p.nodeChunks` chunks of width `p.frp.b` to find the least `0` bit in node
`nodeIdx` at level `lvl`, returning `p.B` if none is `0`. -/
@[expose] def nodeFirstZeroProg : (FreeTreeParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((p, lvl), nodeIdx) => do
    let res ← nodeFirstZeroIterProg ((((p, lvl), nodeIdx), (0, p.B)), p.nodeChunks)
    pure res.2

/-- Frontier-bounded `RealizesBounded .exact` certificate for `nodeFirstZeroProg`. -/
theorem realizesBounded_nodeFirstZero :
    RealizesBounded .exact nodeFirstZeroProg
      (appendWords (appendWords freeTreeParamsWords wordWords) wordWords)
      (WordEncoding.encode (α := ℕ))
      (fun w ((p, lvl), nodeIdx) s =>
        iterationSafe nodeFirstZeroStepProg NodeFirstZeroSafe
          w ((p, lvl), nodeIdx) p.nodeChunks (0, p.B) s ∧
        p.frp.w = w ∧ p.Valid s.frontier ∧ FRTablesRep p.frp s.mem)
      (fun _ _ => 0) := by
  realize [realizesBounded_nodeFirstZeroIter]
  rcases d with ⟨⟨p, lvl⟩, nodeIdx⟩
  obtain ⟨hsafe, hwEq, _⟩ := h
  subst hwEq
  exact hsafe

/-- Pure least `0`-bit index in `[0, min lim p.B)` of node `nodeIdx` at level `lvl`
(`p.B` if none). -/
@[expose] def firstZeroNodePure (p : FreeTreeParams) (lvl nodeIdx lim : ℕ) (mem : ℕ → ℕ) : ℕ :=
  match (List.range (min lim p.B)).find?
      (fun i => !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
        (nodeIdx * p.B + i)) with
  | some j => j
  | none => p.B

private theorem list_find?_congr {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.find? f = l.find? g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a (List.mem_cons_self ..)]
    cases g a
    · exact list_find?_congr fun b hb => h b (List.mem_cons_of_mem _ hb)
    · rfl

private theorem find?_range_add {len a : ℕ} (pred : ℕ → Bool) :
    (List.range (a + len)).find? pred =
      ((List.range a).find? pred).or
        (((List.range len).find? (fun j => pred (a + j))).map (a + ·)) := by
  rw [List.range_add, List.find?_append, List.find?_map]
  rfl

private theorem firstZeroNodePure_step {p : FreeTreeParams} {lvl nodeIdx c : ℕ} {mem : ℕ → ℕ}
    (hw : 0 < p.frp.w) (hbw : p.frp.b ≤ p.frp.w) (hc : c * p.frp.b < p.B) :
    let rem := p.B - c * p.frp.b
    let len := min p.frp.b rem
    let slice := readBitSlice (p.frp.base + p.offTree + lvl * p.regWords)
      ((nodeIdx * p.B + c * p.frp.b) / p.frp.w) ((nodeIdx * p.B + c * p.frp.b) % p.frp.w)
      len p.frp.w mem
    firstZeroNodePure p lvl nodeIdx ((c + 1) * p.frp.b) mem =
      if firstZeroNodePure p lvl nodeIdx (c * p.frp.b) mem < p.B then
        firstZeroNodePure p lvl nodeIdx (c * p.frp.b) mem
      else
        let pos := firstZeroSliceEntry p.frp.b len slice
        if pos < len then c * p.frp.b + pos else p.B := by
  intro rem len slice
  have hmin1 : min (c * p.frp.b) p.B = c * p.frp.b := Nat.min_eq_left hc.le
  have hmin2 : min ((c + 1) * p.frp.b) p.B = c * p.frp.b + len := by
    rw [Nat.succ_mul]; dsimp only [len, rem]; omega
  set pred := fun i => !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
    (nodeIdx * p.B + i)
  have hslice_eq : (List.range len).find? (fun j => !slice.testBit j) =
      (List.range len).find? (fun j => pred (c * p.frp.b + j)) := by
    refine list_find?_congr fun j hj => ?_
    have htb := BitPackedArray.testBit_readBitSlice
      (base := p.frp.base + p.offTree + lvl * p.regWords)
      (wOff := (nodeIdx * p.B + c * p.frp.b) / p.frp.w)
      (bOff := (nodeIdx * p.B + c * p.frp.b) % p.frp.w)
      (k := len) (w := p.frp.w) (Nat.mod_lt _ hw) ((Nat.min_le_left _ _).trans hbw) mem
      (List.mem_range.mp hj)
    have hdiv : ((nodeIdx * p.B + c * p.frp.b) / p.frp.w) * p.frp.w +
        (nodeIdx * p.B + c * p.frp.b) % p.frp.w + j = nodeIdx * p.B + (c * p.frp.b + j) := by
      rw [Nat.mul_comm _ p.frp.w, Nat.div_add_mod]; omega
    change (!slice.testBit j) = pred (c * p.frp.b + j)
    dsimp only [slice, pred, memBit]; rw [htb, hdiv]
  rw [firstZeroNodePure, firstZeroSliceEntry_eq_find?]
  change (match (List.range (min ((c + 1) * p.frp.b) p.B)).find? pred with
      | some j => j | none => p.B) =
    if (match (List.range (min (c * p.frp.b) p.B)).find? pred with
        | some j => j | none => p.B) < p.B then _ else
      ((List.range len).find? (fun j => !slice.testBit j)).getD p.frp.b |> fun pos =>
        if pos < len then c * p.frp.b + pos else p.B
  rw [firstZeroNodePure, hmin1, hmin2, find?_range_add pred, hslice_eq]
  cases hf1 : (List.range (c * p.frp.b)).find? pred with
  | some j =>
    have hj := (List.mem_range.mp (List.mem_of_find?_eq_some hf1)).trans hc
    simp [hj]
  | none =>
    simp only [Nat.lt_irrefl, ↓reduceIte, Option.none_or]
    cases hf2 : (List.range len).find? (fun j => pred (c * p.frp.b + j)) with
    | none =>
      have hnl : ¬(p.frp.b < len) := fun h => by
        have := Nat.min_le_left p.frp.b rem; omega
      simp [hnl]
    | some j =>
      have hj := List.mem_range.mp (List.mem_of_find?_eq_some hf2)
      simp [hj]

private theorem firstZeroNodePure_le_B {p : FreeTreeParams} {lvl nodeIdx k : ℕ} {mem : ℕ → ℕ} :
    firstZeroNodePure p lvl nodeIdx k mem ≤ p.B := by
  unfold firstZeroNodePure
  cases h : (List.range (min k p.B)).find? _ with
  | none => exact le_rfl
  | some j =>
    exact (List.mem_range.mp (List.mem_of_find?_eq_some h)).le.trans (Nat.min_le_right _ _)

private theorem framed_pure_bind {α β : Type} {w c : ℕ} {S : Set ℕ} {s : Memory.State} {v : α}
    {k : α → Memory.Prog β} {Q : β → Memory.State → Prop}
    (h : Memory.FramedTriple w s (k v) c S Q) :
    Memory.FramedTriple w s (pure v >>= k) c S Q :=
  (Memory.FramedTriple.call_eq (c₂ := c) (Memory.FramedTriple.pure ⟨rfl, rfl⟩)
    (Set.empty_subset _) h).mono (Nat.zero_add _).le fun _ _ => id

private theorem nodeFirstZeroStep_pos_framedTriple {p : FreeTreeParams} {s : Memory.State}
    {lvl nodeIdx c best : ℕ} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hlvl : lvl < 6) (hnd : nodeIdx ≤ p.maxNodeIdx) (hc : c < p.nodeChunks)
    (hcB : c * p.frp.b < p.B) (hbest : ¬best < p.B)
    (hst2 : best = firstZeroNodePure p lvl nodeIdx (c * p.frp.b) s.mem) :
    Memory.FramedTriple p.frp.w s
        (nodeFirstZeroStepProg (((p, lvl), nodeIdx), (c, best))) 5 ∅ fun st' u =>
      u = s ∧ st'.1 = c + 1 ∧
        st'.2 = firstZeroNodePure p lvl nodeIdx ((c + 1) * p.frp.b) s.mem := by
  have hft_arith := valid_arith hv
  have hbase_lt : p.frp.base < s.frontier := hft_arith.2.1
  have hst_eq := firstZeroNodePure_step (lvl := lvl) (nodeIdx := nodeIdx) (mem := s.mem)
    hft_arith.1 hft_arith.2.2.1 hcB
  have hb_not_lt : ¬firstZeroNodePure p lvl nodeIdx (c * p.frp.b) s.mem < p.B := hst2 ▸ hbest
  have hbe : best = p.B :=
    Nat.le_antisymm (hst2 ▸ firstZeroNodePure_le_B) (Nat.le_of_not_lt hbest)
  let len := min p.frp.b (p.B - c * p.frp.b)
  let slice := readBitSlice (p.frp.base + p.offTree + lvl * p.regWords)
    ((nodeIdx * p.B + c * p.frp.b) / p.frp.w) ((nodeIdx * p.B + c * p.frp.b) % p.frp.w)
    len p.frp.w s.mem
  have hlen_le : len ≤ p.frp.b := Nat.min_le_left _ _
  have hpre := nodeReadBitSlicePre hv hlvl hnd hcB hlen_le
  have hps := (framedTriple_readBitSliceGen (w := p.frp.w) hpre.2.2.2.2).mono
    (Q' := fun res u => res = slice ∧ u = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hfz := (framedTriple_lookupFirstZeroSlice hv.frp_valid hrep hlen_le (x := slice)).mono
    (Q' := fun res u => res = firstZeroSliceEntry p.frp.b len slice ∧ u = s)
    le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hlen_min :
      (if p.frp.b ≤ p.B - c * p.frp.b then p.frp.b else p.B - c * p.frp.b) = len := by
    split_ifs <;> omega
  unfold nodeFirstZeroStepProg
  dsimp only
  refine (Memory.FramedTriple.read_bind (c := 4) hbase_lt ?_).mono (by decide) fun _ _ => id
  simp only [hc, hbest, hlvl, hnd, ↓reduceIte]
  refine framed_pure_bind ?_
  simp only [hcB, ↓reduceIte]
  refine framed_pure_bind ?_
  refine framed_pure_bind ?_
  rw [hlen_min]
  refine framed_pure_bind ?_
  refine framed_pure_bind ?_
  refine (Memory.FramedTriple.call_eq (c₂ := 2) hps (Set.empty_subset _) ?_).mono
    le_rfl fun _ _ => id
  refine (Memory.FramedTriple.call_eq (c₂ := 0) hfz (Set.empty_subset _) ?_).mono
    (Nat.add_zero _).le fun _ _ => id
  rw [hst_eq]
  simp only [hb_not_lt, ↓reduceIte]
  split_ifs
  · exact Memory.FramedTriple.pure ⟨rfl, rfl, rfl⟩
  · exact Memory.FramedTriple.pure ⟨rfl, rfl, hbe⟩

private theorem nodeFirstZeroStep_framedTriple {p : FreeTreeParams} {s : Memory.State}
    {lvl nodeIdx c best : ℕ} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hlvl : lvl < 6) (hnd : nodeIdx ≤ p.maxNodeIdx) (hc : c < p.nodeChunks)
    (hst2 : best = firstZeroNodePure p lvl nodeIdx (c * p.frp.b) s.mem) :
    Memory.FramedTriple p.frp.w s
        (nodeFirstZeroStepProg (((p, lvl), nodeIdx), (c, best))) 5 ∅ fun st' u =>
      u = s ∧ st'.1 = c + 1 ∧
        st'.2 = firstZeroNodePure p lvl nodeIdx ((c + 1) * p.frp.b) s.mem := by
  have hft_arith := valid_arith hv
  have hbase_lt : p.frp.base < s.frontier := hft_arith.2.1
  by_cases hcB : c * p.frp.b < p.B
  · by_cases hbest : best < p.B
    · have hst_eq := firstZeroNodePure_step (lvl := lvl) (nodeIdx := nodeIdx) (mem := s.mem)
        hft_arith.1 hft_arith.2.2.1 hcB
      unfold nodeFirstZeroStepProg
      framed_triple [hc, hbest]
      refine ⟨rfl, rfl, ?_⟩
      have hb_lt : firstZeroNodePure p lvl nodeIdx (c * p.frp.b) s.mem < p.B := hst2 ▸ hbest
      rw [hst2, hst_eq]
      simp only [hb_lt, ↓reduceIte]
    · exact nodeFirstZeroStep_pos_framedTriple hv hrep hlvl hnd hc hcB hbest hst2
  · have hge : best = firstZeroNodePure p lvl nodeIdx ((c + 1) * p.frp.b) s.mem := by
      rw [hst2]
      unfold firstZeroNodePure
      rw [Nat.succ_mul, Nat.min_eq_right ((Nat.le_of_not_lt hcB).trans (Nat.le_add_right _ _)),
        Nat.min_eq_right (Nat.le_of_not_lt hcB)]
    unfold nodeFirstZeroStepProg
    dsimp only
    refine (Memory.FramedTriple.read_bind (c := 0) hbase_lt ?_).mono (by decide) fun _ _ => id
    simp only [hc, hlvl, hnd, ↓reduceIte]
    split_ifs
    · exact Memory.FramedTriple.pure ⟨rfl, rfl, hge⟩
    · refine framed_pure_bind ?_
      simp only [hcB, ↓reduceIte]
      exact Memory.FramedTriple.pure ⟨rfl, rfl, hge⟩

/-- `Memory.FramedTriple` and `iterationSafe` specification for `nodeFirstZeroProg`. -/
theorem nodeFirstZero_framedTriple {p : FreeTreeParams} {s : Memory.State}
    {lvl nodeIdx : ℕ} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hlvl : lvl < 6) (hnd : nodeIdx ≤ p.maxNodeIdx) :
    (iterationSafe nodeFirstZeroStepProg NodeFirstZeroSafe
        p.frp.w ((p, lvl), nodeIdx) p.nodeChunks (0, p.B) s ∧
      p.frp.w = p.frp.w ∧ p.Valid s.frontier ∧ FRTablesRep p.frp s.mem) ∧
      Memory.FramedTriple p.frp.w s (nodeFirstZeroProg ((p, lvl), nodeIdx))
        (5 * p.nodeChunks) ∅ fun res t =>
          t = s ∧ res = firstZeroNodePure p lvl nodeIdx p.B s.mem := by
  have hmin_full : min (p.nodeChunks * p.frp.b) p.B = p.B := Nat.min_eq_right hv.B_le_chunks
  have hit := Memory.FramedTriple.iterate
    (w := p.frp.w) (S := ∅) (c := 5)
    (body := nodeFirstZeroStepProg)
    (safe := NodeFirstZeroSafe)
    (d := ((p, lvl), nodeIdx)) (n := p.nodeChunks) (a₀ := (0, p.B))
    (Q := fun (st : ℕ × ℕ) (t : Memory.State) =>
      t = s ∧ st.2 = firstZeroNodePure p lvl nodeIdx p.B s.mem)
    (fun (c : ℕ) (st : ℕ × ℕ) (t : Memory.State) => t = s ∧ st.1 = c ∧
      st.2 = firstZeroNodePure p lvl nodeIdx (c * p.frp.b) s.mem)
    ⟨rfl, rfl, by simp [firstZeroNodePure]⟩
    (fun c hc st t ⟨ht, hst1, hst2⟩ _ => by
      rcases st with ⟨c', best⟩
      dsimp only at hst1 hst2
      have hvt : p.Valid t.frontier := ht ▸ hv
      have hrept : FRTablesRep p.frp t.mem := ht ▸ hrep
      have hct : c' < p.nodeChunks := hst1 ▸ hc
      have hst2' : best = firstZeroNodePure p lvl nodeIdx (c' * p.frp.b) t.mem :=
        ht ▸ hst1 ▸ hst2
      exact ⟨⟨rfl, hvt, hrept⟩,
        (nodeFirstZeroStep_framedTriple hvt hrept hlvl hnd hct hst2').mono le_rfl
          fun _ _ ⟨hu, h1, h2⟩ => ⟨hu.trans ht, h1.trans (congrArg (· + 1) hst1), by
            rw [← hst1, ← ht]
            exact h2⟩⟩)
    fun _ _ ⟨ht, _, hst2⟩ _ => ⟨ht, by
      rw [hst2]
      simp [firstZeroNodePure, hmin_full]⟩
  refine ⟨⟨hit.1, rfl, hv, hrep⟩, ?_⟩
  unfold nodeFirstZeroProg
  have hiter : Memory.FramedTriple p.frp.w s
      (nodeFirstZeroIterProg ((((p, lvl), nodeIdx), (0, p.B)), p.nodeChunks))
      (5 * p.nodeChunks) ∅ fun res t =>
        t = s ∧ res.2 = firstZeroNodePure p lvl nodeIdx p.B s.mem := hit.2
  refine (Memory.FramedTriple.call (c₂ := 0) hiter (Set.empty_subset _)
    fun st t ⟨ht, hst2⟩ _ => ?_).mono (Nat.add_zero _).le fun _ _ => id
  subst ht
  exact Memory.FramedTriple.pure ⟨rfl, hst2⟩

/-- Express `firstZeroNodePure` via `(BitString.positions ...).head?`. -/
theorem firstZeroNodePure_eq_head? {p : FreeTreeParams}
    {lvl nodeIdx : ℕ} {mem : ℕ → ℕ} :
    firstZeroNodePure p lvl nodeIdx p.B mem =
      match (BitString.positions fun i : Fin p.B =>
          !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
            (nodeIdx * p.B + i.val)).head? with
      | some c => c.val
      | none => p.B := by
  unfold firstZeroNodePure
  rw [Nat.min_self]
  set f := fun i => !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
    (nodeIdx * p.B + i)
  have hpos : BitString.positions (fun i : Fin p.B => f i.val) =
      (List.finRange p.B).filter (fun i : Fin p.B => f i.val) := rfl
  rw [hpos]
  cases hf : (List.range p.B).find? f with
  | none =>
    have hnone : ((List.finRange p.B).filter (fun i : Fin p.B => f i.val)).head? = none := by
      rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
      intro i _
      have := List.find?_eq_none.mp hf i.val (List.mem_range.mpr i.isLt)
      simpa using this
    rw [hnone]
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hfj := List.find?_some hf
    have hhead : ((List.finRange p.B).filter (fun i : Fin p.B => f i.val)).head? =
        some ⟨j, hj⟩ := by
      have hm : (⟨j, hj⟩ : Fin p.B) ∈ (List.finRange p.B).filter (fun i => f i.val) :=
        List.mem_filter.mpr ⟨List.mem_finRange _, hfj⟩
      cases hfl : (List.finRange p.B).filter (fun i => f i.val) with
      | nil => rw [hfl] at hm; cases hm
      | cons hd tl =>
        rw [List.head?_cons, Option.some.injEq]
        have hmem_hd : hd ∈ (List.finRange p.B).filter (fun i => f i.val) := by
          rw [hfl]
          exact List.mem_cons_self
        have hhd_f : f hd.val = true := (List.mem_filter.mp hmem_hd).2
        have hlt_hd : ¬(hd.val < j) := fun hlt => by
          obtain ⟨_, ⟨xs, _, hxs_eq, hxs_not⟩⟩ := List.find?_eq_some_iff_append.mp hf
          have hmem_r : hd.val ∈ List.range p.B := List.mem_range.mpr hd.isLt
          rw [hxs_eq, List.mem_append] at hmem_r
          have hp := List.pairwise_lt_range (n := p.B)
          rw [hxs_eq, List.pairwise_append] at hp
          rcases hmem_r with h1 | h2
          · exact absurd hhd_f (by simpa using hxs_not hd.val h1)
          · rcases List.mem_cons.mp h2 with heq | h2'
            · omega
            · exact absurd (List.rel_of_pairwise_cons hp.2.1 h2') (by omega)
        have hpw : ((List.finRange p.B).filter (fun i => f i.val)).Pairwise (· < ·) :=
          List.Pairwise.filter _ (List.pairwise_lt_finRange p.B)
        rw [hfl, List.pairwise_cons] at hpw
        rw [hfl] at hm
        rcases List.mem_cons.mp hm with heq | htl
        · exact heq.symm
        · exact absurd (Fin.lt_def.mp (hpw.1 _ htl)) hlt_hd
    rw [hhead]

/-- Zero-cost `Memory.Prog` computing `b ^ k`. -/
@[expose] def powLitProg : ℕ → ℕ → Memory.Prog ℕ
  | 0, _ => pure 1
  | k + 1, b => do
    let p ← powLitProg k b
    pure (p * b)

/-- `Memory.FramedTriple` specification for `powLitProg`. -/
theorem powLitProg_framedTriple (w : ℕ) (k b : ℕ) (s : Memory.State) :
    Memory.FramedTriple w s (powLitProg k b) 0 ∅ fun res t => t = s ∧ res = b ^ k := by
  induction k with
  | zero => exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  | succ k ih =>
    rw [show powLitProg (k + 1) b = (do
        let p ← powLitProg k b
        pure (p * b)) from rfl]
    refine Memory.FramedTriple.call_eq (c₂ := 0)
      (ih.mono (Q' := fun res t => res = b ^ k ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩)
      (Set.empty_subset _) ?_
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- `RealizesBounded .exact` certificate for `powLitProg k`. -/
theorem realizesBounded_powLit : ∀ k : ℕ,
    RealizesBounded .exact (powLitProg k) wordWords (WordEncoding.encode (α := ℕ))
      (fun w b _ => 0 < w ∧ b ^ k < 2 ^ w) (fun _ _ => 0)
  | 0 => by
    rw [show powLitProg 0 = fun _ => pure 1 from rfl]
    realize
    exact Nat.one_lt_two_pow h.1.ne'
  | k + 1 => by
    have ih := realizesBounded_powLit k
    rw [show powLitProg (k + 1) = fun b => (do
        let p ← powLitProg k b
        pure (p * b)) from rfl]
    realize [ih]
    all_goals (obtain ⟨hw0, hb0⟩ := h)
    all_goals first
      | exact hw0
      | (rcases eq_or_ne d 0 with rfl | hd0
         · by_cases hk0 : k = 0
           · simp only [hk0, Nat.pow_zero]
             exact Nat.one_lt_two_pow hw0.ne'
           · simp [hk0]
         · have hb0' : d ^ k * d < 2 ^ w := by
             rw [← Nat.pow_succ]
             exact hb0
           exact (Nat.le_mul_of_pos_right (d ^ k) (Nat.pos_of_ne_zero hd0)).trans_lt hb0')
      | (rw [← clientResult_width w, (powLitProg_framedTriple w k d s).post.2]
         exact hb0)

/-- `powLitProg` leaves memory unchanged. -/
theorem powLit_clientState_zero (w k base : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (powLitProg k base) = s := by
  rw [← clientState_width w]
  exact (powLitProg_framedTriple w k base s).post.1

/-- `powLitProg` computes `base ^ k`. -/
theorem powLit_clientResult_zero (w k base : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (powLitProg k base) = base ^ k := by
  rw [← clientResult_width w]
  exact (powLitProg_framedTriple w k base s).post.2

/-- Child node index `nodeIdx * p.B + c` stays at most `p.maxNodeIdx`. -/
theorem child_le_maxNodeIdx {p : FreeTreeParams} {h nodeIdx c : ℕ}
    (hB : 0 < p.B) (hc : c < p.B)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) :
    nodeIdx * p.B + c ≤ p.maxNodeIdx := by
  have h1 : 1 ≤ p.B ^ h := Nat.one_le_pow _ _ hB
  have hmul : (nodeIdx * p.B + c + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B := by
    calc (nodeIdx * p.B + c + 1) * p.B ≤ (nodeIdx * p.B + p.B) * p.B :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (nodeIdx + 1) * p.B * p.B := by ring
      _ ≤ (nodeIdx + 1) * p.B * p.B * p.B ^ h := Nat.le_mul_of_pos_right _ h1
      _ = (nodeIdx + 1) * p.B ^ (h + 2) := by
          rw [Nat.pow_succ p.B (h + 1), Nat.pow_succ p.B h]
          ring
      _ ≤ (p.maxNodeIdx + 1) * p.B := hbd
  have := Nat.le_of_mul_le_mul_right hmul hB
  omega

/-- Root node index `nodeIdx` stays at most `p.maxNodeIdx`. -/
theorem node_le_maxNodeIdx {p : FreeTreeParams} {h nodeIdx : ℕ} (hB : 0 < p.B)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B) :
    nodeIdx ≤ p.maxNodeIdx := by
  have h1 : 1 ≤ p.B ^ h := Nat.one_le_pow _ _ hB
  have hmul : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B := by
    calc (nodeIdx + 1) * p.B ≤ (nodeIdx + 1) * p.B * p.B ^ h :=
          Nat.le_mul_of_pos_right _ h1
      _ = (nodeIdx + 1) * p.B ^ (h + 1) := by
          rw [Nat.pow_succ p.B h]
          ring
      _ ≤ (p.maxNodeIdx + 1) * p.B := hbd
  have := Nat.le_of_mul_le_mul_right hmul hB
  omega

/-- Word-fit bounds `p.B ^ (k + 1) < 2 ^ p.frp.w`, `p.B ^ (k + 2) < 2 ^ p.frp.w`, and
`6 < 2 ^ p.frp.w` for `k + 1 < 6`. -/
theorem freeTreeAt_w_bounds {p : FreeTreeParams} {frontier k : ℕ}
    (hv : p.Valid frontier) (hk : k + 1 < 6) :
    p.B ^ (k + 1) < 2 ^ p.frp.w ∧ p.B ^ (k + 2) < 2 ^ p.frp.w ∧ 6 < 2 ^ p.frp.w := by
  have hp5 := (Nat.pow_le_pow_right hv.B_pos (by omega : k + 1 ≤ 6)).trans_lt hv.B6_lt
  have hp6 := (Nat.pow_le_pow_right hv.B_pos (by omega : k + 2 ≤ 6)).trans_lt hv.B6_lt
  have h26 : 6 < 2 ^ p.frp.w :=
    (show 6 < p.frp.w by
      have := hv.frp_valid.four_b_lt_w
      have := hv.frp_valid.two_le_b
      omega).trans Nat.lt_two_pow_self
  exact ⟨hp5, hp6, h26⟩

end Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

end
