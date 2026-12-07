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
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.PageSlice
public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Height-5 `B`-ary Word-RAM Free-Slot Radix Tree (`RadixFreeTree`)

This module implements a height-`5` (6-level) `B`-ary bit-indexed free-slot radix tree refining
`Cslib.DataStructure.Dictionary.KickTree.FreeSlotTree` over six strided regions of Word-RAM memory
and Four-Russians chunk lookup tables (`FourRussiansProg`), with zero `KickTree`-specific key or
hash dependencies.

## Main definitions

* `FreeTreeParams`, `freeTreeParamsWords`, `FreeTreeParams.Valid`: 13-word tree descriptor and
  disjointness/fit validity predicate with explicit `nodeChunks` bound (`B ≤ nodeChunks * frp.b`).
* `extractFreeTree`: pure height-`5` `FreeSlotTree p.B 5` view of complement occupancy bitmaps
  (`memBit = false` indicates a free slot).
* `freeTreeFindGenProg`, `freeTreeSetGenProg`, `freeTreeFindInRangeGenProg`: deterministic `O(1)`
  (`O(nodeChunks)`) Word-RAM find, point-update, and aligned-bin find subroutines.

## Main results

* `extractFreeTree_congr`, `isFree_extractFreeTree`, `valid_extractFreeTree_of_zero`: pure tree
  extraction and frame bridges.
* `realizesBounded_*` and `framedTriple_*` for `freeTreeFindGenProg`, `freeTreeSetGenProg`, and
  `freeTreeFindInRangeGenProg` (`¬ReadsWidth`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians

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

private theorem level_bound_of_valid {p : FreeTreeParams} {frontier lvl : ℕ}
    (hv : p.Valid frontier) (hlvl : lvl < 6) :
    p.frp.base + p.offTree + (lvl + 1) * p.regWords ≤ frontier := by
  have h1 : (lvl + 1) * p.regWords ≤ 6 * p.regWords := Nat.mul_le_mul_right _ hlvl
  have h2 := hv.tree_in_bounds
  omega

private theorem node_bit_lt_total {p : FreeTreeParams} {nodeIdx off : ℕ}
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

private theorem mem_level_of_in_bounds {p : FreeTreeParams} {frontier h nodeIdx off : ℕ}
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

private theorem child_bd_le {p : FreeTreeParams} {h nd : ℕ} (i : Fin p.B)
    (hnd : (nd + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) :
    (nd * p.B + i.val + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B := by
  have hi := i.isLt
  calc (nd * p.B + i.val + 1) * p.B ^ (h + 1)
      ≤ (nd * p.B + p.B) * p.B ^ (h + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = (nd + 1) * p.B ^ (h + 2) := by
        rw [Nat.pow_succ]
        ring
    _ ≤ (p.maxNodeIdx + 1) * p.B := hnd

private theorem extractFreeTreeAt_congr_levels {p : FreeTreeParams} {frontier : ℕ}
    (hv : p.Valid frontier) {m₁ m₂ : ℕ → ℕ} :
    ∀ {h nodeIdx : ℕ}, h < 6 → (∀ l ≤ h, ∀ a ∈ p.levelRegion l, m₁ a = m₂ a) →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p m₁ h nodeIdx = extractFreeTreeAt p m₂ h nodeIdx
  | 0, nodeIdx, hh, heq, hbd => by
    dsimp only [extractFreeTreeAt]
    congr 1
    funext i
    rw [Nat.pow_one] at hbd
    have hin := mem_level_of_in_bounds hv (h := 0) hbd i.isLt
    have heqi := heq 0 le_rfl _ hin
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
        ((nodeIdx * p.B + i.val) + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B := fun i => by
      calc ((nodeIdx * p.B + i.val) + 1) * p.B ^ (h + 1)
          ≤ (nodeIdx * p.B + p.B) * p.B ^ (h + 1) := by
            have hi := i.isLt
            exact Nat.mul_le_mul_right _ (by omega)
        _ = (nodeIdx + 1) * p.B ^ (h + 2) := by
            rw [Nat.pow_succ]
            ring
        _ ≤ (p.maxNodeIdx + 1) * p.B := hbd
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

private theorem head?_positions_le {B : ℕ} (f : Fin B → Bool) {c r : Fin B}
    (hd : (BitString.positions f).head? = some c) (hr : f r = true) : c.val ≤ r.val := by
  have hm := BitString.mem_positions.mpr hr
  have hp := BitString.pairwise_positions f
  cases hps : BitString.positions f with
  | nil =>
    rw [hps] at hd
    cases hd
  | cons a l =>
    rw [hps, List.head?_cons, Option.some.injEq] at hd
    subst hd
    rw [hps] at hm hp
    rcases List.mem_cons.mp hm with heq | hl
    · exact (congrArg Fin.val heq).symm.le
    · exact (Fin.lt_def.mp ((List.pairwise_cons.mp hp).1 _ hl)).le

private theorem freeSlotTree_findFree?_le {B : ℕ} :
    ∀ {h : ℕ} (t : FreeSlotTree B h), t.Valid →
      ∀ {i₀ j : ℕ}, t.findFree? = some i₀ → t.isFree j = true → i₀ ≤ j
  | 0, .leaf freeBits, _, i₀, j, hf, hj => by
    dsimp only [FreeSlotTree.findFree?, FreeSlotTree.isFree] at hf hj
    split_ifs at hj with hjB
    cases hd : (BitString.positions freeBits).head? with
    | none =>
      rw [hd] at hf
      cases hf
    | some c =>
      rw [hd, Option.some.injEq] at hf
      subst hf
      exact head?_positions_le freeBits hd hj
  | h + 1, .node _ summary children, hv, i₀, j, hf, hj => by
    rw [FreeSlotTree.findFree?] at hf
    rw [FreeSlotTree.isFree] at hj
    dsimp only at hj
    split_ifs at hj with hpos hjc
    cases hd : (BitString.positions summary).head? with
    | none =>
      rw [hd] at hf
      cases hf
    | some c =>
      rw [hd] at hf
      dsimp only at hf
      cases hc : (children c).findFree? with
      | none =>
        rw [hc] at hf
        cases hf
      | some off =>
        rw [hc, Option.some.injEq] at hf
        subst hf
        set cj : Fin B := ⟨j / B ^ (h + 1), hjc⟩
        have hhas := (FreeSlotTree.hasFree_iff_exists_isFree (children cj) (hv.1 cj)).mpr
          ⟨j % B ^ (h + 1), hj⟩
        have hc_le := head?_positions_le summary hd ((hv.2 cj).trans hhas)
        have hj_eq : cj.val * B ^ (h + 1) + j % B ^ (h + 1) = j := by
          dsimp only [cj]
          rw [Nat.mul_comm, Nat.div_add_mod]
        rcases lt_or_eq_of_le hc_le with hlt | heq
        · have hoff := FreeSlotTree.isFree_lt (children c) off
            (FreeSlotTree.findFree?_sound (children c) (hv.1 c) hc)
          have hlt1 : c.val * B ^ (h + 1) + off < (c.val + 1) * B ^ (h + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_lt_add_left hoff _
          have hlt2 : (c.val + 1) * B ^ (h + 1) ≤ cj.val * B ^ (h + 1) :=
            Nat.mul_le_mul_right _ hlt
          exact (hlt1.trans_le hlt2).le.trans (Nat.le.intro hj_eq)
        · have hfeq : cj = c := Fin.ext heq.symm
          subst hfeq
          have hoff_le := freeSlotTree_findFree?_le (children cj) (hv.1 cj) hc hj
          omega

/-- Equivalence between `FreeSlotTree.findFree?` and `Fin.find?` over `isFree`. -/
theorem freeSlotTree_findFree?_eq_fin_find? {B h : ℕ} {t : FreeSlotTree B h}
    (hv : t.Valid) :
    t.findFree? = (Fin.find? fun r : Fin (B ^ (h + 1)) => t.isFree r.val).map Fin.val := by
  cases hf : t.findFree? with
  | none =>
    symm
    rw [Option.map_eq_none_iff, Fin.find?_eq_none_iff]
    intro r
    cases his : t.isFree r.val with
    | false => rfl
    | true =>
      have hhas := (FreeSlotTree.hasFree_iff_exists_isFree t hv).mpr ⟨r.val, his⟩
      obtain ⟨i, hi⟩ := FreeSlotTree.findFree?_complete t hv hhas
      rw [hf] at hi
      cases hi
  | some i₀ =>
    have his₀ := FreeSlotTree.findFree?_sound t hv hf
    have hi₀_lt := FreeSlotTree.isFree_lt t i₀ his₀
    have hmin : ∀ r' : Fin (B ^ (h + 1)), r' < ⟨i₀, hi₀_lt⟩ → t.isFree r'.val = false := by
      intro r' hr'
      by_contra hnt
      have hle := freeSlotTree_findFree?_le t hv hf (Bool.eq_true_of_not_eq_false hnt)
      exact absurd hle (not_le.mpr (Fin.lt_def.mp hr'))
    cases hfin : Fin.find? (fun r : Fin (B ^ (h + 1)) => t.isFree r.val) with
    | none =>
      have hn := Fin.find?_eq_none_iff.mp hfin ⟨i₀, hi₀_lt⟩
      rw [his₀] at hn
      cases hn
    | some r₁ =>
      obtain ⟨hr₁_tr, hr₁_min⟩ := Fin.mem_find?_iff.mp (Option.mem_def.mpr hfin)
      have h1 : ¬(r₁ < ⟨i₀, hi₀_lt⟩) := fun hlt => by
        rw [hmin r₁ hlt] at hr₁_tr
        cases hr₁_tr
      have h2 : ¬(⟨i₀, hi₀_lt⟩ < r₁) := fun hlt => by
        have hm := hr₁_min ⟨i₀, hi₀_lt⟩ hlt
        rw [his₀] at hm
        exact hm rfl
      exact congrArg some (congrArg Fin.val (le_antisymm (not_lt.mp h2) (not_lt.mp h1)).symm)

/-! ## Section 2: Least `0`-Bit Chunk Scan (`nodeFirstZeroProg`) -/

private def nodeFirstZeroStepProg (d : ((FreeTreeParams × ℕ) × ℕ) × (ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ) := do
  let p := d.1.1.1
  let lvl := d.1.1.2
  let nodeIdx := d.1.2
  let c := d.2.1
  let best := d.2.2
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
          let lvlOff ← pure (lvl * p.regWords)
          let regBase ← pure (p.frp.base + p.offTree + lvlOff)
          let slice ← readPageSliceGenProg ⟨regBase, 0, nodeIdx * p.B + bitOff, len, p.frp.w⟩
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

private theorem valid_arith {p : FreeTreeParams} {frontier : ℕ} (hv : p.Valid frontier) :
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

private theorem nodeSliceAddr_valid {p : FreeTreeParams} {s : Memory.State}
    {lvl nodeIdx bitOff len : ℕ} (hv : p.Valid s.frontier) (hlvl : lvl < 6)
    (hnd : nodeIdx ≤ p.maxNodeIdx) (hbo : bitOff < p.B) (hlen : len ≤ p.frp.b) :
    PageSliceAddr.Valid ⟨p.frp.base + p.offTree + lvl * p.regWords, 0,
      nodeIdx * p.B + bitOff, len, p.frp.w⟩ s := by
  have ha := valid_arith hv
  have hlt_lt : nodeIdx * p.B + bitOff < (p.maxNodeIdx + 1) * p.B := by
    calc nodeIdx * p.B + bitOff < nodeIdx * p.B + p.B := Nat.add_lt_add_left hbo _
      _ = (nodeIdx + 1) * p.B := by ring
      _ ≤ (p.maxNodeIdx + 1) * p.B := Nat.mul_le_mul_right _ (by omega)
  have hdiv2 : (nodeIdx * p.B + bitOff) / p.frp.w + 2 ≤ p.regWords :=
    (Nat.add_le_add_right (Nat.div_le_div_right hlt_lt.le) 2).trans hv.regWords_ge
  have hlt := level_bound_of_valid hv hlvl
  refine ⟨ha.1, hlen.trans ha.2.2.1, ?_⟩
  unfold PageSliceAddr.wordOff
  dsimp only
  rw [Nat.zero_add]
  rw [Nat.succ_mul] at hlt
  omega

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
  realize [realizesBounded_readPageSliceGen, realizesBounded_lookupFirstZeroSlice]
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
       exact (node_bit_lt_total (Nat.mul_le_mul_right _ (by omega)) hbo).trans hv.maxNode_fit)
    | (have hc : c < p.nodeChunks := by assumption
       have hlvl : lvl < 6 := by assumption
       have hbo : c * p.frp.b < p.B := by assumption
       have hps := framedTriple_readPageSliceGen
         ⟨p.frp.base + p.offTree + lvl * p.regWords, 0, nodeIdx * p.B + c * p.frp.b,
           if p.frp.b ≤ p.B - c * p.frp.b then p.frp.b else p.B - c * p.frp.b, p.frp.w⟩ s
         (nodeSliceAddr_valid hv hlvl (by omega) hbo (by split_ifs <;> omega))
       rw [← clientState_width p.frp.w, hps.post.1]
       have hmul : c * p.frp.b + p.frp.b ≤ p.nodeChunks * p.frp.b := by
         rw [← Nat.succ_mul]
         exact Nat.mul_le_mul_right _ hc
       have hle_b := clientResult_lookupFirstZero_le hv.frp_valid hrep
         (x := (Memory.spec 0).clientResult s (readPageSliceGenProg
           ⟨p.frp.base + p.offTree + lvl * p.regWords, 0, nodeIdx * p.B + c * p.frp.b,
             if p.frp.b ≤ p.B - c * p.frp.b then p.frp.b else p.B - c * p.frp.b, p.frp.w⟩))
         (len := if p.frp.b ≤ p.B - c * p.frp.b then p.frp.b else p.B - c * p.frp.b)
         (by split_ifs <;> omega)
       exact ((Nat.add_le_add_left hle_b (c * p.frp.b)).trans hmul).trans_lt hv.chunks_fit)
    | exact ⟨rfl, nodeSliceAddr_valid hv (by assumption) (by omega) (by assumption)
        (by split_ifs <;> omega)⟩
    | (have hlvl : lvl < 6 := by assumption
       have hbo : c * p.frp.b < p.B := by assumption
       have hps := framedTriple_readPageSliceGen
         ⟨p.frp.base + p.offTree + lvl * p.regWords, 0, nodeIdx * p.B + c * p.frp.b,
           if p.frp.b ≤ p.B - c * p.frp.b then p.frp.b else p.B - c * p.frp.b, p.frp.w⟩ s
         (nodeSliceAddr_valid hv hlvl (by omega) hbo (by split_ifs <;> omega))
       rw [← clientState_width p.frp.w, hps.post.1]
       exact hv.frp_valid)

private def nodeFirstZeroIterProg : (((FreeTreeParams × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((d, st), fuel) => iterate nodeFirstZeroStepProg d fuel st

private theorem realizesBounded_nodeFirstZeroIter :
    RealizesBounded .exact nodeFirstZeroIterProg
      (appendWords (appendWords (appendWords (appendWords freeTreeParamsWords wordWords) wordWords)
        (WordEncoding.encode (α := ℕ × ℕ))) wordWords)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe nodeFirstZeroStepProg
        (fun w' x s' => x.1.1.1.frp.w = w' ∧ x.1.1.1.Valid s'.frontier ∧
          FRTablesRep x.1.1.1.frp s'.mem) w d.1.1 d.2 d.1.2 s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀
    (appendWords (appendWords freeTreeParamsWords wordWords) wordWords)
    (WordEncoding.encode (α := ℕ × ℕ))
    realizesBounded_nodeFirstZeroStep one_le_memoryCost_nodeFirstZeroStep

private def nodeFirstZeroProg : (FreeTreeParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((p, lvl), nodeIdx) => do
    let res ← nodeFirstZeroIterProg ((((p, lvl), nodeIdx), (0, p.B)), p.nodeChunks)
    pure res.2

private theorem realizesBounded_nodeFirstZero :
    RealizesBounded .exact nodeFirstZeroProg
      (appendWords (appendWords freeTreeParamsWords wordWords) wordWords)
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe nodeFirstZeroStepProg
        (fun w' x s' => x.1.1.1.frp.w = w' ∧ x.1.1.1.Valid s'.frontier ∧
          FRTablesRep x.1.1.1.frp s'.mem)
        w ((d.1.1, d.1.2), d.2) d.1.1.nodeChunks (0, d.1.1.B) s ∧
        d.1.1.frp.w = w ∧ d.1.1.Valid s.frontier ∧ FRTablesRep d.1.1.frp s.mem)
      (fun _ _ => 0) := by
  realize [realizesBounded_nodeFirstZeroIter]
  rcases d with ⟨⟨p, lvl⟩, nodeIdx⟩
  obtain ⟨hsafe, hwEq, _⟩ := h
  subst hwEq
  exact hsafe

private def firstZeroNodePure (p : FreeTreeParams) (lvl nodeIdx lim : ℕ) (mem : ℕ → ℕ) : ℕ :=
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

private theorem list_head?_mem {α : Type} {l : List α} {a : α} (h : l.head? = some a) : a ∈ l := by
  cases l with
  | nil => cases h
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self ..

private theorem readBitSlice_chunk_testBit {base B w nodeIdx bitOff len j : ℕ}
    {mem : ℕ → ℕ} (hw : 0 < w) (hlen : len ≤ w) (hj : j < len) :
    (readBitSlice base (0 + (nodeIdx * B + bitOff) / w) ((nodeIdx * B + bitOff) % w)
      len w mem).testBit j = memBit base w mem (nodeIdx * B + bitOff + j) := by
  rw [Nat.zero_add]
  unfold readBitSlice memBit
  set bOff := (nodeIdx * B + bitOff) % w
  have hbOff : bOff < w := Nat.mod_lt _ hw
  set k₀ := min len (w - bOff)
  have hdiv : ((nodeIdx * B + bitOff) / w) * w + bOff = nodeIdx * B + bitOff := by
    rw [Nat.mul_comm _ w, Nat.div_add_mod]
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.testBit_shiftRight]
  by_cases hj0 : j < k₀
  · have hlt_w : bOff + j < w := by
      have := Nat.min_le_right len (w - bOff)
      omega
    have hq : (nodeIdx * B + bitOff + j) / w = (nodeIdx * B + bitOff) / w := by
      conv_lhs => rw [← hdiv, Nat.add_assoc, Nat.mul_comm _ w, Nat.mul_add_div hw,
        Nat.div_eq_of_lt hlt_w, Nat.add_zero]
    have hr : (nodeIdx * B + bitOff + j) % w = bOff + j := by
      conv_lhs => rw [← hdiv, Nat.add_assoc, Nat.mul_comm _ w, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt hlt_w]
    simp [hj0, not_le.mpr hj0, hq, hr]
  · have hk0_eq : k₀ = w - bOff := by
      have : ¬(len ≤ w - bOff) := fun h => hj0 (hj.trans_le (Nat.le_min.mpr ⟨le_rfl, h⟩))
      exact Nat.min_eq_right (Nat.le_of_not_le this)
    have hlt_w : j - k₀ < w := by omega
    have hsum : bOff + j = w + (j - k₀) := by omega
    have hq : (nodeIdx * B + bitOff + j) / w = (nodeIdx * B + bitOff) / w + 1 := by
      conv_lhs => rw [← hdiv, Nat.add_assoc, hsum, show ((nodeIdx * B + bitOff) / w) * w +
        (w + (j - k₀)) = w * ((nodeIdx * B + bitOff) / w + 1) + (j - k₀) by ring,
        Nat.mul_add_div hw, Nat.div_eq_of_lt hlt_w, Nat.add_zero]
    have hr : (nodeIdx * B + bitOff + j) % w = j - k₀ := by
      conv_lhs => rw [← hdiv, Nat.add_assoc, hsum, show ((nodeIdx * B + bitOff) / w) * w +
        (w + (j - k₀)) = w * ((nodeIdx * B + bitOff) / w + 1) + (j - k₀) by ring,
        Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt_w]
    rw [hq, hr]
    simp [hj0, not_lt.mp hj0, show j - k₀ < len - k₀ by omega, Nat.add_assoc]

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
      (0 + (nodeIdx * p.B + c * p.frp.b) / p.frp.w) ((nodeIdx * p.B + c * p.frp.b) % p.frp.w)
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
    rw [Nat.succ_mul]
    dsimp only [len, rem]
    omega
  set pred := fun i => !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
    (nodeIdx * p.B + i)
  have hslice_eq : (List.range len).find? (fun j => !slice.testBit j) =
      (List.range len).find? (fun j => pred (c * p.frp.b + j)) := by
    refine list_find?_congr fun j hj => ?_
    dsimp only [pred, slice]
    rw [readBitSlice_chunk_testBit hw ((Nat.min_le_left _ _).trans hbw) (List.mem_range.mp hj)]
    simp only [Nat.add_assoc]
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
        have := Nat.min_le_left p.frp.b rem
        omega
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
    (0 + (nodeIdx * p.B + c * p.frp.b) / p.frp.w) ((nodeIdx * p.B + c * p.frp.b) % p.frp.w)
    len p.frp.w s.mem
  have hlen_le : len ≤ p.frp.b := Nat.min_le_left _ _
  have hps := (framedTriple_readPageSliceGen
    ⟨p.frp.base + p.offTree + lvl * p.regWords, 0,
      nodeIdx * p.B + c * p.frp.b, len, p.frp.w⟩
    s (nodeSliceAddr_valid hv hlvl hnd hcB hlen_le)).mono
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

private theorem nodeFirstZero_framedTriple {p : FreeTreeParams} {s : Memory.State}
    {lvl nodeIdx : ℕ} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hlvl : lvl < 6) (hnd : nodeIdx ≤ p.maxNodeIdx) :
    (iterationSafe nodeFirstZeroStepProg
        (fun w' x s' => x.1.1.1.frp.w = w' ∧ x.1.1.1.Valid s'.frontier ∧
          FRTablesRep x.1.1.1.frp s'.mem)
        p.frp.w ((p, lvl), nodeIdx) p.nodeChunks (0, p.B) s ∧
      p.frp.w = p.frp.w ∧ p.Valid s.frontier ∧ FRTablesRep p.frp s.mem) ∧
      Memory.FramedTriple p.frp.w s (nodeFirstZeroProg ((p, lvl), nodeIdx))
        (5 * p.nodeChunks) ∅ fun res t =>
          t = s ∧ res = firstZeroNodePure p lvl nodeIdx p.B s.mem := by
  have hmin_full : min (p.nodeChunks * p.frp.b) p.B = p.B := Nat.min_eq_right hv.B_le_chunks
  have hit := Memory.FramedTriple.iterate
    (w := p.frp.w) (S := ∅) (c := 5)
    (body := nodeFirstZeroStepProg)
    (safe := fun w' x s' => x.1.1.1.frp.w = w' ∧ x.1.1.1.Valid s'.frontier ∧
      FRTablesRep x.1.1.1.frp s'.mem)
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

/-! ## Section 3: Height-`5` `FreeSlotTree` Find, Set, and Aligned-Range Find -/

private def powLitProg : ℕ → ℕ → Memory.Prog ℕ
  | 0, _ => pure 1
  | k + 1, b => do
    let p ← powLitProg k b
    pure (p * b)

private theorem powLitProg_framedTriple (w : ℕ) (k b : ℕ) (s : Memory.State) :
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

private theorem realizesBounded_powLit : ∀ k : ℕ,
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

/-- Recursive height-`h` `freeTreeFind` program returning the least free slot `< p.B ^ (h + 1)`,
or `p.B ^ (h + 1)` if no free slot exists. -/
def freeTreeFindAtGenProg : (h : ℕ) → FreeTreeParams × ℕ → Memory.Prog ℕ
  | 0, (p, nodeIdx) =>
    if nodeIdx ≤ p.maxNodeIdx then nodeFirstZeroProg ((p, 0), nodeIdx)
    else pure p.B
  | h + 1, (p, nodeIdx) => do
    let powH ← powLitProg (h + 1) p.B
    if nodeIdx ≤ p.maxNodeIdx then do
      let c ← nodeFirstZeroProg ((p, h + 1), nodeIdx)
      if c < p.B then do
        let childOff ← freeTreeFindAtGenProg h (p, nodeIdx * p.B + c)
        if childOff < powH then pure (c * powH + childOff)
        else pure (p.B * powH)
      else pure (p.B * powH)
    else pure (p.B * powH)

/-- Deterministic `O(nodeChunks)` Word-RAM subroutine finding the least free slot of tree
`treeIdx` (`p.B ^ 6` if full). -/
def freeTreeFindGenProg : FreeTreeParams × ℕ → Memory.Prog ℕ :=
  freeTreeFindAtGenProg 5

private theorem child_le_maxNodeIdx {p : FreeTreeParams} {h nodeIdx c : ℕ}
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

private theorem node_le_maxNodeIdx {p : FreeTreeParams} {h nodeIdx : ℕ} (hB : 0 < p.B)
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

private theorem powLit_clientState_zero (w k base : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (powLitProg k base) = s := by
  rw [← clientState_width w]
  exact (powLitProg_framedTriple w k base s).post.1

private theorem powLit_clientResult_zero (w k base : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (powLitProg k base) = base ^ k := by
  rw [← clientResult_width w]
  exact (powLitProg_framedTriple w k base s).post.2

private theorem freeTreeFindAt_w_bounds {p : FreeTreeParams} {frontier k : ℕ}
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

private theorem freeTreeFindAt_succ_lt_pow {B k w c childOff : ℕ}
    (hc : c < B) (hco : childOff < B ^ (k + 1)) (hp6 : B ^ (k + 2) < 2 ^ w) :
    c * B ^ (k + 1) + childOff < 2 ^ w :=
  calc c * B ^ (k + 1) + childOff < c * B ^ (k + 1) + B ^ (k + 1) :=
        Nat.add_lt_add_left hco _
    _ = (c + 1) * B ^ (k + 1) := by ring
    _ ≤ B * B ^ (k + 1) := Nat.mul_le_mul_right _ hc
    _ = B ^ (k + 2) := by
        rw [Nat.pow_succ B (k + 1)]
        ring
    _ < 2 ^ w := hp6

private theorem realizesBounded_freeTreeFindAt_succ {k : ℕ} (hh : k + 1 < 6)
    (ih : RealizesBounded .exact (freeTreeFindAtGenProg k)
      (appendWords freeTreeParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, nodeIdx) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (k + 1) ≤ (p.maxNodeIdx + 1) * p.B ∧ FRTablesRep p.frp s.mem)
      (fun _ _ => 0)) :
    RealizesBounded .exact (freeTreeFindAtGenProg (k + 1))
      (appendWords freeTreeParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, nodeIdx) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (k + 2) ≤ (p.maxNodeIdx + 1) * p.B ∧ FRTablesRep p.frp s.mem)
      (fun _ _ => 0) := by
  have hp := realizesBounded_powLit (k + 1)
  have hdef : freeTreeFindAtGenProg (k + 1) = (fun d => do
      let powH ← powLitProg (k + 1) d.1.B
      if d.2 ≤ d.1.maxNodeIdx then do
        let c ← nodeFirstZeroProg ((d.1, k + 1), d.2)
        if c < d.1.B then do
          let childOff ← freeTreeFindAtGenProg k (d.1, d.2 * d.1.B + c)
          if childOff < powH then pure (c * powH + childOff)
          else pure (d.1.B * powH)
        else pure (d.1.B * powH)
      else pure (d.1.B * powH)) := by
    funext ⟨p, nodeIdx⟩
    rfl
  rw [hdef]
  realize [hp, realizesBounded_nodeFirstZero, ih]
  all_goals (
    rcases d with ⟨p, nodeIdx⟩
    dsimp only at *
    obtain ⟨hwEq, hv, hbd, hrep⟩ := h
    subst hwEq
    have ha := valid_arith hv
    have hnd := node_le_maxNodeIdx hv.B_pos hbd
    obtain ⟨hp5, hp6, h26⟩ := freeTreeFindAt_w_bounds hv hh
    have hnfz := nodeFirstZero_framedTriple hv hrep hh hnd
    have hnfz_st : (Memory.spec 0).clientState s (nodeFirstZeroProg ((p, k + 1), nodeIdx)) = s := by
      rw [← clientState_width p.frp.w]
      exact hnfz.2.post.1
    simp only [powLit_clientState_zero p.frp.w, powLit_clientResult_zero p.frp.w, hnfz_st] at *)
  all_goals first
    | exact hv
    | exact hrep
    | exact ha.1
    | exact hp5
    | exact hnfz.1.1
    | exact (by omega : k + 1 < 6).trans h26
    | exact (by
        rw [← Nat.pow_succ']
        exact hp6)
    | exact (child_le_maxNodeIdx hv.B_pos (by assumption) hbd).trans_lt
        (Nat.lt_of_succ_lt ha.2.2.2.2.1)
    | exact child_bd_le (p := p) (h := k) ⟨_, by assumption⟩ hbd
    | exact freeTreeFindAt_succ_lt_pow (by assumption) (by assumption) hp6

theorem realizesBounded_freeTreeFindAt : ∀ h : ℕ, h < 6 →
    RealizesBounded .exact (freeTreeFindAtGenProg h)
      (appendWords freeTreeParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, nodeIdx) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0)
  | 0, hh => by
    have hdef : freeTreeFindAtGenProg 0 = fun d =>
        if d.2 ≤ d.1.maxNodeIdx then nodeFirstZeroProg ((d.1, 0), d.2)
        else pure d.1.B := by
      funext ⟨p, nodeIdx⟩
      rfl
    rw [hdef]
    realize [realizesBounded_nodeFirstZero]
    all_goals (
      rcases d with ⟨p, nodeIdx⟩
      dsimp only at *
      obtain ⟨hwEq, hv, hbd, hrep⟩ := h
      subst hwEq
      have ha := valid_arith hv
      have hnd := node_le_maxNodeIdx hv.B_pos hbd)
    all_goals first
      | exact rfl
      | exact hv
      | exact hrep
      | exact (nodeFirstZero_framedTriple hv hrep hh hnd).1.1
  | k + 1, hh =>
    realizesBounded_freeTreeFindAt_succ hh (realizesBounded_freeTreeFindAt k (by omega))

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeFindGenProg`. -/
theorem realizesBounded_freeTreeFindGen :
    RealizesBounded .exact freeTreeFindGenProg
      (appendWords freeTreeParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, treeIdx) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0) :=
  realizesBounded_freeTreeFindAt 5 (by decide)

private theorem firstZeroNodePure_eq_head? {p : FreeTreeParams}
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
      | nil =>
        rw [hfl] at hm
        cases hm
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

private theorem freeTreeFindAt_succ_some {p : FreeTreeParams} {h nodeIdx c : ℕ}
    {s : Memory.State}
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTreeAt p s.mem (h + 1) nodeIdx).Valid)
    (hc : c < p.B)
    (hhead : (BitString.positions fun i : Fin p.B =>
      !memBit (p.frp.base + p.offTree + (h + 1) * p.regWords) p.frp.w s.mem
        (nodeIdx * p.B + i.val)).head? = some ⟨c, hc⟩) :
    ∃ slot, (extractFreeTreeAt p s.mem h (nodeIdx * p.B + c)).findFree? = some slot ∧
      slot < p.B ^ (h + 1) ∧
      (nodeIdx * p.B + c + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B ∧
      (extractFreeTreeAt p s.mem h (nodeIdx * p.B + c)).Valid := by
  have hbd' := child_bd_le ⟨c, hc⟩ hbd
  have hch_v := hvalid.1 ⟨c, hc⟩
  have hch_has : (extractFreeTreeAt p s.mem h (nodeIdx * p.B + c)).hasFree = true := by
    have hmem_pos := list_head?_mem hhead
    rw [BitString.mem_positions] at hmem_pos
    exact (hvalid.2 ⟨c, hc⟩).symm.trans hmem_pos
  have hcpl := FreeSlotTree.findFree?_complete _ hch_v hch_has
  have hsome : ((extractFreeTreeAt p s.mem h (nodeIdx * p.B + c)).findFree?).isSome = true := by
    rw [Option.isSome_iff_ne_none]
    intro hnone
    rw [hnone] at hcpl
    obtain ⟨_, hi⟩ := hcpl
    cases hi
  obtain ⟨slot, hfind⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨slot, hfind,
    FreeSlotTree.isFree_lt _ _ (FreeSlotTree.findFree?_sound _ hch_v hfind), hbd', hch_v⟩

private theorem freeTreeFindAt_head_some {p : FreeTreeParams} {lvl nodeIdx : ℕ} {mem : ℕ → ℕ}
    (hc : firstZeroNodePure p lvl nodeIdx p.B mem < p.B) :
    (BitString.positions fun i : Fin p.B =>
      !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
        (nodeIdx * p.B + i.val)).head? =
      some ⟨firstZeroNodePure p lvl nodeIdx p.B mem, hc⟩ := by
  have hfz := firstZeroNodePure_eq_head? (p := p) (lvl := lvl) (nodeIdx := nodeIdx)
    (mem := mem)
  cases hd : (BitString.positions fun i : Fin p.B =>
      !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
        (nodeIdx * p.B + i.val)).head? with
  | none =>
    rw [hd] at hfz
    dsimp only at hfz
    omega
  | some j =>
    rw [hd] at hfz
    dsimp only at hfz
    exact congrArg some (Fin.ext hfz.symm)

private theorem freeTreeFindAt_head_none {p : FreeTreeParams} {lvl nodeIdx : ℕ} {mem : ℕ → ℕ}
    (hnc : ¬firstZeroNodePure p lvl nodeIdx p.B mem < p.B) :
    (BitString.positions fun i : Fin p.B =>
      !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
        (nodeIdx * p.B + i.val)).head? = none := by
  have hfz := firstZeroNodePure_eq_head? (p := p) (lvl := lvl) (nodeIdx := nodeIdx)
    (mem := mem)
  cases hd : (BitString.positions fun i : Fin p.B =>
      !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
        (nodeIdx * p.B + i.val)).head? with
  | none => rfl
  | some j =>
    rw [hd] at hfz
    dsimp only at hfz
    exact absurd j.isLt (by omega)

private theorem framedTriple_freeTreeFindAt : ∀ h : ℕ, h < 6 →
    ∀ {p : FreeTreeParams} {nodeIdx : ℕ} {s : Memory.State},
      p.Valid s.frontier → FRTablesRep p.frp s.mem →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      (extractFreeTreeAt p s.mem h nodeIdx).Valid →
      Memory.FramedTriple p.frp.w s (freeTreeFindAtGenProg h (p, nodeIdx))
        ((h + 1) * (5 * p.nodeChunks)) ∅ fun res t =>
          t = s ∧ res = ((extractFreeTreeAt p s.mem h nodeIdx).findFree?).getD (p.B ^ (h + 1))
  | 0, hh, p, nodeIdx, s, hv, hrep, hbd, _ => by
    have hnd := node_le_maxNodeIdx hv.B_pos hbd
    have hnfz := (nodeFirstZero_framedTriple (lvl := 0) (nodeIdx := nodeIdx) hv hrep hh hnd).2
    unfold freeTreeFindAtGenProg
    simp only [hnd, ↓reduceIte]
    refine hnfz.mono (le_of_eq (by ring)) fun _ _ h => ⟨h.1, ?_⟩
    rw [h.2, firstZeroNodePure_eq_head?, Nat.pow_one]
    simp only [extractFreeTreeAt, FreeSlotTree.findFree?]
    rw [Nat.zero_mul, Nat.add_zero]
    cases (BitString.positions fun i : Fin p.B =>
        !memBit (p.frp.base + p.offTree) p.frp.w s.mem (nodeIdx * p.B + i.val)).head?
    · rfl
    · rfl
  | h + 1, hh, p, nodeIdx, s, hv, hrep, hbd, hvalid => by
    have hnd := node_le_maxNodeIdx hv.B_pos hbd
    have hpow := (powLitProg_framedTriple p.frp.w (h + 1) p.B s).mono
      (Q' := fun res t => res = p.B ^ (h + 1) ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
    set c := firstZeroNodePure p (h + 1) nodeIdx p.B s.mem
    have hnfz := (nodeFirstZero_framedTriple (lvl := h + 1) (nodeIdx := nodeIdx)
      hv hrep hh hnd).2.mono (Q' := fun res t => res = c ∧ t = s)
      le_rfl fun _ _ h => ⟨h.2, h.1⟩
    unfold freeTreeFindAtGenProg
    refine (Memory.FramedTriple.call_eq (c₂ := (h + 2) * (5 * p.nodeChunks)) hpow
      (Set.empty_subset _) ?_).mono (Nat.zero_add _).le fun _ _ => id
    simp only [hnd, ↓reduceIte]
    refine (Memory.FramedTriple.call_eq (c₂ := (h + 1) * (5 * p.nodeChunks)) hnfz
      (Set.empty_subset _) ?_).mono (le_of_eq (by ring)) fun _ _ => id
    by_cases hc : c < p.B
    · have hhead := freeTreeFindAt_head_some (p := p) (lvl := h + 1) (nodeIdx := nodeIdx)
        (mem := s.mem) hc
      change _ = some (⟨c, hc⟩ : Fin p.B) at hhead
      obtain ⟨slot, hfind, hslot_lt, hbd', hch_v⟩ :=
        freeTreeFindAt_succ_some hbd hvalid hc hhead
      have ih := (framedTriple_freeTreeFindAt h (by omega) hv hrep hbd' hch_v).mono
        (Q' := fun res t => res = slot ∧ t = s) le_rfl fun _ _ ⟨ht, hr⟩ =>
        ⟨by rw [hr, hfind, Option.getD_some], ht⟩
      simp only [hc, ↓reduceIte]
      refine (Memory.FramedTriple.call_eq (c₂ := 0) ih (Set.empty_subset _) ?_).mono
        (Nat.add_zero _).le fun _ _ => id
      simp only [hslot_lt, ↓reduceIte]
      refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
      simp only [extractFreeTreeAt, FreeSlotTree.findFree?, hhead, hfind, Option.getD_some]
    · have hnone := freeTreeFindAt_head_none (p := p) (lvl := h + 1) (nodeIdx := nodeIdx)
        (mem := s.mem) hc
      simp only [hc, ↓reduceIte]
      exact Memory.FramedTriple.pure ⟨rfl, by
        simp [extractFreeTreeAt, FreeSlotTree.findFree?, hnone]
        ring⟩

/-- `Memory.FramedTriple` specification for `freeTreeFindGenProg`: returns the least free slot
`< p.B ^ 6` matching `FreeSlotTree.findFree?` (`p.B ^ 6` if full) within `42 * p.nodeChunks`. -/
theorem framedTriple_freeTreeFindGen {p : FreeTreeParams} {treeIdx : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTree p s.mem treeIdx).Valid) :
    Memory.FramedTriple p.frp.w s (freeTreeFindGenProg (p, treeIdx))
      (42 * p.nodeChunks) ∅ fun res t =>
        t = s ∧ res = ((extractFreeTree p s.mem treeIdx).findFree?).getD (p.B ^ 6) :=
  (framedTriple_freeTreeFindAt 5 (by decide) hv hrep htree hvalid).mono
    (by omega) fun _ _ h => h

/-- Recursive height-`h` `freeTreeSet` program setting slot `slot` to `occBit` (`0` = free). -/
def freeTreeSetAtGenProg : (h : ℕ) → FreeTreeParams × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | 0, (p, (nodeIdx, (slot, occBit))) =>
    if nodeIdx ≤ p.maxNodeIdx ∧ slot < p.B then
      writePageSliceGenProg
        (⟨p.frp.base + p.offTree, 0, nodeIdx * p.B + slot, 1, p.frp.w⟩, occBit &&& 1)
    else pure ()
  | h + 1, (p, (nodeIdx, (slot, occBit))) => do
    let powH ← powLitProg (h + 1) p.B
    let childOff := slot / powH
    let childSlot := slot % powH
    let childNode := nodeIdx * p.B + childOff
    if nodeIdx ≤ p.maxNodeIdx ∧ childOff < p.B ∧ childNode ≤ p.maxNodeIdx then do
      freeTreeSetAtGenProg h (p, (childNode, (childSlot, occBit)))
      let fz ← nodeFirstZeroProg ((p, h), childNode)
      let sumBit := if fz = p.B then 1 else 0
      writePageSliceGenProg
        (⟨p.frp.base + p.offTree + (h + 1) * p.regWords, 0,
          nodeIdx * p.B + childOff, 1, p.frp.w⟩, sumBit)
    else pure ()

/-- Deterministic `O(nodeChunks)` Word-RAM subroutine setting slot `slot < p.B ^ 6` of tree
`treeIdx` to occupancy bit `occBit` (`0` = free, `1` = occupied). -/
def freeTreeSetGenProg : FreeTreeParams × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit :=
  freeTreeSetAtGenProg 5

private theorem memBit_writeBitSlice_self {base w idx val : ℕ} (hw : 0 < w)
    (hval : val < 2) (mem : ℕ → ℕ) :
    memBit base w (writeBitSlice base (0 + idx / w) (idx % w) 1 w mem val) idx =
      decide (val = 1) := by
  rw [Nat.zero_add]
  have hrw := readBitSlice_writeBitSlice_self base (idx / w) (idx % w) 1 w mem hval
  unfold readBitSlice at hrw
  have hmod : idx % w < w := Nat.mod_lt _ hw
  have hmin : min 1 (w - idx % w) = 1 := Nat.min_eq_left (by omega)
  have hp1 : 2 ^ 1 - 1 = 1 := rfl
  simp only [hmin, Nat.sub_self, Nat.pow_zero, Nat.and_zero, Nat.zero_shiftLeft,
    Nat.xor_zero, hp1, Nat.shiftRight_and_one] at hrw
  unfold memBit
  rcases Nat.eq_zero_or_pos val with rfl | hpos
  · cases h : (writeBitSlice base (idx / w) (idx % w) 1 w mem 0 (base + idx / w)).testBit
        (idx % w) <;> simp_all
  · have hv1 : val = 1 := by omega
    subst hv1
    cases h : (writeBitSlice base (idx / w) (idx % w) 1 w mem 1 (base + idx / w)).testBit
        (idx % w) <;> simp_all

private theorem memBit_writeBitSlice_ne {base w idx idx' val : ℕ} (hw : 0 < w) (hne : idx' ≠ idx)
    (mem : ℕ → ℕ) :
    memBit base w (writeBitSlice base (0 + idx / w) (idx % w) 1 w mem val) idx' =
      memBit base w mem idx' := by
  rw [Nat.zero_add]
  have hdisj := readBitSlice_writeBitSlice_of_disjoint (base := base)
    (wOff := idx / w) (bOff := idx % w) (k := 1)
    (wOff' := idx' / w) (bOff' := idx' % w) (k' := 1) (w := w)
    (Nat.mod_lt _ hw) (Nat.mod_lt _ hw) (by
      have h1 : (idx / w) * w + idx % w = idx := by rw [Nat.mul_comm, Nat.div_add_mod]
      have h2 : (idx' / w) * w + idx' % w = idx' := by rw [Nat.mul_comm, Nat.div_add_mod]
      rw [h1, h2]
      omega) mem val
  unfold readBitSlice at hdisj
  have hmin : ∀ r, r < w → min 1 (w - r) = 1 := fun r hr => Nat.min_eq_left (by omega)
  have hp1 : 2 ^ 1 - 1 = 1 := rfl
  simp only [hmin _ (Nat.mod_lt _ hw), Nat.sub_self, Nat.pow_zero, Nat.and_zero,
    Nat.zero_shiftLeft, Nat.xor_zero, hp1, Nat.shiftRight_and_one] at hdisj
  unfold memBit
  cases h : (writeBitSlice base (idx / w) (idx % w) 1 w mem val (base + idx' / w)).testBit
      (idx' % w) <;>
    cases h' : (mem (base + idx' / w)).testBit (idx' % w) <;>
    simp_all

private theorem writePageSlice_subset_level {p : FreeTreeParams} {frontier lvl nodeIdx off : ℕ}
    (hv : p.Valid frontier)
    (hbd : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B) (hoff : off < p.B) :
    let a : PageSliceAddr := ⟨p.frp.base + p.offTree + lvl * p.regWords, 0,
      nodeIdx * p.B + off, 1, p.frp.w⟩
    Set.Ico (a.base + a.wordOff) (a.base + a.wordOff + a.touchedWords) ⊆ p.levelRegion lvl := by
  intro a addr ha
  have hlt_lt := node_bit_lt_total hbd hoff
  have hdiv2 : (nodeIdx * p.B + off) / p.frp.w + 2 ≤ p.regWords :=
    (Nat.add_le_add_right (Nat.div_le_div_right hlt_lt.le) 2).trans hv.regWords_ge
  simp only [PageSliceAddr.wordOff, PageSliceAddr.touchedWords, FreeTreeParams.levelRegion,
    Set.mem_Ico] at ha ⊢
  dsimp only [a] at ha
  rw [Nat.zero_add] at ha
  rw [Nat.succ_mul]
  have ⟨ha1, ha2⟩ := ha
  have hadd : p.frp.base + p.offTree + lvl * p.regWords + ((nodeIdx * p.B + off) / p.frp.w + 2) ≤
      p.frp.base + p.offTree + lvl * p.regWords + p.regWords := Nat.add_le_add_left hdiv2 _
  exact ⟨(Nat.le_add_right _ _).trans ha1, by omega⟩

private theorem extractFreeTreeAt_eq_of_outside_level {p : FreeTreeParams} {frontier : ℕ}
    (hv : p.Valid frontier) {lvl : ℕ} {m₁ m₂ : ℕ → ℕ}
    (heq : ∀ a, a ∉ p.levelRegion lvl → m₁ a = m₂ a)
    {h nodeIdx : ℕ} (hl : h < lvl) (hh : h < 6)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B) :
    extractFreeTreeAt p m₁ h nodeIdx = extractFreeTreeAt p m₂ h nodeIdx :=
  extractFreeTreeAt_congr_levels hv hh (fun l hl' a ha => heq a fun hm => by
    simp only [FreeTreeParams.levelRegion, Set.mem_Ico] at ha hm
    have : (l + 1) * p.regWords ≤ lvl * p.regWords := Nat.mul_le_mul_right _ (by omega)
    omega) hbd

private theorem head?_eq_none_iff_any_false {B : ℕ} (f : Fin B → Bool) :
    (BitString.positions f).head? = none ↔ (List.ofFn f).any id = false := by
  cases hd : (BitString.positions f).head? with
  | none =>
    simp only [true_iff, List.any_eq_false]
    intro b hb
    rw [List.mem_ofFn] at hb
    obtain ⟨i, rfl⟩ := hb
    by_contra hnt
    have hm := BitString.mem_positions.mpr hnt
    cases hps : BitString.positions f with
    | nil =>
      rw [hps] at hm
      cases hm
    | cons _ _ =>
      rw [hps] at hd
      cases hd
  | some c =>
    have hm := list_head?_mem hd
    rw [BitString.mem_positions] at hm
    constructor
    · intro h
      cases h
    · intro h
      rw [List.any_eq_false] at h
      exact absurd (h true (List.mem_ofFn.mpr ⟨c, hm⟩)) (by simp)

private theorem firstZeroNodePure_eq_B_iff_hasFree_false {p : FreeTreeParams} {h nodeIdx : ℕ}
    {mem : ℕ → ℕ} :
    (firstZeroNodePure p h nodeIdx p.B mem = p.B) ↔
      (extractFreeTreeAt p mem h nodeIdx).hasFree = false := by
  rw [firstZeroNodePure_eq_head?]
  set f : Fin p.B → Bool := fun i =>
    !memBit (p.frp.base + p.offTree + h * p.regWords) p.frp.w mem (nodeIdx * p.B + i.val)
  have hhas : (extractFreeTreeAt p mem h nodeIdx).hasFree = (List.ofFn f).any id := by
    cases h
    · simp [extractFreeTreeAt, FreeSlotTree.hasFree, f]
    · rfl
  rw [hhas, ← head?_eq_none_iff_any_false f]
  cases hd : (BitString.positions f).head? with
  | none => simp
  | some c => simp [c.isLt.ne]

private theorem freeTreeSet_cost_le (h chunks : ℕ) :
    h * (7 * chunks + 8) + 5 * chunks + 4 ≤ (h + 1) * (7 * chunks + 8) := by
  ring_nf
  omega

private theorem pair_mul_add_inj {B a₁ b₁ a₂ b₂ : ℕ} (hb1 : b₁ < B) (hb2 : b₂ < B)
    (heq : a₁ * B + b₁ = a₂ * B + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : (a₁ * B + b₁) / B = a₁ := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb1, Nat.add_zero]
  have h2 : (a₂ * B + b₂) / B = a₂ := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb2, Nat.add_zero]
  rw [heq] at h1
  have ha := h1.symm.trans h2
  subst ha
  exact ⟨rfl, Nat.add_left_cancel heq⟩

private theorem extractFreeTreeAt_succ_mem_eq {p : FreeTreeParams} {h nodeIdx childOff sumBit : ℕ}
    {s₁ : Memory.State} (hv : p.Valid s₁.frontier) (hh : h + 1 < 6)
    (hnode_lt : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B) (hc_lt : childOff < p.B) :
    let mem₂ := writeBitSlice (p.frp.base + p.offTree + (h + 1) * p.regWords)
      ((nodeIdx * p.B + childOff) / p.frp.w) ((nodeIdx * p.B + childOff) % p.frp.w)
      1 p.frp.w s₁.mem sumBit
    (∀ a, a ∉ p.levelRegion (h + 1) → mem₂ a = s₁.mem a) ∧
      (∀ fc'' : ℕ, (fc'' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
        extractFreeTreeAt p mem₂ h fc'' = extractFreeTreeAt p s₁.mem h fc'') := by
  intro mem₂
  have hout : ∀ a, a ∉ p.levelRegion (h + 1) → mem₂ a = s₁.mem a := fun a haOut => by
    dsimp only [mem₂]
    unfold writeBitSlice
    have hsub : ∀ {x}, x ∈ Set.Ico (p.frp.base + p.offTree + (h + 1) * p.regWords +
        (nodeIdx * p.B + childOff) / p.frp.w)
        (p.frp.base + p.offTree + (h + 1) * p.regWords +
          (nodeIdx * p.B + childOff) / p.frp.w + 2) → x ∈ p.levelRegion (h + 1) := by
      intro x hx
      exact writePageSlice_subset_level hv hnode_lt hc_lt
        (by simpa [PageSliceAddr.wordOff, PageSliceAddr.touchedWords] using hx)
    rw [Function.update_of_ne (fun he => haOut (hsub ⟨by omega, by omega⟩)),
      Function.update_of_ne (fun he => haOut (hsub ⟨by omega, by omega⟩))]
  exact ⟨hout, fun fc'' hfc'' =>
    extractFreeTreeAt_eq_of_outside_level hv hout (Nat.lt_succ_self h) (Nat.lt_of_succ_lt hh) hfc''⟩

private theorem extractFreeTreeAt_succ_sumBit {p : FreeTreeParams} {h nodeIdx slot occBit : ℕ}
    {s s₁ : Memory.State} (hv : p.Valid s.frontier) (hsl : slot < p.B ^ (h + 2))
    (hs1_eq : ∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p s₁.mem h fc' =
        if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
          (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
            (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
        else extractFreeTreeAt p s.mem h fc')
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) :
    let childNode := nodeIdx * p.B + slot / p.B ^ (h + 1)
    let sumBit := if firstZeroNodePure p h childNode p.B s₁.mem = p.B then 1 else 0
    sumBit < 2 ∧
      decide (sumBit = 1) =
        !((extractFreeTreeAt p s.mem h childNode).setSlot (occBit &&& 1 == 0)
          (slot % p.B ^ (h + 1))).hasFree := by
  intro childNode sumBit
  have hc_lt : slot / p.B ^ (h + 1) < p.B :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
  have hsum2 : sumBit < 2 := by
    dsimp only [sumBit]
    split_ifs <;> decide
  have hiff := firstZeroNodePure_eq_B_iff_hasFree_false (p := p) (h := h) (nodeIdx := childNode)
    (mem := s₁.mem)
  have hsum_eq : decide (sumBit = 1) = !(extractFreeTreeAt p s₁.mem h childNode).hasFree := by
    dsimp only [sumBit]
    split_ifs with hB
    · simp [hiff.mp hB]
    · simp [Bool.eq_true_of_not_eq_false fun hf => hB (hiff.mpr hf)]
  rw [hsum_eq, hs1_eq childNode (child_bd_le ⟨slot / p.B ^ (h + 1), hc_lt⟩ hbd)]
  dsimp only [childNode]
  simp only [↓reduceIte]
  exact ⟨hsum2, trivial⟩

private theorem extractFreeTreeAt_succ_self_bits {p : FreeTreeParams} {h nodeIdx slot occBit : ℕ}
    {s s₁ : Memory.State} (hv : p.Valid s.frontier)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ (h + 2))
    (hs1_eq : ∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p s₁.mem h fc' =
        if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
          (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
            (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
        else extractFreeTreeAt p s.mem h fc')
    (hs1_top : ∀ a, a ∈ p.levelRegion (h + 1) → s₁.mem a = s.mem a) :
    let childOff := slot / p.B ^ (h + 1)
    let childNode := nodeIdx * p.B + childOff
    let sumBit := if firstZeroNodePure p h childNode p.B s₁.mem = p.B then 1 else 0
    let mem₂ := writeBitSlice (p.frp.base + p.offTree + (h + 1) * p.regWords)
      (childNode / p.frp.w) (childNode % p.frp.w) 1 p.frp.w s₁.mem sumBit
    (fun i : Fin p.B => !memBit (p.frp.base + p.offTree + (h + 1) * p.regWords) p.frp.w mem₂
        (nodeIdx * p.B + i.val)) =
      fun i : Fin p.B => if i.val == childOff then
        ((extractFreeTreeAt p s.mem h childNode).setSlot (occBit &&& 1 == 0)
          (slot % p.B ^ (h + 1))).hasFree
      else !memBit (p.frp.base + p.offTree + (h + 1) * p.regWords) p.frp.w s.mem
        (nodeIdx * p.B + i.val) := by
  intro childOff childNode sumBit mem₂
  have ha := valid_arith hv
  have hnode_lt : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B :=
    Nat.mul_le_mul_right p.B (Nat.succ_le_succ (node_le_maxNodeIdx hv.B_pos hbd))
  obtain ⟨hsum2, hsum_eq⟩ := extractFreeTreeAt_succ_sumBit hv hsl hs1_eq hbd
  funext i
  by_cases hi : i.val = childOff
  · rw [hi]
    have hmb := memBit_writeBitSlice_self
      (base := p.frp.base + p.offTree + (h + 1) * p.regWords) (idx := childNode) ha.1 hsum2 s₁.mem
    rw [Nat.zero_add] at hmb
    rw [hmb, hsum_eq, Bool.not_not]
    simp [childOff, childNode]
  · have hmb := memBit_writeBitSlice_ne
      (base := p.frp.base + p.offTree + (h + 1) * p.regWords) (idx := childNode)
      (idx' := nodeIdx * p.B + i.val) (val := sumBit) ha.1
      (fun h => hi (Nat.add_left_cancel h)) s₁.mem
    rw [Nat.zero_add] at hmb
    rw [hmb]
    simp only [hi, beq_iff_eq, ↓reduceIte, memBit,
      hs1_top _ (mem_level_of_in_bounds hv hnode_lt i.isLt)]

private theorem extractFreeTreeAt_succ_self {p : FreeTreeParams} {h nodeIdx slot occBit : ℕ}
    {s s₁ : Memory.State} (hv : p.Valid s.frontier) (hh : h + 1 < 6)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ (h + 2))
    (hs1_fr : s₁.frontier = s.frontier)
    (hs1_eq : ∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p s₁.mem h fc' =
        if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
          (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
            (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
        else extractFreeTreeAt p s.mem h fc')
    (hs1_top : ∀ a, a ∈ p.levelRegion (h + 1) → s₁.mem a = s.mem a) :
    let childOff := slot / p.B ^ (h + 1)
    let childNode := nodeIdx * p.B + childOff
    let sumBit := if firstZeroNodePure p h childNode p.B s₁.mem = p.B then 1 else 0
    let mem₂ := writeBitSlice (p.frp.base + p.offTree + (h + 1) * p.regWords)
      (childNode / p.frp.w) (childNode % p.frp.w) 1 p.frp.w s₁.mem sumBit
    extractFreeTreeAt p mem₂ (h + 1) nodeIdx =
      (extractFreeTreeAt p s.mem (h + 1) nodeIdx).setSlot (occBit &&& 1 == 0) slot := by
  intro childOff childNode sumBit mem₂
  have hc_lt : childOff < p.B :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
  have hnode_lt : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B :=
    Nat.mul_le_mul_right p.B (Nat.succ_le_succ (node_le_maxNodeIdx hv.B_pos hbd))
  obtain ⟨_, hch_eq⟩ := extractFreeTreeAt_succ_mem_eq (sumBit := sumBit) (hs1_fr.symm ▸ hv)
    hh hnode_lt hc_lt
  dsimp only [extractFreeTreeAt]
  rw [FreeSlotTree.setSlot]
  have hstride : p.B ^ (h + 1) > 0 := Nat.pow_pos hv.B_pos
  have hc_lt' : slot / p.B ^ (h + 1) < p.B := hc_lt
  simp only [hstride, hc_lt', ↓reduceDIte]
  congr 1
  · exact extractFreeTreeAt_succ_self_bits hv hbd hsl hs1_eq hs1_top
  · funext i
    rw [hch_eq _ (child_bd_le i hbd), hs1_eq _ (child_bd_le i hbd)]
    by_cases hi : i.val = childOff
    · have hfin : i = ⟨slot / p.B ^ (h + 1), hc_lt'⟩ := Fin.ext hi
      rw [hfin, Function.update_self]
      simp only [↓reduceIte]
    · have hfin : i ≠ ⟨slot / p.B ^ (h + 1), hc_lt'⟩ := fun h => hi (congrArg Fin.val h)
      have hne : nodeIdx * p.B + i.val ≠ childNode := fun h =>
        hi (pair_mul_add_inj i.isLt hc_lt h).2
      dsimp only [childNode, childOff] at hne
      rw [Function.update_of_ne hfin]
      simp only [hne, ↓reduceIte]

private theorem extractFreeTreeAt_succ_post {p : FreeTreeParams} {h nodeIdx slot occBit : ℕ}
    {s s₁ : Memory.State} (hv : p.Valid s.frontier) (hh : h + 1 < 6)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ (h + 2))
    (hs1_fr : s₁.frontier = s.frontier)
    (hs1_eq : ∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p s₁.mem h fc' =
        if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
          (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
            (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
        else extractFreeTreeAt p s.mem h fc')
    (hs1_top : ∀ a, a ∈ p.levelRegion (h + 1) → s₁.mem a = s.mem a) :
    let powH := p.B ^ (h + 1)
    let childOff := slot / powH
    let childNode := nodeIdx * p.B + childOff
    let sumBit := if firstZeroNodePure p h childNode p.B s₁.mem = p.B then 1 else 0
    let mem₂ := writeBitSlice (p.frp.base + p.offTree + (h + 1) * p.regWords)
      ((nodeIdx * p.B + childOff) / p.frp.w) ((nodeIdx * p.B + childOff) % p.frp.w)
      1 p.frp.w s₁.mem sumBit
    ∀ fc', (fc' + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p mem₂ (h + 1) fc' =
        if fc' = nodeIdx then
          (extractFreeTreeAt p s.mem (h + 1) nodeIdx).setSlot (occBit &&& 1 == 0) slot
        else extractFreeTreeAt p s.mem (h + 1) fc' := by
  intro powH childOff childNode sumBit mem₂ fc' hfc'
  split_ifs with heq
  · subst heq
    exact extractFreeTreeAt_succ_self hv hh hbd hsl hs1_fr hs1_eq hs1_top
  · have ha := valid_arith hv
    have hc_lt : childOff < p.B :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
    have hbd_mul : ∀ nd, (nd + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B →
        (nd + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B := fun _ hnd =>
      Nat.mul_le_mul_right p.B (Nat.succ_le_succ (node_le_maxNodeIdx hv.B_pos hnd))
    obtain ⟨_, hch_eq⟩ := extractFreeTreeAt_succ_mem_eq (sumBit := sumBit) (hs1_fr.symm ▸ hv)
      hh (hbd_mul nodeIdx hbd) hc_lt
    dsimp only [extractFreeTreeAt]
    congr 1
    · funext i
      have hne : fc' * p.B + i.val ≠ nodeIdx * p.B + childOff := fun h =>
        heq (pair_mul_add_inj i.isLt hc_lt h).1
      have hmb := memBit_writeBitSlice_ne (base := p.frp.base + p.offTree + (h + 1) * p.regWords)
        (idx := nodeIdx * p.B + childOff) (idx' := fc' * p.B + i.val) (val := sumBit) ha.1 hne
        s₁.mem
      rw [Nat.zero_add] at hmb
      dsimp only [mem₂, childOff] at hmb ⊢
      rw [hmb]
      simp only [memBit, hs1_top _ (mem_level_of_in_bounds hv (hbd_mul fc' hfc') i.isLt)]
    · funext i
      have hne : fc' * p.B + i.val ≠ childNode := fun h =>
        heq (pair_mul_add_inj i.isLt hc_lt h).1
      dsimp only [mem₂, childNode, childOff] at hch_eq hne ⊢
      rw [hch_eq _ (child_bd_le i hfc'), hs1_eq _ (child_bd_le i hfc')]
      split_ifs with heq'
      · exact absurd heq' hne
      · rfl

private def treeLevelsRegion (p : FreeTreeParams) (h : ℕ) : Set ℕ :=
  Set.Ico (p.frp.base + p.offTree) (p.frp.base + p.offTree + (h + 1) * p.regWords)

private theorem levelRegion_subset_treeLevelsRegion {p : FreeTreeParams} {lvl h : ℕ}
    (hlh : lvl ≤ h) :
    p.levelRegion lvl ⊆ treeLevelsRegion p h := by
  intro x hx
  simp only [FreeTreeParams.levelRegion, treeLevelsRegion, Set.mem_Ico] at hx ⊢
  have hmul : (lvl + 1) * p.regWords ≤ (h + 1) * p.regWords :=
    Nat.mul_le_mul_right _ (by omega : lvl + 1 ≤ h + 1)
  rw [Nat.succ_mul] at hx hmul
  omega

private theorem treeLevelsRegion_mono {p : FreeTreeParams} {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    treeLevelsRegion p h₁ ⊆ treeLevelsRegion p h₂ := by
  intro x hx
  simp only [treeLevelsRegion, Set.mem_Ico] at hx ⊢
  have hmul : (h₁ + 1) * p.regWords ≤ (h₂ + 1) * p.regWords :=
    Nat.mul_le_mul_right p.regWords (by omega : h₁ + 1 ≤ h₂ + 1)
  omega

private theorem freeTreeSetAt_zero_ft {p : FreeTreeParams} {nodeIdx slot occBit : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed p.frp.w s) (hv : p.Valid s.frontier)
    (hbd : (nodeIdx + 1) * p.B ^ 1 ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ 1) :
    Memory.FramedTriple p.frp.w s (freeTreeSetAtGenProg 0 (p, (nodeIdx, (slot, occBit))))
      (7 * p.nodeChunks + 8) (treeLevelsRegion p 0) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
        (∀ fc', (fc' + 1) * p.B ^ 1 ≤ (p.maxNodeIdx + 1) * p.B →
          extractFreeTreeAt p t.mem 0 fc' =
            if fc' = nodeIdx then
              (extractFreeTreeAt p s.mem 0 nodeIdx).setSlot (occBit &&& 1 == 0) slot
            else extractFreeTreeAt p s.mem 0 fc') := by
  have ha := valid_arith hv
  have hb2 : 1 ≤ p.frp.b := by
    have := hv.frp_valid.two_le_b
    omega
  have hnd := node_le_maxNodeIdx hv.B_pos hbd
  rw [Nat.pow_one] at hsl hbd
  have had : PageSliceAddr.Valid ⟨p.frp.base + p.offTree, 0, nodeIdx * p.B + slot, 1, p.frp.w⟩
      s := by
    simpa only [Nat.zero_mul, Nat.add_zero] using
      nodeSliceAddr_valid (lvl := 0) hv (by decide) hnd hsl hb2
  have hsub := writePageSlice_subset_level (lvl := 0) hv hbd hsl
  simp only [Nat.zero_mul, Nat.add_zero] at hsub
  have hwr := (framedTriple_writePageSliceGen
    ⟨p.frp.base + p.offTree, 0, nodeIdx * p.B + slot, 1, p.frp.w⟩
    (occBit &&& 1) s hwf had).frame_mono (hsub.trans (levelRegion_subset_treeLevelsRegion le_rfl))
  unfold freeTreeSetAtGenProg
  simp only [hnd, hsl, ↓reduceIte, true_and] at hwr ⊢
  refine hwr.mono (Nat.le_add_left _ _) fun _ t ht => ?_
  subst ht
  dsimp only [PageSliceAddr.wordOff, PageSliceAddr.bitOff] at *
  refine ⟨rfl, ⟨hwf.frontier_fits, fun a =>
    BitPackedArray.writeBitSlice_lt_two_pow (by omega : 1 ≤ p.frp.w) hwf.mem_fits _ a⟩,
    fun fc' hfc' => ?_⟩
  rw [Nat.pow_one] at hfc'
  have hlt2 : occBit &&& 1 < 2 := Nat.and_two_pow_sub_one_lt _ 1
  split_ifs with heq
  · subst heq
    dsimp only [extractFreeTreeAt, FreeSlotTree.setSlot]
    congr 1
    funext i
    by_cases hi : i.val = slot
    · rw [hi, memBit_writeBitSlice_self ha.1 hlt2 s.mem, beq_self_eq_true]
      simp only [↓reduceIte]
      rcases (by omega : occBit &&& 1 = 0 ∨ occBit &&& 1 = 1) with h0 | h0
      · simp [h0]
      · simp [h0]
    · rw [memBit_writeBitSlice_ne (idx := fc' * p.B + slot) (idx' := fc' * p.B + i.val)
        ha.1 (fun h => hi (Nat.add_left_cancel h)) s.mem]
      simp only [beq_iff_eq, hi, ↓reduceIte]
  · dsimp only [extractFreeTreeAt]
    congr 1
    funext i
    exact congrArg (! ·) (memBit_writeBitSlice_ne ha.1 (fun h =>
      heq (pair_mul_add_inj i.isLt hsl h).1) s.mem)

private theorem frTablesRep_after_levels {p : FreeTreeParams} {h : ℕ}
    {s s₁ : Memory.State} (hh : h ≤ 5)
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hmod : Memory.Modifies (treeLevelsRegion p h) s s₁) :
    FRTablesRep p.frp s₁.mem :=
  hrep.congr (valid_arith hv).1 fun a haFR =>
    (hmod.mem_eq_of_disjoint (hv.disj_tree_fr.mono_left (treeLevelsRegion_mono hh))
      (by
        simp only [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
          FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico] at haFR
        have := hv.frp_valid.pop_in_bounds
        have := hv.frp_valid.sel_in_bounds
        have := hv.frp_valid.kick_in_bounds
        rcases haFR with (hP | hS) | hK <;> omega) haFR).symm

private theorem treeSet_outside_level {p : FreeTreeParams} {h : ℕ}
    {s s₁ : Memory.State} (hh : h + 1 < 6) (hv : p.Valid s.frontier)
    (hmod : Memory.Modifies (treeLevelsRegion p h) s s₁) :
    ∀ a ∈ p.levelRegion (h + 1), s₁.mem a = s.mem a := fun a haL =>
  hmod.mem_eq_of_not_mem
    (by
      have := level_bound_of_valid hv hh
      simp only [FreeTreeParams.levelRegion, Set.mem_Ico] at haL
      omega)
    fun haT => by
      simp only [FreeTreeParams.levelRegion, treeLevelsRegion, Set.mem_Ico] at haL haT
      omega

private theorem freeTreeSetAt_succ_write_ft {h : ℕ} (hh : h + 1 < 6)
    {p : FreeTreeParams} {nodeIdx slot occBit : ℕ} {s s₁ : Memory.State}
    (hv : p.Valid s.frontier) (hfr1 : s₁.frontier = s.frontier)
    (hwf1 : Memory.WellFormed p.frp.w s₁) (hrep₁ : FRTablesRep p.frp s₁.mem)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B)
    (hsl : slot < p.B ^ (h + 2))
    (hs1_eq : ∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p s₁.mem h fc' =
        if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
          (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
            (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
        else extractFreeTreeAt p s.mem h fc')
    (ih_mod : Memory.Modifies (treeLevelsRegion p h) s s₁) :
    Memory.FramedTriple p.frp.w s₁ (do
      let fz ← nodeFirstZeroProg ((p, h), nodeIdx * p.B + slot / p.B ^ (h + 1))
      writePageSliceGenProg
        (⟨p.frp.base + p.offTree + (h + 1) * p.regWords, 0,
          nodeIdx * p.B + slot / p.B ^ (h + 1), 1, p.frp.w⟩,
          if fz = p.B then 1 else 0))
      (5 * p.nodeChunks + 4) (treeLevelsRegion p (h + 1)) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
        (∀ fc', (fc' + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B →
          extractFreeTreeAt p t.mem (h + 1) fc' =
            if fc' = nodeIdx then
              (extractFreeTreeAt p s.mem (h + 1) nodeIdx).setSlot (occBit &&& 1 == 0) slot
            else extractFreeTreeAt p s.mem (h + 1) fc') := by
  have hb2 : 1 ≤ p.frp.b := by have := hv.frp_valid.two_le_b; omega
  have hnd := node_le_maxNodeIdx hv.B_pos hbd
  have hc : slot / p.B ^ (h + 1) < p.B :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
  have hv₁ : p.Valid s₁.frontier := hfr1.symm ▸ hv
  have hnfz := (nodeFirstZero_framedTriple (lvl := h)
    (nodeIdx := nodeIdx * p.B + slot / p.B ^ (h + 1)) hv₁ hrep₁ (by omega)
    (child_le_maxNodeIdx hv.B_pos hc hbd)).2.mono
    (Q' := fun res t => res =
      firstZeroNodePure p h (nodeIdx * p.B + slot / p.B ^ (h + 1)) p.B s₁.mem ∧ t = s₁)
    le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hwr := (framedTriple_writePageSliceGen
    ⟨p.frp.base + p.offTree + (h + 1) * p.regWords, 0,
      nodeIdx * p.B + slot / p.B ^ (h + 1), 1, p.frp.w⟩
    (if firstZeroNodePure p h (nodeIdx * p.B + slot / p.B ^ (h + 1)) p.B s₁.mem = p.B
      then 1 else 0)
    s₁ hwf1 (nodeSliceAddr_valid hv₁ hh hnd hc hb2)).frame_mono
    ((writePageSlice_subset_level hv₁
      (Nat.mul_le_mul_right p.B (Nat.succ_le_succ hnd)) hc).trans
      (levelRegion_subset_treeLevelsRegion le_rfl))
  refine (Memory.FramedTriple.call_eq (c₂ := 4) hnfz (Set.empty_subset _) ?_).mono
    le_rfl fun _ _ => id
  refine hwr.mono le_rfl fun _ t ht => ?_
  subst ht
  dsimp only [PageSliceAddr.wordOff, PageSliceAddr.bitOff] at *
  rw [Nat.zero_add]
  refine ⟨hfr1, ⟨hwf1.frontier_fits, fun a =>
    BitPackedArray.writeBitSlice_lt_two_pow (valid_arith hv).1 hwf1.mem_fits _ a⟩, ?_⟩
  exact extractFreeTreeAt_succ_post hv hh hbd hsl hfr1 hs1_eq (treeSet_outside_level hh hv ih_mod)

private theorem freeTreeSetAt_succ_ft {h : ℕ} (hh : h + 1 < 6)
    {p : FreeTreeParams} {nodeIdx slot occBit : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B)
    (hsl : slot < p.B ^ (h + 2))
    (ih : Memory.FramedTriple p.frp.w s
      (freeTreeSetAtGenProg h (p, (nodeIdx * p.B + slot / p.B ^ (h + 1),
        (slot % p.B ^ (h + 1), occBit))))
      ((h + 1) * (7 * p.nodeChunks + 8)) (treeLevelsRegion p h) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
        (∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
          extractFreeTreeAt p t.mem h fc' =
            if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
              (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
                (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
            else extractFreeTreeAt p s.mem h fc')) :
    Memory.FramedTriple p.frp.w s (freeTreeSetAtGenProg (h + 1) (p, (nodeIdx, (slot, occBit))))
      ((h + 2) * (7 * p.nodeChunks + 8)) (treeLevelsRegion p (h + 1)) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
        (∀ fc', (fc' + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B →
          extractFreeTreeAt p t.mem (h + 1) fc' =
            if fc' = nodeIdx then
              (extractFreeTreeAt p s.mem (h + 1) nodeIdx).setSlot (occBit &&& 1 == 0) slot
            else extractFreeTreeAt p s.mem (h + 1) fc') := by
  have hnd := node_le_maxNodeIdx hv.B_pos hbd
  have hc : slot / p.B ^ (h + 1) < p.B :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
  have hch := child_le_maxNodeIdx hv.B_pos hc hbd
  obtain ⟨_, s₁, _, _, ih_eq, ih_mod, hfr1, hwf1, hs1_eq⟩ := ih.exists_eq
  have hrep₁ := frTablesRep_after_levels (by omega) hv hrep ih_mod
  have hpow := (powLitProg_framedTriple p.frp.w (h + 1) p.B s).mono
    (Q' := fun res t => res = p.B ^ (h + 1) ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
  unfold freeTreeSetAtGenProg
  refine (Memory.FramedTriple.call_eq (c₂ := (h + 2) * (7 * p.nodeChunks + 8)) hpow
    (Set.empty_subset _) ?_).mono (Nat.zero_add _).le fun _ _ => id
  simp only [hnd, hc, hch, and_self, ↓reduceIte]
  refine (Memory.FramedTriple.call_eq (c₂ := 5 * p.nodeChunks + 4) ih_eq
    (treeLevelsRegion_mono (Nat.le_succ h)) ?_).mono
    (by have hle := freeTreeSet_cost_le (h + 1) p.nodeChunks; omega) fun _ _ => id
  exact freeTreeSetAt_succ_write_ft hh hv hfr1 hwf1 hrep₁ hbd hsl hs1_eq ih_mod

private theorem framedTriple_freeTreeSetAt : ∀ h : ℕ, h < 6 →
    ∀ {p : FreeTreeParams} {nodeIdx slot occBit : ℕ} {s : Memory.State},
      Memory.WellFormed p.frp.w s → p.Valid s.frontier → FRTablesRep p.frp s.mem →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B → slot < p.B ^ (h + 1) →
      Memory.FramedTriple p.frp.w s (freeTreeSetAtGenProg h (p, (nodeIdx, (slot, occBit))))
        ((h + 1) * (7 * p.nodeChunks + 8)) (treeLevelsRegion p h) fun _ t =>
          t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
          (∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
            extractFreeTreeAt p t.mem h fc' =
              if fc' = nodeIdx then
                (extractFreeTreeAt p s.mem h nodeIdx).setSlot (occBit &&& 1 == 0) slot
              else extractFreeTreeAt p s.mem h fc')
  | 0, _, _, _, _, _, _, hwf, hv, _, hbd, hsl => by
    simpa only [Nat.zero_add, Nat.one_mul] using freeTreeSetAt_zero_ft hwf hv hbd hsl
  | h + 1, hh, p, nodeIdx, slot, occBit, s, hwf, hv, hrep, hbd, hsl => by
    have hc : slot / p.B ^ (h + 1) < p.B :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
    have hbd' : (nodeIdx * p.B + slot / p.B ^ (h + 1) + 1) * p.B ^ (h + 1) ≤
        (p.maxNodeIdx + 1) * p.B := by
      calc (nodeIdx * p.B + slot / p.B ^ (h + 1) + 1) * p.B ^ (h + 1)
          ≤ (nodeIdx * p.B + p.B) * p.B ^ (h + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (nodeIdx + 1) * p.B ^ (h + 2) := by
            rw [Nat.pow_succ]
            ring
        _ ≤ (p.maxNodeIdx + 1) * p.B := hbd
    exact freeTreeSetAt_succ_ft hh hv hrep hbd hsl
      (framedTriple_freeTreeSetAt h (by omega) hwf hv hrep hbd'
        (Nat.mod_lt _ (Nat.pow_pos hv.B_pos)))

private theorem freeTreeSetAt_state_props {h : ℕ} (hh : h < 6) {p : FreeTreeParams}
    {nodeIdx slot occBit : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed p.frp.w s) (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ (h + 1)) :
    let t := (Memory.spec p.frp.w).clientState s
      (freeTreeSetAtGenProg h (p, (nodeIdx, (slot, occBit))))
    t.frontier = s.frontier ∧ FRTablesRep p.frp t.mem := by
  have hft := framedTriple_freeTreeSetAt h hh hwf hv hrep hbd hsl (occBit := occBit)
  have hw := (valid_arith hv).1
  refine ⟨hft.post.1, hrep.congr hw fun a haFR => ?_⟩
  refine (hft.modifies.mem_eq_of_disjoint
    (hv.disj_tree_fr.mono_left (treeLevelsRegion_mono (by omega : h ≤ 5))) ?_ haFR).symm
  simp only [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
    FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico] at haFR
  have := hv.frp_valid.pop_in_bounds
  have := hv.frp_valid.sel_in_bounds
  have := hv.frp_valid.kick_in_bounds
  rcases haFR with (hP | hS) | hK <;> omega

private theorem realizesBounded_freeTreeSetAt_zero :
    RealizesBounded .exact (freeTreeSetAtGenProg 0)
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (p, nodeIdx, slot, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ 1 ≤ (p.maxNodeIdx + 1) * p.B ∧ slot < p.B ^ 1 ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0) := by
  have hdef : freeTreeSetAtGenProg 0 = fun d =>
      if d.2.1 ≤ d.1.maxNodeIdx ∧ d.2.2.1 < d.1.B then
        writePageSliceGenProg
          (⟨d.1.frp.base + d.1.offTree, 0, d.2.1 * d.1.B + d.2.2.1, 1, d.1.frp.w⟩,
            d.2.2.2 &&& 1)
      else pure () := by
    funext ⟨p, ⟨nodeIdx, ⟨slot, occBit⟩⟩⟩
    rfl
  rw [hdef]
  realize [realizesBounded_writePageSliceGen]
  all_goals (
    rcases d with ⟨p, nodeIdx, slot, occBit⟩
    dsimp only at *
    obtain ⟨hwEq, hv, hbd, hsl, _⟩ := h
    subst hwEq
    have ha := valid_arith hv
    have hnd := node_le_maxNodeIdx hv.B_pos hbd
    have hb2 : 1 ≤ p.frp.b := by
      have := hv.frp_valid.two_le_b
      omega
    have hsl' : slot < p.B := by simpa [Nat.pow_one] using hsl
    have hbd' : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B := by
      simpa [Nat.pow_one] using hbd
    have htb := hv.tree_in_bounds
    have hfr : s.frontier < 2 ^ p.frp.w := hmem.frontier_fits
    try unfold Fits)
  all_goals first
    | omega
    | exact (node_bit_lt_total hbd' hsl').trans hv.maxNode_fit
    | exact ⟨rfl, by
        simpa only [Nat.zero_mul, Nat.add_zero] using
          nodeSliceAddr_valid (lvl := 0) hv (by decide) hnd hsl' hb2⟩

private theorem freeTreeSetAt_succ_bounds {p : FreeTreeParams} {frontier k slot : ℕ}
    (hv : p.Valid frontier) (hk : k + 1 < 6) (hsl : slot < p.B ^ (k + 2)) :
    1 ≤ p.frp.b ∧ p.B ^ (k + 1) < 2 ^ p.frp.w ∧
      slot / p.B ^ (k + 1) < p.B ∧ 6 < 2 ^ p.frp.w := by
  have hb2 : 1 ≤ p.frp.b := by
    have := hv.frp_valid.two_le_b
    omega
  obtain ⟨hp5, _, h26⟩ := freeTreeFindAt_w_bounds hv hk
  have hco : slot / p.B ^ (k + 1) < p.B :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
  exact ⟨hb2, hp5, hco, h26⟩

private theorem freeTreeSetAt_nfz_st {p : FreeTreeParams} {k childNode : ℕ}
    {s₁ : Memory.State} (hv₁ : p.Valid s₁.frontier) (hrep₁ : FRTablesRep p.frp s₁.mem)
    (hk : k < 6) (hch : childNode ≤ p.maxNodeIdx) :
    (Memory.spec 0).clientState s₁ (nodeFirstZeroProg ((p, k), childNode)) = s₁ := by
  rw [← clientState_width p.frp.w]
  exact (nodeFirstZero_framedTriple hv₁ hrep₁ hk hch).2.post.1

private theorem freeTreeSetAtGenProg_succ_eq (k : ℕ) :
    freeTreeSetAtGenProg (k + 1) = (fun d => do
      let powH ← powLitProg (k + 1) d.1.B
      let childOff := d.2.2.1 / powH
      let childSlot := d.2.2.1 % powH
      let childNode := d.2.1 * d.1.B + childOff
      if d.2.1 ≤ d.1.maxNodeIdx ∧ childOff < d.1.B ∧ childNode ≤ d.1.maxNodeIdx then do
        freeTreeSetAtGenProg k (d.1, (childNode, (childSlot, d.2.2.2)))
        let fz ← nodeFirstZeroProg ((d.1, k), childNode)
        let sumBit := if fz = d.1.B then 1 else 0
        writePageSliceGenProg
          (⟨d.1.frp.base + d.1.offTree + (k + 1) * d.1.regWords, 0,
            d.2.1 * d.1.B + childOff, 1, d.1.frp.w⟩, sumBit)
      else pure ()) := by
  funext ⟨p, ⟨nodeIdx, ⟨slot, occBit⟩⟩⟩
  rfl

private theorem realizesBounded_freeTreeSetAt_succ {k : ℕ} (hh : k + 1 < 6)
    (ih : RealizesBounded .exact (freeTreeSetAtGenProg k)
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (p, nodeIdx, slot, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (k + 1) ≤ (p.maxNodeIdx + 1) * p.B ∧ slot < p.B ^ (k + 1) ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0)) :
    RealizesBounded .exact (freeTreeSetAtGenProg (k + 1))
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (p, nodeIdx, slot, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (k + 2) ≤ (p.maxNodeIdx + 1) * p.B ∧ slot < p.B ^ (k + 2) ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0) := by
  rw [freeTreeSetAtGenProg_succ_eq]
  realize [realizesBounded_powLit (k + 1), ih, realizesBounded_nodeFirstZero,
    realizesBounded_writePageSliceGen]
  all_goals (
    rcases d with ⟨p, nodeIdx, slot, occBit⟩
    dsimp only at *
    obtain ⟨hwEq, hv, hbd, hsl, hrep⟩ := h
    subst hwEq
    have ha := valid_arith hv
    have hnd := node_le_maxNodeIdx hv.B_pos hbd
    obtain ⟨hb2, hp5, hco, h26⟩ := freeTreeSetAt_succ_bounds hv hh hsl
    have hch := child_le_maxNodeIdx hv.B_pos hco hbd
    have hbd' := child_bd_le (p := p) (h := k) ⟨slot / p.B ^ (k + 1), hco⟩ hbd
    have hsp := freeTreeSetAt_state_props (occBit := occBit) (by omega) hmem hv hrep hbd'
      (Nat.mod_lt slot (Nat.pow_pos hv.B_pos))
    have hv₁ : p.Valid _ := hsp.1.symm ▸ hv
    have htb := hv.tree_in_bounds
    have hfr : s.frontier < 2 ^ p.frp.w := hmem.frontier_fits
    simp only [powLit_clientState_zero p.frp.w, powLit_clientResult_zero p.frp.w,
      clientState_width p.frp.w] at *
    try unfold Fits)
  all_goals first
    | exact hv
    | exact hv₁
    | exact hrep
    | exact hsp.2
    | exact ha.1
    | exact hp5
    | exact hbd'
    | exact (by omega : k < 6).trans h26
    | exact (Nat.pow_pos hv.B_pos).ne'
    | exact Nat.mod_lt _ (Nat.pow_pos hv.B_pos)
    | exact (nodeFirstZero_framedTriple hv₁ hsp.2 (by omega) hch).1.1
    | (have hmul : (k + 1) * p.regWords ≤ 6 * p.regWords := Nat.mul_le_mul_right _ (by omega)
       omega)
    | (have hst := freeTreeSetAt_nfz_st hv₁ hsp.2 (k := k) (by omega) hch
       rw [hst]
       exact ⟨rfl, nodeSliceAddr_valid hv₁ hh hnd hco hb2⟩)

theorem realizesBounded_freeTreeSetAt : ∀ h : ℕ, h < 6 →
    RealizesBounded .exact (freeTreeSetAtGenProg h)
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (p, nodeIdx, slot, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B ∧ slot < p.B ^ (h + 1) ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0)
  | 0, _ => realizesBounded_freeTreeSetAt_zero
  | h + 1, hh => realizesBounded_freeTreeSetAt_succ hh (realizesBounded_freeTreeSetAt h (by omega))

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeSetGenProg`. -/
theorem realizesBounded_freeTreeSetGen :
    RealizesBounded .exact freeTreeSetGenProg
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (p, treeIdx, slot, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B ∧ slot < p.B ^ 6 ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0) :=
  realizesBounded_freeTreeSetAt 5 (by decide)

/-- Deterministic `O(nodeChunks)` Word-RAM specification for `freeTreeSetGenProg`. -/
theorem framedTriple_freeTreeSetGen {p : FreeTreeParams} {treeIdx slot occBit : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed p.frp.w s) (hv : p.Valid s.frontier)
    (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ 6) :
    Memory.FramedTriple p.frp.w s (freeTreeSetGenProg (p, (treeIdx, (slot, occBit))))
      (6 * (7 * p.nodeChunks + 8)) p.treeRegion fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
        (∀ fc', (fc' + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B →
          extractFreeTree p t.mem fc' =
            if fc' = treeIdx then
              (extractFreeTree p s.mem treeIdx).setSlot (occBit &&& 1 == 0) slot
            else extractFreeTree p s.mem fc') :=
  framedTriple_freeTreeSetAt 5 (by decide) hwf hv hrep htree hsl

/-- Pure specification corollary of `framedTriple_freeTreeSetGen`. -/
theorem freeTreeSetGenProg_spec {p : FreeTreeParams} {treeIdx slot occBit : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed p.frp.w s) (hv : p.Valid s.frontier)
    (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ 6) :
    (Memory.spec p.frp.w).ValidHistory s
        ((Memory.spec p.frp.w).clientHistory s
          (freeTreeSetGenProg (p, (treeIdx, (slot, occBit))))) ∧
      extractFreeTree p ((Memory.spec p.frp.w).clientState s
        (freeTreeSetGenProg (p, (treeIdx, (slot, occBit))))).mem treeIdx =
        (extractFreeTree p s.mem treeIdx).setSlot (occBit &&& 1 == 0) slot := by
  have h := framedTriple_freeTreeSetGen hwf hv hrep htree hsl (occBit := occBit)
  exact ⟨h.validHistory, by simpa using h.post.2.2 treeIdx htree⟩

/-- Deterministic `O(nodeChunks)` aligned-bin free-slot search (`binSz = 0` searches the whole
tree via `freeTreeFindGenProg`; `0 < binSz ≤ p.frp.b` scans the `binSz`-aligned bin of `hintSlot`
in leaf level `0` using `lookupFirstZeroSliceProg`, returning `p.B ^ 6` if none free). -/
def freeTreeFindInRangeGenProg : FreeTreeParams × (ℕ × (ℕ × ℕ)) → Memory.Prog ℕ
  | (p, (treeIdx, (hintSlot, binSz))) => do
    if binSz = 0 then
      freeTreeFindGenProg (p, treeIdx)
    else
      let pow6 ← powLitProg 6 p.B
      if binSz ≤ p.frp.b ∧ hintSlot < pow6 ∧
          (treeIdx + 1) * pow6 ≤ (p.maxNodeIdx + 1) * p.B then do
        let binStart := (hintSlot / binSz) * binSz
        let rem := pow6 - binStart
        let len := if binSz ≤ rem then binSz else rem
        let slice ← readPageSliceGenProg
          ⟨p.frp.base + p.offTree, 0, treeIdx * pow6 + binStart, len, p.frp.w⟩
        let pos ← lookupFirstZeroSliceProg (p.frp, (slice, len))
        if pos < len then pure (binStart + pos) else pure pow6
      else pure pow6

private theorem binSliceAddr_valid {p : FreeTreeParams} {s : Memory.State}
    {treeIdx binStart len : ℕ} (hv : p.Valid s.frontier)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hbs : binStart < p.B ^ 6) (hlen : len ≤ p.frp.b) :
    PageSliceAddr.Valid ⟨p.frp.base + p.offTree, 0, treeIdx * p.B ^ 6 + binStart, len, p.frp.w⟩
      s := by
  have ha := valid_arith hv
  have hlt : treeIdx * p.B ^ 6 + binStart < (p.maxNodeIdx + 1) * p.B := by
    calc treeIdx * p.B ^ 6 + binStart < treeIdx * p.B ^ 6 + p.B ^ 6 := Nat.add_lt_add_left hbs _
      _ = (treeIdx + 1) * p.B ^ 6 := by ring
      _ ≤ (p.maxNodeIdx + 1) * p.B := htree
  have hdiv2 : (treeIdx * p.B ^ 6 + binStart) / p.frp.w + 2 ≤ p.regWords :=
    (Nat.add_le_add_right (Nat.div_le_div_right hlt.le) 2).trans hv.regWords_ge
  have htb := hv.tree_in_bounds
  have h1r : 1 * p.regWords ≤ 6 * p.regWords := Nat.mul_le_mul_right _ (by decide)
  refine ⟨ha.1, hlen.trans ha.2.2.1, ?_⟩
  unfold PageSliceAddr.wordOff
  dsimp only
  omega

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeFindInRangeGenProg`. -/
private theorem freeTreeFindInRange_post_read {p : FreeTreeParams} {treeIdx hintSlot binSz : ℕ}
    {s : Memory.State} (hv : p.Valid s.frontier)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hbs_le : binSz ≤ p.frp.b) (hhs : hintSlot < p.B ^ 6) :
    let binStart := (hintSlot / binSz) * binSz
    let len := if binSz ≤ p.B ^ 6 - binStart then binSz else p.B ^ 6 - binStart
    (Memory.spec 0).clientState s (readPageSliceGenProg
      ⟨p.frp.base + p.offTree, 0, treeIdx * p.B ^ 6 + binStart, len, p.frp.w⟩) = s := by
  have hbs := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
  have hps := framedTriple_readPageSliceGen
    ⟨p.frp.base + p.offTree, 0, treeIdx * p.B ^ 6 + (hintSlot / binSz) * binSz,
      if binSz ≤ p.B ^ 6 - (hintSlot / binSz) * binSz
        then binSz else p.B ^ 6 - (hintSlot / binSz) * binSz, p.frp.w⟩ s
    (binSliceAddr_valid hv htree hbs (by split_ifs <;> omega))
  dsimp only
  rw [← clientState_width p.frp.w]
  exact hps.post.1

private theorem freeTreeFindInRange_pos_fit {B hintSlot binSz pos w : ℕ}
    (hB6 : B ^ 6 < 2 ^ w) (hhs : hintSlot < B ^ 6)
    (hpos : pos < (if binSz ≤ B ^ 6 - (hintSlot / binSz) * binSz
      then binSz else B ^ 6 - (hintSlot / binSz) * binSz)) :
    (hintSlot / binSz) * binSz + pos < 2 ^ w := by
  have hbs := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
  have hle : (if binSz ≤ B ^ 6 - (hintSlot / binSz) * binSz
      then binSz else B ^ 6 - (hintSlot / binSz) * binSz) ≤ B ^ 6 - (hintSlot / binSz) * binSz := by
    split_ifs <;> omega
  have hlt : (hintSlot / binSz) * binSz + pos < B ^ 6 := by omega
  exact hlt.trans hB6

theorem realizesBounded_freeTreeFindInRangeGen :
    RealizesBounded .exact freeTreeFindInRangeGenProg
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ))
      (fun w (p, treeIdx, _, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B ∧ FRTablesRep p.frp s.mem)
      (fun _ _ => 0) := by
  have hp6 := realizesBounded_powLit 6
  realize [realizesBounded_freeTreeFindGen, hp6, realizesBounded_readPageSliceGen,
    realizesBounded_lookupFirstZeroSlice]
  all_goals (
    rcases d with ⟨p, treeIdx, hintSlot, binSz⟩
    dsimp only at *
    obtain ⟨hwEq, hv, htree, hrep⟩ := h
    subst hwEq
    have ha := valid_arith hv
    have hmn_fit := hv.maxNode_fit
    have h4bw := hv.frp_valid.four_b_lt_w
    have hbw : p.frp.b < 2 ^ p.frp.w := (by omega : p.frp.b < p.frp.w).trans Nat.lt_two_pow_self
    have hB6 := hv.B6_lt
    have hB := ha.2.2.2.1
    have hmn := ha.2.2.2.2.1
    have h1w : 1 < 2 ^ p.frp.w := Nat.one_lt_two_pow ha.1.ne'
    have htb := hv.tree_in_bounds
    have htr_le := node_le_maxNodeIdx (h := 5) hv.B_pos htree
    have hfr : s.frontier < 2 ^ p.frp.w := hmem.frontier_fits
    try simp only [powLit_clientState_zero p.frp.w, powLit_clientResult_zero p.frp.w] at *
    try unfold Fits)
  all_goals first
    | omega
    | (have hhs : hintSlot < p.B ^ 6 := by assumption
       have hbs := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
       exact ((Nat.add_lt_add_left hbs (treeIdx * p.B ^ 6)).trans_le (by
         rw [← Nat.succ_mul]
         exact htree)).trans hmn_fit)
    | exact freeTreeFindInRange_pos_fit (hintSlot := hintSlot) (binSz := binSz) hv.B6_lt
        (by assumption) (by assumption)
    | (have hhs : hintSlot < p.B ^ 6 := by assumption
       have hbs := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
       exact ⟨rfl, binSliceAddr_valid hv htree hbs (by split_ifs <;> omega)⟩)
    | exact ((Nat.div_mul_le_self hintSlot binSz).trans_lt (by assumption)).le
    | (have hhs : hintSlot < p.B ^ 6 := by assumption
       have hbs := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
       split_ifs <;> omega)
    | (rw [freeTreeFindInRange_post_read hv htree (by omega) (by assumption)]
       exact hv.frp_valid)

private theorem findInRange_fin_none {p : FreeTreeParams} {treeIdx binStart binSz len : ℕ}
    {s : Memory.State} (hne0 : binSz ≠ 0) (hlen : len = min binSz (p.B ^ 6 - binStart))
    (hf : (List.range len).find? (fun j =>
      (extractFreeTree p s.mem treeIdx).isFree (binStart + j)) = none) :
    Fin.find? (fun r : Fin (p.B ^ 6) =>
      (extractFreeTree p s.mem treeIdx).isFree r.val &&
        decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))) = none := by
  rw [Fin.find?_eq_none_iff]
  intro r
  by_cases hr : binStart ≤ r.val ∧ r.val < binStart + binSz
  · have hj : r.val - binStart < len := by omega
    have hfn := List.find?_eq_none.mp hf (r.val - binStart) (List.mem_range.mpr hj)
    rw [Nat.add_sub_cancel' hr.1] at hfn
    simp [hne0, hr, hfn]
  · simp [hne0, hr]

private theorem findInRange_fin_some {p : FreeTreeParams} {treeIdx binStart binSz len j : ℕ}
    {s : Memory.State} (hne0 : binSz ≠ 0) (hlen : len = min binSz (p.B ^ 6 - binStart))
    (hf : (List.range len).find? (fun k =>
      (extractFreeTree p s.mem treeIdx).isFree (binStart + k)) = some j)
    (hsum_lt : binStart + j < p.B ^ 6) :
    Fin.find? (fun r : Fin (p.B ^ 6) =>
      (extractFreeTree p s.mem treeIdx).isFree r.val &&
        decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))) =
      some ⟨binStart + j, hsum_lt⟩ := by
  have hj := List.mem_range.mp (List.mem_of_find?_eq_some hf)
  have hfj := List.find?_some hf
  have hj_lt_bin : j < binSz := by omega
  rw [Fin.find?_eq_some_iff]
  refine ⟨by simp [hfj, hne0, hj_lt_bin], fun r hr => ?_⟩
  have hr_lt : r.val < binStart + j := Fin.lt_def.mp hr
  by_cases hrb : binStart ≤ r.val
  · have hsub : r.val - binStart < j := by omega
    obtain ⟨_, ⟨xs, _, hxs_eq, hxs_not⟩⟩ := List.find?_eq_some_iff_append.mp hf
    have hmem := List.mem_range.mpr (hsub.trans hj)
    have hp := List.pairwise_lt_range (n := len)
    rw [hxs_eq, List.pairwise_append] at hp
    rw [hxs_eq, List.mem_append] at hmem
    have hixs : r.val - binStart ∈ xs := by
      rcases hmem with h1 | h2
      · exact h1
      · rcases List.mem_cons.mp h2 with heq | h2'
        · omega
        · exact absurd (List.rel_of_pairwise_cons hp.2.1 h2') (by omega)
    have hnf := hxs_not (r.val - binStart) hixs
    rw [Nat.add_sub_cancel' hrb] at hnf
    have hnf' : (extractFreeTree p s.mem treeIdx).isFree r.val = false := by simpa using hnf
    simp [hne0, hnf']
  · simp [hne0, hrb]

/-- `Memory.FramedTriple` specification for `freeTreeFindInRangeGenProg`: returns the least
free slot in `[binStart, binStart + binSz)` when `0 < binSz ≤ p.frp.b` (or globally when
`binSz = 0`), returning `p.B ^ 6` if none is free, within `42 * p.nodeChunks` charges. -/
private theorem findInRange_slice_find_eq {p : FreeTreeParams}
    {treeIdx binStart binSz frontier : ℕ} (s : Memory.State) (hv : p.Valid frontier)
    (hbs_lt : binStart < p.B ^ 6) (hlen_le : min binSz (p.B ^ 6 - binStart) ≤ p.frp.b) :
    let len := min binSz (p.B ^ 6 - binStart)
    let slice := readBitSlice (p.frp.base + p.offTree)
      (0 + (treeIdx * p.B ^ 6 + binStart) / p.frp.w)
      ((treeIdx * p.B ^ 6 + binStart) % p.frp.w) len p.frp.w s.mem
    (List.range len).find? (fun j => !slice.testBit j) =
      (List.range len).find? (fun j =>
        (extractFreeTree p s.mem treeIdx).isFree (binStart + j)) := by
  have ha := valid_arith hv
  refine list_find?_congr fun j hj => ?_
  have hj_lt := List.mem_range.mp hj
  have hsum_lt : binStart + j < p.B ^ 6 := by
    have : min binSz (p.B ^ 6 - binStart) ≤ p.B ^ 6 - binStart := Nat.min_le_right _ _
    omega
  rw [readBitSlice_chunk_testBit ha.1 (hlen_le.trans ha.2.2.1) hj_lt,
    isFree_extractFreeTree hv.B_pos, decide_eq_true hsum_lt, Bool.true_and, Nat.add_assoc]

private theorem findInRange_nonzero_tail {p : FreeTreeParams}
    {treeIdx binStart binSz frontier : ℕ} {s : Memory.State}
    (hv : p.Valid frontier) (hbz : binSz ≠ 0) (hbs_lt : binStart < p.B ^ 6)
    (hlen_le : min binSz (p.B ^ 6 - binStart) ≤ p.frp.b) :
    let len := min binSz (p.B ^ 6 - binStart)
    let slice := readBitSlice (p.frp.base + p.offTree)
      (0 + (treeIdx * p.B ^ 6 + binStart) / p.frp.w)
      ((treeIdx * p.B ^ 6 + binStart) % p.frp.w) len p.frp.w s.mem
    let fz := firstZeroSliceEntry p.frp.b len slice
    Memory.FramedTriple p.frp.w s
      (if fz < len then pure (binStart + fz) else pure (p.B ^ 6)) 0 ∅ fun res t =>
        t = s ∧
        res = ((Fin.find? fun r : Fin (p.B ^ 6) =>
          (extractFreeTree p s.mem treeIdx).isFree r.val &&
            decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))).map
              Fin.val).getD (p.B ^ 6) := by
  dsimp only
  rw [firstZeroSliceEntry_eq_find?, findInRange_slice_find_eq s hv hbs_lt hlen_le]
  cases hf : (List.range (min binSz (p.B ^ 6 - binStart))).find? (fun j =>
      (extractFreeTree p s.mem treeIdx).isFree (binStart + j)) with
  | none =>
    have hnone := findInRange_fin_none hbz rfl hf
    have hnl : ¬(p.frp.b < min binSz (p.B ^ 6 - binStart)) := not_lt.mpr hlen_le
    simp only [hnl, ↓reduceIte, Option.getD_none]
    refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
    simp only [hbz, false_or] at hnone ⊢
    rw [hnone]
    rfl
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hsum_lt : binStart + j < p.B ^ 6 := by
      have : min binSz (p.B ^ 6 - binStart) ≤ p.B ^ 6 - binStart := Nat.min_le_right _ _
      omega
    simp only [hj, ↓reduceIte, Option.getD_some]
    refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
    have hfin := findInRange_fin_some hbz rfl hf hsum_lt
    simp only [hbz, false_or] at hfin ⊢
    rw [hfin]
    rfl

private theorem findInRange_nonzero_ft {p : FreeTreeParams} {treeIdx hintSlot binSz : ℕ}
    {s : Memory.State} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hbz : binSz ≠ 0) (hbs : binSz ≤ p.frp.b) (hhs : hintSlot < p.B ^ 6) :
    let binStart := (hintSlot / binSz) * binSz
    Memory.FramedTriple p.frp.w s
      (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz))))
      (42 * p.nodeChunks) ∅ fun res t =>
        t = s ∧
        res = ((Fin.find? fun r : Fin (p.B ^ 6) =>
          (extractFreeTree p s.mem treeIdx).isFree r.val &&
            decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))).map
              Fin.val).getD (p.B ^ 6) := by
  intro binStart
  have hbs_lt : binStart < p.B ^ 6 := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
  have hlen_le : min binSz (p.B ^ 6 - binStart) ≤ p.frp.b := (Nat.min_le_left _ _).trans hbs
  let len := min binSz (p.B ^ 6 - binStart)
  let slice := readBitSlice (p.frp.base + p.offTree)
    (0 + (treeIdx * p.B ^ 6 + binStart) / p.frp.w)
    ((treeIdx * p.B ^ 6 + binStart) % p.frp.w) len p.frp.w s.mem
  have hpow := (powLitProg_framedTriple p.frp.w 6 p.B s).mono
    (Q' := fun res t => res = p.B ^ 6 ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hps := (framedTriple_readPageSliceGen ⟨p.frp.base + p.offTree, 0,
    treeIdx * p.B ^ 6 + binStart, len, p.frp.w⟩
    s (binSliceAddr_valid hv htree hbs_lt hlen_le)).mono
    (Q' := fun res t => res = slice ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hfz := (framedTriple_lookupFirstZeroSlice (x := slice) hv.frp_valid hrep hlen_le).mono
    (Q' := fun res t => res = firstZeroSliceEntry p.frp.b len slice ∧ t = s)
    le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hlen_min :
      (if binSz ≤ p.B ^ 6 - (hintSlot / binSz) * binSz
        then binSz else p.B ^ 6 - (hintSlot / binSz) * binSz) = len := by
    dsimp only [len, binStart]
    split_ifs <;> omega
  have hnc : 1 ≤ p.nodeChunks := by
    have := hv.B_pos
    have := hv.B_le_chunks
    rcases Nat.eq_zero_or_pos p.nodeChunks with h0 | hpos
    · simp_all
    · omega
  unfold freeTreeFindInRangeGenProg
  simp only [hbz, ↓reduceIte]
  refine (Memory.FramedTriple.call_eq (c₂ := 42 * p.nodeChunks) hpow
    (Set.empty_subset _) ?_).mono (Nat.zero_add _).le fun _ _ => id
  simp only [hbs, hhs, htree, and_self, ↓reduceIte, hlen_min]
  refine (Memory.FramedTriple.call_eq (c₂ := 2) hps (Set.empty_subset _) ?_).mono
    (by omega) fun _ _ => id
  refine (Memory.FramedTriple.call_eq (c₂ := 0) hfz (Set.empty_subset _) ?_).mono
    le_rfl fun _ _ => id
  simpa only [hbz] using
    findInRange_nonzero_tail (treeIdx := treeIdx) (s := s) hv hbz hbs_lt hlen_le

theorem framedTriple_freeTreeFindInRangeGen {p : FreeTreeParams} {treeIdx hintSlot binSz : ℕ}
    {s : Memory.State} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTree p s.mem treeIdx).Valid)
    (hbin : binSz = 0 ∨ (binSz ≤ p.frp.b ∧ hintSlot < p.B ^ 6)) :
    let binStart := (hintSlot / binSz) * binSz
    Memory.FramedTriple p.frp.w s
      (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz))))
      (42 * p.nodeChunks) ∅ fun res t =>
        t = s ∧
        res = ((Fin.find? fun r : Fin (p.B ^ 6) =>
          (extractFreeTree p s.mem treeIdx).isFree r.val &&
            decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))).map
              Fin.val).getD (p.B ^ 6) := by
  intro binStart
  by_cases hbz : binSz = 0
  · subst hbz
    have hft := framedTriple_freeTreeFindGen hv hrep htree hvalid
    unfold freeTreeFindInRangeGenProg
    simp only [↓reduceIte]
    refine hft.mono le_rfl fun _ _ h => ⟨h.1, ?_⟩
    rw [h.2, freeSlotTree_findFree?_eq_fin_find? hvalid]
    simp
  · obtain rfl | ⟨hbs, hhs⟩ := hbin
    · exact absurd rfl hbz
    · exact findInRange_nonzero_ft hv hrep htree hbz hbs hhs

/-- Pure specification corollary of `framedTriple_freeTreeFindGen`. -/
theorem freeTreeFindGenProg_spec {p : FreeTreeParams} {treeIdx : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTree p s.mem treeIdx).Valid) :
    (Memory.spec p.frp.w).ValidHistory s
        ((Memory.spec p.frp.w).clientHistory s (freeTreeFindGenProg (p, treeIdx))) ∧
      (Memory.spec 0).clientResult s (freeTreeFindGenProg (p, treeIdx)) =
        ((extractFreeTree p s.mem treeIdx).findFree?).getD (p.B ^ 6) ∧
      (Memory.spec 0).clientState s (freeTreeFindGenProg (p, treeIdx)) = s := by
  have h := framedTriple_freeTreeFindGen hv hrep htree hvalid
  refine ⟨h.validHistory, ?_, ?_⟩
  · rw [← clientResult_width p.frp.w]
    exact h.post.2
  · rw [← clientState_width p.frp.w]
    exact h.post.1

/-- Pure specification corollary of `framedTriple_freeTreeFindInRangeGen`. -/
theorem freeTreeFindInRangeGenProg_spec {p : FreeTreeParams} {treeIdx hintSlot binSz : ℕ}
    {s : Memory.State} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTree p s.mem treeIdx).Valid)
    (hbin : binSz = 0 ∨ (binSz ≤ p.frp.b ∧ hintSlot < p.B ^ 6)) :
    let binStart := (hintSlot / binSz) * binSz
    (Memory.spec p.frp.w).ValidHistory s ((Memory.spec p.frp.w).clientHistory s
        (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz))))) ∧
      (Memory.spec 0).clientResult s
        (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz)))) =
        ((Fin.find? fun r : Fin (p.B ^ 6) =>
          (extractFreeTree p s.mem treeIdx).isFree r.val &&
            decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))).map
              Fin.val).getD (p.B ^ 6) ∧
      (Memory.spec 0).clientState s
        (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz)))) = s := by
  have h := framedTriple_freeTreeFindInRangeGen hv hrep htree hvalid hbin
  refine ⟨h.validHistory, ?_, ?_⟩
  · rw [← clientResult_width p.frp.w]
    exact h.post.2
  · rw [← clientState_width p.frp.w]
    exact h.post.1

end Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

end
