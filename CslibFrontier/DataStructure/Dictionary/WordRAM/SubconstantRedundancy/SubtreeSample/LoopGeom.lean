/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import Mathlib.Tactic.Ring

/-!
# Subtree Indexing Geometry and Canonical Layout Disjointness (`SubtreeSample.LoopGeom`)

Pure arithmetic characterization of `TreeSchedule.InSubtree` intervals, primary/alternate seed
slice offsets (`altSeedBaseOffOf`, `seedLevelBaseOff`, `seedNodeBitOff`, `extractAllSeeds`), and
canonical workspace layout disjointness/bit-width bounds toward `#5349` ([LiLiangYuZhou2024],
Section 5.5, Algorithm 4).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.subtreeCount`,
  `subtreeBase`: contiguous level-`j` node count and base index for a level-`ℓ₀` subtree.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.altSeedBaseOffOf`,
  `seedLevelBaseOff`, `seedNodeBitOff`, `extractAllSeeds`: destination seed bit offsets (`useAlt`
  parameterized across primary and alternate seed regions) and full-assignment extractor.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.inSubtree_iff_range`:
  arithmetic characterization of `P.InSubtree ℓ₀ u₀ j v` as the contiguous node interval
  `[subtreeBase P ℓ₀ u₀.val j, subtreeBase P ℓ₀ u₀.val j + subtreeCount P ℓ₀ j)`.
* `seedNodeBitOff_bounds`, `seedNodeBitOff_disjoint`, `seedRegion_le_waitRegion`,
  `workRadixArr_le_forest`, `forestBitOff_lt_layoutTotalBits`: region containment and pairwise
  disjointness across the unified bitstream layout.
* `canonical_idBits_le_descFieldBits`, `canonical_workMax_lt_two_pow_ptrBits`,
  `canonical_descFieldBits_bounds`, `canonical_ptrBits_bounds`: canonical parameter and bit-width
  bounds across `ValidRegime`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Finset

/-! ## Section 1: `InSubtree` Arithmetic & Seed Slice Offsets -/

/-- Number of level-`j` nodes in any level-`ℓ₀` subtree (`ℓ₀ ≤ j`). -/
@[expose] def subtreeCount (P : TreeSchedule) (ℓ₀ j : ℕ) : ℕ :=
  2 ^ (P.cumBranchBits j - P.cumBranchBits ℓ₀)

/-- First level-`j` node index belonging to the subtree rooted at `(ℓ₀, u₀)`. -/
@[expose] def subtreeBase (P : TreeSchedule) (ℓ₀ u₀ j : ℕ) : ℕ :=
  u₀ * subtreeCount P ℓ₀ j

/-- Starting bit offset of level `ℓ`'s alternate (global-rehash) hash-seed slice. -/
@[expose] def altSeedBaseOffOf (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  altSeedRegionOffOf P + ∑ j ∈ Finset.range ℓ, levelSeedSliceBits P j

/-- Destination bit offset for the level-`j` seed slice (`useAlt = 0` primary, `≠ 0` alt). -/
@[expose] def seedLevelBaseOff (P : TreeSchedule) (useAlt j : ℕ) : ℕ :=
  if useAlt = 0 then seedBaseOffOf P j else altSeedBaseOffOf P j

/-- Destination bit offset for node `(j, u)`'s hash seed (`1 ≤ j ≤ depth`). -/
@[expose] def seedNodeBitOff (P : TreeSchedule) (useAlt j u : ℕ) : ℕ :=
  seedLevelBaseOff P useAlt j + u * P.nodeHashSeedBits j

/-- Extract a full `P.SeedAssignment` from the primary (`useAlt = 0`) or alternate (`useAlt ≠ 0`)
seed region of memory `mem` at `streamBase`. -/
@[expose] noncomputable def extractAllSeeds (P : TreeSchedule)
    (useAlt streamBase n_clmul w : ℕ) (mem : ℕ → ℕ) : P.SeedAssignment where
  seed ℓ _ u :=
    extractNodeSeed P ℓ streamBase (seedNodeBitOff P useAlt ℓ u.val) n_clmul w mem

/-- Alternate-region slice offset expressed relative to `altSeedRegionOffOf` and `seedBaseOffOf`. -/
theorem seedLevelBaseOff_alt_eq (P : TreeSchedule) (j : ℕ) :
    altSeedBaseOffOf P j = altSeedRegionOffOf P + (seedBaseOffOf P j - seedBaseOffOf P 0) := by
  dsimp only [altSeedBaseOffOf, seedBaseOffOf]
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.add_sub_cancel_left]

/-- Node count at level `j` equals `2 ^ P.cumBranchBits j`. -/
theorem numNodes_eq_two_pow_cumBranchBits (P : TreeSchedule) (j : ℕ) :
    P.numNodes j = 2 ^ P.cumBranchBits j :=
  rfl

/-- Arithmetic product-to-index value formula for `P.childNodeEquiv ℓ (p, b)`. -/
theorem childNodeEquiv_val (P : TreeSchedule) (ℓ : ℕ) (p : Fin (P.numNodes ℓ))
    (b : Fin (2 ^ P.branchBits ℓ)) :
    (P.childNodeEquiv ℓ (p, b)).val = p.val * 2 ^ P.branchBits ℓ + b.val :=
  (P.val_childNodeEquiv ℓ p b).trans (by rw [Nat.shiftLeft_eq])

/-- Value formula for `P.parentNode ℓ v` as floor division by `2 ^ P.branchBits ℓ`. -/
theorem parentNode_val (P : TreeSchedule) (ℓ : ℕ) (v : Fin (P.numNodes (ℓ + 1))) :
    (P.parentNode ℓ v).val = v.val / 2 ^ P.branchBits ℓ := by
  have heq := congrArg Fin.val (P.childNodeEquiv_parent_branch ℓ v)
  rw [childNodeEquiv_val] at heq
  have hlt := (P.childBranch ℓ v).isLt
  have hpos : 0 < 2 ^ P.branchBits ℓ := Nat.two_pow_pos _
  rw [← heq, Nat.mul_comm _ (2 ^ P.branchBits ℓ), Nat.mul_add_div hpos,
    Nat.div_eq_of_lt hlt, add_zero]

/-- A node's own subtree has size `1`. -/
theorem subtreeCount_refl (P : TreeSchedule) (ℓ₀ : ℕ) : subtreeCount P ℓ₀ ℓ₀ = 1 := by
  simp only [subtreeCount, Nat.sub_self, pow_zero]

private theorem subtreeCount_succ (P : TreeSchedule) {ℓ₀ j : ℕ} (h : ℓ₀ ≤ j) :
    subtreeCount P ℓ₀ (j + 1) = subtreeCount P ℓ₀ j * 2 ^ P.branchBits j := by
  have hcb : P.cumBranchBits ℓ₀ ≤ P.cumBranchBits j := cumBranchBits_mono P h
  change 2 ^ (P.cumBranchBits j + P.branchBits j - P.cumBranchBits ℓ₀) =
    2 ^ (P.cumBranchBits j - P.cumBranchBits ℓ₀) * 2 ^ P.branchBits j
  rw [← Nat.pow_add]
  congr 1
  omega

/-- Subtree node counts are always positive. -/
theorem subtreeCount_pos (P : TreeSchedule) (ℓ₀ j : ℕ) : 0 < subtreeCount P ℓ₀ j :=
  Nat.two_pow_pos _

/-- The level-`j` interval `[subtreeBase, subtreeBase + subtreeCount)` fits in `P.numNodes j`. -/
theorem subtreeBase_add_count_le (P : TreeSchedule) {ℓ₀ j : ℕ} (h : ℓ₀ ≤ j)
    (u₀ : Fin (P.numNodes ℓ₀)) :
    subtreeBase P ℓ₀ u₀.val j + subtreeCount P ℓ₀ j ≤ P.numNodes j := by
  have hcb := cumBranchBits_mono P h
  have hu : u₀.val + 1 ≤ 2 ^ P.cumBranchBits ℓ₀ := by
    have hlt : u₀.val < P.numNodes ℓ₀ := u₀.isLt
    change u₀.val < 2 ^ P.cumBranchBits ℓ₀ at hlt
    omega
  rw [numNodes_eq_two_pow_cumBranchBits P j]
  dsimp only [subtreeBase, subtreeCount]
  calc u₀.val * 2 ^ (P.cumBranchBits j - P.cumBranchBits ℓ₀) +
        2 ^ (P.cumBranchBits j - P.cumBranchBits ℓ₀)
      = (u₀.val + 1) * 2 ^ (P.cumBranchBits j - P.cumBranchBits ℓ₀) := by ring
    _ ≤ 2 ^ P.cumBranchBits ℓ₀ * 2 ^ (P.cumBranchBits j - P.cumBranchBits ℓ₀) :=
        Nat.mul_le_mul_right _ hu
    _ = 2 ^ P.cumBranchBits j := by rw [← Nat.pow_add, Nat.add_sub_of_le hcb]

/-- Value formula for `P.ancestorAt h v` as floor division by `subtreeCount P ℓ₀ j`. -/
theorem ancestorAt_val (P : TreeSchedule) :
    ∀ {ℓ₀ j : ℕ} (h : ℓ₀ ≤ j) (v : Fin (P.numNodes j)),
      (P.ancestorAt h v).val = v.val / subtreeCount P ℓ₀ j
  | ℓ₀, 0, h, v => by
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [P.ancestorAt_refl, subtreeCount_refl, Nat.div_one]
  | ℓ₀, j + 1, h, v => by
    by_cases heq : ℓ₀ = j + 1
    · subst heq
      rw [P.ancestorAt_refl, subtreeCount_refl, Nat.div_one]
    · have hle : ℓ₀ ≤ j := by omega
      rw [P.ancestorAt_succ hle, ancestorAt_val P hle (P.parentNode j v),
        parentNode_val, subtreeCount_succ P hle, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- Arithmetic characterization of `P.InSubtree ℓ₀ u₀ j v` as the contiguous node-index range
`[subtreeBase P ℓ₀ u₀.val j, subtreeBase P ℓ₀ u₀.val j + subtreeCount P ℓ₀ j)`. -/
theorem inSubtree_iff_range (P : TreeSchedule) {ℓ₀ j : ℕ} (u₀ : Fin (P.numNodes ℓ₀))
    (v : Fin (P.numNodes j)) :
    P.InSubtree ℓ₀ u₀ j v ↔
      ℓ₀ ≤ j ∧
      subtreeBase P ℓ₀ u₀.val j ≤ v.val ∧
      v.val < subtreeBase P ℓ₀ u₀.val j + subtreeCount P ℓ₀ j := by
  dsimp only [TreeSchedule.InSubtree, subtreeBase]
  constructor
  · rintro ⟨h, hanc⟩
    have hq := congrArg Fin.val hanc
    rw [ancestorAt_val P h v] at hq
    have hcpos := subtreeCount_pos P ℓ₀ j
    have hmul : subtreeCount P ℓ₀ j * (v.val / subtreeCount P ℓ₀ j) +
        v.val % subtreeCount P ℓ₀ j = v.val := Nat.div_add_mod v.val (subtreeCount P ℓ₀ j)
    have hmod := Nat.mod_lt v.val hcpos
    rw [hq, Nat.mul_comm] at hmul
    exact ⟨h, by omega, by omega⟩
  · rintro ⟨h, hlo, hhi⟩
    refine ⟨h, Fin.ext ?_⟩
    rw [ancestorAt_val P h v]
    have hcpos := subtreeCount_pos P ℓ₀ j
    have h1 : u₀.val ≤ v.val / subtreeCount P ℓ₀ j :=
      (Nat.le_div_iff_mul_le hcpos).mpr hlo
    have h2 : v.val / subtreeCount P ℓ₀ j < u₀.val + 1 :=
      Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]
        exact hhi)
    omega

/-- Total floor capacity across a subtree (`subtreeCount P ℓ₀ j * P.nFloor j`) is bounded by
`P.nFloor ℓ₀`. -/
theorem subtreeCount_mul_nFloor_le (P : TreeSchedule) {ℓ₀ j : ℕ}
    (hℓ₀ : ℓ₀ ≤ j) (hjd : j ≤ P.depth) :
    subtreeCount P ℓ₀ j * P.nFloor j ≤ P.nFloor ℓ₀ := by
  induction j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hℓ₀
    rw [subtreeCount_refl, one_mul]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hℓ₀ with rfl | hlt
    · rw [subtreeCount_refl, one_mul]
    · have hm : ℓ₀ ≤ m := by omega
      rw [subtreeCount_succ P hm, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (P.nFloor_step_le m hjd)).trans
        (ih hm (Nat.le_of_succ_le hjd))

/-! ## Section 2: Seed & Workspace Region Containment and Disjointness -/

/-- Cumulative seed-slice bit bounds in both primary and alternate seed regions. -/
theorem sum_levelSeedSliceBits_lt_base (P : TreeSchedule) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) :
    seedBaseOffOf P ℓ + levelSeedSliceBits P ℓ ≤ altSeedRegionOffOf P ∧
    altSeedBaseOffOf P ℓ + levelSeedSliceBits P ℓ ≤ waitRegionOffOf P := by
  have hsum_le : ∑ j ∈ Finset.range ℓ, levelSeedSliceBits P j + levelSeedSliceBits P ℓ ≤
      ∑ j ∈ Finset.range (P.depth + 1), levelSeedSliceBits P j := by
    rw [← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  dsimp only [seedBaseOffOf, altSeedBaseOffOf, altSeedRegionOffOf, waitRegionOffOf]
  exact ⟨by omega, by omega⟩

/-- Bit-range containment for each level-`ℓ` node seed (`1 ≤ ℓ ≤ depth`) within its primary or
alternate seed region. -/
theorem seedNodeBitOff_bounds (P : TreeSchedule) (useAlt : ℕ) {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ P.depth) (u : ℕ) (hu : u < P.numNodes ℓ) :
    (if useAlt = 0 then seedRegionOffOf P else altSeedRegionOffOf P) ≤
      seedNodeBitOff P useAlt ℓ u ∧
    seedNodeBitOff P useAlt ℓ u + P.nodeHashSeedBits ℓ ≤
      (if useAlt = 0 then altSeedRegionOffOf P else waitRegionOffOf P) := by
  have hslice : levelSeedSliceBits P ℓ = P.numNodes ℓ * P.nodeHashSeedBits ℓ := by
    dsimp only [levelSeedSliceBits]
    rw [ite_eq_right (by omega), ite_eq_left hℓ]
  have hum : (u + 1) * P.nodeHashSeedBits ℓ ≤ P.numNodes ℓ * P.nodeHashSeedBits ℓ :=
    Nat.mul_le_mul_right _ hu
  rw [Nat.add_mul, Nat.one_mul] at hum
  have ⟨hA, hB⟩ := sum_levelSeedSliceBits_lt_base P hℓ
  rw [hslice] at hA hB
  by_cases ha : useAlt = 0
  · dsimp only [seedNodeBitOff, seedLevelBaseOff, seedBaseOffOf] at *
    simp only [ha, ↓reduceIte]
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), by omega⟩
  · dsimp only [seedNodeBitOff, seedLevelBaseOff, altSeedBaseOffOf] at *
    simp only [ha, ↓reduceIte]
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), by omega⟩

/-- Pairwise disjointness of node hash-seed bit intervals for distinct `(ℓ, u)` pairs at
`1 ≤ ℓ ≤ depth`. -/
theorem seedNodeBitOff_disjoint (P : TreeSchedule) (useAlt : ℕ)
    {ℓ₁ ℓ₂ : ℕ} (h1₁ : 1 ≤ ℓ₁) (hℓ₁ : ℓ₁ ≤ P.depth) (h1₂ : 1 ≤ ℓ₂) (hℓ₂ : ℓ₂ ≤ P.depth)
    {u₁ u₂ : ℕ} (hu₁ : u₁ < P.numNodes ℓ₁) (hu₂ : u₂ < P.numNodes ℓ₂)
    (hne : (ℓ₁, u₁) ≠ (ℓ₂, u₂)) :
    seedNodeBitOff P useAlt ℓ₁ u₁ + P.nodeHashSeedBits ℓ₁ ≤ seedNodeBitOff P useAlt ℓ₂ u₂ ∨
    seedNodeBitOff P useAlt ℓ₂ u₂ + P.nodeHashSeedBits ℓ₂ ≤ seedNodeBitOff P useAlt ℓ₁ u₁ := by
  have hmono : ∀ {a b : ℕ}, a < b → b ≤ P.depth → 1 ≤ a → ∀ (ua : ℕ), ua < P.numNodes a →
      ∀ (ub : ℕ), seedNodeBitOff P useAlt a ua + P.nodeHashSeedBits a ≤
        seedNodeBitOff P useAlt b ub := by
    intro a b hab hb ha1 ua hua ub
    have hsl : levelSeedSliceBits P a = P.numNodes a * P.nodeHashSeedBits a := by
      dsimp only [levelSeedSliceBits]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hsum : ∑ j ∈ Finset.range a, levelSeedSliceBits P j + levelSeedSliceBits P a ≤
        ∑ j ∈ Finset.range b, levelSeedSliceBits P j := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
    have hm : ua * P.nodeHashSeedBits a + P.nodeHashSeedBits a ≤
        P.numNodes a * P.nodeHashSeedBits a := by
      rw [← Nat.add_one_mul]
      exact Nat.mul_le_mul_right _ hua
    dsimp only [seedNodeBitOff, seedLevelBaseOff]
    split_ifs <;> dsimp only [seedBaseOffOf, altSeedBaseOffOf] <;> omega
  rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
  · exact Or.inl (hmono hlt hℓ₂ h1₁ u₁ hu₁ u₂)
  · have hne_u : u₁ ≠ u₂ := fun h => hne (by rw [h])
    dsimp only [seedNodeBitOff]
    rcases lt_or_gt_of_ne hne_u with h | h
    · left
      have hm : (u₁ + 1) * P.nodeHashSeedBits ℓ₁ ≤ u₂ * P.nodeHashSeedBits ℓ₁ :=
        Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    · right
      have hm : (u₂ + 1) * P.nodeHashSeedBits ℓ₁ ≤ u₁ * P.nodeHashSeedBits ℓ₁ :=
        Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
  · exact Or.inr (hmono hgt hℓ₁ h1₂ u₂ hu₂ u₁)

/-- Monotonicity chain across descriptor, seed, alternate seed, waiting-list, and workspace
bitstream regions. -/
theorem seedRegion_le_waitRegion (P : TreeSchedule) :
    descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ seedRegionOffOf P ∧
    seedRegionOffOf P ≤ altSeedRegionOffOf P ∧
    altSeedRegionOffOf P ≤ waitRegionOffOf P ∧
    waitRegionOffOf P ≤ workRadixArrOffOf P := by
  dsimp only [seedRegionOffOf, altSeedRegionOffOf, waitRegionOffOf, dfsTabOffOf, dfsScratchOffOf,
    workRadixArrOffOf, workPathOffOf, workTmpHdrOffOf, leafSpillHdrBaseOffOf,
    leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf]
  omega

/-- Exact adjacency and monotonicity chain across workspace scratch sub-regions up to
`forestBitOffOf P`. -/
theorem workRadixArr_le_forest (P : TreeSchedule) :
    workRadixArrOffOf P ≤ workRadixTmpOffOf P ∧
    workRadixTmpOffOf P ≤ workRadixCntOffOf P ∧
    workRadixCntOffOf P + 2 ^ maxRadBitsOf P * ptrBitsOf P = workSubtreeItemsOffOf P ∧
    workSubtreeItemsOffOf P + workMaxSubtreeItems P * (6 * descFieldBits P + 1) =
      workBucketCntOffOf P ∧
    workBucketCntOffOf P + workBucketCntLenOf P * ptrBitsOf P = workRootPrefOffOf P ∧
    workRootPrefOffOf P ≤ forestBitOffOf P := by
  dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
    workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
    workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf]
  omega

/-- `forestBitOffOf` sits strictly below `layoutTotalBits h`. -/
theorem forestBitOff_lt_layoutTotalBits {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    forestBitOffOf (canonicalSchedule h) < layoutTotalBits h := by
  dsimp only [layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf]
  omega

/-! ## Section 3: Canonical `TreeSchedule` Parameter & Bit-Width Bounds -/

/-- `idBits` is antitone along `1 ≤ i ≤ j ≤ depth` on `canonicalSchedule h`. -/
theorem canonical_idBits_antitone {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).idBits j ≤ (canonicalSchedule h).idBits i :=
  Ops.idBits_anti_of_le (canonicalSchedule h) hi hij hj

/-- Per-level ID universe `2 * 2 ^ idBits ℓ < U` and width fit `idBits ℓ ≤ descFieldBits`
for all `1 ≤ ℓ ≤ depth`. -/
theorem canonical_idBits_le_descFieldBits {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    2 * 2 ^ (canonicalSchedule h).idBits ℓ < U ∧
    (canonicalSchedule h).idBits ℓ ≤ descFieldBits (canonicalSchedule h) := by
  let P := canonicalSchedule h
  have h2u : 2 * 2 ^ P.idBits ℓ < U := Ops.two_mul_two_pow_idBits_lt_univ h h1 hℓ
  have huniv : P.univ = U := canonicalSchedule_univ h
  have hU_pow : U ≤ 2 ^ descFieldBits P := by
    dsimp only [descFieldBits]
    rw [huniv]
    exact Nat.le_pow_clog Nat.one_lt_two U
  have hpow : 2 ^ P.idBits ℓ ≤ 2 ^ descFieldBits P := by omega
  exact ⟨h2u, (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hpow⟩

/-- Per-edge quotient remainder width `remBits ℓ ≤ descFieldBits` for `1 ≤ ℓ < depth`. -/
theorem canonical_remBits_le_descFieldBits {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ < (canonicalSchedule h).depth) :
    (canonicalSchedule h).remBits ℓ ≤ descFieldBits (canonicalSchedule h) := by
  have hst := (canonicalSchedule h).idBits_step_le ℓ h1 hℓ
  have hd : (canonicalSchedule h).idBits ℓ ≤ descFieldBits (canonicalSchedule h) :=
    (canonical_idBits_le_descFieldBits h h1 hℓ.le).2
  dsimp only [TreeSchedule.remBits]
  omega

/-- Every level `ℓ ≤ P.depth` has `P.numNodes ℓ ≤ P.cap`. -/
theorem canonical_numNodes_le_cap (P : TreeSchedule) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) :
    P.numNodes ℓ ≤ P.cap := by
  have hnf_pos : 1 ≤ P.nFloor ℓ := P.nFloor_pos ℓ hℓ
  have hprod : ∀ m ≤ P.depth, P.numNodes m * P.nFloor m ≤ P.cap := by
    intro m hm
    induction m with
    | zero => rw [P.numNodes_zero, one_mul, P.nFloor_zero]
    | succ k ih =>
      rw [P.numNodes_succ, TreeSchedule.branchFactor, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (P.nFloor_step_le k hm)).trans (ih (Nat.le_of_succ_le hm))
  exact (Nat.le_mul_of_pos_right _ hnf_pos).trans (hprod ℓ hℓ)

/-- `nFloor` is antitone along `i ≤ j ≤ P.depth`. -/
theorem canonical_nFloor_antitone (P : TreeSchedule) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ P.depth) : P.nFloor j ≤ P.nFloor i := by
  have hpos : 1 ≤ subtreeCount P i j := subtreeCount_pos P i j
  calc P.nFloor j ≤ subtreeCount P i j * P.nFloor j := Nat.le_mul_of_pos_left _ hpos
    _ ≤ P.nFloor i := subtreeCount_mul_nFloor_le P hij hj

/-- Concentration slack bound `P.nHigh ℓ ≤ 2 * P.nFloor ℓ` for all `ℓ ≤ P.depth`. -/
theorem canonical_nHigh_le_two_mul_nFloor (P : TreeSchedule) {ℓ : ℕ}
    (hcr : P.ConcentrationReady) (hℓ : ℓ ≤ P.depth) :
    P.nHigh ℓ ≤ 2 * P.nFloor ℓ := by
  by_cases h0 : ℓ = 0
  · subst h0
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_left rfl, P.nFloor_zero]
    omega
  · have hdl : 2 * P.delta ℓ ≤ P.nFloor ℓ := hcr.two_mul_delta_le_nFloor ℓ (by omega) hℓ
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_right h0]
    omega

/-- `workMaxSubtreeItems` fits strictly inside `ptrBitsOf`-bit pointers across `ValidRegime`. -/
theorem canonical_workMax_lt_two_pow_ptrBits {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    workMaxSubtreeItems (canonicalSchedule h) < 2 ^ ptrBitsOf (canonicalSchedule h) := by
  let P := canonicalSchedule h
  have hcr := canonicalSchedule_concentrationReady h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hd1 : 2 * P.delta 1 ≤ P.nFloor 1 := hcr.two_mul_delta_le_nFloor 1 le_rfl h1d
  have hnh1 : P.nHigh 1 = P.nFloor 1 + P.delta 1 := by
    dsimp only [TreeSchedule.nHigh]
    exact ite_eq_right one_ne_zero
  have hwm : workMaxSubtreeItems P ≤ 4 * P.nFloor 1 := by
    dsimp only [workMaxSubtreeItems]
    omega
  set r := redundancyRatio n R
  set k := treeDepth U r
  have hkd : P.depth = k := canonicalSchedule_depth h
  have h1k : 1 ≤ k := hkd ▸ h1d
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have hnf1_hi : P.nFloor 1 ≤ 2 * (Nat.log 2 U) ^ 9 := by
    have hnf_eq : P.nFloor 1 = nFloor n U r k 1 := canonicalSchedule_nFloor_eq h 1
    have hhi := (targetSize_le_nFloor_and_lt (hT_pos 1 h1k) (hT_le 1 h1k)).2
    have hts : targetSize n U r k 1 = (Nat.log 2 U) ^ 9 := by
      have he := targetSize_eq_levelScale_pow (n := n) (U := U) (r := r) (k := k) (ℓ := 1) le_rfl
      dsimp only [levelScale] at he
      have h1lt : 1 < k := hkd ▸ P.two_le_depth
      rw [ite_eq_left h1lt] at he
      simpa only [show Nat.iterLog 1 U = Nat.log 2 U from rfl] using he
    rw [hnf_eq, ← hts]
    exact hhi.le
  have h18 := h.two_pow_eighteen_mul_log_univ_pow_le
  have hcap : P.cap = n := canonicalSchedule_cap h
  have hwm_cap : workMaxSubtreeItems P ≤ P.cap := by
    rw [hcap]
    have h1 : workMaxSubtreeItems P ≤ 8 * (Nat.log 2 U) ^ 9 := by omega
    have h2 : 8 * (Nat.log 2 U) ^ 9 ≤ 2 ^ 18 * (Nat.log 2 U) ^ 9 :=
      Nat.mul_le_mul_right _ (by decide)
    exact h1.trans (h2.trans h18)
  have hpow : P.cap + 2 ≤ 2 ^ ptrBitsOf P := by
    dsimp only [ptrBitsOf]
    exact Nat.le_pow_clog Nat.one_lt_two _
  exact lt_of_le_of_lt hwm_cap (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hpow)

/-- Level-`ℓ` upper threshold `nHigh ℓ` (`1 ≤ ℓ ≤ depth`) is bounded by `workMaxSubtreeItems`. -/
theorem canonical_nHigh_le_workMax {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).nHigh ℓ ≤ workMaxSubtreeItems (canonicalSchedule h) := by
  let P := canonicalSchedule h
  change P.nHigh ℓ ≤ workMaxSubtreeItems P
  have hℓ' : ℓ ≤ P.depth := hℓ
  have hcr := canonicalSchedule_concentrationReady h
  rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
  · dsimp only [workMaxSubtreeItems]
    omega
  · have hnh := canonical_nHigh_le_two_mul_nFloor P hcr hℓ'
    have hnf2 : 2 * P.nFloor ℓ ≤ P.nFloor 1 := by
      have hbb : 1 ≤ P.branchBits 1 := P.branchBits_pos 1 (by omega : 1 < P.depth)
      have hcb_ge : P.cumBranchBits 2 ≤ P.cumBranchBits ℓ := cumBranchBits_mono P (by omega)
      have hcb2 : P.cumBranchBits 2 = P.cumBranchBits 1 + P.branchBits 1 := rfl
      have hpos : 2 ≤ subtreeCount P 1 ℓ := by
        dsimp only [subtreeCount]
        exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
      calc 2 * P.nFloor ℓ ≤ subtreeCount P 1 ℓ * P.nFloor ℓ := Nat.mul_le_mul_right _ hpos
        _ ≤ P.nFloor 1 := subtreeCount_mul_nFloor_le P h1 hℓ'
    have hnh1 : P.nHigh 1 = P.nFloor 1 + P.delta 1 := by
      dsimp only [TreeSchedule.nHigh]
      exact ite_eq_right one_ne_zero
    have hwm_def : workMaxSubtreeItems P = P.nHigh 1 + 2 * P.delta 1 := rfl
    omega

/-- Branch factor `2 ^ branchBits ℓ` (`1 ≤ ℓ < depth`) fits inside `workBucketCntLenOf`. -/
theorem canonical_branchFactor_le_workBucketCntLen {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ < (canonicalSchedule h).depth) :
    2 ^ (canonicalSchedule h).branchBits ℓ ≤ workBucketCntLenOf (canonicalSchedule h) := by
  let P := canonicalSchedule h
  have hstep := P.nFloor_step_le ℓ hℓ
  have hnf1 : 1 ≤ P.nFloor (ℓ + 1) := P.nFloor_pos (ℓ + 1) hℓ
  have hle_nf : 2 ^ P.branchBits ℓ ≤ P.nFloor ℓ :=
    (Nat.le_mul_of_pos_right _ hnf1).trans hstep
  have hle_1 : P.nFloor ℓ ≤ P.nFloor 1 := canonical_nFloor_antitone P h1 hℓ.le
  have hnh1 : P.nHigh 1 = P.nFloor 1 + P.delta 1 := by
    dsimp only [TreeSchedule.nHigh]
    exact ite_eq_right one_ne_zero
  have hwm_def : workMaxSubtreeItems P = P.nHigh 1 + 2 * P.delta 1 := rfl
  calc 2 ^ P.branchBits ℓ ≤ P.nFloor 1 := hle_nf.trans hle_1
    _ ≤ workMaxSubtreeItems P := by omega
    _ ≤ workBucketCntLenOf P := le_max_right _ _

/-- `1 ≤ descFieldBits P ≤ w` whenever `Fits w U`. -/
theorem canonical_descFieldBits_bounds {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hfitU : Fits w U) :
    1 ≤ descFieldBits (canonicalSchedule h) ∧ descFieldBits (canonicalSchedule h) ≤ w := by
  have hU1 : 1 < U := by
    have := h.two_le_n
    have := h.two_mul_n_le_univ
    omega
  have huniv : (canonicalSchedule h).univ = U := canonicalSchedule_univ h
  dsimp only [descFieldBits]
  rw [huniv]
  exact ⟨(Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by simpa only [pow_one] using hU1),
    Nat.clog_le_of_le_pow (le_of_lt hfitU)⟩

/-- `1 ≤ ptrBitsOf P ≤ w` whenever `Fits w U`. -/
theorem canonical_ptrBits_bounds {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hfitU : Fits w U) :
    1 ≤ ptrBitsOf (canonicalSchedule h) ∧ ptrBitsOf (canonicalSchedule h) ≤ w := by
  have hU := h.two_mul_n_le_univ
  have hn := h.two_le_n
  have hcap : (canonicalSchedule h).cap = n := canonicalSchedule_cap h
  dsimp only [ptrBitsOf]
  rw [hcap]
  refine ⟨(Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega),
    Nat.clog_le_of_le_pow (by
      dsimp only [Fits] at hfitU
      omega)⟩

/-! ## Section 4: Non-Vacuity Witness -/

private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      Fits w U ∧
      1 ≤ descFieldBits P ∧ descFieldBits P ≤ w ∧
      1 ≤ ptrBitsOf P ∧ ptrBitsOf P ≤ w ∧
      forestBitOffOf P < layoutTotalBits h ∧
      workMaxSubtreeItems P < 2 ^ ptrBitsOf P ∧
      P.InSubtree 1 ⟨0, P.numNodes_pos 1⟩ 1 ⟨0, P.numNodes_pos 1⟩ := by
  let L := thresholdLogN 1 1
  let w := 2 * L + 1
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 :=
    (Nat.pow_mul 2 L 2).symm.trans
      ((congrArg (2 ^ ·) (Nat.mul_comm L 2)).trans (pow_one (2 ^ (2 * L))).symm)
  have h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L,
      le_rfl, by
        rw [Nat.log_pow Nat.one_lt_two L]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩
  have hfitU : Fits w (2 ^ (2 * L)) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, h, hfitU,
    (canonical_descFieldBits_bounds h hfitU).1, (canonical_descFieldBits_bounds h hfitU).2,
    (canonical_ptrBits_bounds h hfitU).1, (canonical_ptrBits_bounds h hfitU).2,
    forestBitOff_lt_layoutTotalBits h, canonical_workMax_lt_two_pow_ptrBits h,
    (inSubtree_iff_range (canonicalSchedule h) ⟨0, _⟩ ⟨0, _⟩).mpr ?_⟩
  exact ⟨le_rfl,
    by
      dsimp only [subtreeBase]
      omega,
    by
      dsimp only [subtreeBase]
      exact Nat.add_pos_right _ (subtreeCount_pos _ _ _)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
