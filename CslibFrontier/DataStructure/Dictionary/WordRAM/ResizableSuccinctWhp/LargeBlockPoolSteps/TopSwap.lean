/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps.ActStep
import CslibFrontier.Foundations.Logic.Function.UpdateKernel
import CslibFrontier.Tactic.UpdateSimp

/-!
# Top-Boundary Swap and Cleaning Preservation for `BlockPoolState`

All definitions and theorems in this module are **original**. They prove `CoreValid` and live
logical-coordinate lookup preservation across `BlockPoolState.commitTopSwap`,
`BlockPoolState.topSwapStepOne`, and `BlockPoolState.topCleanOne`.

## Main definitions

* `BlockPoolState.CommitTopSwapFrame`: named frame of preserved fields and
  `Equiv.swap topSwapSrc topSwapDst`-transposed block metadata tables for `commitTopSwap`.
* `BlockPoolState.TopCleanStartSwapSpec`: named startup specification when `topCleanOne` opens a
  new top-boundary swap moving the committed slab at `bFull - 2` to `unresStack findTopSwapIdx`.

## Main results

* `BlockPoolState.CoreValid.commitTopSwap_fields_and_unres`: `commitTopSwap` satisfies
  `CommitTopSwapFrame`.
* `BlockPoolState.CoreValid.topSwapStepOne_spec`: advancing or committing an active top-boundary
  swap satisfies `StepPreserves`.
* `BlockPoolState.CoreValid.topClean_startSwap_spec`: starting a top-boundary swap on a committed
  slab at `bFull - 2` satisfies `TopCleanStartSwapSpec`.
* `BlockPoolState.CoreValid.topCleanOne_spec`: executing one top-boundary cleaning step (assuming
  `actCode b = K → q b < maxSlabs` for every `b < M`) satisfies `StepPreserves`.

## Implementation notes

During an active top-boundary swap (`topSwapAct = 1`), `effBlk` swaps `topSwapSrc` and
`topSwapDst` on all offsets `< topSwapCur`. Each intermediate `topSwapStepOne` tick emits one
physical swap at offset `topSwapCur` and increments `topSwapCur`. On the final tick
(`topSwapCur + 1 = K`), `commitTopSwap` absorbs the full `Equiv.swap topSwapSrc topSwapDst`
transposition into all block metadata tables (`blkTag`, `blkMeta1`, `blkMeta2`, `unresStack`,
`tbPhysBlk`, `slabOf`, `actBlk`) and clears `topSwapAct` to `0`. Packaging the startup step as
`TopCleanStartSwapSpec` eliminates long positional projection chains in downstream metadata
programs.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Finset

namespace BlockPoolState

/-- Named frame of all preserved fields and `Equiv.swap topSwapSrc topSwapDst`-transposed block
metadata tables from `bp` to `bp' = bp.commitTopSwap`. -/
structure CommitTopSwapFrame (bp bp' : BlockPoolState) : Prop where
  /-- Bucket count `M` is preserved. -/
  M : bp'.M = bp.M
  /-- Slab size `K` is preserved. -/
  K : bp'.K = bp.K
  /-- Per-bucket slab capacity `maxSlabs` is preserved. -/
  maxSlabs : bp'.maxSlabs = bp.maxSlabs
  /-- Live slot count `nSide` is preserved. -/
  nSide : bp'.nSide = bp.nSide
  /-- Committed slab count map `q` is preserved. -/
  q : bp'.q = bp.q
  /-- Tail length map `r` is preserved. -/
  r : bp'.r = bp.r
  /-- Tail ring head map `head` is preserved. -/
  head : bp'.head = bp.head
  /-- Active job code map `actCode` is preserved. -/
  actCode : bp'.actCode = bp.actCode
  /-- Tail ring directory `tailRing` is preserved. -/
  tailRing : bp'.tailRing = bp.tailRing
  /-- Unreserved stack length `unresLen` is preserved. -/
  unresLen : bp'.unresLen = bp.unresLen
  /-- Tail-block ID high-water mark `tbHighWater` is preserved. -/
  tbHighWater : bp'.tbHighWater = bp.tbHighWater
  /-- Free tail-block stack pointer `freeTbTop` is preserved. -/
  freeTbTop : bp'.freeTbTop = bp.freeTbTop
  /-- Free tail-block stack `freeTbStack` is preserved. -/
  freeTbStack : bp'.freeTbStack = bp.freeTbStack
  /-- Tail owner bucket map `tailOwnerBkt` is preserved. -/
  tailOwnerBkt : bp'.tailOwnerBkt = bp.tailOwnerBkt
  /-- Tail owner ring slot map `tailOwnerRing` is preserved. -/
  tailOwnerRing : bp'.tailOwnerRing = bp.tailOwnerRing
  /-- Top-boundary swap active flag is cleared to `0`. -/
  topSwapAct : bp'.topSwapAct = 0
  /-- Block tags are permuted by `Equiv.swap topSwapSrc topSwapDst`. -/
  blkTag : ∀ P, bp'.blkTag P = bp.blkTag (Equiv.swap bp.topSwapSrc bp.topSwapDst P)
  /-- First block metadata is permuted by `Equiv.swap topSwapSrc topSwapDst`. -/
  blkMeta1 : ∀ P, bp'.blkMeta1 P = bp.blkMeta1 (Equiv.swap bp.topSwapSrc bp.topSwapDst P)
  /-- Second block metadata is permuted by `Equiv.swap topSwapSrc topSwapDst`. -/
  blkMeta2 : ∀ P, bp'.blkMeta2 P = bp.blkMeta2 (Equiv.swap bp.topSwapSrc bp.topSwapDst P)
  /-- Unreserved stack entries are permuted by `Equiv.swap topSwapSrc topSwapDst`. -/
  unresStack : ∀ i < bp.unresLen,
    bp'.unresStack i = Equiv.swap bp.topSwapSrc bp.topSwapDst (bp.unresStack i)

/-- Startup specification when `topCleanOne` opens a new top-boundary swap moving the committed
slab `bp.bFull - 2` to the unreserved block `bp.unresStack bp.findTopSwapIdx`. -/
structure TopCleanStartSwapSpec (bp : BlockPoolState) : Prop where
  /-- The selected unreserved-stack index lies below `bp.unresLen`. -/
  idx_lt : bp.findTopSwapIdx < bp.unresLen
  /-- The destination block is a full block `< bp.bFull`. -/
  dst_lt : bp.unresStack bp.findTopSwapIdx < bp.bFull
  /-- The destination block stays at least three blocks below `bp.bFull`. -/
  dst_add_three_le : bp.unresStack bp.findTopSwapIdx + 3 ≤ bp.bFull
  /-- The destination block is initially unreserved (`blkTag = 0`). -/
  dst_blkTag : bp.blkTag (bp.unresStack bp.findTopSwapIdx) = 0
  /-- The started swap state satisfies `CoreValid`. -/
  coreValid : (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).CoreValid
  /-- Starting the top-boundary swap preserves every `toPhys` coordinate. -/
  toPhys : ∀ b' loc',
    (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).toPhys b' loc' =
      bp.toPhys b' loc'
  /-- The started swap state activates `topSwapAct = 1`. -/
  topSwapAct :
    (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).topSwapAct = 1
  /-- The started swap state sets `topSwapSrc = bp.bFull - 2`. -/
  topSwapSrc :
    (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).topSwapSrc = bp.bFull - 2
  /-- The started swap state sets `topSwapDst = bp.unresStack bp.findTopSwapIdx`. -/
  topSwapDst :
    (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).topSwapDst =
      bp.unresStack bp.findTopSwapIdx
  /-- The started swap state initializes `topSwapCur = 0`. -/
  topSwapCur :
    (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).topSwapCur = 0
  /-- `topCleanOne` equals one `topSwapStepOne` from the started swap state. -/
  topCleanOne_eq :
    bp.topCleanOne =
      (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).topSwapStepOne

section CommitTopSwap

variable {bp bp' : BlockPoolState}

private theorem CommitTopSwapFrame.bFull (hf : CommitTopSwapFrame bp bp') :
    bp'.bFull = bp.bFull := by
  unfold BlockPoolState.bFull
  rw [hf.nSide, hf.K]

private theorem CommitTopSwapFrame.actCur (hf : CommitTopSwapFrame bp bp') (b : ℕ) :
    bp'.actCur b = bp.actCur b :=
  actCur_of_eq hf.K (congrFun hf.actCode b)

private theorem swap_mem_iff {s : Set ℕ} {S D : ℕ} (hS : S ∈ s) (hD : D ∈ s) (P : ℕ) :
    Equiv.swap S D P ∈ s ↔ P ∈ s :=
  ⟨fun h => Equiv.swap_apply_self S D P ▸ (Equiv.bijOn_swap hS hD).mapsTo h,
    fun h => (Equiv.bijOn_swap hS hD).mapsTo h⟩

private theorem update_inv_swap_single (f key : ℕ → ℕ) (S D : ℕ) {i : ℕ}
    (hkey_D : f (key D) = D) (hinv : key (f i) = i) (hneS : f i ≠ S) :
    Function.update f (key D) S i = Equiv.swap S D (f i) := by
  by_cases hiD : i = key D
  · subst hiD
    rw [Function.update_self, hkey_D]
    exact (Equiv.swap_apply_right S D).symm
  · rw [Function.update_of_ne hiD]
    have hneD : f i ≠ D := fun h => hiD (hinv.symm.trans (by rw [h]))
    exact (Equiv.swap_apply_of_ne_of_ne hneS hneD).symm

private theorem update_inv_swap_double (f key : ℕ → ℕ) (S D : ℕ) {i : ℕ}
    (hkey_D : f (key D) = D) (hkey_S : f (key S) = S) (hinv : key (f i) = i) :
    Function.update (Function.update f (key D) S) (key S) D i = Equiv.swap S D (f i) := by
  by_cases hiS : i = key S
  · subst hiS
    rw [Function.update_self, hkey_S]
    exact (Equiv.swap_apply_left S D).symm
  · update_simp using update_inv_swap_single f key S D hkey_D hinv
      (fun h => hiS (hinv.symm.trans (by rw [h])))

/-- `commitTopSwap` preserves non-swap state fields and permutes `blkTag`, `blkMeta1`, `blkMeta2`,
and `unresStack` by `Equiv.swap topSwapSrc topSwapDst`. -/
theorem CoreValid.commitTopSwap_fields_and_unres (hv : bp.CoreValid) (ha1 : bp.topSwapAct = 1) :
    CommitTopSwapFrame bp bp.commitTopSwap := by
  obtain ⟨_, hS_lt, hD_lt, hD_tag0, _⟩ := hv.topSwap_valid ha1
  set S := bp.topSwapSrc
  set D := bp.topSwapDst
  obtain ⟨_, hposD_eq⟩ := hv.unres_bwd D hD_lt hD_tag0
  -- Each branch of `commitTopSwap` applies the same two-point updates to block metadata.
  have hbt : bp.commitTopSwap.blkTag =
      Function.update (Function.update bp.blkTag D (bp.blkTag S)) S 0 := by
    unfold commitTopSwap
    dsimp only
    split_ifs <;> rfl
  have hm1 : bp.commitTopSwap.blkMeta1 =
      Function.update (Function.update bp.blkMeta1 D (bp.blkMeta1 S)) S (bp.blkMeta1 D) := by
    unfold commitTopSwap
    dsimp only
    split_ifs <;> rfl
  have hm2 : bp.commitTopSwap.blkMeta2 =
      Function.update (Function.update bp.blkMeta2 D (bp.blkMeta2 S)) S (bp.blkMeta2 D) := by
    unfold commitTopSwap
    dsimp only
    split_ifs <;> rfl
  have huS : ∀ i < bp.unresLen,
      bp.commitTopSwap.unresStack i = Equiv.swap S D (bp.unresStack i) := fun i hi => by
    obtain ⟨_, ht0, hm1i⟩ := hv.unres_fwd i hi
    unfold commitTopSwap
    dsimp only
    by_cases hS0 : bp.blkTag S = 0
    · rw [ite_eq_left hS0]
      obtain ⟨_, hposS_eq⟩ := hv.unres_bwd S hS_lt hS0
      exact update_inv_swap_double bp.unresStack bp.blkMeta1 S D hposD_eq hposS_eq hm1i
    · rw [ite_eq_right hS0]
      split_ifs <;> exact update_inv_swap_single bp.unresStack bp.blkMeta1 S D hposD_eq hm1i
        (fun h => hS0 (h ▸ ht0))
  have hbt' : ∀ P, bp.commitTopSwap.blkTag P = bp.blkTag (Equiv.swap S D P) := fun P => by
    rw [hbt, ← hD_tag0]
    exact congrFun (Equiv.comp_swap_eq_update S D bp.blkTag).symm P
  have hm1' : ∀ P, bp.commitTopSwap.blkMeta1 P = bp.blkMeta1 (Equiv.swap S D P) := fun P =>
    hm1 ▸ congrFun (Equiv.comp_swap_eq_update S D bp.blkMeta1).symm P
  have hm2' : ∀ P, bp.commitTopSwap.blkMeta2 P = bp.blkMeta2 (Equiv.swap S D P) := fun P =>
    hm2 ▸ congrFun (Equiv.comp_swap_eq_update S D bp.blkMeta2).symm P
  generalize hcs : bp.commitTopSwap = bp' at hbt' hm1' hm2' huS ⊢
  unfold commitTopSwap at hcs
  dsimp only at hcs
  split_ifs at hcs <;> subst hcs <;>
    exact
      { M := rfl, K := rfl, maxSlabs := rfl, nSide := rfl, q := rfl, r := rfl, head := rfl,
        actCode := rfl, tailRing := rfl, unresLen := rfl, tbHighWater := rfl, freeTbTop := rfl,
        freeTbStack := rfl, tailOwnerBkt := rfl, tailOwnerRing := rfl, topSwapAct := rfl,
        blkTag := hbt', blkMeta1 := hm1', blkMeta2 := hm2', unresStack := huS }

private theorem CoreValid.commitTopSwap_tbPhysBlk (hv : bp.CoreValid) (ha1 : bp.topSwapAct = 1) :
    (∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
      bp.commitTopSwap.tbPhysBlk (bp.blkMeta2 P) = Equiv.swap bp.topSwapSrc bp.topSwapDst P) ∧
    bp.commitTopSwap.TbAllocInv := by
  obtain ⟨_, hS_lt, hD_lt, hD_tag0, _⟩ := hv.topSwap_valid ha1
  set S := bp.topSwapSrc
  set D := bp.topSwapDst
  set τ := Equiv.swap S D
  obtain ⟨_, htbD_eq⟩ := hv.tbAlloc.tb_fwd D hD_lt.le (Or.inl hD_tag0)
  have htb : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
      bp.commitTopSwap.tbPhysBlk (bp.blkMeta2 P) = τ P := fun P hP ht => by
    obtain ⟨_, htb_P⟩ := hv.tbAlloc.tb_fwd P hP ht
    have hinv : bp.blkMeta2 (bp.tbPhysBlk (bp.blkMeta2 P)) = bp.blkMeta2 P :=
      congrArg bp.blkMeta2 htb_P
    unfold commitTopSwap
    dsimp only
    by_cases hS0 : bp.blkTag S = 0
    · rw [ite_eq_left hS0]
      obtain ⟨_, htbS_eq⟩ := hv.tbAlloc.tb_fwd S hS_lt.le (Or.inl hS0)
      exact (update_inv_swap_double bp.tbPhysBlk bp.blkMeta2 S D htbD_eq htbS_eq hinv).trans
        (congrArg τ htb_P)
    · rw [ite_eq_right hS0]
      by_cases hS1 : bp.blkTag S = 1
      · rw [ite_eq_left hS1]
        exact (update_inv_swap_single bp.tbPhysBlk bp.blkMeta2 S D htbD_eq hinv
          (fun h => by
            rw [htb_P] at h
            rw [h, hS1] at ht
            omega)).trans (congrArg τ htb_P)
      · rw [ite_eq_right hS1]
        have hS_lt3 := hv.blkTag_lt S hS_lt
        have hS2 : bp.blkTag S = 2 := by omega
        obtain ⟨_, htbS_eq⟩ := hv.tbAlloc.tb_fwd S hS_lt.le (Or.inr hS2)
        exact (update_inv_swap_double bp.tbPhysBlk bp.blkMeta2 S D htbD_eq htbS_eq hinv).trans
          (congrArg τ htb_P)
  have hf := hv.commitTopSwap_fields_and_unres ha1
  have hBf := hf.bFull
  have hτ_le : ∀ P, τ P ≤ bp.bFull ↔ P ≤ bp.bFull :=
    swap_mem_iff (s := Set.Iic bp.bFull) hS_lt.le hD_lt.le
  exact ⟨htb,
    { freeTb_inj := by
        rw [hf.freeTbTop, hf.freeTbStack]
        exact hv.tbAlloc.freeTb_inj
      tbHighWater_le_max := by
        rw [hf.tbHighWater, hf.M]
        exact hv.tbAlloc.tbHighWater_le_max
      tb_fwd := fun P hP ht => by
        obtain ⟨hm2_lt, _⟩ := hv.tbAlloc.tb_fwd _ ((hτ_le P).mpr (hBf ▸ hP)) (hf.blkTag P ▸ ht)
        refine ⟨?_, ?_⟩
        · rw [hf.blkMeta2, hf.tbHighWater]
          exact hm2_lt
        · rw [hf.blkMeta2, htb _ ((hτ_le P).mpr (hBf ▸ hP)) (hf.blkTag P ▸ ht),
            Equiv.swap_apply_self]
      freeTb_valid := fun i hi => by
        obtain ⟨hfs_lt, hfs_ne⟩ := hv.tbAlloc.freeTb_valid i (hf.freeTbTop ▸ hi)
        refine ⟨?_, fun P hP ht => ?_⟩
        · rw [hf.freeTbStack, hf.tbHighWater]
          exact hfs_lt
        · rw [hf.blkMeta2, hf.freeTbStack]
          exact hfs_ne _ ((hτ_le P).mpr (hBf ▸ hP)) (hf.blkTag P ▸ ht)
      tbHighWater_supply := by
        rw [hf.tbHighWater, hf.freeTbTop, hBf, Finset.card_equiv τ
          (t := (Finset.range (bp.bFull + 1)).filter
            (fun P => bp.blkTag P = 0 ∨ bp.blkTag P = 2))
          fun P => by
            simp only [τ, S, D, mem_filter, mem_range, Nat.lt_succ_iff, hf.blkTag, hτ_le]]
        exact hv.tbAlloc.tbHighWater_supply }⟩

private theorem CoreValid.commitTopSwap_owner_maps (hv : bp.CoreValid) (ha1 : bp.topSwapAct = 1) :
    (∀ b < bp.M, ∀ vp < bp.q b,
      bp.commitTopSwap.slabOf b vp = Equiv.swap bp.topSwapSrc bp.topSwapDst (bp.slabOf b vp)) ∧
    (∀ b < bp.M, bp.actCode b ≠ 0 →
      bp.commitTopSwap.actBlk b = Equiv.swap bp.topSwapSrc bp.topSwapDst (bp.actBlk b)) := by
  obtain ⟨_, hS_lt, _, hD_tag0, _⟩ := hv.topSwap_valid ha1
  set S := bp.topSwapSrc
  set D := bp.topSwapDst
  have hslab_ne : ∀ (hS1 : bp.blkTag S ≠ 1) b, b < bp.M → ∀ vp < bp.q b,
      bp.slabOf b vp = Equiv.swap S D (bp.slabOf b vp) := fun hS1 b hb vp hvp => by
    obtain ⟨_, h1, _, _⟩ := hv.slab_fwd b hb vp hvp
    have hneD : bp.slabOf b vp ≠ D := fun h => by
      rw [h, hD_tag0] at h1
      omega
    exact (Equiv.swap_apply_of_ne_of_ne (fun h => hS1 (by rwa [← h])) hneD).symm
  have hact_ne : ∀ (hS2 : bp.blkTag S ≠ 2) b, b < bp.M → bp.actCode b ≠ 0 →
      bp.actBlk b = Equiv.swap S D (bp.actBlk b) := fun hS2 b hb hne => by
    obtain ⟨_, h1, _⟩ := hv.act_fwd b hb hne
    have hneD : bp.actBlk b ≠ D := fun h => by
      rw [h, hD_tag0] at h1
      omega
    exact (Equiv.swap_apply_of_ne_of_ne (fun h => hS2 (by rwa [← h])) hneD).symm
  unfold commitTopSwap
  dsimp only
  by_cases ht0 : bp.blkTag S = 0
  · rw [ite_eq_left ht0]
    exact ⟨hslab_ne (by omega), hact_ne (by omega)⟩
  · rw [ite_eq_right ht0]
    by_cases ht1 : bp.blkTag S = 1
    -- Source block is a pure slab: update its `(blkMeta1 S, blkMeta2 S)` entry in `slabOf`.
    · rw [ite_eq_left ht1]
      dsimp only
      obtain ⟨_, _, hslS⟩ := hv.slab_bwd S hS_lt ht1
      refine ⟨fun b hb vp hvp => ?_, hact_ne (by omega)⟩
      obtain ⟨_, hs1, hm1, hm2⟩ := hv.slab_fwd b hb vp hvp
      have hneD : bp.slabOf b vp ≠ D := fun h => by
        rw [h, hD_tag0] at hs1
        exact absurd hs1 (by decide)
      by_cases hS : b = bp.blkMeta1 S ∧ vp = bp.blkMeta2 S
      · obtain ⟨rfl, rfl⟩ := hS
        rw [Function.update_self, Function.update_self, hslS]
        exact (Equiv.swap_apply_left S D).symm
      · rw [Function.update_update_apply_of_ne hS]
        have hneS : bp.slabOf b vp ≠ S :=
          fun h => hS ⟨hm1.symm.trans (by rw [h]), hm2.symm.trans (by rw [h])⟩
        exact (Equiv.swap_apply_of_ne_of_ne hneS hneD).symm
    -- Source block is an active block: update its `blkMeta1 S` entry in `actBlk`.
    · rw [ite_eq_right ht1]
      dsimp only
      have hS_lt3 := hv.blkTag_lt S hS_lt
      have ht2 : bp.blkTag S = 2 := by omega
      obtain ⟨_, _, hacS⟩ := hv.act_bwd S hS_lt ht2
      refine ⟨hslab_ne ht1, fun b hb hne => ?_⟩
      obtain ⟨_, ha2, hm1⟩ := hv.act_fwd b hb hne
      have hneD : bp.actBlk b ≠ D := fun h => by
        rw [h, hD_tag0] at ha2
        omega
      simpa only [Equiv.swap_comm] using
        update_inv_swap_single bp.actBlk bp.blkMeta1 D S hacS hm1 hneD

private theorem CoreValid.commitTopSwap_coreValid (hv : bp.CoreValid) (ha1 : bp.topSwapAct = 1) :
    bp.commitTopSwap.CoreValid := by
  obtain ⟨_, hS_lt, hD_lt, _, _⟩ := hv.topSwap_valid ha1
  set τ := Equiv.swap bp.topSwapSrc bp.topSwapDst
  have hτ_inv : ∀ P, τ (τ P) = P := Equiv.swap_apply_self _ _
  have hτ_lt : ∀ P, τ P < bp.bFull ↔ P < bp.bFull :=
    swap_mem_iff (s := Set.Iio bp.bFull) hS_lt hD_lt
  have hτ_le : ∀ P, τ P ≤ bp.bFull ↔ P ≤ bp.bFull :=
    swap_mem_iff (s := Set.Iic bp.bFull) hS_lt.le hD_lt.le
  have hf := hv.commitTopSwap_fields_and_unres ha1
  obtain ⟨htb, htb_inv⟩ := hv.commitTopSwap_tbPhysBlk ha1
  obtain ⟨hsl, hab⟩ := hv.commitTopSwap_owner_maps ha1
  have hBf := hf.bFull
  have hrem : bp.commitTopSwap.rem = bp.rem := by
    unfold rem
    rw [hf.nSide, hf.K]
  have hacur := hf.actCur
  -- Transport every `CoreValid` field along the involution `τ = Equiv.swap topSwapSrc topSwapDst`.
  exact
    { M_pos := hf.M.symm ▸ hv.M_pos
      K_ge := hf.K.symm ▸ hv.K_ge
      tbAlloc := htb_inv
      topSwap_act_le := hf.topSwapAct ▸ Nat.zero_le 1
      topSwap_valid := fun h => absurd (hf.topSwapAct.symm.trans h) (by decide)
      bkt_bounds := fun b hb => by
        rw [hf.q, hf.maxSlabs, hf.r, hf.K, hf.head, hf.actCode, hacur]
        exact hv.bkt_bounds b (hf.M ▸ hb)
      blkTag_lt := fun P hP => hf.blkTag P ▸ hv.blkTag_lt _ ((hτ_lt P).mpr (hBf ▸ hP))
      blkTag_top := by
        rw [hBf, hf.blkTag,
          Equiv.swap_apply_of_ne_of_ne (ne_of_lt hS_lt).symm (ne_of_lt hD_lt).symm]
        exact hv.blkTag_top
      unres_fwd := fun i hi => by
        rw [hf.unresStack i (hf.unresLen ▸ hi), hBf, hf.blkTag, hf.blkMeta1, hτ_lt, hτ_inv]
        exact hv.unres_fwd i (hf.unresLen ▸ hi)
      unres_bwd := fun P hP ht => by
        obtain ⟨a1, a2⟩ := hv.unres_bwd _ ((hτ_lt P).mpr (hBf ▸ hP)) (hf.blkTag P ▸ ht)
        refine ⟨?_, ?_⟩
        · rw [hf.blkMeta1, hf.unresLen]
          exact a1
        · rw [hf.blkMeta1, hf.unresStack _ a1, a2, hτ_inv]
      slab_fwd := fun b hb vp hvp => by
        rw [hsl b (hf.M ▸ hb) vp (hf.q ▸ hvp), hBf, hf.blkTag, hf.blkMeta1, hf.blkMeta2,
          hτ_lt, hτ_inv]
        exact hv.slab_fwd b (hf.M ▸ hb) vp (hf.q ▸ hvp)
      slab_bwd := fun P hP ht => by
        obtain ⟨a1, a2, a3⟩ := hv.slab_bwd _ ((hτ_lt P).mpr (hBf ▸ hP)) (hf.blkTag P ▸ ht)
        refine ⟨?_, ?_, ?_⟩
        · rw [hf.M, hf.blkMeta1]
          exact a1
        · rw [hf.blkMeta1, hf.blkMeta2, hf.q]
          exact a2
        · rw [hf.blkMeta1, hf.blkMeta2, hsl _ a1 _ a2, a3, hτ_inv]
      act_fwd := fun b hb hne => by
        rw [hab b (hf.M ▸ hb) (hf.actCode ▸ hne), hBf, hf.blkTag, hf.blkMeta1, hτ_lt, hτ_inv]
        exact hv.act_fwd b (hf.M ▸ hb) (hf.actCode ▸ hne)
      act_bwd := fun P hP ht => by
        obtain ⟨a1, a2, a3⟩ := hv.act_bwd _ ((hτ_lt P).mpr (hBf ▸ hP)) (hf.blkTag P ▸ ht)
        refine ⟨?_, ?_, ?_⟩
        · rw [hf.M, hf.blkMeta1]
          exact a1
        · rw [hf.blkMeta1, hf.actCode]
          exact a2
        · rw [hf.blkMeta1, hab _ a1 a2, a3, hτ_inv]
      tail_fwd := fun b hb k hge hlt => by
        obtain ⟨ht_lt, hP_le, hm2_eq, hkind, hob_eq, hor_eq⟩ :=
          hv.tail_fwd b (hf.M ▸ hb) k (hacur b ▸ hge) (hf.r ▸ hlt)
        have hP02 : bp.blkTag (bp.tbPhysBlk
            (bp.tailRing b ((bp.head b + k) % (6 * bp.K)) / bp.K)) = 0 ∨
            bp.blkTag (bp.tbPhysBlk
            (bp.tailRing b ((bp.head b + k) % (6 * bp.K)) / bp.K)) = 2 :=
          hkind.imp And.left fun ⟨_, ht2, _⟩ => ht2
        have htb_t : bp.commitTopSwap.tbPhysBlk
            (bp.tailRing b ((bp.head b + k) % (6 * bp.K)) / bp.K) =
            τ (bp.tbPhysBlk (bp.tailRing b ((bp.head b + k) % (6 * bp.K)) / bp.K)) := by
          have h := htb _ hP_le hP02
          rwa [hm2_eq] at h
        dsimp only
        rw [hf.M, hf.K, hBf, hrem, hf.head, hf.tailRing, hf.tailOwnerBkt, hf.tailOwnerRing,
          htb_t, hτ_le, hf.blkTag, hf.blkMeta1, hf.blkMeta2, hτ_inv, hτ_lt, hacur]
        exact ⟨ht_lt, hP_le, hm2_eq, hkind, hob_eq, hor_eq⟩
      tail_bwd := fun P hP off hoff hdom hor' => by
        rw [hBf, hrem] at hdom
        rw [hf.blkTag, hf.blkMeta1, hacur] at hor'
        dsimp only
        rw [hf.M, hf.K, hf.r, hf.head, hf.tailRing, hf.tailOwnerBkt, hf.tailOwnerRing,
          hf.blkMeta2, hacur]
        exact hv.tail_bwd _ ((hτ_le P).mpr (hBf ▸ hP)) off (hf.K ▸ hoff) (by rwa [hτ_lt]) hor' }

private theorem CoreValid.commitTopSwap_toPhys (hv : bp.CoreValid) (ha1 : bp.topSwapAct = 1) :
    bp.commitTopSwap.nSide = bp.nSide ∧
    (∀ b', bp.commitTopSwap.bktCount b' = bp.bktCount b') ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b',
      bp.commitTopSwap.toPhys b' loc' =
        ({ bp with topSwapCur := bp.K } : BlockPoolState).toPhys b' loc') := by
  have hf := hv.commitTopSwap_fields_and_unres ha1
  obtain ⟨htb, _⟩ := hv.commitTopSwap_tbPhysBlk ha1
  obtain ⟨hsl, hab⟩ := hv.commitTopSwap_owner_maps ha1
  have hK_pos := hv.K_pos
  have hacur := hf.actCur
  have hacur_f : ∀ b, ({ bp with topSwapCur := bp.K } : BlockPoolState).actCur b = bp.actCur b :=
    fun _ => rfl
  have heff' : ∀ P o, bp.commitTopSwap.effBlk P o = P := fun P o => by
    unfold effBlk
    rw [hf.topSwapAct]
    simp
  have heff_f : ∀ P o, o < bp.K → ({ bp with topSwapCur := bp.K } : BlockPoolState).effBlk P o =
      Equiv.swap bp.topSwapSrc bp.topSwapDst P := fun P o ho => by
    unfold effBlk
    simp [ha1, ho]
  have hbc' : ∀ b', bp.commitTopSwap.bktCount b' = bp.bktCount b' := fun _ => by
    unfold bktCount
    rw [hf.q, hf.K, hf.r]
  refine ⟨hf.nSide, hbc', fun b' hb' loc' hloc' => ?_⟩
  unfold toPhys
  dsimp only
  rw [hf.q, hf.K, hacur, hacur_f, hf.head, hf.tailRing]
  by_cases h1 : loc' < bp.q b' * bp.K
  · rw [ite_eq_left h1, ite_eq_left h1, heff', heff_f _ _ (Nat.mod_lt loc' hK_pos),
      hsl b' hb' (loc' / bp.K) ((Nat.div_lt_iff_lt_mul hK_pos).mpr h1)]
  · rw [ite_eq_right h1, ite_eq_right h1]
    set k := loc' - bp.q b' * bp.K
    by_cases h2 : k < bp.actCur b'
    · obtain ⟨_, _, _, hc_le, _⟩ := hv.bkt_bounds b' hb'
      have hkK : k < bp.K := h2.trans_le (actCur_le_K hc_le)
      rw [ite_eq_left h2, ite_eq_left h2, heff', heff_f _ _ hkK,
        hab b' hb' (actCode_ne_zero_of_lt_actCur h2)]
    · rw [ite_eq_right h2, ite_eq_right h2]
      have hk_lt_r : k < bp.r b' := by
        unfold bktCount at hloc'
        omega
      obtain ⟨_, hP_le, hm2_eq, hkind, _, _⟩ := hv.tail_fwd b' hb' k (Nat.le_of_not_lt h2) hk_lt_r
      set t := bp.tailRing b' ((bp.head b' + k) % (6 * bp.K))
      have hP02 : bp.blkTag (bp.tbPhysBlk (t / bp.K)) = 0 ∨
          bp.blkTag (bp.tbPhysBlk (t / bp.K)) = 2 :=
        hkind.imp And.left fun ⟨_, ht2, _⟩ => ht2
      have htb_t : bp.commitTopSwap.tbPhysBlk (t / bp.K) =
          Equiv.swap bp.topSwapSrc bp.topSwapDst (bp.tbPhysBlk (t / bp.K)) := by
        have h := htb (bp.tbPhysBlk (t / bp.K)) hP_le hP02
        rwa [hm2_eq] at h
      unfold physOfTail
      dsimp only
      rw [hf.K, heff', heff_f _ _ (Nat.mod_lt t hK_pos), htb_t]

end CommitTopSwap

section TopSwapAndClean

variable {bp : BlockPoolState}

private theorem CoreValid.topSwap_mid_toPhys (hv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) {α : Type*} (arr : ℕ → α)
    {b' loc' : ℕ} (hb' : b' < bp.M) :
    PhysSwap.apply ⟨bp.topSwapSrc * bp.K + bp.topSwapCur, bp.topSwapDst * bp.K + bp.topSwapCur⟩
      arr (({ bp with topSwapCur := bp.topSwapCur + 1 } : BlockPoolState).toPhys b' loc') =
      arr (bp.toPhys b' loc') := by
  have hK := hv.K_pos
  obtain ⟨hcur_lt, _, _, _, _⟩ := hv.topSwap_valid ha1
  set S := bp.topSwapSrc
  set D := bp.topSwapDst
  set cur := bp.topSwapCur
  set bp' : BlockPoolState := { bp with topSwapCur := cur + 1 }
  set sw : PhysSwap := ⟨S * bp.K + cur, D * bp.K + cur⟩
  have hstep : ∀ P off, off < bp.K →
      sw.apply arr (bp'.effBlk P off * bp.K + off) = arr (bp.effBlk P off * bp.K + off) :=
    fun P off hoff =>
      PhysSwap.apply_effBlock_slot bp.effBlk bp'.effBlk arr hoff hcur_lt
        (by
          unfold effBlk
          simp only [cur, lt_self_iff_false, and_false, ↓reduceIte])
        (by
          unfold effBlk
          simp only [bp', ha1, S, D, Nat.lt_succ_self, and_self, ↓reduceIte, Equiv.swap_apply_def])
        (fun ho => by
          have hiff : off < cur + 1 ↔ off < cur := by omega
          unfold effBlk
          simp only [bp', cur, hiff])
  have hq' : bp'.q = bp.q := rfl
  have hK' : bp'.K = bp.K := rfl
  have hsl' : bp'.slabOf = bp.slabOf := rfl
  have hab' : bp'.actBlk = bp.actBlk := rfl
  have hhd' : bp'.head = bp.head := rfl
  have htr' : bp'.tailRing = bp.tailRing := rfl
  have hac' : bp'.actCur b' = bp.actCur b' := rfl
  change sw.apply arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')
  unfold toPhys
  dsimp only
  rw [hq', hK', hsl', hab', hhd', htr', hac']
  by_cases h1 : loc' < bp.q b' * bp.K
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact hstep _ _ (Nat.mod_lt loc' hK)
  · rw [ite_eq_right h1, ite_eq_right h1]
    set k := loc' - bp.q b' * bp.K
    by_cases h2 : k < bp.actCur b'
    · obtain ⟨_, _, _, hc_le, _⟩ := hv.bkt_bounds b' hb'
      rw [ite_eq_left h2, ite_eq_left h2]
      exact hstep _ _ (h2.trans_le (actCur_le_K hc_le))
    · rw [ite_eq_right h2, ite_eq_right h2]
      unfold physOfTail
      exact hstep _ _ (Nat.mod_lt _ hK)

/-- `topSwapStepOne` preserves `CoreValid`, `nSide`, `bktCount`, swap index bounds `< nSide`, and
every live `(b', loc')` lookup across `applySwaps osw.toList`. -/
theorem CoreValid.topSwapStepOne_spec.{u} (hv : bp.CoreValid) :
    StepPreserves.{u} bp bp.topSwapStepOne.1 bp.topSwapStepOne.2 := by
  have hn := bp.nSide_eq
  unfold topSwapStepOne
  by_cases ha0 : bp.topSwapAct = 0
  · rw [ite_eq_left ha0]
    exact .refl hv
  · rw [ite_eq_right ha0]
    have hact_le := hv.topSwap_act_le
    have ha1 : bp.topSwapAct = 1 := by omega
    obtain ⟨hcur_lt, hS_lt, hD_lt, hD_tag0, hSD⟩ := hv.topSwap_valid ha1
    have hpS : bp.topSwapSrc * bp.K + bp.topSwapCur < bp.nSide :=
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hS_lt hcur_lt).trans_le (by omega)
    have hpD : bp.topSwapDst * bp.K + bp.topSwapCur < bp.nSide :=
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hD_lt hcur_lt).trans_le (by omega)
    by_cases hmid : bp.topSwapCur + 1 < bp.K
    -- Mid-swap tick: increment `topSwapCur` and emit the physical swap at `topSwapCur`.
    · rw [ite_eq_left hmid]
      dsimp only
      exact
        { coreValid :=
            { hv with
              tbAlloc := { hv.tbAlloc with }
              topSwap_valid := fun _ => ⟨hmid, hS_lt, hD_lt, hD_tag0, hSD⟩ }
          nSide := rfl
          bktCount := fun _ => rfl
          swap_lt := fun sw h => by
            injection h with he
            rw [← he]
            exact ⟨hpS, hpD⟩
          toPhys_applySwaps := fun arr b' loc' hb' _ => by
            simp only [Option.toList_some, applySwaps_cons, applySwaps_nil]
            exact hv.topSwap_mid_toPhys ha1 arr hb' }
    -- Final swap tick (`topSwapCur + 1 = K`): commit the block transposition into metadata tables.
    · rw [ite_eq_right hmid]
      dsimp only
      obtain ⟨hn', hbc', htp_c⟩ := hv.commitTopSwap_toPhys ha1
      have hcur_eq : ({ bp with topSwapCur := bp.K } : BlockPoolState) =
          { bp with topSwapCur := bp.topSwapCur + 1 } := by
        congr 1
        omega
      exact
        { coreValid := hv.commitTopSwap_coreValid ha1
          nSide := hn'
          bktCount := hbc'
          swap_lt := fun sw h => by
            injection h with he
            rw [← he]
            exact ⟨hpS, hpD⟩
          toPhys_applySwaps := fun arr b' loc' hb' hloc' => by
            simp only [Option.toList_some, applySwaps_cons, applySwaps_nil]
            rw [htp_c b' hb' loc' hloc', hcur_eq]
            exact hv.topSwap_mid_toPhys ha1 arr hb' }

/-- Shared top-clean startup step: when `2 ≤ bFull`, `topSwapAct ≠ 1`, `blkTag (bFull - 2)` is
neither `0` nor `2` (a committed slab), and `3 ≤ unresLen`, `findTopSwapIdx` selects an unreserved
block `D` with `D + 3 ≤ bFull`, `startTopSwap (bFull - 2) D` satisfies `CoreValid` and preserves
`toPhys`, and `topCleanOne` equals `(startTopSwap (bFull - 2) D).topSwapStepOne`. -/
theorem CoreValid.topClean_startSwap_spec (hv : bp.CoreValid)
    (hge2 : 2 ≤ bp.bFull) (ha1 : bp.topSwapAct ≠ 1) (ht0 : bp.blkTag (bp.bFull - 2) ≠ 0)
    (ht2 : bp.blkTag (bp.bFull - 2) ≠ 2) (h3 : 3 ≤ bp.unresLen) :
    TopCleanStartSwapSpec bp := by
  obtain ⟨_, hidx_lt, hD_add3⟩ := hv.findTopSwapIdx_spec h3
  obtain ⟨hD_lt, hD_tag0, _⟩ := hv.unres_fwd bp.findTopSwapIdx hidx_lt
  obtain ⟨hv_s, htp_s⟩ :=
    hv.startTopSwap_coreValid (S := bp.bFull - 2) ha1 (by omega) hD_lt hD_tag0 (by omega)
  exact
    { idx_lt := hidx_lt
      dst_lt := hD_lt
      dst_add_three_le := hD_add3
      dst_blkTag := hD_tag0
      coreValid := hv_s
      toPhys := htp_s
      topSwapAct := rfl
      topSwapSrc := rfl
      topSwapDst := rfl
      topSwapCur := rfl
      topCleanOne_eq := by
        unfold topCleanOne
        rw [ite_eq_right (not_lt.mpr hge2)]
        dsimp only
        rw [ite_eq_right ha1, ite_eq_right ht0, ite_eq_right ht2, ite_eq_left h3] }

/-- `topCleanOne` preserves `CoreValid`, `nSide`, `bktCount`, swap index bounds `< nSide`, and every
live `(b', loc')` lookup across `applySwaps osw.toList`. -/
theorem CoreValid.topCleanOne_spec.{u} (hv : bp.CoreValid)
    (hprom_q : ∀ b < bp.M, bp.actCode b = bp.K → bp.q b < bp.maxSlabs) :
    StepPreserves.{u} bp bp.topCleanOne.1 bp.topCleanOne.2 := by
  by_cases hlt2 : bp.bFull < 2
  · unfold topCleanOne
    rw [ite_eq_left hlt2]
    exact .refl hv
  · set P := bp.bFull - 2
    by_cases ha1 : bp.topSwapAct = 1
    -- Active top-swap branch: advance the swap when it touches `P` or `P` is still non-unreserved.
    · unfold topCleanOne
      rw [ite_eq_right hlt2]
      dsimp only
      rw [ite_eq_left ha1]
      split_ifs
      · exact hv.topSwapStepOne_spec
      · exact .refl hv
    · by_cases ht0 : bp.blkTag P = 0
      · unfold topCleanOne
        rw [ite_eq_right hlt2]
        dsimp only
        rw [ite_eq_right ha1, ite_eq_left ht0]
        exact .refl hv
      · by_cases ht2 : bp.blkTag P = 2
        -- Active promotion/demotion on `P`: step its owning bucket via `actStepOne`.
        · unfold topCleanOne
          rw [ite_eq_right hlt2]
          dsimp only
          rw [ite_eq_right ha1, ite_eq_right ht0, ite_eq_left ht2]
          obtain ⟨hb_m, _, _⟩ := hv.act_bwd P (by omega) ht2
          exact hv.actStepOne_spec hb_m (hprom_q _ hb_m)
        · by_cases h3 : 3 ≤ bp.unresLen
          -- Committed slab at `P` with sufficient unreserved blocks: start and step a top swap.
          · have hs := hv.topClean_startSwap_spec (by omega) ha1 ht0 ht2 h3
            rw [hs.topCleanOne_eq]
            have hspec := hs.coreValid.topSwapStepOne_spec.{u}
            exact
              { coreValid := hspec.coreValid
                nSide := hspec.nSide
                bktCount := hspec.bktCount
                swap_lt := hspec.swap_lt
                toPhys_applySwaps := fun arr b' loc' hb' hloc' =>
                  (hspec.toPhys_applySwaps arr b' loc' hb' hloc').trans
                    (congrArg arr (hs.toPhys b' loc')) }
          · unfold topCleanOne
            rw [ite_eq_right hlt2]
            dsimp only
            rw [ite_eq_right ha1, ite_eq_right ht0, ite_eq_right ht2, ite_eq_right h3]
            exact .refl hv

end TopSwapAndClean

end BlockPoolState

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
