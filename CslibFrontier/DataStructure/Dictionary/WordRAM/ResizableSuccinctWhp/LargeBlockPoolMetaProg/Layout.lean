/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolOps
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.GlueVector
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Memory Layout, Representation, and Packed Primitives for `BlockPoolState`

Defines the six-region packed Word-RAM memory layout `BlockPoolLayout`, its 14-field validity
invariant `BlockPoolLayout.Valid`, the representation relation `BlockPoolRep`, caller-slot
preservation predicate `BktMetaOtherFrame`, and shared `FramedTriple` / `RealizesBounded` packed
array access primitives used by `LargeBlockPoolMetaProg` submodules.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Six-region Word-RAM memory layout for `BlockPoolState`. -/
structure BlockPoolLayout where
  M : ℕ
  K : ℕ
  maxSlabs : ℕ
  maxBlks : ℕ
  bktStride : ℕ
  ptrBits : ℕ
  w : ℕ
  hdrBase : ℕ
  bktMetaBase : ℕ
  slabOfBase : ℕ
  tailRingBase : ℕ
  blkBase : ℕ
  tailOwnerBase : ℕ
  deriving DecidableEq

word_enc_structure encBlockPoolLayout : BlockPoolLayout where
  M : wordWords, K : wordWords, maxSlabs : wordWords, maxBlks : wordWords,
  bktStride : wordWords, ptrBits : wordWords, w : wordWords, hdrBase : wordWords,
  bktMetaBase : wordWords, slabOfBase : wordWords, tailRingBase : wordWords,
  blkBase : wordWords, tailOwnerBase : wordWords

instance : WordEncoding BlockPoolLayout := ⟨13, encBlockPoolLayout⟩

namespace BlockPoolLayout

section Helpers

variable (L : BlockPoolLayout)

/-- Packed entry capacity of the shared tail-ring and tail-block allocator array. -/
abbrev tailRingCap : ℕ := 6 * L.M * L.K + 16 * L.M

/-- Exclusive end word address of a packed `N`-entry region at `b`. -/
abbrev endOf (b N : ℕ) : ℕ := b + packedWords N L.ptrBits L.w

/-- Word-address interval `[b, L.endOf b N)` of a packed `N`-entry region. -/
abbrev reg (b N : ℕ) : Set ℕ := Set.Ico b (L.endOf b N)

/-- Eight-word header region `[hdrBase, hdrBase + 8)`. -/
abbrev hdrReg : Set ℕ := Set.Ico L.hdrBase (L.hdrBase + 8)

/-- Packed per-bucket metadata region of stride `bktStride` across `M` buckets. -/
abbrev bktMetaReg : Set ℕ := L.reg L.bktMetaBase (L.bktStride * L.M)

/-- Packed per-bucket slab directory region of capacity `M * maxSlabs`. -/
abbrev slabOfReg : Set ℕ := L.reg L.slabOfBase (L.M * L.maxSlabs)

/-- Packed tail-ring and interleaved tail-block stack/map region. -/
abbrev tailRingReg : Set ℕ := L.reg L.tailRingBase L.tailRingCap

/-- Packed physical-block table and unreserved-block stack region. -/
abbrev blkReg : Set ℕ := L.reg L.blkBase (4 * L.maxBlks)

/-- Packed reverse tail-owner `(tailOwnerBkt, tailOwnerRing)` region. -/
abbrev tailOwnerReg : Set ℕ := L.reg L.tailOwnerBase (16 * L.M * L.K)

/-- Union of all six word regions occupied by `BlockPoolLayout`. -/
@[expose] def footprint : Set ℕ :=
  L.hdrReg ∪ L.bktMetaReg ∪ L.slabOfReg ∪ L.tailRingReg ∪ L.blkReg ∪ L.tailOwnerReg

/-- Every word address in `L.footprint` lies strictly below `fr`. -/
@[expose] def inFrontier (fr : ℕ) : Prop := ∀ a ∈ L.footprint, a < fr

/-- Read entry `idx` from `bktMetaReg`. -/
@[expose] def rdBktMeta (m : ℕ → ℕ) (idx : ℕ) : ℕ :=
  readPacked L.bktMetaBase L.ptrBits L.w m idx

/-- Read `slabOf b vp` from `slabOfReg`. -/
@[expose] def rdSlabOf (m : ℕ → ℕ) (b vp : ℕ) : ℕ :=
  readPacked L.slabOfBase L.ptrBits L.w m (b * L.maxSlabs + vp)

/-- Read `tailRing b rk` from `tailRingReg`. -/
@[expose] def rdTailRing (m : ℕ → ℕ) (b rk : ℕ) : ℕ :=
  readPacked L.tailRingBase L.ptrBits L.w m (b * (6 * L.K) + rk)

/-- Read `freeTbStack i` from `tailRingReg`. -/
@[expose] def rdFreeTbStack (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  readPacked L.tailRingBase L.ptrBits L.w m (6 * L.M * L.K + 2 * i)

/-- Read `tbPhysBlk tb` from `tailRingReg`. -/
@[expose] def rdTbPhysBlk (m : ℕ → ℕ) (tb : ℕ) : ℕ :=
  readPacked L.tailRingBase L.ptrBits L.w m (6 * L.M * L.K + 2 * tb + 1)

/-- Read `blkTag P` from `blkReg`. -/
@[expose] def rdBlkTag (m : ℕ → ℕ) (P : ℕ) : ℕ :=
  readPacked L.blkBase L.ptrBits L.w m (4 * P)

/-- Read `blkMeta1 P` from `blkReg`. -/
@[expose] def rdBlkMeta1 (m : ℕ → ℕ) (P : ℕ) : ℕ :=
  readPacked L.blkBase L.ptrBits L.w m (4 * P + 1)

/-- Read `blkMeta2 P` from `blkReg`. -/
@[expose] def rdBlkMeta2 (m : ℕ → ℕ) (P : ℕ) : ℕ :=
  readPacked L.blkBase L.ptrBits L.w m (4 * P + 2)

/-- Read `unresStack i` from `blkReg`. -/
@[expose] def rdUnresStack (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  readPacked L.blkBase L.ptrBits L.w m (4 * i + 3)

/-- Read `tailOwnerBkt t` from `tailOwnerReg`. -/
@[expose] def rdTailOwnerBkt (m : ℕ → ℕ) (t : ℕ) : ℕ :=
  readPacked L.tailOwnerBase L.ptrBits L.w m (2 * t)

/-- Read `tailOwnerRing t` from `tailOwnerReg`. -/
@[expose] def rdTailOwnerRing (m : ℕ → ℕ) (t : ℕ) : ℕ :=
  readPacked L.tailOwnerBase L.ptrBits L.w m (2 * t + 1)

/-- Well-formedness and disjointness invariant for `BlockPoolLayout` at machine width `wM`. -/
structure Valid (wM : ℕ) : Prop where
  hwEq : wM = L.w
  hptrBits : L.ptrBits ≤ wM
  hM : 1 ≤ L.M
  hK : 64 ≤ L.K
  hmaxBlksPos : 1 ≤ L.maxBlks
  hbktStride : 5 ≤ L.bktStride
  hmaxSlabsCap : L.maxSlabs < 2 ^ L.ptrBits
  hmaxBlksCap : L.maxBlks ≤ 2 ^ L.ptrBits
  htailCap : 8 * L.M * L.K ≤ 2 ^ L.ptrBits
  hfitBktMeta : Fits wM (L.bktStride * L.M)
  hfitSlabOf : Fits wM (L.M * L.maxSlabs)
  hfitBlk : Fits wM (4 * L.maxBlks)
  hdisj : List.Pairwise Disjoint
    [L.hdrReg, L.bktMetaReg, L.slabOfReg, L.tailRingReg, L.blkReg, L.tailOwnerReg]
  hfitRegs : Fits wM (L.hdrBase + 8) ∧
    Fits wM (L.endOf L.bktMetaBase (L.bktStride * L.M)) ∧
    Fits wM (L.endOf L.slabOfBase (L.M * L.maxSlabs)) ∧
    Fits wM (L.endOf L.tailRingBase L.tailRingCap) ∧
    Fits wM (L.endOf L.blkBase (4 * L.maxBlks)) ∧
    Fits wM (L.endOf L.tailOwnerBase (16 * L.M * L.K))

/-- Frame on caller-owned slots `5 ≤ s < bktStride` of `bktMetaReg`. -/
@[expose] def BktMetaOtherFrame (m₁ m₂ : ℕ → ℕ) : Prop :=
  ∀ b < L.M, ∀ s, 5 ≤ s → s < L.bktStride →
    L.rdBktMeta m₂ (L.bktStride * b + s) = L.rdBktMeta m₁ (L.bktStride * b + s)

end Helpers

end BlockPoolLayout

/-- Representation relation `BlockPoolRep L bp m` connecting concrete word memory `m` to
`bp : BlockPoolState`. -/
structure BlockPoolRep (L : BlockPoolLayout) (bp : BlockPoolState) (m : ℕ → ℕ) : Prop where
  M_eq : bp.M = L.M
  K_eq : bp.K = L.K
  maxSlabs_eq : bp.maxSlabs = L.maxSlabs
  nSide_lt : bp.nSide < L.maxBlks * L.K
  nSide_fits : Fits L.w bp.nSide
  hdr_nSide : m (L.hdrBase + 0) = bp.nSide
  hdr_unresLen : m (L.hdrBase + 1) = bp.unresLen
  hdr_tbHighWater : m (L.hdrBase + 2) = bp.tbHighWater
  hdr_freeTbTop : m (L.hdrBase + 3) = bp.freeTbTop
  hdr_topSwapAct : m (L.hdrBase + 4) = bp.topSwapAct
  hdr_topSwapSrc : m (L.hdrBase + 5) = bp.topSwapSrc
  hdr_topSwapDst : m (L.hdrBase + 6) = bp.topSwapDst
  hdr_topSwapCur : m (L.hdrBase + 7) = bp.topSwapCur
  bkt_q : ∀ b < L.M, L.rdBktMeta m (L.bktStride * b + 0) = bp.q b
  bkt_r : ∀ b < L.M, L.rdBktMeta m (L.bktStride * b + 1) = bp.r b
  bkt_head : ∀ b < L.M, L.rdBktMeta m (L.bktStride * b + 2) = bp.head b
  bkt_actCode : ∀ b < L.M, L.rdBktMeta m (L.bktStride * b + 3) = bp.actCode b
  bkt_actBlk : ∀ b < L.M, bp.actCode b ≠ 0 →
    L.rdBktMeta m (L.bktStride * b + 4) = bp.actBlk b
  bkt_slabOf : ∀ b < L.M, ∀ vp < bp.q b, L.rdSlabOf m b vp = bp.slabOf b vp
  bkt_tailRing : ∀ b < L.M, ∀ k, bp.actCur b ≤ k → k < bp.r b →
    L.rdTailRing m b ((bp.head b + k) % (6 * L.K)) = bp.tailRing b ((bp.head b + k) % (6 * L.K))
  blkTag : ∀ P ≤ bp.bFull, L.rdBlkTag m P = bp.blkTag P
  blkMeta1 : ∀ P < bp.bFull, L.rdBlkMeta1 m P = bp.blkMeta1 P
  blkMeta2 : ∀ P ≤ bp.bFull, L.rdBlkMeta2 m P = bp.blkMeta2 P
  unresStack : ∀ i < bp.unresLen, L.rdUnresStack m i = bp.unresStack i
  freeTbStack : ∀ i < bp.freeTbTop, L.rdFreeTbStack m i = bp.freeTbStack i
  tbPhysBlk : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
    L.rdTbPhysBlk m (bp.blkMeta2 P) = bp.tbPhysBlk (bp.blkMeta2 P)
  tailOwnerBkt : ∀ t, bp.LiveTail t → L.rdTailOwnerBkt m t = bp.tailOwnerBkt t
  tailOwnerRing : ∀ t, bp.LiveTail t → L.rdTailOwnerRing m t = bp.tailOwnerRing t

/-- Encode `Option PhysSwap` into the unboxed 3-word tuple `(tag, (p₁, p₂))`. -/
@[expose] def encOptSwap : Option PhysSwap → ℕ × (ℕ × ℕ)
  | none => (0, (0, 0))
  | some sw => (1, (sw.p₁, sw.p₂))

namespace BlockPoolLayout

private theorem Valid.nine_le_ptrBits {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    9 ≤ L.ptrBits := by
  have hlo : 2 ^ 9 ≤ 8 * L.M * L.K :=
    (by decide : 2 ^ 9 = 8 * 1 * 64) ▸
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 hval.hM) hval.hK
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans hval.htailCap)

private theorem mul_le_w_mul_packedWords (N k w : ℕ) (hw : 0 < w) :
    N * k ≤ w * packedWords N k w := by
  unfold packedWords
  rw [Nat.mul_add]
  have hmod := Nat.mod_lt (N * k + w - 1) hw
  have hdiv := Nat.div_add_mod (N * k + w - 1) w
  omega

private theorem packedWords_sum_le_of_disj {wM b₁ N₁ b₂ N₂ ptrBits w : ℕ}
    (hdisj : Disjoint (Set.Ico b₁ (b₁ + packedWords N₁ ptrBits w))
      (Set.Ico b₂ (b₂ + packedWords N₂ ptrBits w)))
    (hf₁ : Fits wM (b₁ + packedWords N₁ ptrBits w))
    (hf₂ : Fits wM (b₂ + packedWords N₂ ptrBits w)) :
    packedWords N₁ ptrBits w + packedWords N₂ ptrBits w ≤ 2 ^ wM := by
  let S₁ := Finset.Ico b₁ (b₁ + packedWords N₁ ptrBits w)
  let S₂ := Finset.Ico b₂ (b₂ + packedWords N₂ ptrBits w)
  have hfd : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun a ha₁ ha₂ =>
    Set.disjoint_left.mp hdisj (Finset.mem_Ico.mp ha₁) (Finset.mem_Ico.mp ha₂)
  have hsub : S₁ ∪ S₂ ⊆ Finset.Ico 0 (2 ^ wM) := fun a ha => by
    rcases Finset.mem_union.mp ha with ha₁ | ha₂
    · exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp ha₁).2.trans_le hf₁.le⟩
    · exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp ha₂).2.trans_le hf₂.le⟩
  have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico 0 (2 ^ wM))
  rw [Finset.card_union_of_disjoint hfd, Nat.card_Ico, Nat.card_Ico, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left, Nat.sub_zero] at hcard
  exact hcard

/-- Under `L.Valid wM`, `16 * L.M * L.K` fits in a `wM`-bit word. -/
theorem Valid.fit_tailOwner {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    Fits wM (16 * L.M * L.K) := by
  by_cases hbig : L.ptrBits + 2 ≤ wM
  · have h2p : 2 * 2 ^ L.ptrBits < 2 ^ wM :=
      pow_succ' 2 L.ptrBits ▸ Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have h16 : 16 * L.M * L.K ≤ 2 * 2 ^ L.ptrBits :=
      (show 16 * L.M * L.K = 2 * (8 * L.M * L.K) by ring) ▸
        Nat.mul_le_mul_left 2 hval.htailCap
    exact h16.trans_lt h2p
  · have hwle : wM ≤ L.ptrBits + 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hbig)
    have hw_pos : 0 < L.w := by
      have := hval.nine_le_ptrBits
      have := hval.hptrBits
      have := hval.hwEq
      omega
    have hdisj : Disjoint L.tailRingReg L.tailOwnerReg := by
      have hp := hval.hdisj
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hp
      exact hp.2.2.2.1.2
    have hsum := packedWords_sum_le_of_disj hdisj hval.hfitRegs.2.2.2.1 hval.hfitRegs.2.2.2.2.2
    rw [← hval.hwEq] at hsum
    by_contra hnot
    have hmul := Nat.mul_le_mul_left wM (hsum.trans (not_lt.mp hnot))
    have h1 := mul_le_w_mul_packedWords L.tailRingCap L.ptrBits wM (hval.hwEq ▸ hw_pos)
    have h2 := mul_le_w_mul_packedWords (16 * L.M * L.K) L.ptrBits wM (hval.hwEq ▸ hw_pos)
    have hptr9 := hval.nine_le_ptrBits
    have hadd : 22 * L.M * L.K ≤ L.tailRingCap + 16 * L.M * L.K := by
      unfold tailRingCap
      rw [show 22 * L.M * L.K = 6 * L.M * L.K + 16 * L.M * L.K by ring]
      omega
    have hstrict : (16 * wM) * (L.M * L.K) < (22 * L.ptrBits) * (L.M * L.K) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hval.hM (by linarith [hval.hK]))
    nlinarith

/-- Under `L.Valid wM`, machine word width satisfies `11 ≤ wM`. -/
theorem Valid.eleven_le_w {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    11 ≤ wM := by
  have h1024 : 2 ^ 10 < 2 ^ wM :=
    ((by decide : 2 ^ 10 = 16 * 1 * 64) ▸
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hval.hM) hval.hK).trans_lt hval.fit_tailOwner
  have hlt10 : 10 < wM := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1024
  omega

/-- Under `L.Valid wM`, `0 < L.K`. -/
theorem Valid.K_pos {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) : 0 < L.K := by
  have := hval.hK
  omega

/-- Under `L.Valid wM`, `0 < L.w`. -/
theorem Valid.w_pos {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) : 0 < L.w := by
  have := hval.eleven_le_w
  rw [← hval.hwEq]
  omega

/-- Under `L.Valid wM`, `6 * L.K` fits in a `wM`-bit word. -/
theorem Valid.fits_6K {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    Fits wM (6 * L.K) :=
  (by nlinarith [hval.hM] : 6 * L.K ≤ 16 * L.M * L.K).trans_lt hval.fit_tailOwner

/-- Under `L.Valid wM`, `L.K` fits in a `wM`-bit word. -/
theorem Valid.fits_K {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) : Fits wM L.K :=
  (by omega : L.K ≤ 6 * L.K).trans_lt hval.fits_6K

/-- Under `L.Valid wM`, `L.maxBlks` fits in a `wM`-bit word. -/
theorem Valid.fits_maxBlks {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    Fits wM L.maxBlks :=
  (by omega : L.maxBlks ≤ 4 * L.maxBlks).trans_lt hval.hfitBlk

/-- Under `L.Valid wM`, `L.tailRingCap` fits in a `wM`-bit word. -/
theorem Valid.fits_tailRingCap {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    Fits wM L.tailRingCap := by
  have hle : L.tailRingCap ≤ 16 * L.M * L.K := by
    unfold tailRingCap
    have h1 : 16 * L.M ≤ 2 * L.M * L.K := by nlinarith [hval.hM, hval.hK]
    nlinarith
  exact hle.trans_lt hval.fit_tailOwner

/-- Bundled arithmetic bounds derived from `L.Valid wM` for `omega` callsites. -/
theorem Valid.bounds_for_omega {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    L.bktStride * L.M < 2 ^ wM ∧ L.M * L.maxSlabs < 2 ^ wM ∧ 4 * L.maxBlks < 2 ^ wM ∧
    16 * L.M * L.K < 2 ^ wM ∧ L.M < 2 ^ wM ∧ L.K < 2 ^ wM ∧
    L.bktStride < 2 ^ wM ∧ L.maxSlabs < 2 ^ wM ∧ L.maxBlks < 2 ^ wM ∧
    6 * L.M < 2 ^ wM ∧ 6 * L.K < 2 ^ wM ∧ 64 ≤ L.K := by
  have hfitTO := hval.fit_tailOwner
  have hM := hval.hM
  have hK := hval.hK
  exact ⟨hval.hfitBktMeta, hval.hfitSlabOf, hval.hfitBlk, hfitTO,
    (by nlinarith : L.M ≤ 16 * L.M * L.K).trans_lt hfitTO, hval.fits_K,
    (Nat.le_mul_of_pos_right L.bktStride hM).trans_lt hval.hfitBktMeta,
    (Nat.le_mul_of_pos_left L.maxSlabs hM).trans_lt hval.hfitSlabOf,
    hval.fits_maxBlks, (by nlinarith : 6 * L.M ≤ 16 * L.M * L.K).trans_lt hfitTO,
    hval.fits_6K, hK⟩

/-- Any `L.ptrBits`-bit `readPacked` result fits in `w` bits under `L.Valid w`. -/
theorem Valid.fits_readPacked_ptr {w base idx : ℕ} {m : ℕ → ℕ} {L : BlockPoolLayout}
    (hval : L.Valid w) : Fits w (readPacked base L.ptrBits L.w m idx) :=
  (readPacked_lt _ _ _ _ _).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (hval.hwEq ▸ hval.hptrBits))

/-- Every encoded word of `BlockPoolLayout` fits in `wM` bits under `Valid wM`. -/
theorem Valid.fits_encode {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM) :
    ∀ i, Fits wM (encBlockPoolLayout L i) := by
  have hb := hval.bounds_for_omega
  have hf := hval.hfitRegs
  intro i
  fin_cases i
  · exact hb.2.2.2.2.1
  · exact hb.2.2.2.2.2.1
  · exact hb.2.2.2.2.2.2.2.1
  · exact hb.2.2.2.2.2.2.2.2.1
  · exact hb.2.2.2.2.2.2.1
  · exact hval.hptrBits.trans_lt Nat.lt_two_pow_self
  · exact hval.hwEq ▸ Nat.lt_two_pow_self
  · exact (by omega : L.hdrBase ≤ L.hdrBase + 8).trans_lt hf.1
  · exact Nat.le_add_right _ _ |>.trans_lt hf.2.1
  · exact Nat.le_add_right _ _ |>.trans_lt hf.2.2.1
  · exact Nat.le_add_right _ _ |>.trans_lt hf.2.2.2.1
  · exact Nat.le_add_right _ _ |>.trans_lt hf.2.2.2.2.1
  · exact Nat.le_add_right _ _ |>.trans_lt hf.2.2.2.2.2

/-- Reflexivity of `BktMetaOtherFrame`. -/
theorem BktMetaOtherFrame.refl (L : BlockPoolLayout) (m : ℕ → ℕ) :
    L.BktMetaOtherFrame m m :=
  fun _ _ _ _ _ => rfl

/-- Transitivity of `BktMetaOtherFrame`. -/
theorem BktMetaOtherFrame.trans {L : BlockPoolLayout} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁₂ : L.BktMetaOtherFrame m₁ m₂) (h₂₃ : L.BktMetaOtherFrame m₂ m₃) :
    L.BktMetaOtherFrame m₁ m₃ :=
  fun b hb s hs5 hs_lt => (h₂₃ b hb s hs5 hs_lt).trans (h₁₂ b hb s hs5 hs_lt)

/-- Subset embeddings for all six regions of `BlockPoolLayout` into `L.footprint`. -/
theorem reg_sub_fp (L : BlockPoolLayout) :
    L.hdrReg ⊆ L.footprint ∧ L.bktMetaReg ⊆ L.footprint ∧ L.slabOfReg ⊆ L.footprint ∧
    L.tailRingReg ⊆ L.footprint ∧ L.blkReg ⊆ L.footprint ∧ L.tailOwnerReg ⊆ L.footprint :=
  ⟨fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))),
   fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))),
   fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h))),
   fun _ h => Or.inl (Or.inl (Or.inr h)),
   fun _ h => Or.inl (Or.inr h),
   fun _ h => Or.inr h⟩

/-- Any state transition whose modification frame is disjoint from `bktMetaReg` preserves
`BktMetaOtherFrame`. -/
theorem BktMetaOtherFrame.of_modifies_disj {wM : ℕ} {L : BlockPoolLayout}
    {S : Set ℕ} {s t : Memory.State} (hval : L.Valid wM) (hfr : L.inFrontier s.frontier)
    (hdisj : Disjoint S L.bktMetaReg) (hm : Memory.Modifies S s t) :
    L.BktMetaOtherFrame s.mem t.mem := by
  intro b hb st _ hst_lt
  have hidx : L.bktStride * b + st < L.bktStride * L.M := by
    have : L.bktStride * b + L.bktStride ≤ L.bktStride * L.M :=
      (Nat.mul_succ L.bktStride b).symm ▸ Nat.mul_le_mul_left L.bktStride hb
    omega
  refine readPacked_congr hval.w_pos (fun a ha => ?_) hidx
  exact hm.2 a (hfr a (L.reg_sub_fp.2.1 ha)) (Set.disjoint_right.mp hdisj ha)

/-- Extract frontier upper bounds for each of the six layout regions from `L.inFrontier fr`. -/
theorem inFrontier_bounds {L : BlockPoolLayout} {fr : ℕ} (hfr : L.inFrontier fr) :
    L.hdrBase + 8 ≤ fr ∧
    L.endOf L.bktMetaBase (L.bktStride * L.M) ≤ fr ∧
    L.endOf L.slabOfBase (L.M * L.maxSlabs) ≤ fr ∧
    L.endOf L.tailRingBase L.tailRingCap ≤ fr ∧
    L.endOf L.blkBase (4 * L.maxBlks) ≤ fr ∧
    L.endOf L.tailOwnerBase (16 * L.M * L.K) ≤ fr :=
  ⟨ico_add_le_of_subset (by decide) (L.reg_sub_fp.1.trans (Set.Subset.refl _)) hfr,
   packedWords_add_le_of_subset L.reg_sub_fp.2.1 hfr,
   packedWords_add_le_of_subset L.reg_sub_fp.2.2.1 hfr,
   packedWords_add_le_of_subset L.reg_sub_fp.2.2.2.1 hfr,
   packedWords_add_le_of_subset L.reg_sub_fp.2.2.2.2.1 hfr,
   packedWords_add_le_of_subset L.reg_sub_fp.2.2.2.2.2 hfr⟩

/-- All pairwise region disjointness facts unpacked from `L.Valid w`. -/
theorem Valid.disj_pairs {w : ℕ} {L : BlockPoolLayout} (hval : L.Valid w) :
    (Disjoint L.hdrReg L.bktMetaReg ∧ Disjoint L.hdrReg L.slabOfReg ∧
      Disjoint L.hdrReg L.tailRingReg ∧ Disjoint L.hdrReg L.blkReg ∧
      Disjoint L.hdrReg L.tailOwnerReg) ∧
    (Disjoint L.bktMetaReg L.slabOfReg ∧ Disjoint L.bktMetaReg L.tailRingReg ∧
      Disjoint L.bktMetaReg L.blkReg ∧ Disjoint L.bktMetaReg L.tailOwnerReg) ∧
    (Disjoint L.slabOfReg L.tailRingReg ∧ Disjoint L.slabOfReg L.blkReg ∧
      Disjoint L.slabOfReg L.tailOwnerReg) ∧
    (Disjoint L.tailRingReg L.blkReg ∧ Disjoint L.tailRingReg L.tailOwnerReg) ∧
    Disjoint L.blkReg L.tailOwnerReg := by
  have hp := hval.hdisj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hp
  exact ⟨⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2⟩,
    ⟨hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2.1, hp.2.1.2.2.2⟩,
    ⟨hp.2.2.1.1, hp.2.2.1.2.1, hp.2.2.1.2.2⟩,
    ⟨hp.2.2.2.1.1, hp.2.2.2.1.2⟩, hp.2.2.2.2.1⟩

/-- Unreserved stack length cannot exceed `bFull` under `CoreValid`. -/
theorem unresLen_le_bFull_of_cv {bp : BlockPoolState} (hv : bp.CoreValid) :
    bp.unresLen ≤ bp.bFull := by
  let S := Finset.range bp.unresLen
  have hsub : S.image bp.unresStack ⊆ Finset.range bp.bFull := fun P hP => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hP
    exact Finset.mem_range.mpr (hv.unres_fwd i (Finset.mem_range.mp hi)).1
  have hinj : Set.InjOn bp.unresStack S := fun i hi j hj heq => by
    have h1 := (hv.unres_fwd i (Finset.mem_range.mp hi)).2.2
    have h2 := (hv.unres_fwd j (Finset.mem_range.mp hj)).2.2
    rw [heq, h2] at h1
    exact h1.symm
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_range] at hcard
  exact hcard

/-- Free tail-block stack height cannot exceed `8 * bp.M` under `CoreValid`. -/
theorem freeTbTop_le_max_of_cv {bp : BlockPoolState} (hv : bp.CoreValid) :
    bp.freeTbTop ≤ 8 * bp.M := by
  let S := Finset.range bp.freeTbTop
  have hsub : S.image bp.freeTbStack ⊆ Finset.range (8 * bp.M) := fun tb htb => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp htb
    exact Finset.mem_range.mpr
      ((hv.tbAlloc.freeTb_valid i (Finset.mem_range.mp hi)).1.trans_le
        hv.tbAlloc.tbHighWater_le_max)
  have hinj : Set.InjOn bp.freeTbStack S := fun i hi j hj heq =>
    hv.tbAlloc.freeTb_inj (i := i) (Finset.mem_range.mp hi)
      (j := j) (Finset.mem_range.mp hj) heq
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_range] at hcard
  exact hcard

/-- Every live tail-block item index lies strictly below `8 * bp.M * bp.K`. -/
theorem liveTail_lt_of_cv {bp : BlockPoolState} (hv : bp.CoreValid)
    {t : ℕ} (ht : bp.LiveTail t) : t < 8 * bp.M * bp.K := by
  obtain ⟨b, hb, k, hk_ge, hk_lt, htr⟩ := ht
  have htf := hv.tail_fwd b hb k hk_ge hk_lt
  dsimp only at htf
  rw [htr] at htf
  exact htf.1

/-- `bp.bFull < L.maxBlks` when `bp.nSide < L.maxBlks * L.K`. -/
theorem bFull_lt_maxBlks_of_cv {L : BlockPoolLayout} {bp : BlockPoolState}
    (hv : bp.CoreValid) (hns : bp.nSide < L.maxBlks * L.K) (hK : bp.K = L.K) :
    bp.bFull < L.maxBlks := by
  unfold BlockPoolState.bFull
  rw [hK]
  exact (Nat.div_lt_iff_lt_mul (hK ▸ hv.K_pos)).mpr hns

/-- Index `L.bktStride * b + j` lies within `bktMetaReg` for `b < L.M` and `j < 5`. -/
theorem bktMeta_idx_lt {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM)
    {b j : ℕ} (hb : b < L.M) (hj : j < 5) :
    L.bktStride * b + j < L.bktStride * L.M := by
  have := hval.hbktStride
  have hmul : L.bktStride * b + L.bktStride ≤ L.bktStride * L.M :=
    (Nat.mul_succ L.bktStride b).symm ▸ Nat.mul_le_mul_left L.bktStride hb
  omega

/-- Index `L.bktStride * b + j` fits in `wM` bits under `L.Valid wM`. -/
theorem bktMeta_idx_fit {wM : ℕ} {L : BlockPoolLayout} (hval : L.Valid wM)
    {b j : ℕ} (hb : b < L.M) (hj : j < 5) :
    Fits wM (L.bktStride * b + j) :=
  (bktMeta_idx_lt hval hb hj).trans hval.hfitBktMeta

/-- Index `b * L.maxSlabs + vp` lies within `slabOfReg`. -/
theorem slabOf_idx_lt {L : BlockPoolLayout} {b vp : ℕ}
    (hb : b < L.M) (hvp : vp < L.maxSlabs) :
    b * L.maxSlabs + vp < L.M * L.maxSlabs := by
  have hmul : b * L.maxSlabs + L.maxSlabs ≤ L.M * L.maxSlabs :=
    (Nat.succ_mul b L.maxSlabs).symm ▸ Nat.mul_le_mul_right L.maxSlabs hb
  omega

/-- Index `b * (6 * L.K) + rk` lies within `tailRingReg`. -/
theorem tailRing_idx_lt {L : BlockPoolLayout} {b rk : ℕ}
    (hb : b < L.M) (hrk : rk < 6 * L.K) :
    b * (6 * L.K) + rk < L.tailRingCap := by
  have hmul : (b + 1) * (6 * L.K) ≤ L.M * (6 * L.K) := Nat.mul_le_mul_right _ hb
  unfold tailRingCap
  nlinarith

/-- Interleaved `freeTbStack` and `tbPhysBlk` slots for `tb < 8 * L.M` lie within `tailRingCap`. -/
theorem tb_idx_lt {L : BlockPoolLayout} {tb : ℕ} (htb : tb < 8 * L.M) :
    6 * L.M * L.K + 2 * tb < L.tailRingCap ∧ 6 * L.M * L.K + 2 * tb + 1 < L.tailRingCap := by
  unfold tailRingCap
  exact ⟨by omega, by omega⟩

end BlockPoolLayout

/-- Any single bucket's count is bounded by `bp.nSide` under `CoreValid`. -/
theorem BlockPoolRep.bktCount_le_nSide {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid) (hb : b < L.M) :
    bp.bktCount b ≤ bp.nSide := by
  rw [← hcv.sum_bktCount_eq_nSide]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (hrep.M_eq ▸ hb))

private theorem BlockPoolRep.congr_bkt {wM : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m₁ m₂ : ℕ → ℕ} (hval : L.Valid wM) (hcv : bp.CoreValid)
    (hrep : BlockPoolRep L bp m₁) (h : ∀ a ∈ L.footprint, m₂ a = m₁ a)
    {b : ℕ} (hb : b < L.M) :
    (∀ j < 5, (j = 4 → bp.actCode b ≠ 0) →
      L.rdBktMeta m₂ (L.bktStride * b + j) = L.rdBktMeta m₁ (L.bktStride * b + j)) ∧
    (∀ vp < bp.q b, L.rdSlabOf m₂ b vp = L.rdSlabOf m₁ b vp) ∧
    (∀ k, bp.actCur b ≤ k → k < bp.r b →
      L.rdTailRing m₂ b ((bp.head b + k) % (6 * L.K)) =
        L.rdTailRing m₁ b ((bp.head b + k) % (6 * L.K))) := by
  have hc : ∀ {base N idx : ℕ}, L.reg base N ⊆ L.footprint → idx < N →
      readPacked base L.ptrBits L.w m₂ idx = readPacked base L.ptrBits L.w m₁ idx :=
    fun hsub hidx => readPacked_congr hval.w_pos (fun a ha => h a (hsub ha)) hidx
  have hqm := (hcv.bkt_bounds b (hrep.M_eq.symm ▸ hb)).1
  have hK6 : 0 < 6 * L.K := Nat.mul_pos (by decide) (by linarith [hval.hK])
  refine ⟨fun j hj _ => hc L.reg_sub_fp.2.1 (BlockPoolLayout.bktMeta_idx_lt hval hb hj),
    fun vp hvp => hc L.reg_sub_fp.2.2.1
      (BlockPoolLayout.slabOf_idx_lt hb (hrep.maxSlabs_eq ▸ hvp.trans_le hqm)),
    fun k _ _ => hc L.reg_sub_fp.2.2.2.1 (BlockPoolLayout.tailRing_idx_lt hb (Nat.mod_lt _ hK6))⟩

/-- Memory congruence for `BlockPoolRep` across functions agreeing on `L.footprint`. -/
theorem BlockPoolRep.congr_mem {wM : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m₁ m₂ : ℕ → ℕ} (hval : L.Valid wM) (hcv : bp.CoreValid)
    (hrep : BlockPoolRep L bp m₁) (h : ∀ a ∈ L.footprint, m₂ a = m₁ a) :
    BlockPoolRep L bp m₂ := by
  have hc : ∀ {base N idx : ℕ}, L.reg base N ⊆ L.footprint → idx < N →
      readPacked base L.ptrBits L.w m₂ idx = readPacked base L.ptrBits L.w m₁ idx :=
    fun hsub hidx => readPacked_congr hval.w_pos (fun a ha => h a (hsub ha)) hidx
  have hh : ∀ j < 8, m₂ (L.hdrBase + j) = m₁ (L.hdrBase + j) :=
    fun j hj => h _ (L.reg_sub_fp.1 ⟨Nat.le_add_right _ _, by omega⟩)
  have hBf_lt := BlockPoolLayout.bFull_lt_maxBlks_of_cv hcv hrep.nSide_lt hrep.K_eq
  have h16 : 2 * (8 * L.M * L.K) = 16 * L.M * L.K := by ring
  refine
    { M_eq := hrep.M_eq, K_eq := hrep.K_eq, maxSlabs_eq := hrep.maxSlabs_eq
      nSide_lt := hrep.nSide_lt, nSide_fits := hrep.nSide_fits
      hdr_nSide := (hh 0 (by omega)).trans hrep.hdr_nSide
      hdr_unresLen := (hh 1 (by omega)).trans hrep.hdr_unresLen
      hdr_tbHighWater := (hh 2 (by omega)).trans hrep.hdr_tbHighWater
      hdr_freeTbTop := (hh 3 (by omega)).trans hrep.hdr_freeTbTop
      hdr_topSwapAct := (hh 4 (by omega)).trans hrep.hdr_topSwapAct
      hdr_topSwapSrc := (hh 5 (by omega)).trans hrep.hdr_topSwapSrc
      hdr_topSwapDst := (hh 6 (by omega)).trans hrep.hdr_topSwapDst
      hdr_topSwapCur := (hh 7 (by omega)).trans hrep.hdr_topSwapCur
      bkt_q := fun b hb => ((congr_bkt hval hcv hrep h hb).1 0 (by omega) nofun).trans
        (hrep.bkt_q b hb)
      bkt_r := fun b hb => ((congr_bkt hval hcv hrep h hb).1 1 (by omega) nofun).trans
        (hrep.bkt_r b hb)
      bkt_head := fun b hb => ((congr_bkt hval hcv hrep h hb).1 2 (by omega) nofun).trans
        (hrep.bkt_head b hb)
      bkt_actCode := fun b hb => ((congr_bkt hval hcv hrep h hb).1 3 (by omega) nofun).trans
        (hrep.bkt_actCode b hb)
      bkt_actBlk := fun b hb hne =>
        ((congr_bkt hval hcv hrep h hb).1 4 (by omega) fun _ => hne).trans
          (hrep.bkt_actBlk b hb hne)
      bkt_slabOf := fun b hb vp hvp =>
        ((congr_bkt hval hcv hrep h hb).2.1 vp hvp).trans (hrep.bkt_slabOf b hb vp hvp)
      bkt_tailRing := fun b hb k hk1 hk2 =>
        ((congr_bkt hval hcv hrep h hb).2.2 k hk1 hk2).trans (hrep.bkt_tailRing b hb k hk1 hk2)
      blkTag := fun P hP => (hc L.reg_sub_fp.2.2.2.2.1 (by omega)).trans (hrep.blkTag P hP)
      blkMeta1 := fun P hP => (hc L.reg_sub_fp.2.2.2.2.1 (by omega)).trans (hrep.blkMeta1 P hP)
      blkMeta2 := fun P hP => (hc L.reg_sub_fp.2.2.2.2.1 (by omega)).trans (hrep.blkMeta2 P hP)
      unresStack := fun i hi => by
        have := hi.trans_le ((BlockPoolLayout.unresLen_le_bFull_of_cv hcv).trans hBf_lt.le)
        exact (hc L.reg_sub_fp.2.2.2.2.1 (by omega)).trans (hrep.unresStack i hi)
      freeTbStack := fun i hi =>
        (hc L.reg_sub_fp.2.2.2.1 (BlockPoolLayout.tb_idx_lt
          (hrep.M_eq ▸ hi.trans_le (BlockPoolLayout.freeTbTop_le_max_of_cv hcv))).1).trans
          (hrep.freeTbStack i hi)
      tbPhysBlk := fun P hP ht =>
        (hc L.reg_sub_fp.2.2.2.1 (BlockPoolLayout.tb_idx_lt (hrep.M_eq ▸
          ((hcv.tbAlloc.tb_fwd P hP ht).1.trans_le hcv.tbAlloc.tbHighWater_le_max))).2).trans
          (hrep.tbPhysBlk P hP ht)
      tailOwnerBkt := fun t ht => by
        have ht_lt := (BlockPoolLayout.liveTail_lt_of_cv hcv ht).trans_eq
          (by rw [hrep.M_eq, hrep.K_eq])
        exact (hc L.reg_sub_fp.2.2.2.2.2 (by omega)).trans (hrep.tailOwnerBkt t ht)
      tailOwnerRing := fun t ht => by
        have ht_lt := (BlockPoolLayout.liveTail_lt_of_cv hcv ht).trans_eq
          (by rw [hrep.M_eq, hrep.K_eq])
        exact (hc L.reg_sub_fp.2.2.2.2.2 (by omega)).trans (hrep.tailOwnerRing t ht) }

private theorem readPacked_zero_of_disj {L : BlockPoolLayout} {m : ℕ → ℕ} {base N idx : ℕ}
    (hw : 0 < L.w) (hz : ∀ a ∈ L.footprint, a ≠ L.hdrBase + 2 → m a = 0)
    (hsub : L.reg base N ⊆ L.footprint) (hdisj : Disjoint (L.reg base N) {L.hdrBase + 2})
    (hidx : idx < N) : readPacked base L.ptrBits L.w m idx = 0 := by
  have hlt := wordOffset_add_one_lt_packedWords (N := N) (k := L.ptrBits) hw hidx
  have ha0 : base + wordOffset L.ptrBits L.w idx ∈ L.reg base N := by
    unfold BlockPoolLayout.reg BlockPoolLayout.endOf
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have ha1 : base + wordOffset L.ptrBits L.w idx + 1 ∈ L.reg base N := by
    unfold BlockPoolLayout.reg BlockPoolLayout.endOf
    exact ⟨by omega, by omega⟩
  exact readPacked_zero (hz _ (hsub ha0) (Set.disjoint_left.mp hdisj ha0))
    (hz _ (hsub ha1) (Set.disjoint_left.mp hdisj ha1))

/-- Representation of `BlockPoolState.empty` in memory zeroed across `footprint \ {hdrBase + 2}`
with `m (hdrBase + 2) = 1`. -/
theorem BlockPoolRep.of_zero {wM : ℕ} {L : BlockPoolLayout} {m : ℕ → ℕ}
    (hval : L.Valid wM)
    (hz : ∀ a ∈ L.footprint, a ≠ L.hdrBase + 2 → m a = 0)
    (h2 : m (L.hdrBase + 2) = 1) :
    BlockPoolRep L (BlockPoolState.empty L.M L.K L.maxSlabs) m := by
  have hw := hval.w_pos
  have h11 := hval.eleven_le_w
  have hd := hval.disj_pairs
  have hdisj : ∀ R, Disjoint L.hdrReg R → Disjoint R {L.hdrBase + 2} := fun _ h =>
    Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp h ⟨by omega, by omega⟩)
  have hh : ∀ j < 8, j ≠ 2 → m (L.hdrBase + j) = 0 := fun j hj _ =>
    hz _ (L.reg_sub_fp.1 ⟨Nat.le_add_right _ _, by omega⟩) (by omega)
  have hrp_bm : ∀ {j}, j < L.bktStride * L.M → L.rdBktMeta m j = 0 :=
    readPacked_zero_of_disj hw hz L.reg_sub_fp.2.1 (hdisj _ hd.1.1)
  have hrp_bk : ∀ {j}, j < 4 → readPacked L.blkBase L.ptrBits L.w m j = 0 := fun hj =>
    readPacked_zero_of_disj hw hz L.reg_sub_fp.2.2.2.2.1 (hdisj _ hd.1.2.2.2.1)
      (by linarith [hval.hmaxBlksPos])
  have hP0 : ∀ {P}, P ≤ (BlockPoolState.empty L.M L.K L.maxSlabs).bFull → P = 0 := fun hP => by
    simpa [BlockPoolState.bFull, BlockPoolState.empty] using hP
  exact
    { M_eq := rfl, K_eq := rfl, maxSlabs_eq := rfl
      nSide_lt := Nat.mul_pos hval.hmaxBlksPos (by linarith [hval.hK])
      nSide_fits := hval.hwEq ▸ Nat.two_pow_pos _
      hdr_nSide := hh 0 (by omega) (by omega), hdr_unresLen := hh 1 (by omega) (by omega)
      hdr_tbHighWater := h2, hdr_freeTbTop := hh 3 (by omega) (by omega)
      hdr_topSwapAct := hh 4 (by omega) (by omega), hdr_topSwapSrc := hh 5 (by omega) (by omega)
      hdr_topSwapDst := hh 6 (by omega) (by omega), hdr_topSwapCur := hh 7 (by omega) (by omega)
      bkt_q := fun b hb => hrp_bm (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))
      bkt_r := fun b hb => hrp_bm (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))
      bkt_head := fun b hb => hrp_bm (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))
      bkt_actCode := fun b hb => hrp_bm (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))
      bkt_actBlk := fun _ _ h => absurd rfl h
      bkt_slabOf := fun _ _ _ h => by simp [BlockPoolState.empty] at h
      bkt_tailRing := fun _ _ _ _ h => by simp [BlockPoolState.empty] at h
      blkTag := fun _ hP => hP0 hP ▸ hrp_bk (by omega)
      blkMeta1 := fun _ hP => by simp [BlockPoolState.bFull, BlockPoolState.empty] at hP
      blkMeta2 := fun _ hP => hP0 hP ▸ hrp_bk (by omega)
      unresStack := fun _ h => by simp [BlockPoolState.empty] at h
      freeTbStack := fun _ h => by simp [BlockPoolState.empty] at h
      tbPhysBlk := fun _ hP _ => hP0 hP ▸ readPacked_zero_of_disj hw hz L.reg_sub_fp.2.2.2.1
        (hdisj _ hd.1.2.2.1) (BlockPoolLayout.tb_idx_lt (tb := 0) (by linarith [hval.hM])).2
      tailOwnerBkt := fun _ ⟨_, _, _, _, hlt, _⟩ => by simp [BlockPoolState.empty] at hlt
      tailOwnerRing := fun _ ⟨_, _, _, _, hlt, _⟩ => by simp [BlockPoolState.empty] at hlt }

/-- Framed triple for reading one `L.ptrBits`-bit packed word at zero offset. -/
theorem ft_rdPacked {w base N idx : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.endOf base N ≤ s₀.frontier) (hidx : idx < N) :
    Memory.FramedTriple w s₀
      (readPackedGenProg (((base, 0), (L.ptrBits, L.w)), idx)) 2 ∅
      fun r t => r = readPacked base L.ptrBits L.w s₀.mem idx ∧ t = s₀ := by
  have hfr' : base + packedWords N L.ptrBits L.w ≤ s₀.frontier := hfr
  have hft := framedTriple_readPacked0 (w := w) (base := base) (N := N) (k := L.ptrBits)
    (idx := idx) (s := s₀) (hval.hwEq ▸ hval.w_pos) hidx (hval.hwEq ▸ hfr')
  simpa only [← hval.hwEq] using hft

/-- Framed triple for writing one `L.ptrBits`-bit packed word at zero offset. -/
theorem ft_wrPacked {w base N idx val : ℕ} {S : Set ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.endOf base N ≤ s₀.frontier) (hidx : idx < N) (hsub : L.reg base N ⊆ S) :
    Memory.FramedTriple w s₀
      (writePackedGenProg ((((base, 0), (L.ptrBits, L.w)), idx), val)) 4 S
      fun r t => r = () ∧ t = ⟨writePacked base L.ptrBits L.w s₀.mem idx val, s₀.frontier⟩ := by
  have hfr' : base + packedWords N L.ptrBits L.w ≤ s₀.frontier := hfr
  have hft := framedTriple_writePacked0 (w := w) (base := base) (N := N) (k := L.ptrBits)
    (idx := idx) (val := val) (S := S) (s := s₀) (hval.hwEq ▸ hval.w_pos) hval.hptrBits
    hidx hwf (hval.hwEq ▸ hfr') (hval.hwEq ▸ hsub)
  simpa only [← hval.hwEq] using hft

private theorem realizesBounded_pure_slot {α β : Type} [WordEncoding α] [WordEncoding β]
    [NeZero (WordEncoding.width α)]
    (f : α → β) (g : Fin (WordEncoding.width β) → (Fin (WordEncoding.width α) → ℕ) → ℕ)
    (hfg : ∀ x i, WordEncoding.encode (f x) i = g i (WordEncoding.encode x))
    (hg : ∀ i, GlueComputable .exact (g i) (fun _ => True)
      (fun v => Finset.univ.sup' Finset.univ_nonempty v)) :
    RealizesBounded .exact (fun x => (pure (f x) : Memory.Prog β))
      (WordEncoding.encode (α := α)) (WordEncoding.encode (α := β))
      (fun _ _ _ => True ∧ True) (fun _ _ => 0) :=
  RealizesBounded.pure₀ (B := .exact) WordEncoding.encode WordEncoding.encode f g
    (P := fun _ => True) (bound := fun v => Finset.univ.sup' Finset.univ_nonempty v)
    (fun _ _ => True) hfg hg
    (fun _ _ hw _ _ => (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ => hw j)

private theorem realizesBounded_rdSlot (slot : Fin 13) (NFn : BlockPoolLayout → ℕ)
    (hfitReg : ∀ {w} {L : BlockPoolLayout}, L.Valid w →
      Fits w (encBlockPoolLayout L slot + packedWords (NFn L) L.ptrBits L.w)) :
    RealizesBounded .exact
      (fun (L, idx) => readPackedGenProg (((encBlockPoolLayout L slot, 0), (L.ptrBits, L.w)), idx))
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, idx) _ => L.Valid w ∧ idx < NFn L) (fun _ _ => 0) := by
  let enc1 := WordEncoding.encode (α := BlockPoolLayout × ℕ)
  let enc2 := WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)
  let k₁ := WordEncoding.width (BlockPoolLayout × ℕ)
  let g : Fin 5 → (Fin k₁ → ℕ) → ℕ := fun i v => match i.val with
    | 0 => v (Fin.castAdd 1 slot) | 1 => 0 | 2 => v (Fin.castAdd 1 5)
    | 3 => v (Fin.castAdd 1 6) | _ => v ⟨13, by decide⟩
  have hpure := realizesBounded_pure_slot
    (fun p : BlockPoolLayout × ℕ => (((encBlockPoolLayout p.1 slot, 0), (p.1.ptrBits, p.1.w)), p.2))
    g (fun ⟨L, idx⟩ i => by
      fin_cases i
      · dsimp [g, WordEncoding.encode, WordEncoding.width, Fin.appendEquiv]
        rw [Fin.append_left]
        rfl
      all_goals
        simp [g, WordEncoding.encode, WordEncoding.width, Fin.appendEquiv,
          Fin.append, Fin.addCases]
      all_goals rfl)
    (fun i => by
      fin_cases i
      · exact GlueComputable.proj _ (fun _ _ => Finset.le_sup' _ (Finset.mem_univ _))
      · exact GlueComputable.const 0 (fun _ _ => Nat.zero_le _)
      all_goals exact GlueComputable.proj _ (fun _ _ => Finset.le_sup' _ (Finset.mem_univ _)))
  have hr := realizesBounded_readPackedGen.reindex
    (fun p : (BlockPoolLayout × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => p.2)
    ((enc1.prodMap enc2).trans (Fin.appendEquiv k₁ 5).toEmbedding)
    (Fin.natAdd k₁) (fun _ i => (Fin.append_right _ _ i).symm)
  have hbind := RealizesBounded.bind₀_of_run hpure hr
    (fun (L, idx) _ => (((encBlockPoolLayout L slot, 0), (L.ptrBits, L.w)), idx))
    (fun _ s => s) (fun _ _ => rfl) (fun _ _ => rfl)
  refine (hbind.congr (fun _ => (pure_bind _ _).symm)).consequence (fun w ⟨L, idx⟩ _ _ _ ⟨hv, hi⟩ =>
    ⟨⟨trivial, trivial⟩, ⟨NFn L, hv.hwEq, hv.hwEq ▸ hv.w_pos, hv.hwEq ▸ hv.hptrBits, hi,
      by simpa only [packedWords, Nat.add_zero, hv.hwEq] using hfitReg hv⟩⟩)
    (fun _ _ => le_rfl)

private theorem realizesBounded_wrSlot (slot : Fin 13) (NFn : BlockPoolLayout → ℕ)
    (hfitReg : ∀ {w} {L : BlockPoolLayout}, L.Valid w →
      Fits w (encBlockPoolLayout L slot + packedWords (NFn L) L.ptrBits L.w)) :
    RealizesBounded .exact
      (fun (L, (idx, val)) =>
        writePackedGenProg ((((encBlockPoolLayout L slot, 0), (L.ptrBits, L.w)), idx), val))
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (idx, val)) _ => L.Valid w ∧ idx < NFn L ∧ Fits w val) (fun _ _ => 0) := by
  let enc1 := WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))
  let enc2 := WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ)
  let k₁ := WordEncoding.width (BlockPoolLayout × (ℕ × ℕ))
  let g : Fin 6 → (Fin k₁ → ℕ) → ℕ := fun i v => match i.val with
    | 0 => v (Fin.castAdd 2 slot) | 1 => 0 | 2 => v (Fin.castAdd 2 5)
    | 3 => v (Fin.castAdd 2 6) | 4 => v ⟨13, by decide⟩ | _ => v ⟨14, by decide⟩
  have hpure := realizesBounded_pure_slot
    (fun p : BlockPoolLayout × (ℕ × ℕ) =>
      ((((encBlockPoolLayout p.1 slot, 0), (p.1.ptrBits, p.1.w)), p.2.1), p.2.2))
    g (fun ⟨L, ⟨idx, val⟩⟩ i => by
      fin_cases i
      · dsimp [g, WordEncoding.encode, WordEncoding.width, Fin.appendEquiv]
        rw [Fin.append_left]
        rfl
      all_goals simp [g, WordEncoding.encode, WordEncoding.width, Fin.appendEquiv,
        Fin.append, Fin.addCases])
    (fun i => by
      fin_cases i
      · exact GlueComputable.proj _ (fun _ _ => Finset.le_sup' _ (Finset.mem_univ _))
      · exact GlueComputable.const 0 (fun _ _ => Nat.zero_le _)
      all_goals exact GlueComputable.proj _ (fun _ _ => Finset.le_sup' _ (Finset.mem_univ _)))
  have hwr := realizesBounded_writePackedGen.reindex
    (fun p : (BlockPoolLayout × (ℕ × ℕ)) × ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) => p.2)
    ((enc1.prodMap enc2).trans (Fin.appendEquiv k₁ 6).toEmbedding)
    (Fin.natAdd k₁) (fun _ i => (Fin.append_right _ _ i).symm)
  have hbind := RealizesBounded.bind₀_of_run hpure hwr
    (fun (L, (idx, val)) _ => ((((encBlockPoolLayout L slot, 0), (L.ptrBits, L.w)), idx), val))
    (fun _ s => s) (fun _ _ => rfl) (fun _ _ => rfl)
  refine (hbind.congr (fun _ => (pure_bind _ _).symm)).consequence
    (fun w ⟨L, ⟨idx, val⟩⟩ _ _ _ ⟨hv, hi, _⟩ =>
      ⟨⟨trivial, trivial⟩, ⟨NFn L, hv.hwEq, hv.hwEq ▸ hv.w_pos, hv.hwEq ▸ hv.hptrBits, hi,
        by simpa only [packedWords, Nat.add_zero, hv.hwEq] using hfitReg hv⟩⟩)
    (fun _ _ => le_rfl)

/-- Read entry `idx` from `bktMetaReg`. -/
@[expose] def rdBktMetaProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, idx) => readPackedGenProg (((L.bktMetaBase, 0), (L.ptrBits, L.w)), idx)

/-- Read entry `idx` from `slabOfReg`. -/
@[expose] def rdSlabOfIdxProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, idx) => readPackedGenProg (((L.slabOfBase, 0), (L.ptrBits, L.w)), idx)

/-- Read entry `idx` from `tailRingReg`. -/
@[expose] def rdTailRingIdxProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, idx) => readPackedGenProg (((L.tailRingBase, 0), (L.ptrBits, L.w)), idx)

/-- Write `(idx, val)` into `bktMetaReg`. -/
@[expose] def wrBktMetaProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (idx, val)) => writePackedGenProg ((((L.bktMetaBase, 0), (L.ptrBits, L.w)), idx), val)

/-- Write `(idx, val)` into `tailRingReg`. -/
@[expose] def wrTailRingIdxProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (idx, val)) => writePackedGenProg ((((L.tailRingBase, 0), (L.ptrBits, L.w)), idx), val)

/-- Write `(idx, val)` into `blkReg`. -/
@[expose] def wrBlkArrProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (idx, val)) => writePackedGenProg ((((L.blkBase, 0), (L.ptrBits, L.w)), idx), val)

/-- Bounded realization for `rdBktMetaProg`. -/
theorem realizesBounded_rdBktMeta :
    RealizesBounded .exact rdBktMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, idx) _ => L.Valid w ∧ idx < L.bktStride * L.M) (fun _ _ => 0) :=
  realizesBounded_rdSlot 8 (fun L => L.bktStride * L.M) (fun h => h.hfitRegs.2.1)

/-- Bounded realization for `rdSlabOfIdxProg`. -/
theorem realizesBounded_rdSlabOfIdx :
    RealizesBounded .exact rdSlabOfIdxProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, idx) _ => L.Valid w ∧ idx < L.M * L.maxSlabs) (fun _ _ => 0) :=
  realizesBounded_rdSlot 9 (fun L => L.M * L.maxSlabs) (fun h => h.hfitRegs.2.2.1)

/-- Bounded realization for `rdTailRingIdxProg`. -/
theorem realizesBounded_rdTailRingIdx :
    RealizesBounded .exact rdTailRingIdxProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, idx) _ => L.Valid w ∧ idx < L.tailRingCap) (fun _ _ => 0) :=
  realizesBounded_rdSlot 10 (fun L => L.tailRingCap) (fun h => h.hfitRegs.2.2.2.1)

/-- Bounded realization for `wrBktMetaProg`. -/
theorem realizesBounded_wrBktMeta :
    RealizesBounded .exact wrBktMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (idx, val)) _ => L.Valid w ∧ idx < L.bktStride * L.M ∧ Fits w val)
      (fun _ _ => 0) :=
  realizesBounded_wrSlot 8 (fun L => L.bktStride * L.M) (fun h => h.hfitRegs.2.1)

/-- Bounded realization for `wrTailRingIdxProg`. -/
theorem realizesBounded_wrTailRingIdx :
    RealizesBounded .exact wrTailRingIdxProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (idx, val)) _ => L.Valid w ∧ idx < L.tailRingCap ∧ Fits w val)
      (fun _ _ => 0) :=
  realizesBounded_wrSlot 10 (fun L => L.tailRingCap) (fun h => h.hfitRegs.2.2.2.1)

/-- Bounded realization for `wrBlkArrProg`. -/
theorem realizesBounded_wrBlkArr :
    RealizesBounded .exact wrBlkArrProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (idx, val)) _ => L.Valid w ∧ idx < 4 * L.maxBlks ∧ Fits w val)
      (fun _ _ => 0) :=
  realizesBounded_wrSlot 11 (fun L => 4 * L.maxBlks) (fun h => h.hfitRegs.2.2.2.2.1)

/-- Client result of `rdBktMetaProg`. -/
theorem clientResult_rdBktMetaProg (L : BlockPoolLayout) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (rdBktMetaProg (L, idx)) = L.rdBktMeta s.mem idx := rfl

/-- Client state of `rdBktMetaProg`. -/
theorem clientState_rdBktMetaProg (L : BlockPoolLayout) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (rdBktMetaProg (L, idx)) = s := rfl

/-- Client result of `rdSlabOfIdxProg`. -/
theorem clientResult_rdSlabOfIdxProg (L : BlockPoolLayout) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (rdSlabOfIdxProg (L, idx)) =
      readPacked L.slabOfBase L.ptrBits L.w s.mem idx := rfl

/-- Client state of `rdSlabOfIdxProg`. -/
theorem clientState_rdSlabOfIdxProg (L : BlockPoolLayout) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (rdSlabOfIdxProg (L, idx)) = s := rfl

/-- Client result of `rdTailRingIdxProg`. -/
theorem clientResult_rdTailRingIdxProg (L : BlockPoolLayout) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (rdTailRingIdxProg (L, idx)) =
      readPacked L.tailRingBase L.ptrBits L.w s.mem idx := rfl

/-- Client state of `rdTailRingIdxProg`. -/
theorem clientState_rdTailRingIdxProg (L : BlockPoolLayout) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (rdTailRingIdxProg (L, idx)) = s := rfl

/-- Memory-cost lower bound for `wrBktMetaProg` (used by loop termination). -/
theorem memoryCost_wrBktMetaProg (L : BlockPoolLayout) (idx val : ℕ) (s : Memory.State) :
    4 ≤ memoryCost (wrBktMetaProg (L, (idx, val))) s := by
  unfold wrBktMetaProg writePackedGenProg
  rw [memoryCost_writePackedProg]

/-- Framed triple for reading `bktMetaReg`. -/
theorem ft_rdBktMeta {w idx : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hidx : idx < L.bktStride * L.M) :
    Memory.FramedTriple w s₀ (rdBktMetaProg (L, idx)) 2 ∅ fun r t =>
      r = L.rdBktMeta s₀.mem idx ∧ t = s₀ :=
  ft_rdPacked hval (BlockPoolLayout.inFrontier_bounds hfr).2.1 hidx

/-- Framed triple for reading `slabOfReg`. -/
theorem ft_rdSlabOf {w idx : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hidx : idx < L.M * L.maxSlabs) :
    Memory.FramedTriple w s₀ (rdSlabOfIdxProg (L, idx)) 2 ∅ fun r t =>
      r = readPacked L.slabOfBase L.ptrBits L.w s₀.mem idx ∧ t = s₀ :=
  ft_rdPacked hval (BlockPoolLayout.inFrontier_bounds hfr).2.2.1 hidx

/-- Framed triple for reading `tailRingReg`. -/
theorem ft_rdTailRing {w idx : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hidx : idx < L.tailRingCap) :
    Memory.FramedTriple w s₀ (rdTailRingIdxProg (L, idx)) 2 ∅ fun r t =>
      r = readPacked L.tailRingBase L.ptrBits L.w s₀.mem idx ∧ t = s₀ :=
  ft_rdPacked hval (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.1 hidx

/-- Generic framed triple for writing one `L.ptrBits`-bit slot in `[base, L.endOf base N)`. -/
theorem ft_wrSlot {w base N idx val : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.endOf base N ≤ s₀.frontier) (hidx : idx < N) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀
      (writePackedGenProg ((((base, 0), (L.ptrBits, L.w)), idx), val)) 4 (L.reg base N)
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        readPacked base L.ptrBits L.w t.mem idx = val ∧
        ∀ idx', idx' ≠ idx → readPacked base L.ptrBits L.w t.mem idx' =
          readPacked base L.ptrBits L.w s₀.mem idx' := by
  refine (ft_wrPacked hval hwf hfr hidx Set.Subset.rfl).wellFormed hwf |>.mono
    le_rfl fun r t ⟨⟨hr, ht⟩, hwt⟩ => ?_
  subst ht
  exact ⟨hr, rfl, hwt, readPacked_writePacked_self _ _ _ _ _ hv,
    fun _ hne => readPacked_writePacked_of_ne hval.w_pos _ hne _⟩

/-- Framed triple for writing one entry in `bktMetaReg`. -/
theorem ft_wrBktMeta {w idx val : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hidx : idx < L.bktStride * L.M) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (wrBktMetaProg (L, (idx, val))) 4 L.bktMetaReg
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        L.rdBktMeta t.mem idx = val ∧
        ∀ idx', idx' ≠ idx → L.rdBktMeta t.mem idx' = L.rdBktMeta s₀.mem idx' :=
  ft_wrSlot hval hwf (BlockPoolLayout.inFrontier_bounds hfr).2.1 hidx hv

/-- Framed triple for writing one entry in `tailRingReg`. -/
theorem ft_wrTailRing {w idx val : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hidx : idx < L.tailRingCap) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (wrTailRingIdxProg (L, (idx, val))) 4 L.tailRingReg
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        readPacked L.tailRingBase L.ptrBits L.w t.mem idx = val ∧
        ∀ idx', idx' ≠ idx → readPacked L.tailRingBase L.ptrBits L.w t.mem idx' =
          readPacked L.tailRingBase L.ptrBits L.w s₀.mem idx' :=
  ft_wrSlot hval hwf (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.1 hidx hv

/-- Framed triple for writing one entry in `blkReg`. -/
theorem ft_wrBlk {w idx val : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hidx : idx < 4 * L.maxBlks) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (wrBlkArrProg (L, (idx, val))) 4 L.blkReg
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        readPacked L.blkBase L.ptrBits L.w t.mem idx = val ∧
        ∀ idx', idx' ≠ idx → readPacked L.blkBase L.ptrBits L.w t.mem idx' =
          readPacked L.blkBase L.ptrBits L.w s₀.mem idx' :=
  ft_wrSlot hval hwf (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.2.1 hidx hv

/-- Reading from a packed region disjoint from `S` is preserved across `Modifies S`. -/
theorem rdPacked_eq_of_modifies_disj {w base N idx : ℕ} {S : Set ℕ}
    {L : BlockPoolLayout} {s t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s.frontier)
    (hsub : L.reg base N ⊆ L.footprint) (hdisj : Disjoint S (L.reg base N))
    (hidx : idx < N) (hm : Memory.Modifies S s t) :
    readPacked base L.ptrBits L.w t.mem idx = readPacked base L.ptrBits L.w s.mem idx :=
  readPacked_congr hval.w_pos
    (fun a ha => hm.2 a (hfr a (hsub ha)) (Set.disjoint_right.mp hdisj ha)) hidx

/-- Reading from `hdrReg` is preserved across `Modifies S` when `Disjoint S L.hdrReg`. -/
theorem hdr_eq_of_modifies_disj {S : Set ℕ} {L : BlockPoolLayout} {s t : Memory.State}
    {j : ℕ} (hfr : L.inFrontier s.frontier) (hj : j < 8) (hdisj : Disjoint S L.hdrReg)
    (hm : Memory.Modifies S s t) :
    t.mem (L.hdrBase + j) = s.mem (L.hdrBase + j) :=
  hm.2 _ (hfr _ (L.reg_sub_fp.1 ⟨Nat.le_add_right _ _, by omega⟩))
    (Set.disjoint_right.mp hdisj ⟨Nat.le_add_right _ _, by omega⟩)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
