/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackDemoteProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Fallback Pool Slot Deletion, `topSwap` Undo, and Pure-Slab Compaction (`FallbackDrainProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations ([BenderFarachColtonKuszmaulKuszmaul2024]), built atop
`FallbackDemoteProg`. Downstream fallback dictionary deletion and fallback-entry routines
consume `fbDeleteSlotProg`, `PoolItemsRefines.comp_perm`, `fbUndoTopSwapProg`,
`fbCompactPureStepProg`, and `fbCompactPureLoopProg` under `#3167` and `#5356`.

1. **Slot deletion (`fbDeleteSlotProg`):**
   Deletes any live fallback slot `hitP < nSide`. Tail slots delegate to the private
   `fbPopTailAtProg` helper (swap with `nSide - 1`, pop via `slotIoPopBackProg`, decrement
   `nSide`), while full-block slots run `fbMaybePromoteProg`, demote `hitP / L.mp.K` via
   `fbDemoteBlkProg`, and pop the relocated tail slot (`RealizesBounded .exact`, `¬ReadsWidth`,
   frame `L.OwnsAddr`).
2. **Permutation transfer, `topSwap` undo, and pure-slab compaction:**
   * `PoolItemsRefines.comp_perm` transports `PoolItemsRefines` along any bounded mutual inverse
     pair on `[0, nSide)`.
   * `fbUndoTopSwapProg` checks header slot `hdrBase + 4` (`topSwapAct`), reverts any partial
     `topSwapCur`-slot range swap via `fbSwapRangeProg`, and clears `topSwapAct` to `0`
     (`RealizesBounded .exact`, `¬ReadsWidth`, upper-bound cost `1` when idle and
     `81 * bp.topSwapCur + 6` when active, frame `L.OwnsAddr`).
   * `fbCompactPureStepProg` and `fbCompactPureLoopProg` sweep physical blocks `[0, bFull)` over
     `(L, bFull) : BlockPoolSysLayout × ℕ` and cursor `(curBlk, sPure) : ℕ × ℕ`, swapping each pure
     slab (`blkTag = 1`) and its three packed metadata lanes (`0, 1, 2`) into block `sPure`
     (`RealizesBounded .exact`, `¬ReadsWidth`, single-step upper-bound cost `81 * L.mp.K + 39`
     when pure and `3` otherwise, frame `L.mp.blkReg ∪ L.io.ownedSet`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbDeleteSlotProg`: certified fallback
  slot deletion routine handling both tail slots and full-block slots.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbUndoTopSwapProg`: certified undo
  routine for an interrupted top-boundary range swap (`topSwapAct = 1`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbCompactPureStepProg`: single-step
  pure-slab prefix compaction routine over `BlockPoolSysLayout × ℕ` and `ℕ × ℕ`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbCompactPureLoopProg`: bounded
  `fuel`-step compaction loop iterating `fbCompactPureStepProg`.

## Main results

* `frontier_fbDeleteSlotProg`, `realizesBounded_fbDeleteSlot`, `fbDeleteSlotProg_spec`: frontier
  preservation, `RealizesBounded .exact` (`¬ReadsWidth`), and `Memory.FramedTriple` specification
  for `fbDeleteSlotProg`.
* `PoolItemsRefines.comp_perm`: permutation invariance of `PoolItemsRefines` under bounded mutual
  inverses on `[0, nSide)`.
* `frontier_fbUndoTopSwapProg`, `realizesBounded_fbUndoTopSwap`, `fbUndoTopSwapProg_spec`:
  frontier preservation, `RealizesBounded .exact` (`¬ReadsWidth`), and `Memory.FramedTriple`
  specification for `fbUndoTopSwapProg`.
* `frontier_fbCompactPureStep`, `realizesBounded_fbCompactPureStep`, `fbCompactPureStepProg_spec`:
  frontier preservation, `RealizesBounded .exact` (`¬ReadsWidth`), and single-step
  `Memory.FramedTriple` specification for `fbCompactPureStepProg`.
* `frontier_fbCompactPureLoopProg`, `realizesBounded_fbCompactPureLoop`,
  `fbCompactPureLoopProg_spec`: frontier preservation, `RealizesBounded .exact` (`¬ReadsWidth`),
  and invariant-parameterized `Memory.FramedTriple` loop specification for `fbCompactPureLoopProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.FeistelQuotient

private theorem equivSwap_lt {i j n x : ℕ} (hi : i < n) (hj : j < n) (hx : x < n) :
    Equiv.swap i j x < n := by
  dsimp only [Equiv.swap_apply_def]
  split_ifs <;> assumption

private theorem sixteen_le_pow {w : ℕ} (h11 : 11 ≤ w) : 16 ≤ 2 ^ w :=
  le_trans (by decide : 16 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by decide) h11)

private theorem div_mod_block {k blk off : ℕ} (hk : 0 < k) (hoff : off < k) :
    (blk * k + off) / k = blk ∧ (blk * k + off) % k = off :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hoff, Nat.zero_add],
   by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]⟩

private theorem blk_read_lt_pow {mp : BlockPoolLayout} {w : ℕ} (hv : mp.Valid w)
    (mem : ℕ → ℕ) (idx : ℕ) : readPacked mp.blkBase mp.ptrBits mp.w mem idx < 2 ^ w :=
  Nat.lt_of_lt_of_le (readPacked_lt mp.blkBase mp.ptrBits mp.w mem idx)
    (Nat.pow_le_pow_right (by decide) hv.hptrBits)

private theorem sys_hdr_word_bounds {L : BlockPoolSysLayout} {w : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (hmem : Memory.WellFormed w s) :
    L.mp.hdrBase + 8 ≤ s.frontier ∧ s.frontier < 2 ^ w ∧ s.mem L.mp.hdrBase < 2 ^ w ∧
    16 ≤ 2 ^ w ∧ 0 < L.mp.K ∧ s.mem L.mp.hdrBase / L.mp.K ≤ s.mem L.mp.hdrBase ∧
    0 < L.io.pgL.w := by
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  exact ⟨hhb, hmem.frontier_fits, hmem.mem_fits L.mp.hdrBase,
    sixteen_le_pow hv.mp_valid.eleven_le_w, hv.mp_valid.K_pos, Nat.div_le_self _ _,
    hv.io_valid.hwEq ▸ hv.io_valid.hw⟩

private theorem ft_slotIoPopBack {io : SlotIoLayout} {w len : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : io.Valid w) (hfr : io.inFrontier s.frontier)
    (hinv : io.StateInv s.mem len) (hpos : 0 < len) :
    let slack' :=
      if io.usePaged = 0 ∨ (extractPageUnperm io.pgL s.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s (slotIoPopBackProg io) 1400 io.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
        io.StateInvWithSlack t.mem (len - 1) slack' ∧
        (∀ idx < len - 1, slotIoPairAt io t.mem idx = slotIoPairAt io s.mem idx) ∧
        (io.usePaged ≠ 0 →
          extractPageUnperm io.pgL t.mem =
            ((extractPageUnperm io.pgL s.mem).popBackSlot io.side).1 ∧
          (extractPagePair io.pgL t.mem).virtLen io.partner.side =
            (extractPagePair io.pgL s.mem).virtLen io.partner.side ∧
          (extractPagePair io.pgL t.mem).totalItems + 1 =
            (extractPagePair io.pgL s.mem).totalItems ∧
          ∀ idx < (extractPagePair io.pgL s.mem).virtLen io.partner.side,
            slotIoPairAt io.partner t.mem idx = slotIoPairAt io.partner s.mem idx) := by
  rcases hv.hwEq with rfl
  exact slotIoPopBackProg_framedTriple hwf hv hfr hinv hpos

/-! ## Section 1: Tail Pop and Slot Deletion -/

private def fbPopTailWriteProg : BlockPoolSysLayout × ℕ → Memory.Prog Unit
  | (L, last) => do
    slotIoPopBackProg L.io
    Memory.write L.mp.hdrBase last

private theorem frontier_fbPopTailWriteProg (L : BlockPoolSysLayout) (last : ℕ)
    (s : Memory.State) (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbPopTailWriteProg (L, last))).frontier = s.frontier := by
  unfold fbPopTailWriteProg
  rw [StateTransitionSpec.clientState_bind, clientState_write]
  exact (rwConfined_slotIoPopBackProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq

private theorem realizesBounded_fbPopTailWrite :
    RealizesBounded .exact fbPopTailWriteProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hpb := realizesBounded_slotIoPopBack
  realize
  all_goals
    rcases d with ⟨L, last⟩
    obtain ⟨hv, _, hioFr⟩ := h
    first | exact hv.io_valid | exact hioFr

private def fbPopTailAtProg : BlockPoolSysLayout × ℕ → Memory.Prog Unit
  | (L, p) => do
    let nSide ← Memory.read L.mp.hdrBase
    let fb0 ← Memory.read (L.mp.hdrBase + 1)
    if fb0 ≤ nSide / L.mp.K then
      let fbBase := fb0 * L.mp.K
      if fbBase ≤ p then
        if p < nSide then do
          let last := nSide - 1
          fbSwapTailSlotsProg ⟨L, fbBase, p - fbBase, last - fbBase⟩
          fbPopTailWriteProg (L, last)
        else pure ()
      else pure ()
    else pure ()

private theorem frontier_fbPopTailAtProg (L : BlockPoolSysLayout) (p : ℕ) (s : Memory.State)
    (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbPopTailAtProg (L, p))).frontier = s.frontier := by
  unfold fbPopTailAtProg
  iterate 2 rw [StateTransitionSpec.clientState_bind, clientState_read]
  dsimp only
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, frontier_fbPopTailWriteProg _ _ _ hw]
    exact frontier_fbSwapTailSlotsProg _ s hw
  all_goals rfl

private theorem realizesBounded_fbPopTailAt :
    RealizesBounded .exact fbPopTailAtProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hsw := realizesBounded_fbSwapTailSlots
  have hwr := realizesBounded_fbPopTailWrite
  realize
  all_goals
    rcases d with ⟨L, p⟩
    obtain ⟨hv, hfr⟩ := h
    obtain ⟨hhb, hfrW, hnsW, h2w, hK, hdivLe, hwIo⟩ := sys_hdr_word_bounds hv hfr hmem
    have hpW : p < 2 ^ w := hwords 27
    dsimp only [Fits, StateTransitionSpec.clientState] at *
    first
    | exact hv
    | exact hfr
    | exact hK.ne'
    | (rw [frontier_fbSwapTailSlotsProg _ s hwIo]
       exact hfr)
    | stride_omega

private theorem popTail_owner_eq {fb fb₁ : FallbackState} {k p last : ℕ}
    (hK : fb.K = k) (hK₁ : fb₁.K = k) (hblk₁ : fb₁.fullBlocks = fb.fullBlocks)
    (hob₁ : fb₁.ownerBlk = fb.ownerBlk)
    (hot₁ : fb₁.ownerTail =
      (PhysSwap.mk (p - fb.fullBlocks * k) (last - fb.fullBlocks * k)).apply fb.ownerTail)
    (hpGe : fb.fullBlocks * k ≤ p) (hlastGe : fb.fullBlocks * k ≤ last) (q : ℕ) :
    fb₁.owner q = (PhysSwap.mk p last).apply fb.owner q := by
  set fbBase := fb.fullBlocks * k
  rw [PhysSwap.apply_eq_swap]
  unfold FallbackState.owner
  rw [hblk₁, hK₁, hK, hob₁, hot₁, PhysSwap.apply_eq_swap]
  dsimp only [Equiv.swap_apply_def]
  split_ifs <;> first | rfl | omega

private theorem popTail_validWith {fb fb' : FallbackState} {maxT t₁ t₂ : ℕ}
    (hM : fb'.M = fb.M) (hK : fb'.K = fb.K) (hns : fb'.nSide = fb.nSide - 1)
    (hblk : fb'.fullBlocks = fb.fullBlocks) (hob : fb'.ownerBlk = fb.ownerBlk)
    (hot : fb'.ownerTail = (PhysSwap.mk t₁ t₂).apply fb.ownerTail)
    (hfb : fb.ValidWith maxT) (hlastGe : fb.fullBlocks * fb.K ≤ fb.nSide - 1)
    (ht₁ : t₁ < fb.tailLen) (ht₂ : t₂ < fb.tailLen) :
    fb'.ValidWith maxT where
  blocks_le := hblk.symm ▸ hK.symm ▸ hns.symm ▸ hlastGe
  tail_le := by
    have htl := hfb.tail_le
    simp only [FallbackState.tailLen, hns, hblk, hK] at htl ⊢
    omega
  blk_lt b hb := hM.symm ▸ hob.symm ▸ hfb.blk_lt b (hblk ▸ hb)
  tail_lt t ht := by
    rw [hot, PhysSwap.apply_eq_swap, hM]
    refine hfb.tail_lt _ (equivSwap_lt ht₁ ht₂ ?_)
    simp only [FallbackState.tailLen, hns, hblk, hK] at ht ⊢
    omega

private theorem popTail_partner {io : SlotIoLayout} {len slack' : ℕ} {m₀ m₁ m₂ m₃ : ℕ → ℕ}
    (hw : 0 < io.pgL.w) (hio₂ : io.StateInvWithSlack m₂ (len - 1) slack')
    (hioEq : ∀ a ∈ io.ownedSet, m₃ a = m₂ a) (hnz : io.usePaged ≠ 0)
    (hpg₁ : extractPageUnperm io.pgL m₁ = extractPageUnperm io.pgL m₀ ∧
      ∀ idx < (extractPagePair io.pgL m₀).virtLen io.partner.side,
        slotIoPairAt io.partner m₁ idx = slotIoPairAt io.partner m₀ idx)
    (hpg₂ : extractPageUnperm io.pgL m₂ = ((extractPageUnperm io.pgL m₁).popBackSlot io.side).1 ∧
      (extractPagePair io.pgL m₂).virtLen io.partner.side =
        (extractPagePair io.pgL m₁).virtLen io.partner.side ∧
      (extractPagePair io.pgL m₂).totalItems + 1 = (extractPagePair io.pgL m₁).totalItems ∧
      ∀ idx < (extractPagePair io.pgL m₁).virtLen io.partner.side,
        slotIoPairAt io.partner m₂ idx = slotIoPairAt io.partner m₁ idx) :
    (extractPagePair io.pgL m₃).virtLen io.partner.side =
      (extractPagePair io.pgL m₀).virtLen io.partner.side ∧
    (extractPagePair io.pgL m₃).totalItems + 1 = (extractPagePair io.pgL m₀).totalItems ∧
    ∀ idx < (extractPagePair io.pgL m₀).virtLen io.partner.side,
      slotIoPairAt io.partner m₃ idx = slotIoPairAt io.partner m₀ idx := by
  obtain ⟨hu₁, hp₁⟩ := hpg₁
  obtain ⟨_, hvl₂, htot₂, hp₂⟩ := hpg₂
  obtain ⟨hu₃, hp₃⟩ := io.partner_congr_of_outside hw hio₂ hioEq hnz
  have hst₁ : extractPagePair io.pgL m₁ = extractPagePair io.pgL m₀ :=
    congrArg PageUnpermState.st hu₁
  have hst₃ : extractPagePair io.pgL m₃ = extractPagePair io.pgL m₂ :=
    congrArg PageUnpermState.st hu₃
  refine ⟨by rw [hst₃, hvl₂, hst₁], by rw [hst₃, htot₂, hst₁], fun idx hidx => ?_⟩
  exact (hp₃ idx (hvl₂.symm ▸ hst₁.symm ▸ hidx)).trans
    ((hp₂ idx (hst₁.symm ▸ hidx)).trans (hp₁ idx hidx))

private theorem popTail_slack_eq {io : SlotIoLayout} {m₀ m₁ : ℕ → ℕ}
    (h : io.usePaged ≠ 0 → extractPageUnperm io.pgL m₁ = extractPageUnperm io.pgL m₀) :
    (if io.usePaged = 0 ∨ (extractPageUnperm io.pgL m₁).cleanPhase = 0 then 0 else 24) =
      if io.usePaged = 0 ∨ (extractPageUnperm io.pgL m₀).cleanPhase = 0 then 0 else 24 := by
  by_cases h0 : io.usePaged = 0
  · simp only [h0, true_or, ↓reduceIte]
  · simp only [h0, false_or, h h0]

private theorem popTail_refines {U V bBits : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {fb fb₁ fb₃ : FallbackState}
    {pr₀ pr₁ pr₃ : ℕ → ℕ × ℕ} {k p : ℕ} {u : Fin U}
    (href : PoolItemsRefines U V bBits hBkt fb.nSide fb.owner pr₀ s_abs)
    (hpos : 0 < fb.nSide) (hK : fb.K = k) (hK₁ : fb₁.K = k) (hK₃ : fb₃.K = k)
    (hblk₁ : fb₁.fullBlocks = fb.fullBlocks) (hob₁ : fb₁.ownerBlk = fb.ownerBlk)
    (hot₁ : fb₁.ownerTail =
      (PhysSwap.mk (p - fb.fullBlocks * k) (fb.nSide - 1 - fb.fullBlocks * k)).apply fb.ownerTail)
    (hblk₃ : fb₃.fullBlocks = fb.fullBlocks) (hob₃ : fb₃.ownerBlk = fb.ownerBlk)
    (hot₃ : fb₃.ownerTail = fb₁.ownerTail)
    (hpGe : fb.fullBlocks * k ≤ p) (hpLt : p < fb.nSide)
    (hpr₁ : ∀ q < fb.nSide, pr₁ q = (PhysSwap.mk p (fb.nSide - 1)).apply pr₀ q)
    (hpr₃ : ∀ q < fb.nSide - 1, pr₃ q = pr₁ q)
    (howP : fb.owner p = feistelBucket bBits hBkt u.val)
    (hprP : (pr₀ p).1 = keyQuotient bBits u.val) :
    PoolItemsRefines U V bBits hBkt (fb.nSide - 1) fb₃.owner pr₃
      (Function.update s_abs u none) := by
  set last := fb.nSide - 1
  have hlastLt := Nat.sub_lt hpos Nat.one_pos
  have how₁ : ∀ q < fb.nSide, fb₁.owner q = (PhysSwap.mk p last).apply fb.owner q := fun q _ =>
    popTail_owner_eq hK hK₁ hblk₁ hob₁ hot₁ hpGe (by omega) q
  exact ((href.apply_swap (sw := ⟨p, last⟩) hpLt hlastLt).congr how₁ hpr₁).pop_last hpos
    (by rw [how₁ last hlastLt, (PhysSwap.mk p last).apply_p₂, howP])
    (by rw [hpr₁ last hlastLt, (PhysSwap.mk p last).apply_p₂, hprP])
    (fun q _ => by
      rw [FallbackState.owner, FallbackState.owner, hblk₃, hblk₁, hK₃, hK₁, hob₃, hob₁, hot₃])
    hpr₃

private theorem fbPopTailAtProg_spec {U V bBits w maxT p : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hfb : (extractFallback L.mp s₀.mem).ValidWith maxT)
    (hmaxT : maxT ≤ 8 * L.mp.M * L.mp.K)
    (hio : L.io.StateInv s₀.mem (extractFallback L.mp s₀.mem).nSide)
    (href : PoolItemsRefines U V bBits hBkt (extractFallback L.mp s₀.mem).nSide
      (extractFallback L.mp s₀.mem).owner (slotIoPairAt L.io s₀.mem) s_abs)
    (hpGe : (extractFallback L.mp s₀.mem).fullBlocks * L.mp.K ≤ p)
    (hpLt : p < (extractFallback L.mp s₀.mem).nSide)
    (u : Fin U)
    (howP : (extractFallback L.mp s₀.mem).owner p = feistelBucket bBits hBkt u.val)
    (hprP : (slotIoPairAt L.io s₀.mem p).1 = keyQuotient bBits u.val) :
    let fb := extractFallback L.mp s₀.mem
    let slack' :=
      if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀ (fbPopTailAtProg (L, p)) 1495 L.OwnsAddr fun r t =>
      let fb' := extractFallback L.mp t.mem
      r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ fb'.nSide = fb.nSide - 1 ∧
      fb'.ValidWith maxT ∧ L.io.StateInvWithSlack t.mem (fb.nSide - 1) slack' ∧
      PoolItemsRefines U V bBits hBkt (fb.nSide - 1) fb'.owner (slotIoPairAt L.io t.mem)
        (Function.update s_abs u none) ∧
      (L.io.usePaged ≠ 0 →
        (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side =
          (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side ∧
        (extractPagePair L.io.pgL t.mem).totalItems + 1 =
          (extractPagePair L.io.pgL s₀.mem).totalItems ∧
        ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
          slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  set fb := extractFallback L.mp s₀.mem
  set fbBase := fb.fullBlocks * L.mp.K
  set last := fb.nSide - 1
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  have hK := hv.mp_valid.K_pos
  have hdiv : fb.fullBlocks ≤ fb.nSide / L.mp.K := by
    have hbl := hfb.blocks_le
    stride_omega
  have ht₁ : p - fbBase < fb.tailLen := Nat.sub_lt_sub_right hpGe hpLt
  have ht₂ : last - fbBase < fb.tailLen := Nat.sub_lt_sub_right (by omega) (by omega)
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  unfold fbPopTailAtProg fbPopTailWriteProg
  iterate 2 framed_triple_step
  dsimp only
  rw [show s₀.mem (L.mp.hdrBase + 1) = fb.fullBlocks from rfl,
    show s₀.mem L.mp.hdrBase = fb.nSide from rfl, ite_eq_left hdiv, ite_eq_left hpGe,
    ite_eq_left hpLt]
  have hsw := fbSwapTailSlotsProg_spec (args := ⟨L, fbBase, p - fbBase, last - fbBase⟩) hwf hv hfr
    hio (ht₁.trans_le (hfb.tail_le.trans hmaxT)) (ht₂.trans_le (hfb.tail_le.trans hmaxT))
    (show fbBase + (p - fbBase) < fb.nSide by omega)
    (show fbBase + (last - fbBase) < fb.nSide by omega)
  dsimp only at hsw
  refine (hsw.call (c₂ := 1401) (Set.union_subset (fun _ ha => Or.inl (Or.inr ha))
    Set.subset_union_right) fun _ s₁ ⟨_, hwf₁, hfr₁, hfb₁, hio₁, harr₁, hpg₁⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  have hpb := ft_slotIoPopBack hwf₁ hv.io_valid (hfr₁.symm ▸ hfr.2) hio₁ (by omega)
  dsimp only at hpb
  refine hpb.call (c₂ := 1) Set.subset_union_right
    fun _ s₂ ⟨_, hwf₂, hfr₂, hio₂Raw, harr₂, hpg₂⟩ hm₁₂ => ?_
  have hio₂ := popTail_slack_eq (fun hnz => (hpg₁ hnz).1) ▸ hio₂Raw
  have hlastFit : Fits w last := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (hwf.mem_fits L.mp.hdrBase)
  refine ((Memory.FramedTriple.write (S := L.mp.hdrReg)
    (Q := fun r t => r = () ∧ t = ⟨Function.update s₂.mem L.mp.hdrBase last, s₂.frontier⟩)
    (hfr₂.symm ▸ hfr₁.symm ▸ by omega) hlastFit
    (Set.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right (by decide)⟩) ⟨rfl, rfl⟩).wellFormed
    hwf₂).weaken (fun _ ha => Or.inl (L.mp.reg_sub_fp.1 ha)) fun _ _ ⟨⟨_, ht⟩, hwf₃⟩ _ => ?_
  subst ht
  have hfb₂ : extractFallback L.mp s₂.mem = extractFallback L.mp s₁.mem :=
    extractFallback_congr hv.mp_valid.w_pos fun a ha =>
      hm₁₂.2 a (hfr₁.symm ▸ hfr.1 a ha) (Set.disjoint_left.mp hv.disjoint ha)
  have hfb₃ := (extractFallback_writeNSide (val := last) hv.mp_valid (mem := s₂.mem)).trans
    (by rw [hfb₂, hfb₁])
  have hioEq : ∀ a ∈ L.io.ownedSet, Function.update s₂.mem L.mp.hdrBase last a = s₂.mem a :=
    fun a ha => Function.update_of_ne (fun (he : a = L.mp.hdrBase) => Set.disjoint_left.mp
      hv.disjoint (he ▸ L.mp.reg_sub_fp.1 ⟨le_rfl, Nat.lt_add_of_pos_right (by decide)⟩) ha) _ _
  obtain ⟨hio₃, harr₃⟩ := L.io.congr_of_outside hwIo hio₂ hioEq
  set m₃ := Function.update s₂.mem L.mp.hdrBase last
  refine ⟨rfl, hwf₃, hfr₂.trans hfr₁, congrArg FallbackState.nSide hfb₃,
    popTail_validWith (fb := fb) (fb' := extractFallback L.mp m₃) rfl rfl
      (congrArg FallbackState.nSide hfb₃) (by rw [hfb₃]) (by rw [hfb₃])
      (congrArg FallbackState.ownerTail hfb₃) hfb (show fbBase ≤ last by omega) ht₁ ht₂, hio₃,
    popTail_refines (fb := fb) (fb₁ := extractFallback L.mp s₁.mem)
      (fb₃ := extractFallback L.mp m₃) href (by omega) rfl rfl rfl (by rw [hfb₁]) (by rw [hfb₁])
      (congrArg FallbackState.ownerTail hfb₁) (by rw [hfb₃]) (by rw [hfb₃])
      ((congrArg FallbackState.ownerTail hfb₃).trans (congrArg FallbackState.ownerTail hfb₁).symm)
      hpGe hpLt
      (fun q hq => by rw [harr₁ q hq, Nat.add_sub_of_le hpGe, Nat.add_sub_of_le (by omega)])
      (fun q hq => (harr₃ q hq).trans (harr₂ q hq)) howP hprP,
    fun hnz => popTail_partner hwIo hio₂ hioEq hnz (hpg₁ hnz) (hpg₂ hnz)⟩

private def fbDemotePopRunProg : (BlockPoolSysLayout × ℕ) × ℕ → Memory.Prog Unit
  | ((L, blk), off) => do
    let fb1 ← Memory.read (L.mp.hdrBase + 1)
    let nSide ← Memory.read L.mp.hdrBase
    if blk < fb1 then
      if fb1 ≤ nSide / L.mp.K then do
        fbDemoteBlkProg (L, blk)
        fbPopTailAtProg (L, (fb1 - 1) * L.mp.K + off)
      else pure ()
    else pure ()

private theorem frontier_fbDemotePopRunProg (L : BlockPoolSysLayout) (blk off : ℕ)
    (s : Memory.State) (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbDemotePopRunProg ((L, blk), off))).frontier = s.frontier := by
  unfold fbDemotePopRunProg
  iterate 2 rw [StateTransitionSpec.clientState_bind, clientState_read]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, frontier_fbPopTailAtProg _ _ _ hw]
    exact frontier_fbDemoteBlkProg _ s hw
  all_goals rfl

private theorem realizesBounded_fbDemotePopRun :
    RealizesBounded .exact fbDemotePopRunProg
      (WordEncoding.encode (α := (BlockPoolSysLayout × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, _), off) s => L.Valid w ∧ L.inFrontier s.frontier ∧ off < L.mp.K)
      (fun _ _ => 0) := by
  have hdb := realizesBounded_fbDemoteBlk
  have hpt := realizesBounded_fbPopTailAt
  realize
  all_goals
    rcases d with ⟨⟨L, blk⟩, off⟩
    obtain ⟨hv, hfr, hoff⟩ := h
    obtain ⟨hhb, hfrW, hnsW, h2w, hK, hdivLe, hwIo⟩ := sys_hdr_word_bounds hv hfr hmem
    dsimp only [Fits, StateTransitionSpec.clientState] at *
    first
    | exact hv
    | exact hfr
    | exact hK.ne'
    | (rw [frontier_fbDemoteBlkProg (L, blk) s hwIo]
       exact hfr)
    | stride_omega

/-- Delete any live fallback slot `hitP < nSide`: tail slots delegate directly to
`fbPopTailAtProg`, while full-block slots run `fbMaybePromoteProg`, demote `hitP / L.mp.K` via
`fbDemoteBlkProg`, and pop the relocated slot (`¬ReadsWidth`, frame `L.OwnsAddr`). -/
def fbDeleteSlotProg : BlockPoolSysLayout × ℕ → Memory.Prog Unit
  | (L, hitP) => do
    let fb0 ← Memory.read (L.mp.hdrBase + 1)
    let blk := hitP / L.mp.K
    let off := hitP % L.mp.K
    if blk < fb0 then do
      fbMaybePromoteProg L
      fbDemotePopRunProg ((L, blk), off)
    else
      fbPopTailAtProg (L, hitP)

/-- `fbDeleteSlotProg` preserves `s.frontier`. -/
theorem frontier_fbDeleteSlotProg (x : BlockPoolSysLayout × ℕ) (s : Memory.State)
    (hw : 0 < x.1.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbDeleteSlotProg x)).frontier = s.frontier := by
  rcases x with ⟨L, hitP⟩
  unfold fbDeleteSlotProg
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  dsimp only
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, frontier_fbDemotePopRunProg _ _ _ _ hw]
    exact frontier_fbMaybePromoteProg L s hw
  · exact frontier_fbPopTailAtProg L hitP s hw

/-- Parameter-free `RealizesBounded .exact` certificate for `fbDeleteSlotProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fbDeleteSlot :
    RealizesBounded .exact fbDeleteSlotProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hmp := realizesBounded_fbMaybePromote
  have hrun := realizesBounded_fbDemotePopRun
  have hpt := realizesBounded_fbPopTailAt
  realize
  all_goals
    rcases d with ⟨L, hitP⟩
    obtain ⟨hv, hmpFr, hioFr⟩ := h
    obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hmpFr
    have hfrW := hmem.frontier_fits
    have hpW : hitP < 2 ^ w := hwords 27
    have h2w := sixteen_le_pow hv.mp_valid.eleven_le_w
    have hK := hv.mp_valid.K_pos
    have hKlt : L.mp.K < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hv.mp_valid.hM))
        hv.mp_valid.fit_tailOwner
    have hdivLe : hitP / L.mp.K ≤ hitP := Nat.div_le_self _ _
    have hmodLt : hitP % L.mp.K < L.mp.K := Nat.mod_lt hitP hK
    have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
    dsimp only [Fits, StateTransitionSpec.clientState] at *
    first
    | exact hv
    | exact ⟨hmpFr, hioFr⟩
    | exact hK.ne'
    | exact hmodLt
    | (rw [frontier_fbMaybePromoteProg L s hwIo]
       exact ⟨hmpFr, hioFr⟩)
    | omega

private theorem deleteSlot_partner {io : SlotIoLayout} {m₀ m₁ m₂ m₃ : ℕ → ℕ}
    (hpg₁ : extractPageUnperm io.pgL m₁ = extractPageUnperm io.pgL m₀ ∧
      ∀ idx < (extractPagePair io.pgL m₀).virtLen io.partner.side,
        slotIoPairAt io.partner m₁ idx = slotIoPairAt io.partner m₀ idx)
    (hpg₂ : extractPageUnperm io.pgL m₂ = extractPageUnperm io.pgL m₁ ∧
      ∀ idx < (extractPagePair io.pgL m₁).virtLen io.partner.side,
        slotIoPairAt io.partner m₂ idx = slotIoPairAt io.partner m₁ idx)
    (hpg₃ : (extractPagePair io.pgL m₃).virtLen io.partner.side =
        (extractPagePair io.pgL m₂).virtLen io.partner.side ∧
      (extractPagePair io.pgL m₃).totalItems + 1 = (extractPagePair io.pgL m₂).totalItems ∧
      ∀ idx < (extractPagePair io.pgL m₂).virtLen io.partner.side,
        slotIoPairAt io.partner m₃ idx = slotIoPairAt io.partner m₂ idx) :
    (extractPagePair io.pgL m₃).virtLen io.partner.side =
      (extractPagePair io.pgL m₀).virtLen io.partner.side ∧
    (extractPagePair io.pgL m₃).totalItems + 1 = (extractPagePair io.pgL m₀).totalItems ∧
    ∀ idx < (extractPagePair io.pgL m₀).virtLen io.partner.side,
      slotIoPairAt io.partner m₃ idx = slotIoPairAt io.partner m₀ idx := by
  have hst₁ : extractPagePair io.pgL m₁ = extractPagePair io.pgL m₀ :=
    congrArg PageUnpermState.st hpg₁.1
  have hst₂ : extractPagePair io.pgL m₂ = extractPagePair io.pgL m₁ :=
    congrArg PageUnpermState.st hpg₂.1
  have hst := hst₂.trans hst₁
  obtain ⟨hvl₃, htot₃, hp₃⟩ := hpg₃
  exact ⟨hst ▸ hvl₃, hst ▸ htot₃, fun idx hidx =>
    (hp₃ idx (hst.symm ▸ hidx)).trans ((hpg₂.2 idx (hst₁.symm ▸ hidx)).trans (hpg₁.2 idx hidx))⟩

private theorem fb_fullBlocks_lt_of_tail {fb : FallbackState} {maxBlks : ℕ}
    (hM : 1 ≤ fb.M) (hbl : fb.fullBlocks * fb.K ≤ fb.nSide) (hfit : fb.nSide ≤ maxBlks * fb.K)
    (hgt : 5 * fb.M * fb.K < fb.tailLen) : fb.fullBlocks < maxBlks := by
  have hK5 : fb.K ≤ 5 * fb.M * fb.K :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hM)
  dsimp only [FallbackState.tailLen] at hgt
  refine Nat.lt_of_mul_lt_mul_right (a := fb.K) (by omega)

private theorem deleteSlot_full_branch {U V bBits w hitP : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hfb : (extractFallback L.mp s₀.mem).Valid)
    (hltBlk : hitP / L.mp.K < (extractFallback L.mp s₀.mem).fullBlocks)
    (hnsFit : (extractFallback L.mp s₀.mem).nSide ≤ L.mp.maxBlks * L.mp.K)
    (hio : L.io.StateInv s₀.mem (extractFallback L.mp s₀.mem).nSide)
    (href : PoolItemsRefines U V bBits hBkt (extractFallback L.mp s₀.mem).nSide
      (extractFallback L.mp s₀.mem).owner (slotIoPairAt L.io s₀.mem) s_abs)
    (u : Fin U)
    (howP : (extractFallback L.mp s₀.mem).owner hitP = feistelBucket bBits hBkt u.val)
    (hprP : (slotIoPairAt L.io s₀.mem hitP).1 = keyQuotient bBits u.val) :
    let fb := extractFallback L.mp s₀.mem
    let tl := fb.tailLen
    let slack' :=
      if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀
      (fbMaybePromoteProg L >>= fun _ => fbDemotePopRunProg ((L, hitP / L.mp.K), hitP % L.mp.K))
      ((3 * tl + 1) * L.mp.M + (3 * tl + 179) * L.mp.K + 7 * (tl - L.mp.K) + 7 * tl + 1521)
      L.OwnsAddr fun r t =>
        let fb' := extractFallback L.mp t.mem
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ fb'.nSide = fb.nSide - 1 ∧
        fb'.Valid ∧ L.io.StateInvWithSlack t.mem (fb.nSide - 1) slack' ∧
        PoolItemsRefines U V bBits hBkt (fb.nSide - 1) fb'.owner (slotIoPairAt L.io t.mem)
          (Function.update s_abs u none) ∧
        (L.io.usePaged ≠ 0 →
          (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side =
            (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side ∧
          (extractPagePair L.io.pgL t.mem).totalItems + 1 =
            (extractPagePair L.io.pgL s₀.mem).totalItems ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  set fb := extractFallback L.mp s₀.mem
  have hK := hv.mp_valid.K_pos
  have hoff : hitP % L.mp.K < L.mp.K := Nat.mod_lt hitP hK
  have hdmEq : hitP / L.mp.K * L.mp.K + hitP % L.mp.K = hitP :=
    (congrArg (· + hitP % L.mp.K) (Nat.mul_comm _ _)).trans (Nat.div_add_mod _ _)
  have hmp := fbMaybePromoteProg_spec hwf hv hfr hfb
    (fb_fullBlocks_lt_of_tail hv.mp_valid.hM hfb.blocks_le hnsFit) hio href
  have hfbEq : extractFallback L.mp s₀.mem = fb := rfl
  have hcost : (3 * fb.tailLen + 93) * L.mp.K + 86 * L.mp.K = (3 * fb.tailLen + 179) * L.mp.K :=
    (Nat.add_mul _ _ _).symm
  dsimp only at hmp
  rw [hfbEq] at hmp
  refine (hmp.call (c₂ := 7 * fb.tailLen + 86 * L.mp.K + 1512) Set.Subset.rfl
    fun _ s₁ ⟨_, hwf₁, hfr₁, hns₁, hblkLe₁, htl₁, hval₁, hio₁, href₁, hlow₁, hpg₁⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  set fb1 := (extractFallback L.mp s₁.mem).fullBlocks
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  have hblkLt₁ : hitP / L.mp.K < fb1 := hltBlk.trans_le hblkLe₁
  have hfb1Le : fb1 ≤ L.mp.maxBlks :=
    Nat.le_of_mul_le_mul_right (hval₁.blocks_le.trans (hns₁.symm ▸ hnsFit)) hK
  have hfb1Div : fb1 ≤ fb.nSide / L.mp.K :=
    (Nat.le_div_iff_mul_le hK).mpr (hval₁.blocks_le.trans hns₁.le)
  unfold fbDemotePopRunProg
  iterate 2 framed_triple_step
  rw [show s₁.mem (L.mp.hdrBase + 1) = fb1 from rfl, show s₁.mem L.mp.hdrBase = fb.nSide from hns₁,
    ite_eq_left hblkLt₁, ite_eq_left hfb1Div]
  have h68 : 6 * L.mp.M * L.mp.K ≤ 8 * L.mp.M * L.mp.K := Nat.mul_le_mul_right _ (by omega)
  have hdm := fbDemoteBlkProg_spec hwf₁ hv (hfr₁.symm ▸ hfr) hval₁ h68 hfb1Le htl₁ hblkLt₁
    (hns₁.symm ▸ hio₁) (hns₁.symm ▸ href₁)
  have htlLe : (extractFallback L.mp s₁.mem).tailLen ≤ fb.tailLen := by
    have hbm : fb.fullBlocks * L.mp.K ≤ fb1 * L.mp.K := Nat.mul_le_mul_right L.mp.K hblkLe₁
    change (extractFallback L.mp s₁.mem).nSide - fb1 * L.mp.K ≤ fb.nSide - fb.fullBlocks * L.mp.K
    rw [hns₁]
    omega
  dsimp only at hdm
  refine (hdm.call (c₂ := 1495) Set.Subset.rfl
    fun _ s₂ ⟨_, hwf₂, hfr₂, hns₂, hblk₂, hval₂, hio₂, href₂, hslot₂, hpg₂⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  have hsplit : (fb1 - 1) * L.mp.K + L.mp.K = fb1 * L.mp.K := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.one_le_of_lt hblkLt₁)]
  have hb₁ : fb1 * L.mp.K ≤ (extractFallback L.mp s₁.mem).nSide := hval₁.blocks_le
  have hlsLt : (fb1 - 1) * L.mp.K + hitP % L.mp.K < (extractFallback L.mp s₂.mem).nSide := by
    rw [hns₂]
    omega
  obtain ⟨hprLs, howLs⟩ := hslot₂ (hitP % L.mp.K) hoff
  obtain ⟨hprLo, howLo⟩ := hlow₁ hitP ((Nat.div_lt_iff_lt_mul hK).mp hltBlk)
  have hpt := fbPopTailAtProg_spec hwf₂ hv (hfr₂.symm ▸ hfr₁.symm ▸ hfr) hval₂ h68
    (hns₂.symm ▸ hio₂) (hns₂.symm ▸ href₂) (hblk₂ ▸ Nat.le_add_right _ _) hlsLt u
    ((hdmEq ▸ howLs).trans (howLo.trans howP))
    ((congrArg Prod.fst ((hdmEq ▸ hprLs).trans hprLo)).trans hprP)
  dsimp only at hpt
  have hsl := (popTail_slack_eq (fun hnz => (hpg₂ hnz).1)).trans
    (popTail_slack_eq (fun hnz => (hpg₁ hnz).1))
  refine hpt.mono le_rfl fun r t ⟨hr, hwf₃, hfr₃, hns₃, hval₃, hio₃, href₃, hpg₃⟩ => ?_
  rw [hns₂, hns₁] at hns₃ hio₃ href₃
  exact ⟨hr, hwf₃, hfr₃.trans (hfr₂.trans hfr₁), hns₃, hval₃, hsl ▸ hio₃, href₃,
    fun hnz => deleteSlot_partner (hpg₁ hnz) (hpg₂ hnz) (hpg₃ hnz)⟩

/-- `Memory.FramedTriple` specification for `fbDeleteSlotProg` (frame `L.OwnsAddr`). Requires
`nSide ≤ L.mp.maxBlks * L.mp.K` only when `hitP` lies in a full block
(`hitP / L.mp.K < fullBlocks`). -/
theorem fbDeleteSlotProg_spec {U V bBits w hitP : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hfb : (extractFallback L.mp s₀.mem).Valid)
    (hnsFit : hitP / L.mp.K < (extractFallback L.mp s₀.mem).fullBlocks →
      (extractFallback L.mp s₀.mem).nSide ≤ L.mp.maxBlks * L.mp.K)
    (hio : L.io.StateInv s₀.mem (extractFallback L.mp s₀.mem).nSide)
    (href : PoolItemsRefines U V bBits hBkt (extractFallback L.mp s₀.mem).nSide
      (extractFallback L.mp s₀.mem).owner (slotIoPairAt L.io s₀.mem) s_abs)
    (hpLt : hitP < (extractFallback L.mp s₀.mem).nSide)
    (u : Fin U)
    (howP : (extractFallback L.mp s₀.mem).owner hitP = feistelBucket bBits hBkt u.val)
    (hprP : (slotIoPairAt L.io s₀.mem hitP).1 = keyQuotient bBits u.val) :
    let fb := extractFallback L.mp s₀.mem
    let tl := fb.tailLen
    let slack' :=
      if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀ (fbDeleteSlotProg (L, hitP))
      ((3 * tl + 1) * L.mp.M + (3 * tl + 179) * L.mp.K + 7 * (tl - L.mp.K) + 7 * tl + 1522)
      L.OwnsAddr fun r t =>
        let fb' := extractFallback L.mp t.mem
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ fb'.nSide = fb.nSide - 1 ∧
        fb'.Valid ∧ L.io.StateInvWithSlack t.mem (fb.nSide - 1) slack' ∧
        PoolItemsRefines U V bBits hBkt (fb.nSide - 1) fb'.owner (slotIoPairAt L.io t.mem)
          (Function.update s_abs u none) ∧
        (L.io.usePaged ≠ 0 →
          (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side =
            (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side ∧
          (extractPagePair L.io.pgL t.mem).totalItems + 1 =
            (extractPagePair L.io.pgL s₀.mem).totalItems ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  unfold fbDeleteSlotProg
  framed_triple_step
  dsimp only
  rw [show s₀.mem (L.mp.hdrBase + 1) = (extractFallback L.mp s₀.mem).fullBlocks from rfl]
  by_cases hltBlk : hitP / L.mp.K < (extractFallback L.mp s₀.mem).fullBlocks
  · rw [ite_eq_left hltBlk]
    exact deleteSlot_full_branch hwf hv hfr hfb hltBlk (hnsFit hltBlk) hio href u howP hprP
  · rw [ite_eq_right hltBlk]
    have hK := hv.mp_valid.K_pos
    have hpGe : (extractFallback L.mp s₀.mem).fullBlocks * L.mp.K ≤ hitP :=
      Nat.le_of_not_lt fun h => hltBlk ((Nat.div_lt_iff_lt_mul hK).mpr h)
    have h68 : 6 * L.mp.M * L.mp.K ≤ 8 * L.mp.M * L.mp.K := Nat.mul_le_mul_right _ (by omega)
    exact (fbPopTailAtProg_spec hwf hv hfr hfb h68 hio href hpGe hpLt u howP hprP).mono
      (by omega) fun _ _ h => h

/-! ## Section 2: Permutation Transfer, `topSwap` Undo, and Pure-Slab Compaction -/

/-- Transport `PoolItemsRefines` along any pair of mutual inverses `(σ, σInv)` preserving the
prefix `[0, nSide)`. -/
theorem PoolItemsRefines.comp_perm {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow ow' : ℕ → ℕ} {pr pr' : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs)
    (σ σInv : ℕ → ℕ)
    (hleft : ∀ p < nSide, σInv (σ p) = p)
    (hright : ∀ q < nSide, σ (σInv q) = q)
    (hlt : ∀ p < nSide, σ p < nSide)
    (hltInv : ∀ q < nSide, σInv q < nSide)
    (how : ∀ p < nSide, ow' p = ow (σ p))
    (hpr : ∀ p < nSide, pr' p = pr (σ p)) :
    PoolItemsRefines U V bBits hBkt nSide ow' pr' s_abs where
  slot_valid p hp := by
    rw [how p hp, hpr p hp]
    exact h.slot_valid _ (hlt p hp)
  slot_inj p₁ hp₁ p₂ hp₂ he1 he2 := by
    rw [how p₁ hp₁, how p₂ hp₂] at he1
    rw [hpr p₁ hp₁, hpr p₂ hp₂] at he2
    have hσ := congrArg σInv (h.slot_inj _ (hlt p₁ hp₁) _ (hlt p₂ hp₂) he1 he2)
    rwa [hleft p₁ hp₁, hleft p₂ hp₂] at hσ
  models u v := by
    rw [h.models u v]
    constructor
    · rintro ⟨q, hq, h1, h2, h3⟩
      refine ⟨σInv q, hltInv q hq, ?_, ?_, ?_⟩
      · rw [how _ (hltInv q hq), hright q hq]
        exact h1
      · rw [hpr _ (hltInv q hq), hright q hq]
        exact h2
      · rw [hpr _ (hltInv q hq), hright q hq]
        exact h3
    · rintro ⟨p, hp, h1, h2, h3⟩
      rw [how p hp] at h1
      rw [hpr p hp] at h2 h3
      exact ⟨σ p, hlt p hp, h1, h2, h3⟩

/-- Undo an active partial top-boundary swap (`hdrBase + 4 = 1`) by reverting the swapped
`topSwapCur`-slot prefix between `topSwapSrc * K` and `topSwapDst * K` via `fbSwapRangeProg` and
clearing `topSwapAct` to `0` (`¬ReadsWidth`, frame `L.OwnsAddr`). -/
def fbUndoTopSwapProg (L : BlockPoolSysLayout) : Memory.Prog Unit := do
  let act ← Memory.read (L.mp.hdrBase + 4)
  if act = 1 then do
    let nSide ← Memory.read L.mp.hdrBase
    let src ← Memory.read (L.mp.hdrBase + 5)
    let dst ← Memory.read (L.mp.hdrBase + 6)
    let cur ← Memory.read (L.mp.hdrBase + 7)
    let k := L.mp.K
    if src ≤ nSide / k then
      if dst ≤ nSide / k then do
        fbSwapRangeProg ⟨L, src * k, dst * k, cur⟩
        Memory.write (L.mp.hdrBase + 4) 0
      else pure ()
    else pure ()
  else pure ()

/-- `fbUndoTopSwapProg` preserves `s.frontier`. -/
theorem frontier_fbUndoTopSwapProg (L : BlockPoolSysLayout) (s : Memory.State)
    (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbUndoTopSwapProg L)).frontier = s.frontier := by
  unfold fbUndoTopSwapProg
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  dsimp only
  split_ifs
  · iterate 4 rw [StateTransitionSpec.clientState_bind, clientState_read]
    split_ifs
    · rw [StateTransitionSpec.clientState_bind, clientState_write]
      exact frontier_fbSwapRangeProg _ s hw
    all_goals rfl
  · rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fbUndoTopSwapProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fbUndoTopSwap :
    RealizesBounded .exact fbUndoTopSwapProg
      (WordEncoding.encode (α := BlockPoolSysLayout)) (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hsr := realizesBounded_fbSwapRange
  realize
  all_goals
    obtain ⟨hv, hfr⟩ := h
    obtain ⟨hhb, hfrW, hnsW, h2w, hK, hdivLe, _⟩ := sys_hdr_word_bounds hv hfr hmem
    dsimp only [Fits, StateTransitionSpec.clientState] at *
    first | exact hv | exact hfr | exact hK.ne' | stride_omega

private theorem blockPoolRep_clear_topSwap {w : ℕ} {mp : BlockPoolLayout} {bp : BlockPoolState}
    {m m₀ : ℕ → ℕ} (hval : mp.Valid w) (hmFits : ∀ j < 8, Fits w (m (mp.hdrBase + j)))
    (hcv : bp.CoreValid)
    (habs : (mp.packedLayout hval).abs m =
      Function.update ((mp.packedLayout hval).abs m₀) (.hdr 4) 0)
    (hm₀ : BlockPoolRep mp bp m₀) (hm₀Fits : ∀ j < 8, Fits w (m₀ (mp.hdrBase + j))) :
    BlockPoolRep mp { bp with topSwapAct := 0 } m := by
  have hh : ∀ j < 8, m (mp.hdrBase + j) = (mp.packedLayout hval).abs m (.hdr j) :=
    fun j hj => (mp.abs_hdr hval hj (hval.hwEq ▸ hmFits j hj)).symm
  have h03 : ∀ j < 4, m (mp.hdrBase + j) = m₀ (mp.hdrBase + j) := fun j hj => by
    have hne : (.hdr j : BlockPoolCell) ≠ .hdr 4 := fun h => by
      cases h
      omega
    rw [hh j (by omega), habs, Function.update_of_ne hne,
      mp.abs_hdr hval (by omega) (hval.hwEq ▸ hm₀Fits j (by omega))]
  have h4 : m (mp.hdrBase + 4) = 0 := by rw [hh 4 (by decide), habs, Function.update_self]
  have h5 : m (mp.hdrBase + 5) = bp.topSwapSrc := by
    rw [hh 5 (by decide), habs, Function.update_of_ne (fun h => by cases h),
      mp.abs_hdr hval (by decide) (hval.hwEq ▸ hm₀Fits 5 (by decide)), hm₀.hdr_topSwapSrc]
  have h6 : m (mp.hdrBase + 6) = bp.topSwapDst := by
    rw [hh 6 (by decide), habs, Function.update_of_ne (fun h => by cases h),
      mp.abs_hdr hval (by decide) (hval.hwEq ▸ hm₀Fits 6 (by decide)), hm₀.hdr_topSwapDst]
  have h7 : m (mp.hdrBase + 7) = bp.topSwapCur := by
    rw [hh 7 (by decide), habs, Function.update_of_ne (fun h => by cases h),
      mp.abs_hdr hval (by decide) (hval.hwEq ▸ hm₀Fits 7 (by decide)), hm₀.hdr_topSwapCur]
  exact BlockPoolRep.of_nonHdr_abs hval hcv hm₀ h03 h4 h5 h6 h7 fun c hc _ => by
    rw [habs, Function.update_of_ne (hc 4)]

private theorem topSwap_range_disj {src dst bFull cur k nSide : ℕ}
    (hcur : cur < k) (hsrc : src < bFull) (hdst : dst < bFull) (hne : src ≠ dst)
    (hbf : bFull * k ≤ nSide) :
    src * k + cur ≤ nSide ∧ dst * k + cur ≤ nSide ∧
      (src * k = dst * k ∨ src * k + cur ≤ dst * k ∨ dst * k + cur ≤ src * k) := by
  refine ⟨by stride_omega, by stride_omega, ?_⟩
  rcases lt_trichotomy src dst with hlt | heq | hgt
  · exact Or.inr (Or.inl (by stride_omega))
  · exact absurd heq hne
  · exact Or.inr (Or.inr (by stride_omega))

private theorem div_mod_range_hit {a b cur k p : ℕ} (hk : 0 < k) (hcur : cur < k)
    (hr : a * k ≤ p ∧ p < a * k + cur) :
    p / k = a ∧ p % k = p - a * k ∧ p - a * k < cur ∧
    (b * k + (p - a * k)) / k = b ∧ (b * k + (p - a * k)) % k = p - a * k := by
  have hoff : p - a * k < k := by omega
  have h1 := div_mod_block hk hoff (blk := a)
  have h2 := div_mod_block hk hoff (blk := b)
  rw [Nat.add_sub_of_le hr.1] at h1
  exact ⟨h1.1, h1.2, by omega, h2.1, h2.2⟩

private theorem undoTopSwap_effBlk_eq {bp : BlockPoolState} {k : ℕ} (hk : 0 < k)
    (hact1 : bp.topSwapAct = 1) (hcurK : bp.topSwapCur < k) (p : ℕ) :
    let σ := swapRangeIdx (bp.topSwapSrc * k) (bp.topSwapDst * k) bp.topSwapCur
    p / k = bp.effBlk (σ p / k) (σ p % k) ∧ p % k = σ p % k := by
  dsimp only
  unfold swapRangeIdx BlockPoolState.effBlk
  by_cases h1 : bp.topSwapSrc * k ≤ p ∧ p < bp.topSwapSrc * k + bp.topSwapCur
  · obtain ⟨hpd, hpm, hlt, hqd, hqm⟩ := div_mod_range_hit (b := bp.topSwapDst) hk hcurK h1
    rw [ite_eq_left h1, hpd, hpm, hqd, hqm, ite_eq_left ⟨hact1, hlt⟩, Equiv.swap_apply_right]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : bp.topSwapDst * k ≤ p ∧ p < bp.topSwapDst * k + bp.topSwapCur
    · obtain ⟨hpd, hpm, hlt, hqd, hqm⟩ := div_mod_range_hit (b := bp.topSwapSrc) hk hcurK h2
      rw [ite_eq_left h2, hpd, hpm, hqd, hqm, ite_eq_left ⟨hact1, hlt⟩, Equiv.swap_apply_left]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right h2]
      refine ⟨?_, rfl⟩
      by_cases hc : bp.topSwapAct = 1 ∧ p % k < bp.topSwapCur
      · have hpDm : p / k * k + p % k = p :=
          (congrArg (· + p % k) (Nat.mul_comm _ _)).trans (Nat.div_add_mod p k)
        have hns : p / k ≠ bp.topSwapSrc := fun he =>
          have h : bp.topSwapSrc * k + p % k = p := he ▸ hpDm
          h1 ⟨by omega, by omega⟩
        have hnd : p / k ≠ bp.topSwapDst := fun he =>
          have h : bp.topSwapDst * k + p % k = p := he ▸ hpDm
          h2 ⟨by omega, by omega⟩
        rw [ite_eq_left hc, Equiv.swap_apply_of_ne_of_ne hns hnd]
      · rw [ite_eq_right hc]

private theorem undoTopSwap_active {U V bBits w slack : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hcv : bp.CoreValid) (hrep : BlockPoolRep L.mp bp s₀.mem)
    (hact1 : bp.topSwapAct = 1) (hio : L.io.StateInvWithSlack s₀.mem bp.nSide slack)
    (href : PoolItemsRefines U V bBits hBkt bp.nSide (fun p => (bp.ownerOf p).1)
      (slotIoPairAt L.io s₀.mem) s_abs) :
    let bp₁ := { bp with topSwapAct := 0 }
    Memory.FramedTriple w s₀
      (do
        let nSide ← Memory.read L.mp.hdrBase
        let src ← Memory.read (L.mp.hdrBase + 5)
        let dst ← Memory.read (L.mp.hdrBase + 6)
        let cur ← Memory.read (L.mp.hdrBase + 7)
        if src ≤ nSide / L.mp.K then
          if dst ≤ nSide / L.mp.K then do
            fbSwapRangeProg ⟨L, src * L.mp.K, dst * L.mp.K, cur⟩
            Memory.write (L.mp.hdrBase + 4) 0
          else pure ()
        else pure ())
      (81 * bp.topSwapCur + 5) L.OwnsAddr fun r t =>
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        bp₁.CoreValid ∧ BlockPoolRep L.mp bp₁ t.mem ∧ L.io.StateInvWithSlack t.mem bp.nSide slack ∧
        PoolItemsRefines U V bBits hBkt bp.nSide (fun p => (bp₁.ownerOf p).1)
          (slotIoPairAt L.io t.mem) s_abs ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  obtain ⟨hcurK, hsrcB, hdstB, _, hne⟩ := hcv.topSwap_valid hact1
  have hK := hv.mp_valid.K_pos
  have hbfLe : bp.bFull * L.mp.K ≤ bp.nSide := hrep.K_eq ▸ Nat.div_mul_le_self bp.nSide bp.K
  obtain ⟨hb1, hb2, hdisj⟩ := topSwap_range_disj (hrep.K_eq ▸ hcurK) hsrcB hdstB hne hbfLe
  have hsDiv : bp.topSwapSrc ≤ bp.nSide / L.mp.K := by stride_omega
  have hdDiv : bp.topSwapDst ≤ bp.nSide / L.mp.K := by stride_omega
  iterate 4 framed_triple_step
  rw [show s₀.mem L.mp.hdrBase = bp.nSide from hrep.hdr_nSide, hrep.hdr_topSwapSrc,
    hrep.hdr_topSwapDst, hrep.hdr_topSwapCur, ite_eq_left hsDiv, ite_eq_left hdDiv]
  set σ := swapRangeIdx (bp.topSwapSrc * L.mp.K) (bp.topSwapDst * L.mp.K) bp.topSwapCur
  have hsr := fbSwapRangeProg_spec (args := ⟨L, bp.topSwapSrc * L.mp.K, bp.topSwapDst * L.mp.K,
    bp.topSwapCur⟩) hwf hv hfr hio hb1 hb2 hdisj
  dsimp only at hsr
  refine (hsr.call (c₂ := 1) Set.subset_union_right
    fun _ s₁ ⟨_, hwf₁, hfr₁, hio₁, harr₁, hpg₁⟩ hm₁ => ?_).mono (by omega) fun _ _ h => h
  have h0Fit : Fits w 0 := Nat.pow_pos (by decide : 0 < 2)
  have hrep₁ := BlockPoolRep.congr_mem hv.mp_valid hcv hrep fun a ha =>
    hm₁.2 a (hfr.1 a ha) (Set.disjoint_left.mp hv.disjoint ha)
  refine (ft_wrHdr_abs hv.mp_valid hwf₁ (hfr₁.symm ▸ hfr.1) (j := 4) (by decide) h0Fit).weaken
    (fun _ ha => Or.inl (L.mp.reg_sub_fp.1 ha)) fun _ t ⟨_, hfr₂, hwf₂, habs⟩ hm₂ => ?_
  have hioEq : ∀ a ∈ L.io.ownedSet, t.mem a = s₁.mem a := fun a ha =>
    hm₂.2 a (hfr₁.symm ▸ hfr.2.mem_owned_lt ha) fun haHdr =>
      Set.disjoint_left.mp hv.disjoint (L.mp.reg_sub_fp.1 haHdr) ha
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  obtain ⟨hio₂, harr₂⟩ := L.io.congr_of_outside hwIo hio₁ hioEq
  have howσ : ∀ p < bp.nSide, ({ bp with topSwapAct := 0 }.ownerOf p).1 = (bp.ownerOf (σ p)).1 := by
    intro p _
    obtain ⟨heff, hmod⟩ := undoTopSwap_effBlk_eq hK hact1 (hrep.K_eq ▸ hcurK) p
    unfold BlockPoolState.ownerOf BlockPoolState.ownerOfTail
    dsimp only
    have h0Eff : ∀ B off, ({ bp with topSwapAct := 0 } : BlockPoolState).effBlk B off = B :=
      fun _ _ => ite_eq_right fun h => Nat.zero_ne_one h.1
    rw [h0Eff, show ∀ b, ({ bp with topSwapAct := 0 } : BlockPoolState).actCur b = bp.actCur b from
      fun _ => rfl, hrep.K_eq, heff, hmod]
  refine ⟨rfl, hwf₂, hfr₂.trans hfr₁,
    { hcv with
      tbAlloc := { hcv.tbAlloc with }
      topSwap_act_le := Nat.zero_le 1
      topSwap_valid := fun h => absurd h Nat.zero_ne_one },
    blockPoolRep_clear_topSwap hv.mp_valid (fun _ _ => hwf₂.mem_fits _) hcv habs
      hrep₁ (fun _ _ => hwf₁.mem_fits _),
    hio₂, href.comp_involution σ (fun _ _ => swapRangeIdx_involutive hdisj)
      (fun _ hp => swapRangeIdx_lt hb1 hb2 hp) howσ (fun p hp => (harr₂ p hp).trans (harr₁ p hp)),
    fun hnz => ?_⟩
  obtain ⟨hu₁, hp₁⟩ := hpg₁ hnz
  obtain ⟨hu₂, hp₂⟩ := L.io.partner_congr_of_outside hwIo hio₁ hioEq hnz
  exact ⟨hu₂.trans hu₁, fun idx hi =>
    (hp₂ idx (congrArg (fun u => u.st.virtLen L.io.partner.side) hu₁.symm ▸ hi)).trans (hp₁ idx hi)⟩

/-- `Memory.FramedTriple` specification for `fbUndoTopSwapProg` (upper-bound cost `1` when
`bp.topSwapAct = 0` and `81 * bp.topSwapCur + 6` when `bp.topSwapAct = 1`, frame `L.OwnsAddr`). -/
theorem fbUndoTopSwapProg_spec {U V bBits w slack : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hcv : bp.CoreValid) (hrep : BlockPoolRep L.mp bp s₀.mem)
    (hio : L.io.StateInvWithSlack s₀.mem bp.nSide slack)
    (href : PoolItemsRefines U V bBits hBkt bp.nSide (fun p => (bp.ownerOf p).1)
      (slotIoPairAt L.io s₀.mem) s_abs) :
    let bp₁ := { bp with topSwapAct := 0 }
    Memory.FramedTriple w s₀ (fbUndoTopSwapProg L)
      (if bp.topSwapAct = 1 then 81 * bp.topSwapCur + 6 else 1) L.OwnsAddr fun r t =>
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        bp₁.CoreValid ∧ BlockPoolRep L.mp bp₁ t.mem ∧ L.io.StateInvWithSlack t.mem bp.nSide slack ∧
        PoolItemsRefines U V bBits hBkt bp.nSide (fun p => (bp₁.ownerOf p).1)
          (slotIoPairAt L.io t.mem) s_abs ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  unfold fbUndoTopSwapProg
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcv.topSwap_act_le with h0 | h1
  · rw [ite_eq_right (by omega : bp.topSwapAct ≠ 1)]
    have hbpEq : { bp with topSwapAct := 0 } = bp := by
      cases bp
      dsimp only at h0 ⊢
      subst h0
      rfl
    framed_triple_step
    dsimp only
    rw [hrep.hdr_topSwapAct, ite_eq_right (by omega : bp.topSwapAct ≠ 1)]
    exact (Memory.FramedTriple.pure
      ⟨rfl, hwf, rfl, hbpEq ▸ hcv, hbpEq ▸ hrep, hio, hbpEq ▸ href,
        fun _ => ⟨rfl, fun _ _ => rfl⟩⟩).mono (Nat.zero_le _) fun _ _ h => h
  · rw [ite_eq_left h1]
    framed_triple_step
    dsimp only
    rw [hrep.hdr_topSwapAct, ite_eq_left h1]
    exact undoTopSwap_active hwf hv hfr hcv hrep h1 hio href

private def fbSwapSlabLaneProg : (BlockPoolLayout × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((mp, lane), (curBlk, sPure)) => do
    let v₁ ← rdBlkArrProg (mp, 4 * sPure + lane)
    let v₂ ← rdBlkArrProg (mp, 4 * curBlk + lane)
    wrBlkArrProg (mp, (4 * sPure + lane, v₂))
    wrBlkArrProg (mp, (4 * curBlk + lane, v₁))

private theorem realizesBounded_fbSwapSlabLane :
    RealizesBounded .exact fbSwapSlabLaneProg
      (WordEncoding.encode (α := (BlockPoolLayout × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((mp, lane), (curBlk, sPure)) _ =>
        mp.Valid w ∧ lane < 4 ∧ curBlk < mp.maxBlks ∧ sPure < mp.maxBlks)
      (fun _ _ => 0) := by
  have hrd := realizesBounded_rdBlkArr
  have hwr := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨⟨mp, lane⟩, ⟨curBlk, sPure⟩⟩
    obtain ⟨hv, hlane, hcur, hsp⟩ := h
    have hfit := hv.hfitBlk
    have h2w := sixteen_le_pow hv.eleven_le_w
    have hv1 := blk_read_lt_pow hv s.mem (4 * sPure + lane)
    have hv2 := blk_read_lt_pow hv s.mem (4 * curBlk + lane)
    dsimp only [Fits, StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at *
    first | exact hv | exact hv1 | exact hv2 | omega

private theorem ft_fbSwapSlabLane {w lane curBlk sPure : ℕ} {mp : BlockPoolLayout}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : mp.Valid w)
    (hfr : mp.inFrontier s₀.frontier) (hlane : lane < 4)
    (hcur : curBlk < mp.maxBlks) (hsp : sPure < mp.maxBlks) :
    Memory.FramedTriple w s₀ (fbSwapSlabLaneProg ((mp, lane), (curBlk, sPure))) 12 mp.blkReg
      fun r t =>
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        ∀ b < mp.maxBlks, ∀ ln < 4,
          readPacked mp.blkBase mp.ptrBits mp.w t.mem (4 * b + ln) =
            readPacked mp.blkBase mp.ptrBits mp.w s₀.mem
              (4 * (if ln = lane then Equiv.swap sPure curBlk b else b) + ln) := by
  set v₁ := readPacked mp.blkBase mp.ptrBits mp.w s₀.mem (4 * sPure + lane)
  set v₂ := readPacked mp.blkBase mp.ptrBits mp.w s₀.mem (4 * curBlk + lane)
  have hr1 := ft_rdBlk hv hfr (idx := 4 * sPure + lane) (by omega)
  have hr2 := ft_rdBlk hv hfr (idx := 4 * curBlk + lane) (by omega)
  unfold fbSwapSlabLaneProg
  refine Memory.FramedTriple.mono (c := 2 + (2 + 8)) ?_ (by decide) fun _ _ h => h
  iterate 2 framed_triple_step
  refine (ft_wrBlk hv hwf hfr (idx := 4 * sPure + lane) (val := v₂) (by omega)
    (readPacked_lt mp.blkBase mp.ptrBits mp.w s₀.mem _)).call (c₂ := 4) Set.Subset.rfl
    fun _ s₁ ⟨_, hfr₁, hwf₁, hself₁, hne₁⟩ _ => ?_
  refine (ft_wrBlk hv hwf₁ (hfr₁.symm ▸ hfr) (idx := 4 * curBlk + lane) (val := v₁) (by omega)
    (readPacked_lt mp.blkBase mp.ptrBits mp.w s₀.mem _)).mono le_rfl
    fun r t ⟨hr, hfr₂, hwf₂, hself₂, hne₂⟩ =>
    ⟨hr, hwf₂, hfr₂.trans hfr₁, fun b _ ln hln => ?_⟩
  by_cases hle : ln = lane
  · subst hle
    rw [ite_eq_left rfl]
    by_cases hbc : b = curBlk
    · rw [hbc, hself₂, Equiv.swap_apply_right]
    · rw [hne₂ _ (by omega)]
      by_cases hbs : b = sPure
      · rw [hbs, hself₁, Equiv.swap_apply_left]
      · rw [hne₁ _ (by omega), Equiv.swap_apply_of_ne_of_ne hbs hbc]
  · rw [ite_eq_right hle, hne₂ _ (by omega), hne₁ _ (by omega)]

private def fbCompactSwapBlkProg : BlockPoolSysLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (curBlk, sPure)) => do
    let k := L.mp.K
    fbSwapRangeProg ⟨L, sPure * k, curBlk * k, k⟩
    fbSwapSlabLaneProg ((L.mp, 0), (curBlk, sPure))
    fbSwapSlabLaneProg ((L.mp, 1), (curBlk, sPure))
    fbSwapSlabLaneProg ((L.mp, 2), (curBlk, sPure))

private theorem frontier_fbCompactSwapBlkProg (x : BlockPoolSysLayout × (ℕ × ℕ))
    (s : Memory.State) (hw : 0 < x.1.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbCompactSwapBlkProg x)).frontier = s.frontier := by
  rcases x with ⟨L, ⟨curBlk, sPure⟩⟩
  have hln : ∀ lane t,
      let st := (Memory.spec 0).clientState t (fbSwapSlabLaneProg ((L.mp, lane), (curBlk, sPure)))
      st.frontier = t.frontier := fun _ _ => rfl
  unfold fbCompactSwapBlkProg
  dsimp only
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientState_bind, hln, hln, hln]
  exact frontier_fbSwapRangeProg _ s hw

private theorem realizesBounded_fbCompactSwapBlk :
    RealizesBounded .exact fbCompactSwapBlkProg
      (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (curBlk, sPure)) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ curBlk * L.mp.K < 2 ^ w ∧
        sPure * L.mp.K < 2 ^ w ∧ curBlk < L.mp.maxBlks ∧ sPure < L.mp.maxBlks)
      (fun _ _ => 0) := by
  have hsr := realizesBounded_fbSwapRange
  have hsl := realizesBounded_fbSwapSlabLane
  realize
  all_goals
    rcases d with ⟨L, ⟨curBlk, sPure⟩⟩
    obtain ⟨hv, hfr, hcurK, hspK, hcur, hsp⟩ := h
    have h2w := sixteen_le_pow hv.mp_valid.eleven_le_w
    dsimp only [Fits] at *
    first | exact hv | exact hv.mp_valid | exact hfr | exact hcur | exact hsp | omega

private theorem ft_fbSwapThreeLanes {w curBlk sPure : ℕ} {mp : BlockPoolLayout}
    {s₁ : Memory.State} (hwf : Memory.WellFormed w s₁) (hv : mp.Valid w)
    (hfr : mp.inFrontier s₁.frontier) (hcur : curBlk < mp.maxBlks) (hsp : sPure < mp.maxBlks) :
    Memory.FramedTriple w s₁
      (do
        fbSwapSlabLaneProg ((mp, 0), (curBlk, sPure))
        fbSwapSlabLaneProg ((mp, 1), (curBlk, sPure))
        fbSwapSlabLaneProg ((mp, 2), (curBlk, sPure)))
      36 mp.blkReg fun r t =>
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₁.frontier ∧
        ∀ b < mp.maxBlks, ∀ ln < 4,
          readPacked mp.blkBase mp.ptrBits mp.w t.mem (4 * b + ln) =
            readPacked mp.blkBase mp.ptrBits mp.w s₁.mem
              (4 * (if ln < 3 then Equiv.swap sPure curBlk b else b) + ln) := by
  refine (ft_fbSwapSlabLane hwf hv hfr (by decide) hcur hsp).call
    (c₂ := 24) Set.Subset.rfl fun _ s₂ ⟨_, hwf₂, hfr₂, hl0⟩ _ => ?_
  refine (ft_fbSwapSlabLane hwf₂ hv (hfr₂.symm ▸ hfr) (by decide) hcur hsp).call
    (c₂ := 12) Set.Subset.rfl fun _ s₃ ⟨_, hwf₃, hfr₃, hl1⟩ _ => ?_
  refine (ft_fbSwapSlabLane hwf₃ hv (hfr₃.symm ▸ hfr₂.symm ▸ hfr) (by decide) hcur hsp).mono
    le_rfl fun r t ⟨hr, hwf₄, hfr₄, hl2⟩ =>
    ⟨hr, hwf₄, hfr₄.trans (hfr₃.trans hfr₂), fun b hb ln hln => ?_⟩
  have hsb := equivSwap_lt hsp hcur hb
  rcases (by omega : ln = 2 ∨ ln = 1 ∨ ln = 0 ∨ ln = 3) with rfl | rfl | rfl | rfl
  · rw [hl2 _ hb _ hln, ite_eq_left rfl, hl1 _ hsb _ hln, ite_eq_right (by decide),
      hl0 _ hsb _ hln, ite_eq_right (by decide), ite_eq_left (by decide)]
  · rw [hl2 _ hb _ hln, ite_eq_right (by decide), hl1 _ hb _ hln, ite_eq_left rfl,
      hl0 _ hsb _ hln, ite_eq_right (by decide), ite_eq_left (by decide)]
  · rw [hl2 _ hb _ hln, ite_eq_right (by decide), hl1 _ hb _ hln, ite_eq_right (by decide),
      hl0 _ hb _ hln, ite_eq_left rfl, ite_eq_left (by decide)]
  · rw [hl2 _ hb _ hln, ite_eq_right (by decide), hl1 _ hb _ hln, ite_eq_right (by decide),
      hl0 _ hb _ hln, ite_eq_right (by decide), ite_eq_right (by decide)]

private theorem ft_fbCompactSwapBlk {w nSide slack curBlk sPure : ℕ} {L : BlockPoolSysLayout}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hio : L.io.StateInvWithSlack s₀.mem nSide slack)
    (hspLe : sPure ≤ curBlk) (hcurMb : curBlk < L.mp.maxBlks)
    (hcurNs : (curBlk + 1) * L.mp.K ≤ nSide) :
    Memory.FramedTriple w s₀ (fbCompactSwapBlkProg (L, (curBlk, sPure)))
      (81 * L.mp.K + 36) (L.mp.blkReg ∪ L.io.ownedSet) fun r t =>
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        L.io.StateInvWithSlack t.mem nSide slack ∧
        (∀ p < nSide, slotIoPairAt L.io t.mem p =
          slotIoPairAt L.io s₀.mem (swapRangeIdx (sPure * L.mp.K) (curBlk * L.mp.K) L.mp.K p)) ∧
        (∀ b < L.mp.maxBlks, ∀ ln < 4,
          readPacked L.mp.blkBase L.mp.ptrBits L.mp.w t.mem (4 * b + ln) =
            readPacked L.mp.blkBase L.mp.ptrBits L.mp.w s₀.mem
              (4 * (if ln < 3 then Equiv.swap sPure curBlk b else b) + ln)) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  rw [Nat.add_one_mul] at hcurNs
  have hb1 : sPure * L.mp.K + L.mp.K ≤ nSide := by stride_omega
  have hdisj : sPure * L.mp.K = curBlk * L.mp.K ∨
      sPure * L.mp.K + L.mp.K ≤ curBlk * L.mp.K ∨ curBlk * L.mp.K + L.mp.K ≤ sPure * L.mp.K :=
    (eq_or_lt_of_le hspLe).elim (fun h => Or.inl (by rw [h])) fun hlt =>
      Or.inr (Or.inl (by stride_omega))
  have hspMb : sPure < L.mp.maxBlks := hspLe.trans_lt hcurMb
  have hsr := fbSwapRangeProg_spec (args := ⟨L, sPure * L.mp.K, curBlk * L.mp.K, L.mp.K⟩)
    hwf hv hfr hio hb1 hcurNs hdisj
  dsimp only at hsr
  have hblkSub : L.mp.blkReg ⊆ L.mp.footprint := fun _ ha => Or.inl (Or.inr ha)
  unfold fbCompactSwapBlkProg
  dsimp only
  refine hsr.call (c₂ := 36) Set.subset_union_right
    fun _ s₁ ⟨_, hwf₁, hfr₁, hio₁, harr₁, hpg₁⟩ hm₁ => ?_
  have hblk₁ : ∀ b < L.mp.maxBlks, ∀ ln < 4,
      readPacked L.mp.blkBase L.mp.ptrBits L.mp.w s₁.mem (4 * b + ln) =
        readPacked L.mp.blkBase L.mp.ptrBits L.mp.w s₀.mem (4 * b + ln) := fun b hb ln hln =>
    rdPacked_eq_of_modifies_disj hv.mp_valid hfr.1 hblkSub
      (hv.disjoint.symm.mono_right hblkSub) (by omega) hm₁
  refine (ft_fbSwapThreeLanes hwf₁ hv.mp_valid (hfr₁.symm ▸ hfr.1) hcurMb hspMb).weaken
    Set.subset_union_left fun r t ⟨hr, hwf₄, hfr₄, hlanes⟩ hm₂ => ?_
  have hioEq : ∀ a ∈ L.io.ownedSet, t.mem a = s₁.mem a := fun a ha =>
    hm₂.2 a (hfr₁.symm ▸ hfr.2.mem_owned_lt ha)
      (Set.disjoint_right.mp (hv.disjoint.mono_left hblkSub) ha)
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  obtain ⟨hio₄, harr₄⟩ := L.io.congr_of_outside hwIo hio₁ hioEq
  refine ⟨hr, hwf₄, hfr₄.trans hfr₁, hio₄,
    fun p hp => (harr₄ p hp).trans (harr₁ p hp), fun b hb ln hln => ?_, fun hnz => ?_⟩
  · have hsb := equivSwap_lt hspMb hcurMb hb
    rw [hlanes _ hb _ hln]
    split_ifs <;> exact hblk₁ _ (by first | exact hsb | exact hb) _ hln
  · obtain ⟨hu₁, hp₁⟩ := hpg₁ hnz
    obtain ⟨hu₄, hp₄⟩ := L.io.partner_congr_of_outside hwIo hio₁ hioEq hnz
    exact ⟨hu₄.trans hu₁, fun idx hi =>
      (hp₄ idx (congrArg (fun u => u.st.virtLen L.io.partner.side) hu₁.symm ▸ hi)).trans
        (hp₁ idx hi)⟩

/-- Single step of the pure-slab prefix compaction sweep over `(L, bFull) : BlockPoolSysLayout × ℕ`
and cursor `(curBlk, sPure) : ℕ × ℕ`: when `curBlk < bFull` holds a pure slab (`blkTag = 1`) and
`sPure ≤ curBlk`, swap its `K` virtual slots and packed metadata lanes `0, 1, 2` with block
`sPure` and advance both cursors; otherwise leave memory unchanged (`¬ReadsWidth`, frame
`L.mp.blkReg ∪ L.io.ownedSet`). -/
def fbCompactPureStepProg : (BlockPoolSysLayout × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((L, bFull), (curBlk, sPure)) => do
    -- Unconditional header read ensures `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let nSide ← Memory.read L.mp.hdrBase
    if curBlk < bFull then
      if curBlk < L.mp.maxBlks then do
        let tag ← rdBlkArrProg (L.mp, 4 * curBlk)
        if tag = 1 then
          if sPure ≤ curBlk then
            if bFull ≤ nSide / L.mp.K then do
              fbCompactSwapBlkProg (L, (curBlk, sPure))
              pure (curBlk + 1, sPure + 1)
            else pure (curBlk + 1, sPure)
          else pure (curBlk + 1, sPure)
        else pure (curBlk + 1, sPure)
      else pure (curBlk, sPure)
    else pure (curBlk, sPure)

/-- `fbCompactPureStepProg` preserves `s.frontier`. -/
theorem frontier_fbCompactPureStep (ctx : BlockPoolSysLayout × ℕ) (acc : ℕ × ℕ) (s : Memory.State)
    (hw : 0 < ctx.1.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbCompactPureStepProg (ctx, acc))).frontier = s.frontier := by
  rcases ctx with ⟨L, bFull⟩
  rcases acc with ⟨curBlk, sPure⟩
  unfold fbCompactPureStepProg
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  by_cases h1 : curBlk < bFull
  · by_cases h2 : curBlk < L.mp.maxBlks
    · rw [ite_eq_left h1, ite_eq_left h2, StateTransitionSpec.clientState_bind,
        clientState_rdBlkArrProg]
      split_ifs
      · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        exact frontier_fbCompactSwapBlkProg (L, (curBlk, sPure)) s hw
      all_goals rfl
    · rw [ite_eq_left h1, ite_eq_right h2]
      rfl
  · rw [ite_eq_right h1]
    rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fbCompactPureStepProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_fbCompactPureStep :
    RealizesBounded .exact fbCompactPureStepProg
      (WordEncoding.encode (α := (BlockPoolSysLayout × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (ctx, _) s => ctx.1.Valid w ∧ ctx.1.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrd := realizesBounded_rdBlkArr
  have hsw := realizesBounded_fbCompactSwapBlk
  realize
  all_goals
    rcases d with ⟨⟨L, bFull⟩, ⟨curBlk, sPure⟩⟩
    obtain ⟨hv, hfr⟩ := h
    obtain ⟨hhb, hfrW, hnsW, h2w, hK, hdivLe, _⟩ := sys_hdr_word_bounds hv hfr hmem
    have hfit := hv.mp_valid.hfitBlk
    have hspW : sPure < 2 ^ w := hwords 29
    dsimp only [Fits, StateTransitionSpec.clientState] at *
    first
    | exact hv
    | exact hv.mp_valid
    | exact hfr
    | exact hK.ne'
    | stride_omega

/-- `Memory.FramedTriple` specification for one active iteration (`acc.1 < ctx.2`) of
`fbCompactPureStepProg` (upper-bound cost `81 * ctx.1.mp.K + 39` when block `acc.1` has
`blkTag = 1` and `3` otherwise, frame `ctx.1.mp.blkReg ∪ ctx.1.io.ownedSet`). -/
theorem fbCompactPureStepProg_spec {w nSide slack : ℕ} {ctx : BlockPoolSysLayout × ℕ}
    {acc : ℕ × ℕ} {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : ctx.1.Valid w)
    (hfr : ctx.1.inFrontier s₀.frontier) (hns : s₀.mem ctx.1.mp.hdrBase = nSide)
    (hio : ctx.1.io.StateInvWithSlack s₀.mem nSide slack) (hcur : acc.1 < ctx.2)
    (hbfMb : ctx.2 ≤ ctx.1.mp.maxBlks) (hbfNs : ctx.2 * ctx.1.mp.K ≤ nSide)
    (hsp : acc.2 ≤ acc.1) :
    let L := ctx.1
    let isPure := L.mp.rdBlkTag s₀.mem acc.1 = 1
    letI : Decidable isPure := inferInstance
    Memory.FramedTriple w s₀ (fbCompactPureStepProg (ctx, acc))
      (if isPure then 81 * L.mp.K + 39 else 3) (L.mp.blkReg ∪ L.io.ownedSet) fun r t =>
        if isPure then
          r = (acc.1 + 1, acc.2 + 1) ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
          L.io.StateInvWithSlack t.mem nSide slack ∧
          (∀ p < nSide, slotIoPairAt L.io t.mem p =
            slotIoPairAt L.io s₀.mem
              (swapRangeIdx (acc.2 * L.mp.K) (acc.1 * L.mp.K) L.mp.K p)) ∧
          (∀ b < L.mp.maxBlks, ∀ ln < 4,
            readPacked L.mp.blkBase L.mp.ptrBits L.mp.w t.mem (4 * b + ln) =
              readPacked L.mp.blkBase L.mp.ptrBits L.mp.w s₀.mem
                (4 * (if ln < 3 then Equiv.swap acc.2 acc.1 b else b) + ln)) ∧
          (L.io.usePaged ≠ 0 →
            extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
            ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
              slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx)
        else
          r = (acc.1 + 1, acc.2) ∧ t = s₀ := by
  rcases ctx with ⟨L, bFull⟩
  rcases acc with ⟨curBlk, sPure⟩
  dsimp only at *
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  have hcurMb : curBlk < L.mp.maxBlks := hcur.trans_le hbfMb
  have hK := hv.mp_valid.K_pos
  have hbfDiv : bFull ≤ nSide / L.mp.K := by stride_omega
  have hcurNs : (curBlk + 1) * L.mp.K ≤ nSide := (Nat.mul_le_mul_right L.mp.K hcur).trans hbfNs
  have hrd := ft_rdBlk hv.mp_valid hfr.1 (idx := 4 * curBlk) (by omega)
  unfold fbCompactPureStepProg
  dsimp only
  refine Memory.FramedTriple.mono
    (c := (if L.mp.rdBlkTag s₀.mem curBlk = 1 then 81 * L.mp.K + 38 else 2) + 1)
    ?_ (by split_ifs <;> omega) fun _ _ h => h
  framed_triple_step
  rw [hns, ite_eq_left hcur, ite_eq_left hcurMb]
  refine (hrd.call_eq (Set.empty_subset _)
    (c₂ := if L.mp.rdBlkTag s₀.mem curBlk = 1 then 81 * L.mp.K + 36 else 0) ?_).mono
    (by split_ifs <;> omega) fun _ _ h => h
  rw [show readPacked L.mp.blkBase L.mp.ptrBits L.mp.w s₀.mem (4 * curBlk) =
    L.mp.rdBlkTag s₀.mem curBlk from rfl]
  by_cases hp : L.mp.rdBlkTag s₀.mem curBlk = 1
  · simp only [hp, ↓reduceIte]
    rw [ite_eq_left hsp, ite_eq_left hbfDiv]
    exact (ft_fbCompactSwapBlk hwf hv hfr hio hsp hcurMb hcurNs).call (c₂ := 0) Set.Subset.rfl
      fun _ _ ⟨_, hwf₁, hfr₁, hio₁, harr₁, hblk₁, hpg₁⟩ _ =>
        Memory.FramedTriple.pure ⟨rfl, hwf₁, hfr₁, hio₁, harr₁, hblk₁, hpg₁⟩
  · simp only [hp, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Bounded iteration wrapper sweeping `fuel` steps of `fbCompactPureStepProg` starting from
cursor `acc` (`¬ReadsWidth`, frame `L.mp.blkReg ∪ L.io.ownedSet`). -/
def fbCompactPureLoopProg : ((BlockPoolSysLayout × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((ctx, acc), fuel) => iterate fbCompactPureStepProg ctx fuel acc

/-- `fbCompactPureLoopProg` preserves `s.frontier`. -/
theorem frontier_fbCompactPureLoopProg (ctx : BlockPoolSysLayout × ℕ) (acc : ℕ × ℕ) (fuel : ℕ)
    (s : Memory.State) (hw : 0 < ctx.1.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbCompactPureLoopProg ((ctx, acc), fuel))).frontier =
      s.frontier := by
  unfold fbCompactPureLoopProg
  dsimp only
  exact (@iterationSafe_of_frontier (BlockPoolSysLayout × ℕ) (ℕ × ℕ) fbCompactPureStepProg
    (fun _ _ _ => True) 0 ctx (fun _ _ _ => frontier_fbCompactPureStep ctx _ _ hw) s trivial
    fuel acc).2

/-- Parameter-free `RealizesBounded .exact` certificate for `fbCompactPureLoopProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_fbCompactPureLoop :
    RealizesBounded .exact fbCompactPureLoopProg
      (WordEncoding.encode (α := ((BlockPoolSysLayout × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((ctx, _), _) s => ctx.1.Valid w ∧ ctx.1.inFrontier s.frontier) (fun _ _ => 0) := by
  refine (realizesBounded_iterate₀_frontier fbCompactPureStepProg
    (fun w ctx fr => ctx.1.Valid w ∧ ctx.1.inFrontier fr) realizesBounded_fbCompactPureStep
    (fun ⟨⟨L, _⟩, _⟩ s =>
      one_le_memoryCost_bind_left (le_rfl : 1 ≤ memoryCost (Memory.read L.mp.hdrBase) s))
    (fun w ctx a s h => frontier_fbCompactPureStep ctx a s
      (h.1.io_valid.hwEq ▸ h.1.io_valid.hw))).consequence
    (fun _ _ _ _ _ h => h) (fun _ _ => le_rfl)

/-- `Memory.FramedTriple` induction wrapper for `fbCompactPureLoopProg` sweeping `fuel` iterations
of `fbCompactPureStepProg` under step invariant `Inv` (upper-bound cost
`(81 * ctx.1.mp.K + 39) * fuel`, frame `ctx.1.mp.blkReg ∪ ctx.1.io.ownedSet`). -/
theorem fbCompactPureLoopProg_spec {w : ℕ} {ctx : BlockPoolSysLayout × ℕ} {acc₀ : ℕ × ℕ}
    {fuel : ℕ} {s₀ : Memory.State} (Inv : ℕ → ℕ × ℕ → Memory.State → Prop)
    (hInv0 : Inv 0 acc₀ s₀)
    (hStep : ∀ k, k < fuel → ∀ acc t, Inv k acc t →
      (∀ a < s₀.frontier, a ∉ ctx.1.mp.blkReg ∪ ctx.1.io.ownedSet → t.mem a = s₀.mem a) →
      Memory.FramedTriple w t (fbCompactPureStepProg (ctx, acc)) (81 * ctx.1.mp.K + 39)
        (ctx.1.mp.blkReg ∪ ctx.1.io.ownedSet) (fun acc' t' => Inv (k + 1) acc' t')) :
    Memory.FramedTriple w s₀ (fbCompactPureLoopProg ((ctx, acc₀), fuel))
      ((81 * ctx.1.mp.K + 39) * fuel) (ctx.1.mp.blkReg ∪ ctx.1.io.ownedSet)
      (fun acc t => Inv fuel acc t) := by
  unfold fbCompactPureLoopProg
  dsimp only
  exact (Memory.FramedTriple.iterate (safe := fun _ _ _ => True) Inv hInv0
    (fun k hk acc t hInv hm => ⟨trivial, hStep k hk acc t hInv hm.2⟩)
    fun _ _ h _ => h).2

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
