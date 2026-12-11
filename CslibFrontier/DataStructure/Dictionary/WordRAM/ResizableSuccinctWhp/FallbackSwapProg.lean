/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackBaseProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Deterministic `1 · OPT` Fallback Pool Range Swap and Tail-Slot Primitives (`FallbackSwapProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations ([BenderFarachColtonKuszmaulKuszmaul2024]), stacked on
`FallbackBaseProg`. Full fallback block promotion, demotion, deletion, and in-place transition from
`BlockPoolState` consume these primitives under `#3167` and `#5356`.

1. **Loop-frontier and index-involution helpers:**
   Combines `iterationSafe_of_stepInv` and `iterate_invariant_of` into `iterationSafe_of_frontier`,
   proves `PoolItemsRefines.comp_involution` for finite-prefix involutions on `[0, nSide)`, and
   provides the range-swap involution `swapRangeIdx` (`swapRangeIdx_lt`, `swapRangeIdx_involutive`,
   `swapRangeIdx_step`) alongside single-pair transposition `swapIdx` (`swapIdx_involutive`,
   `swapIdx_lt`, `physSwap_apply_eq_swapIdx`, `filter_card_comp_swapIdx`).
2. **Range-swap primitive (`FbSwapRangeArgs`, `fbSwapRangeProg`):**
   Swaps `len` consecutive virtual slots `[b₁, b₁ + len)` and `[b₂, b₂ + len)` in `sysL.io`
   (`RealizesBounded .exact`, `¬ReadsWidth`, upper-bound cost `81 * len`, frame `sysL.io.ownedSet`),
   preserving `SlotIoLayout.StateInvWithSlack` and partner state when paged.
3. **Read-only heavy-bucket and matching-slot scans (`fbFindHeavyBktLoopProg`,
   `FbFindMatchArgs`, `fbFindMatchLoopProg`):**
   Scans bucket indices `0 .. mp.M - 1` (upper-bound cost `(3 * tailLen + 1) * mp.M`, `S = ∅`) to
   locate a bucket with at least `mp.K` tail occurrences via `FallbackState.exists_heavy_tail_bkt`,
   and scans `[dst, tailLen)` (upper-bound cost `3 * (tailLen - dst)`, `S = ∅`) to locate the first
   tail index owned by `bStar`.
4. **Simultaneous tail-slot swap (`FbSwapTailArgs`, `fbSwapTailSlotsProg`):**
   Swaps tail offsets `t₁, t₂` simultaneously in `sysL.io` at `(fbBase + t₁, fbBase + t₂)` and in
   the packed `tailOwnerReg` even lanes `(2 * t₁, 2 * t₂)` (upper-bound cost `92`, frame
   `sysL.mp.tailOwnerReg ∪ sysL.io.ownedSet`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.swapRangeIdx`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.swapIdx`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FbSwapRangeArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbSwapRangeProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbFindHeavyBktLoopProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FbFindMatchArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbFindMatchLoopProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FbSwapTailArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbSwapTailSlotsProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.iterationSafe_of_frontier`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PoolItemsRefines.comp_involution`.
* `swapRangeIdx_lt`, `swapRangeIdx_involutive`, `swapRangeIdx_step`, `swapIdx_involutive`,
  `swapIdx_lt`, `physSwap_apply_eq_swapIdx`, `filter_card_comp_swapIdx`.
* `frontier_fbSwapRangeProg`, `realizesBounded_fbSwapRange`, `fbSwapRangeProg_spec`.
* `clientState_fbFindHeavyBktLoopProg`, `realizesBounded_fbFindHeavyBktLoop`,
  `fbFindHeavyBktLoop_spec`.
* `clientState_fbFindMatchLoopProg`, `realizesBounded_fbFindMatchLoop`,
  `exists_tail_match_of_lt_card`, `fbFindMatchLoop_spec`.
* `frontier_fbSwapTailSlotsProg`, `realizesBounded_fbSwapTailSlots`, `fbSwapTailSlotsProg_spec`.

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
open Finset

/-! ## Section 1: Frontier-Invariant Iteration and Index-Involution Helpers -/

/-- A step function preserving `s.frontier` under `P w d s.frontier` yields both `iterationSafe`
and frontier preservation for `iterate step d fuel a`. -/
theorem iterationSafe_of_frontier {D A : Type}
    (step : D × A → Memory.Prog A) (P : ℕ → D → ℕ → Prop) {w : ℕ}
    (hfr : ∀ d a s, P w d s.frontier →
      ((Memory.spec 0).clientState s (step (d, a))).frontier = s.frontier)
    {d : D} {s : Memory.State} (h0 : P w d s.frontier) (fuel : ℕ) (a : A) :
    iterationSafe step (fun w' (d', _) s' => P w' d' s'.frontier) w d fuel a s ∧
      ((Memory.spec 0).clientState s (iterate step d fuel a)).frontier = s.frontier :=
  ⟨iterationSafe_of_stepInv step (fun w' (d', _) s' => P w' d' s'.frontier) w d
      (fun _ _ s' => P w d s'.frontier)
      (fun _ _ t ht => ⟨ht, (hfr d _ t ht).symm ▸ ht⟩) h0,
    iterate_invariant_of step d (fun _ _ t => t.frontier = s.frontier)
      (fun _ _ t ht => (hfr d _ t (ht.symm ▸ h0)).trans ht) rfl⟩

/-- Reindexing `ownerFn` and `pairFn` by an involution `σ` on `[0, nSide)` preserves
`PoolItemsRefines`. -/
theorem PoolItemsRefines.comp_involution {U V bBits : ℕ} {hBkt : ℕ → ℕ} {nSide : ℕ}
    {ow ow' : ℕ → ℕ} {pr pr' : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (h : PoolItemsRefines U V bBits hBkt nSide ow pr s_abs)
    (σ : ℕ → ℕ) (hinv : ∀ p < nSide, σ (σ p) = p) (hlt : ∀ p < nSide, σ p < nSide)
    (how : ∀ p < nSide, ow' p = ow (σ p))
    (hpr : ∀ p < nSide, pr' p = pr (σ p)) :
    PoolItemsRefines U V bBits hBkt nSide ow' pr' s_abs where
  slot_valid p hp := how p hp ▸ hpr p hp ▸ h.slot_valid (σ p) (hlt p hp)
  slot_inj p₁ hp₁ p₂ hp₂ he1 he2 := by
    have hin := h.slot_inj (σ p₁) (hlt p₁ hp₁) (σ p₂) (hlt p₂ hp₂)
      ((how p₁ hp₁).symm.trans (he1.trans (how p₂ hp₂)))
      (congrArg Prod.fst (hpr p₁ hp₁) ▸ congrArg Prod.fst (hpr p₂ hp₂) ▸ he2)
    calc p₁ = σ (σ p₁) := (hinv p₁ hp₁).symm
      _ = σ (σ p₂) := congrArg σ hin
      _ = p₂ := hinv p₂ hp₂
  models u v := (h.models u v).trans
    ⟨fun ⟨p, hp, h1, h2, h3⟩ =>
      ⟨σ p, hlt p hp, by rwa [how _ (hlt p hp), hinv p hp],
        by rwa [hpr _ (hlt p hp), hinv p hp], by rwa [hpr _ (hlt p hp), hinv p hp]⟩,
    fun ⟨p, hp, h1, h2, h3⟩ =>
      ⟨σ p, hlt p hp, (how p hp) ▸ h1, (hpr p hp) ▸ h2, (hpr p hp) ▸ h3⟩⟩

/-- Index involution swapping `[b₁, b₁ + len)` with `[b₂, b₂ + len)` when equal or disjoint. -/
@[expose] def swapRangeIdx (b₁ b₂ len p : ℕ) : ℕ :=
  if b₁ ≤ p ∧ p < b₁ + len then
    b₂ + (p - b₁)
  else if b₂ ≤ p ∧ p < b₂ + len then
    b₁ + (p - b₂)
  else
    p

/-- `swapRangeIdx b₁ b₂ len` maps `[0, nSide)` into itself when both intervals lie in `[0, nSide)`.
-/
theorem swapRangeIdx_lt {b₁ b₂ len nSide p : ℕ}
    (h₁ : b₁ + len ≤ nSide) (h₂ : b₂ + len ≤ nSide) (hp : p < nSide) :
    swapRangeIdx b₁ b₂ len p < nSide := by
  unfold swapRangeIdx
  split_ifs <;> omega

/-- `swapRangeIdx b₁ b₂ len` is an involution whenever the two intervals coincide or are disjoint.
-/
theorem swapRangeIdx_involutive {b₁ b₂ len p : ℕ}
    (hdisj : b₁ = b₂ ∨ b₁ + len ≤ b₂ ∨ b₂ + len ≤ b₁) :
    swapRangeIdx b₁ b₂ len (swapRangeIdx b₁ b₂ len p) = p := by
  unfold swapRangeIdx
  by_cases h1 : b₁ ≤ p ∧ p < b₁ + len
  · rw [ite_eq_left h1]
    rcases hdisj with rfl | hle | hle
    · rw [ite_eq_left (by omega)]
      omega
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
  · rw [ite_eq_right h1]
    by_cases h2 : b₂ ≤ p ∧ p < b₂ + len
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
      omega
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

/-- Swapping `(b₁ + k, b₂ + k)` after `swapRangeIdx b₁ b₂ k` yields `swapRangeIdx b₁ b₂ (k + 1)`.
-/
theorem swapRangeIdx_step {α : Type*} {b₁ b₂ k : ℕ} {arr : ℕ → α}
    (hdisj : b₁ = b₂ ∨ b₁ + (k + 1) ≤ b₂ ∨ b₂ + (k + 1) ≤ b₁) (p : ℕ) :
    (PhysSwap.mk (b₁ + k) (b₂ + k)).apply (fun q => arr (swapRangeIdx b₁ b₂ k q)) p =
      arr (swapRangeIdx b₁ b₂ (k + 1) p) := by
  have hfix₁ : swapRangeIdx b₁ b₂ k (b₁ + k) = b₁ + k := by
    unfold swapRangeIdx
    rcases hdisj with rfl | _ | _ <;> (split_ifs <;> omega)
  have hfix₂ : swapRangeIdx b₁ b₂ k (b₂ + k) = b₂ + k := by
    unfold swapRangeIdx
    rcases hdisj with rfl | _ | _ <;> (split_ifs <;> omega)
  let sw : PhysSwap := ⟨b₁ + k, b₂ + k⟩
  by_cases hp1 : p = b₁ + k
  · subst hp1
    rw [sw.apply_p₁, hfix₂]
    unfold swapRangeIdx
    rw [ite_eq_left (by omega)]
    exact congrArg arr (by omega)
  · by_cases hp2 : p = b₂ + k
    · subst hp2
      rw [sw.apply_p₂, hfix₁]
      unfold swapRangeIdx
      rcases hdisj with rfl | _ | _
      · exact absurd rfl hp1
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        exact congrArg arr (by omega)
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        exact congrArg arr (by omega)
    · rw [sw.apply_of_ne _ hp1 hp2]
      unfold swapRangeIdx
      have hc1 : (b₁ ≤ p ∧ p < b₁ + (k + 1)) ↔ (b₁ ≤ p ∧ p < b₁ + k) := by omega
      have hc2 : (b₂ ≤ p ∧ p < b₂ + (k + 1)) ↔ (b₂ ≤ p ∧ p < b₂ + k) := by omega
      simp only [hc1, hc2]

/-- Transposition swapping indices `i` and `j` and fixing every other index. -/
@[expose] def swapIdx (i j x : ℕ) : ℕ :=
  if x = i then j else if x = j then i else x

/-- `swapIdx i j` is an involution. -/
theorem swapIdx_involutive (i j x : ℕ) : swapIdx i j (swapIdx i j x) = x := by
  unfold swapIdx
  split_ifs <;> omega

/-- `swapIdx i j` preserves `[0, n)` when `i < n` and `j < n`. -/
theorem swapIdx_lt {i j n x : ℕ} (hi : i < n) (hj : j < n) (hx : x < n) :
    swapIdx i j x < n := by
  unfold swapIdx
  split_ifs <;> assumption

/-- Pointwise evaluation of `(PhysSwap.mk i j).apply f` via `swapIdx i j`. -/
theorem physSwap_apply_eq_swapIdx {α : Type*} (i j : ℕ) (f : ℕ → α) (x : ℕ) :
    (PhysSwap.mk i j).apply f x = f (swapIdx i j x) := by
  let sw : PhysSwap := ⟨i, j⟩
  by_cases h1 : x = i
  · subst h1
    rw [sw.apply_p₁]
    unfold swapIdx
    rw [ite_eq_left rfl]
  · by_cases h2 : x = j
    · subst h2
      rw [sw.apply_p₂]
      unfold swapIdx
      rw [ite_eq_right h1, ite_eq_left rfl]
    · rw [sw.apply_of_ne f h1 h2]
      unfold swapIdx
      rw [ite_eq_right h1, ite_eq_right h2]

/-- Precomposing with `swapIdx i j` (`i, j < n`) preserves fiber counts on `Finset.range n`. -/
theorem filter_card_comp_swapIdx {n i j b : ℕ} {ot : ℕ → ℕ} (hi : i < n) (hj : j < n) :
    ((Finset.range n).filter (fun t => ot (swapIdx i j t) = b)).card =
      ((Finset.range n).filter (fun t => ot t = b)).card :=
  Finset.card_bij (fun t _ => swapIdx i j t)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_range.mpr (swapIdx_lt hi hj (mem_range.mp h1)), h2⟩)
    (fun t₁ _ t₂ _ heq => by
      have h := congrArg (swapIdx i j) heq
      rwa [swapIdx_involutive, swapIdx_involutive] at h)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := mem_filter.mp ht
      refine ⟨swapIdx i j t,
        mem_filter.mpr ⟨mem_range.mpr (swapIdx_lt hi hj (mem_range.mp h1)), ?_⟩,
        swapIdx_involutive i j t⟩
      rwa [swapIdx_involutive])

private theorem memoryCost_read_bind_pos {α : Type} (addr : ℕ) (k : ℕ → Memory.Prog α)
    (s : Memory.State) : 1 ≤ memoryCost (Memory.read addr >>= k) s := by
  rw [Realization.memoryCost_bind']
  change 1 ≤ 1 + _
  omega

private theorem stateInvWithSlack_len_le {io : SlotIoLayout} {mem : ℕ → ℕ} {len slack : ℕ}
    (h : io.StateInvWithSlack mem len slack) : len ≤ io.pgL.nCap := by
  unfold SlotIoLayout.StateInvWithSlack at h
  split_ifs at h
  · exact h
  · obtain ⟨_, _, htot, hvl, _⟩ := h
    unfold PagePairState.totalItems at htot
    cases hs : io.side <;> rw [hs] at hvl <;> omega

private theorem tailOwner_eq_extract {mp : BlockPoolLayout} {mem : ℕ → ℕ} {t : ℕ}
    (ht : t < 8 * mp.M * mp.K) :
    readPacked mp.tailOwnerBase mp.ptrBits mp.w mem (2 * t) =
      (extractFallback mp mem).ownerTail t := by
  dsimp only [extractFallback, BlockPoolLayout.rdTailOwnerBkt]
  rw [ite_eq_left ht]

private theorem meta_tail_step_bounds {mp : BlockPoolLayout} {w : ℕ} {s : Memory.State}
    (hv : mp.Valid w) (hfr : mp.inFrontier s.frontier) (hmem : Memory.WellFormed w s) :
    mp.hdrBase < s.frontier ∧ s.frontier < 2 ^ w ∧ 8 * mp.M * mp.K < 2 ^ w ∧
    8 * mp.M < 2 ^ w ∧ 1 < 2 ^ w ∧ 2 * (8 * mp.M * mp.K) < 2 ^ w ∧
    16 * mp.M * mp.K < 2 ^ w := by
  have h16 : 16 * mp.M * mp.K < 2 ^ w := hv.fit_tailOwner
  have h28 : 2 * (8 * mp.M * mp.K) = 16 * mp.M * mp.K :=
    (Nat.mul_assoc 2 (8 * mp.M) mp.K).symm.trans
      (congrArg (· * mp.K) (Nat.mul_assoc 2 8 mp.M).symm)
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hfr_w : s.frontier < 2 ^ w := hmem.frontier_fits
  have h11 := hv.eleven_le_w
  have h8m : 8 * mp.M ≤ 8 * mp.M * mp.K := Nat.le_mul_of_pos_right _ hv.K_pos
  omega

/-! ## Section 2: Range-Swap Primitive (`FbSwapRangeArgs`, `fbSwapRangeProg`) -/

/-- 30-word argument bundle for `fbSwapRangeProg`. -/
structure FbSwapRangeArgs where
  /-- Underlying fallback `BlockPoolSysLayout` (`27` words). -/
  sysL : BlockPoolSysLayout
  /-- Start virtual index of the first slot range. -/
  b₁ : ℕ
  /-- Start virtual index of the second slot range. -/
  b₂ : ℕ
  /-- Number of consecutive virtual slots to swap. -/
  len : ℕ
  deriving DecidableEq

/-- Faithful 30-word register encoding of `FbSwapRangeArgs`. -/
word_enc_structure encFbSwapRangeArgs : FbSwapRangeArgs where
  sysL : encBlockPoolSysLayout, b₁ : wordWords, b₂ : wordWords, len : wordWords

instance : WordEncoding FbSwapRangeArgs := ⟨30, encFbSwapRangeArgs⟩

private def fbSwapRangeStepProg : FbSwapRangeArgs × ℕ → Memory.Prog ℕ
  | (⟨L, b₁, b₂, _⟩, cur) => do
    -- Unconditional header read guarantees `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let _ ← Memory.read L.mp.hdrBase
    if cur < L.io.pgL.nCap then
      if b₁ < L.io.pgL.nCap - cur then
        if b₂ < L.io.pgL.nCap - cur then do
          slotIoSwapProg (L.io, (b₁ + cur, b₂ + cur))
          pure (cur + 1)
        else pure cur
      else pure cur
    else pure cur

private def FbSwapRangeStepPre (w : ℕ) : FbSwapRangeArgs × ℕ → Memory.State → Prop
  | (args, _), s => args.sysL.Valid w ∧ args.sysL.inFrontier s.frontier

private theorem frontier_fbSwapRangeStep (args : FbSwapRangeArgs) (cur : ℕ)
    (s : Memory.State) (hw : 0 < args.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbSwapRangeStepProg (args, cur))).frontier = s.frontier := by
  rcases args with ⟨L, b₁, b₂, _⟩
  unfold fbSwapRangeStepProg
  dsimp only
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    exact (rwConfined_slotIoSwapProg (L := L.io) hw Set.Subset.rfl Set.Subset.rfl).frontier_eq
      (w := 0)
  all_goals rfl

private theorem realizesBounded_fbSwapRangeStep :
    RealizesBounded .exact fbSwapRangeStepProg
      (WordEncoding.encode (α := FbSwapRangeArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      FbSwapRangeStepPre (fun _ _ => 0) := by
  have hsw := realizesBounded_slotIoSwap
  realize
  all_goals
    rcases d with ⟨⟨L, b₁, b₂, _⟩, cur⟩
    obtain ⟨hv, hfr⟩ := h
    have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
    have hfr_w := hmem.frontier_fits
    -- Word offsets inside the 30-word `FbSwapRangeArgs` bundle followed by 1-word `cur`.
    have hnc_w : L.io.pgL.nCap < 2 ^ w := hwords 21
    have hb1_w : b₁ < 2 ^ w := hwords 27
    have hb2_w : b₂ < 2 ^ w := hwords 28
    have hc_w : cur < 2 ^ w := hwords 30
    dsimp only [Fits] at *
    first | exact hv.io_valid | exact hfr.2 | omega

/-- Swap `args.len` consecutive virtual slots `[args.b₁, args.b₁ + args.len)` and
`[args.b₂, args.b₂ + args.len)` in `args.sysL.io` (`¬ReadsWidth`, upper-bound cost `81 * args.len`,
modifies at most `args.sysL.io.ownedSet`). -/
def fbSwapRangeProg : FbSwapRangeArgs → Memory.Prog Unit
  | args => do
    let _ ← iterate fbSwapRangeStepProg args args.len 0
    pure ()

/-- `fbSwapRangeProg` preserves `s.frontier`. -/
theorem frontier_fbSwapRangeProg (args : FbSwapRangeArgs) (s : Memory.State)
    (hw : 0 < args.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbSwapRangeProg args)).frontier = s.frontier := by
  unfold fbSwapRangeProg
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  exact (iterationSafe_of_frontier fbSwapRangeStepProg
    (fun _ d _ => 0 < d.sysL.io.pgL.w) (w := 0) frontier_fbSwapRangeStep hw args.len 0).2

/-- Parameter-free `RealizesBounded .exact` certificate for `fbSwapRangeProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fbSwapRange :
    RealizesBounded .exact fbSwapRangeProg
      (WordEncoding.encode (α := FbSwapRangeArgs))
      (WordEncoding.encode (α := Unit))
      (fun w args s => args.sysL.Valid w ∧ args.sysL.inFrontier s.frontier) (fun _ _ => 0) := by
  have hiter := (RealizesBounded.iterate₀
    (WordEncoding.encode (α := FbSwapRangeArgs))
    (WordEncoding.encode (α := ℕ))
    realizesBounded_fbSwapRangeStep
    (fun ⟨args, _⟩ s => memoryCost_read_bind_pos args.sysL.mp.hdrBase _ s)).consequence
    (safe' := fun w ((args, _), _) s => args.sysL.Valid w ∧ args.sysL.inFrontier s.frontier)
    (work' := fun _ _ => 0)
    (fun _ ((_, cur), fuel) s _ _ h =>
      (iterationSafe_of_frontier fbSwapRangeStepProg
        (fun w' d' fr' => d'.sysL.Valid w' ∧ d'.sysL.inFrontier fr')
        (fun d' cur' s' hd' =>
          frontier_fbSwapRangeStep d' cur' s' (hd'.1.io_valid.hwEq ▸ hd'.1.io_valid.hw))
        h fuel cur).1)
    (fun _ _ => le_rfl)
  realize
  · exact h.1
  · exact h.2

/-- `Memory.FramedTriple` specification for `fbSwapRangeProg` (upper-bound cost `81 * args.len`,
modifies at most `args.sysL.io.ownedSet`). -/
theorem fbSwapRangeProg_spec {args : FbSwapRangeArgs} {w nSide slack : ℕ}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : args.sysL.Valid w)
    (hfr : args.sysL.inFrontier s₀.frontier)
    (hinv : args.sysL.io.StateInvWithSlack s₀.mem nSide slack)
    (hb₁ : args.b₁ + args.len ≤ nSide) (hb₂ : args.b₂ + args.len ≤ nSide)
    (hdisj : args.b₁ = args.b₂ ∨ args.b₁ + args.len ≤ args.b₂ ∨ args.b₂ + args.len ≤ args.b₁) :
    let L := args.sysL
    Memory.FramedTriple w s₀ (fbSwapRangeProg args) (81 * args.len) L.io.ownedSet
      fun r t =>
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        L.io.StateInvWithSlack t.mem nSide slack ∧
        (∀ p < nSide, slotIoPairAt L.io t.mem p =
          slotIoPairAt L.io s₀.mem (swapRangeIdx args.b₁ args.b₂ args.len p)) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  rcases args with ⟨L, b₁, b₂, len⟩
  dsimp only at *
  have hns_le := stateInvWithSlack_len_le hinv
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  unfold fbSwapRangeProg
  refine (Memory.FramedTriple.iterate (body := fbSwapRangeStepProg)
    (safe := FbSwapRangeStepPre) (w := w) (s := s₀) (c := 81) (S := L.io.ownedSet)
    (d := ⟨L, b₁, b₂, len⟩) (n := len) (a₀ := 0)
    (Q := fun _ t => Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      L.io.StateInvWithSlack t.mem nSide slack ∧
      (∀ p < nSide,
        slotIoPairAt L.io t.mem p = slotIoPairAt L.io s₀.mem (swapRangeIdx b₁ b₂ len p)) ∧
      (L.io.usePaged ≠ 0 →
        extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
        ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
          slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx))
    (fun k cur t => cur = k ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      L.io.StateInvWithSlack t.mem nSide slack ∧
      (∀ p < nSide,
        slotIoPairAt L.io t.mem p = slotIoPairAt L.io s₀.mem (swapRangeIdx b₁ b₂ k p)) ∧
      (L.io.usePaged ≠ 0 →
        extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
        ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
          slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx))
    ⟨rfl, hwf, rfl, hinv,
      fun p _ => congrArg (slotIoPairAt L.io s₀.mem) (by
        unfold swapRangeIdx
        split_ifs <;> omega),
      fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
    (fun k hk cur t ⟨hcur, hwft, hfrt, hiot, harrt, hpartt⟩ _ => by
      subst hcur
      refine ⟨⟨hv, hfrt ▸ hfr⟩, ?_⟩
      unfold fbSwapRangeStepProg
      dsimp only
      refine (Memory.FramedTriple.read_bind (c := 80) (by omega) ?_).mono
        (by decide : 80 + 1 ≤ 81) fun _ _ h => h
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      have hsw := hv.io_valid.hwEq ▸ slotIoSwapProg_framedTriple
        (hv.io_valid.hwEq ▸ hwft) (hv.io_valid.hwEq ▸ hv.io_valid) (hfrt ▸ hfr.2) hiot
        (p₁ := b₁ + cur) (p₂ := b₂ + cur) (by omega) (by omega)
      refine hsw.call (c₂ := 0) Set.Subset.rfl
        fun _ t₁ ⟨_, hwf₁, hfr₁, hio₁, harr₁, hpart₁⟩ _ =>
          Memory.FramedTriple.pure ⟨rfl, hwf₁, hfr₁.trans hfrt, hio₁, fun p hp => ?_, fun hnz => ?_⟩
      · have hdisj_c : b₁ = b₂ ∨ b₁ + (cur + 1) ≤ b₂ ∨ b₂ + (cur + 1) ≤ b₁ := by omega
        rw [harr₁ p hp, physSwap_apply_eq_swapIdx, harrt _ (swapIdx_lt (by omega) (by omega) hp),
          ← physSwap_apply_eq_swapIdx (b₁ + cur) (b₂ + cur)
            (fun q => slotIoPairAt L.io s₀.mem (swapRangeIdx b₁ b₂ cur q)) p]
        exact swapRangeIdx_step hdisj_c p
      · obtain ⟨hu₀, hp₀⟩ := hpartt hnz
        obtain ⟨hu₁, hp₁⟩ := hpart₁ hnz
        have hvl := congrArg (fun u => u.st.virtLen L.io.partner.side) hu₀
        exact ⟨hu₁.trans hu₀, fun idx hi => (hp₁ idx (hvl.symm ▸ hi)).trans (hp₀ idx hi)⟩)
    fun _ _ h _ => h.2).2.call (c₂ := 0) Set.Subset.rfl
      fun _ _ h _ => Memory.FramedTriple.pure ⟨rfl, h⟩

/-! ## Section 3: Heavy-Bucket Tail Scan (`fbFindHeavyBktLoopProg`) -/

private def fbCountBktStepProg : (BlockPoolLayout × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((mp, (tailLen, b)), (t, cnt)) => do
    -- Unconditional header read guarantees `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let _ ← Memory.read mp.hdrBase
    if t < tailLen then
      if t < 8 * mp.M * mp.K then
        if cnt < 8 * mp.M * mp.K then do
          let bt ← rdTailOwnerProg (mp, 2 * t)
          if bt = b then pure (t + 1, cnt + 1) else pure (t + 1, cnt)
        else pure (t, cnt)
      else pure (t, cnt)
    else pure (t, cnt)

private def FbMetaValidPre {α β : Type} (w : ℕ) : (BlockPoolLayout × α) × β → Memory.State → Prop
  | ((mp, _), _), s => mp.Valid w ∧ mp.inFrontier s.frontier

private theorem clientState_fbCountBktStep (x : (BlockPoolLayout × (ℕ × ℕ)) × (ℕ × ℕ))
    (s : Memory.State) : (Memory.spec 0).clientState s (fbCountBktStepProg x) = s := by
  rcases x with ⟨⟨mp, tailLen, b⟩, t, cnt⟩
  unfold fbCountBktStepProg
  dsimp only
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_rdTailOwnerProg]
    split_ifs <;> rfl
  all_goals rfl

private theorem realizesBounded_fbCountBktStep :
    RealizesBounded .exact fbCountBktStepProg
      (WordEncoding.encode (α := (BlockPoolLayout × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      FbMetaValidPre (fun _ _ => 0) := by
  have hrt := realizesBounded_rdTailOwner
  realize
  all_goals
    rcases d with ⟨⟨mp, tailLen, b⟩, t, cnt⟩
    have hm := meta_tail_step_bounds h.1 h.2 hmem
    dsimp only [Fits] at *
    first | exact h.1 | exact (BlockPoolLayout.tailOwner_idx_lt ‹t < 8 * mp.M * mp.K›).1 |
      omega

private theorem fbCountBktLoop_framed {mp : BlockPoolLayout} {w tailLen b : ℕ} {s₀ : Memory.State}
    (hv : mp.Valid w) (hfr : mp.inFrontier s₀.frontier) (htl_le : tailLen ≤ 8 * mp.M * mp.K) :
    Memory.FramedTriple w s₀ (iterate fbCountBktStepProg (mp, (tailLen, b)) tailLen (0, 0))
      (3 * tailLen) ∅ fun r t =>
        t = s₀ ∧ r.2 = ((Finset.range tailLen).filter
          (fun i => (extractFallback mp s₀.mem).ownerTail i = b)).card := by
  set ot := (extractFallback mp s₀.mem).ownerTail
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
  refine (Memory.FramedTriple.iterate (safe := FbMetaValidPre) (w := w) (s := s₀) (c := 3) (S := ∅)
    (fun k r t => t = s₀ ∧ r.1 = k ∧ r.2 = ((Finset.range k).filter (fun i => ot i = b)).card)
    ⟨rfl, rfl, rfl⟩
    (fun k hk ⟨idx, cnt⟩ t ⟨ht_s, hidx, hcnt⟩ _ => by
      dsimp only at hidx hcnt
      subst hidx
      rw [ht_s]
      have hcnt_le : cnt ≤ idx := by
        rw [hcnt]
        exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
      have hidx_8 : idx < 8 * mp.M * mp.K := hk.trans_le htl_le
      refine ⟨⟨hv, hfr⟩, ?_⟩
      unfold fbCountBktStepProg
      dsimp only
      refine (Memory.FramedTriple.read_bind (c := 2) (by omega) ?_).mono
        (by decide : 2 + 1 ≤ 3) fun _ _ h => h
      rw [ite_eq_left hk, ite_eq_left hidx_8, ite_eq_left (by omega)]
      refine (ft_rdTailOwner hv hfr (BlockPoolLayout.tailOwner_idx_lt hidx_8).1).call_eq
        (c₂ := 0) (Set.empty_subset _) ?_
      rw [tailOwner_eq_extract hidx_8]
      have hcard : ((Finset.range (idx + 1)).filter (fun i => ot i = b)).card =
          if ot idx = b then cnt + 1 else cnt := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs
        · rw [Finset.card_insert_of_notMem
              (fun hm => Finset.notMem_range_self (Finset.mem_filter.mp hm).1), hcnt]
        · exact hcnt.symm
      split_ifs with heq
      · exact Memory.FramedTriple.pure ⟨rfl, rfl, by rw [hcard, ite_eq_left heq]⟩
      · exact Memory.FramedTriple.pure ⟨rfl, rfl, by rw [hcard, ite_eq_right heq]⟩)
    fun _ _ ⟨ht_s, _, hcnt⟩ _ => ⟨ht_s, hcnt⟩).2

private def fbFindHeavyBktStepProg : (BlockPoolLayout × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((mp, tailLen), (b, bStar)) => do
    -- Unconditional header read guarantees `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let _ ← Memory.read mp.hdrBase
    if b < mp.M then do
      let tc ← iterate fbCountBktStepProg (mp, (tailLen, b)) tailLen (0, 0)
      if mp.K ≤ tc.2 then pure (b + 1, b) else pure (b + 1, bStar)
    else pure (b, bStar)

private theorem clientState_fbFindHeavyBktStep (x : (BlockPoolLayout × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : (Memory.spec 0).clientState s (fbFindHeavyBktStepProg x) = s := by
  rcases x with ⟨⟨mp, tailLen⟩, b, bStar⟩
  unfold fbFindHeavyBktStepProg
  dsimp only
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  split_ifs
  · have hcs := iterate_invariant_of fbCountBktStepProg (mp, (tailLen, b))
      (fun _ _ t => t = s) (fun _ a t ht => ht ▸ clientState_fbCountBktStep _ s)
      (n := tailLen) (a := (0, 0)) (s := s) rfl
    rw [StateTransitionSpec.clientState_bind, hcs]
    split_ifs <;> rfl
  · rfl

private theorem realizesBounded_fbFindHeavyBktStep :
    RealizesBounded .exact fbFindHeavyBktStepProg
      (WordEncoding.encode (α := (BlockPoolLayout × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      FbMetaValidPre (fun _ _ => 0) := by
  have hst := realizesBounded_fbCountBktStep
  have hiter := RealizesBounded.iterate₀
    (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ × ℕ))
    hst (fun ⟨⟨mp, _, _⟩, _⟩ s => memoryCost_read_bind_pos mp.hdrBase _ s)
  realize
  all_goals
    rcases d with ⟨⟨mp, tailLen⟩, b, bStar⟩
    obtain ⟨hv, hfr⟩ := h
    have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have hfr_w := hmem.frontier_fits
    have hbd := hv.bounds_for_omega
    have h11 := hv.eleven_le_w
    dsimp only [Fits] at *
    first | omega |
      exact (iterationSafe_of_frontier fbCountBktStepProg
        (fun w' d' fr' => d'.1.Valid w' ∧ d'.1.inFrontier fr')
        (fun d' a' s' _ => congrArg Memory.State.frontier (clientState_fbCountBktStep (d', a') s'))
        ⟨hv, hfr⟩ tailLen (0, 0)).1

/-- Read-only outer scan over buckets `0 .. mp.M - 1` (`¬ReadsWidth`, upper-bound cost
`(3 * tailLen + 1) * mp.M`) returning a bucket occurring at least `mp.K` times in
`ownerTail[0 .. tailLen)` whenever one exists. -/
def fbFindHeavyBktLoopProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (mp, tailLen) => do
    let res ← iterate fbFindHeavyBktStepProg (mp, tailLen) mp.M (0, 0)
    pure res.2

/-- `fbFindHeavyBktLoopProg` leaves the memory state unchanged. -/
theorem clientState_fbFindHeavyBktLoopProg (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (fbFindHeavyBktLoopProg x) = s := by
  rcases x with ⟨mp, tailLen⟩
  unfold fbFindHeavyBktLoopProg
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  exact iterate_invariant_of fbFindHeavyBktStepProg (mp, tailLen) (fun _ _ t => t = s)
    (fun _ a t ht => ht ▸ clientState_fbFindHeavyBktStep _ s) rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fbFindHeavyBktLoopProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_fbFindHeavyBktLoop :
    RealizesBounded .exact fbFindHeavyBktLoopProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (mp, _) s => mp.Valid w ∧ mp.inFrontier s.frontier) (fun _ _ => 0) := by
  have hst := realizesBounded_fbFindHeavyBktStep
  have hiter := RealizesBounded.iterate₀
    (WordEncoding.encode (α := BlockPoolLayout × ℕ))
    (WordEncoding.encode (α := ℕ × ℕ))
    hst (fun ⟨⟨mp, _⟩, _⟩ s => memoryCost_read_bind_pos mp.hdrBase _ s)
  realize
  rcases d with ⟨mp, tailLen⟩
  obtain ⟨hv, hfr⟩ := h
  exact (iterationSafe_of_frontier fbFindHeavyBktStepProg
    (fun w' d' fr' => d'.1.Valid w' ∧ d'.1.inFrontier fr')
    (fun d' a' s' _ =>
      congrArg Memory.State.frontier (clientState_fbFindHeavyBktStep (d', a') s'))
    ⟨hv, hfr⟩ mp.M (0, 0)).1

/-- Read-only `Memory.FramedTriple` specification for `fbFindHeavyBktLoopProg` (upper-bound cost
`(3 * tailLen + 1) * mp.M`, `S = ∅`). -/
theorem fbFindHeavyBktLoop_spec {mp : BlockPoolLayout} {w tailLen : ℕ} {s₀ : Memory.State}
    (hv : mp.Valid w) (hfr : mp.inFrontier s₀.frontier)
    (htl_ge : mp.M * mp.K ≤ tailLen) (htl_le : tailLen ≤ 8 * mp.M * mp.K)
    (hown : ∀ t < tailLen, (extractFallback mp s₀.mem).ownerTail t < mp.M) :
    Memory.FramedTriple w s₀ (fbFindHeavyBktLoopProg (mp, tailLen))
      ((3 * tailLen + 1) * mp.M) ∅ fun bStar t =>
        t = s₀ ∧ bStar < mp.M ∧
        mp.K ≤ ((Finset.range tailLen).filter
          (fun i => (extractFallback mp s₀.mem).ownerTail i = bStar)).card := by
  set ot := (extractFallback mp s₀.mem).ownerTail
  obtain ⟨b₀, hb₀_lt, hb₀_cnt⟩ :=
    FallbackState.exists_heavy_tail_bkt hv.hM htl_ge hown
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold fbFindHeavyBktLoopProg
  refine (Memory.FramedTriple.iterate (body := fbFindHeavyBktStepProg)
    (safe := FbMetaValidPre) (w := w) (s := s₀) (c := 3 * tailLen + 1) (S := ∅)
    (d := (mp, tailLen)) (n := mp.M) (a₀ := (0, 0))
    (Q := fun r t => t = s₀ ∧ r.2 < mp.M ∧
      mp.K ≤ ((Finset.range tailLen).filter (fun i => ot i = r.2)).card)
    (fun k r t => t = s₀ ∧ r.1 = k ∧
      ((r.2 < mp.M ∧ mp.K ≤ ((Finset.range tailLen).filter (fun i => ot i = r.2)).card) ∨
        k ≤ b₀))
    ⟨rfl, rfl, Or.inr (Nat.zero_le _)⟩
    (fun k hk ⟨b, bStar⟩ t ⟨ht_s, hb, hor⟩ _ => by
      dsimp only at hb hor
      subst hb
      rw [ht_s]
      refine ⟨⟨hv, hfr⟩, ?_⟩
      unfold fbFindHeavyBktStepProg
      dsimp only
      refine (Memory.FramedTriple.read_bind (c := 3 * tailLen) (by omega) ?_).mono
        le_rfl fun _ _ h => h
      rw [ite_eq_left hk]
      refine (fbCountBktLoop_framed (b := b) hv hfr htl_le).call (c₂ := 0) (Set.empty_subset _)
        fun tc t₁ ⟨ht₁, hcnt⟩ _ => ?_
      rw [ht₁, hcnt]
      split_ifs with hge
      · exact Memory.FramedTriple.pure ⟨rfl, rfl, Or.inl ⟨hk, hge⟩⟩
      · refine Memory.FramedTriple.pure ⟨rfl, rfl, hor.imp id fun hle => ?_⟩
        have hne : b ≠ b₀ := fun heq => hge (heq ▸ hb₀_cnt)
        omega)
    fun _ _ ⟨ht_s, _, hor⟩ _ => ⟨ht_s, hor.resolve_right (by omega)⟩).2.call (c₂ := 0)
      (Set.empty_subset _) fun _ _ h _ => Memory.FramedTriple.pure h

/-! ## Section 4: Matching Tail-Slot Scan (`FbFindMatchArgs`, `fbFindMatchLoopProg`) -/

/-- 16-word argument bundle for `fbFindMatchLoopProg`. -/
structure FbFindMatchArgs where
  /-- Fallback block-pool metadata layout (`13` words). -/
  mp : BlockPoolLayout
  /-- Active tail length `tailLen ≤ 8 * mp.M * mp.K`. -/
  tailLen : ℕ
  /-- Target bucket index to locate in `[dst, tailLen)`. -/
  bStar : ℕ
  /-- Inclusive starting tail offset `dst`. -/
  dst : ℕ
  deriving DecidableEq

/-- Faithful 16-word register encoding of `FbFindMatchArgs`. -/
word_enc_structure encFbFindMatchArgs : FbFindMatchArgs where
  mp : encBlockPoolLayout, tailLen : wordWords, bStar : wordWords, dst : wordWords

instance : WordEncoding FbFindMatchArgs := ⟨16, encFbFindMatchArgs⟩

/-- 3-word loop accumulator for `fbFindMatchStepProg`. -/
private structure FbFindMatchAcc where
  cur : ℕ
  found : ℕ
  src : ℕ

private word_enc_structure encFbFindMatchAcc : FbFindMatchAcc where
  cur : wordWords, found : wordWords, src : wordWords

private instance : WordEncoding FbFindMatchAcc := ⟨3, encFbFindMatchAcc⟩

private def fbFindMatchStepProg : FbFindMatchArgs × FbFindMatchAcc → Memory.Prog FbFindMatchAcc
  | (⟨mp, tailLen, bStar, _⟩, ⟨t, found, src⟩) => do
    -- Unconditional header read guarantees `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let _ ← Memory.read mp.hdrBase
    if t < tailLen then
      if t < 8 * mp.M * mp.K then do
        let bt ← rdTailOwnerProg (mp, 2 * t)
        if found = 0 ∧ bt = bStar then pure ⟨t + 1, 1, t⟩ else pure ⟨t + 1, found, src⟩
      else pure ⟨t, found, src⟩
    else pure ⟨t, found, src⟩

private def FbFindMatchStepPre (w : ℕ) : FbFindMatchArgs × FbFindMatchAcc → Memory.State → Prop
  | (args, _), s => args.mp.Valid w ∧ args.mp.inFrontier s.frontier

private theorem clientState_fbFindMatchStep (x : FbFindMatchArgs × FbFindMatchAcc)
    (s : Memory.State) : (Memory.spec 0).clientState s (fbFindMatchStepProg x) = s := by
  rcases x with ⟨⟨mp, tailLen, bStar, _⟩, ⟨t, found, src⟩⟩
  unfold fbFindMatchStepProg
  dsimp only
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_rdTailOwnerProg]
    split_ifs <;> rfl
  all_goals rfl

private theorem realizesBounded_fbFindMatchStep :
    RealizesBounded .exact fbFindMatchStepProg
      (WordEncoding.encode (α := FbFindMatchArgs × FbFindMatchAcc))
      (WordEncoding.encode (α := FbFindMatchAcc))
      FbFindMatchStepPre (fun _ _ => 0) := by
  have hrt := realizesBounded_rdTailOwner
  realize
  all_goals
    rcases d with ⟨⟨mp, tailLen, bStar, _⟩, ⟨t, found, src⟩⟩
    have hm := meta_tail_step_bounds h.1 h.2 hmem
    dsimp only [Fits] at *
    first | exact h.1 | exact (BlockPoolLayout.tailOwner_idx_lt ‹t < 8 * mp.M * mp.K›).1 |
      omega

/-- Read-only scan over `[args.dst, args.tailLen)` (`¬ReadsWidth`, upper-bound cost
`3 * (args.tailLen - args.dst)`) returning the first tail index `src ∈ [args.dst, args.tailLen)`
with `ownerTail src = args.bStar` (or `args.dst` if none). -/
def fbFindMatchLoopProg : FbFindMatchArgs → Memory.Prog ℕ
  | args =>
    if args.dst ≤ args.tailLen then do
      let res ← iterate fbFindMatchStepProg args (args.tailLen - args.dst)
        ⟨args.dst, 0, args.dst⟩
      pure res.src
    else
      pure args.dst

/-- `fbFindMatchLoopProg` leaves the memory state unchanged. -/
theorem clientState_fbFindMatchLoopProg (args : FbFindMatchArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (fbFindMatchLoopProg args) = s := by
  unfold fbFindMatchLoopProg
  dsimp only
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    exact iterate_invariant_of fbFindMatchStepProg args (fun _ _ t => t = s)
      (fun _ a t ht => ht ▸ clientState_fbFindMatchStep _ s) rfl
  · rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fbFindMatchLoopProg` (`¬ReadsWidth`).
-/
theorem realizesBounded_fbFindMatchLoop :
    RealizesBounded .exact fbFindMatchLoopProg
      (WordEncoding.encode (α := FbFindMatchArgs)) (WordEncoding.encode (α := ℕ))
      (fun w args s => args.mp.Valid w ∧ args.mp.inFrontier s.frontier) (fun _ _ => 0) := by
  have hst := realizesBounded_fbFindMatchStep
  have hiter := RealizesBounded.iterate₀
    (WordEncoding.encode (α := FbFindMatchArgs))
    (WordEncoding.encode (α := FbFindMatchAcc))
    hst (fun ⟨args, _⟩ s => memoryCost_read_bind_pos args.mp.hdrBase _ s)
  realize
  all_goals
    rcases d with ⟨mp, tailLen, bStar, dst⟩
    obtain ⟨hv, hfr⟩ := h
    have h11 := hv.eleven_le_w
    dsimp only [Fits] at *
    first | omega |
      exact (iterationSafe_of_frontier fbFindMatchStepProg
        (fun w' d' fr' => d'.mp.Valid w' ∧ d'.mp.inFrontier fr')
        (fun d' a' s' _ =>
          congrArg Memory.State.frontier (clientState_fbFindMatchStep (d', a') s'))
        ⟨hv, hfr⟩ (tailLen - dst) ⟨dst, 0, dst⟩).1

/-- If strictly more than `dst` entries of `ot` on `[0, tailLen)` equal `bStar`, then some match
lies in `[dst, tailLen)`. -/
theorem exists_tail_match_of_lt_card {tailLen bStar dst : ℕ} {ot : ℕ → ℕ}
    (hlt : dst < ((Finset.range tailLen).filter (fun t => ot t = bStar)).card) :
    ∃ j, dst ≤ j ∧ j < tailLen ∧ ot j = bStar := by
  by_contra hno
  push Not at hno
  have hsub : (Finset.range tailLen).filter (fun t => ot t = bStar) ⊆ Finset.range dst := by
    intro t ht
    obtain ⟨ht_lt, hot⟩ := mem_filter.mp ht
    rw [mem_range] at ht_lt ⊢
    by_contra hge
    exact hno t (Nat.le_of_not_lt hge) ht_lt hot
  have hle := (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  omega

/-- Read-only `Memory.FramedTriple` specification for `fbFindMatchLoopProg` (upper-bound cost
`3 * (args.tailLen - args.dst)`, `S = ∅`). -/
theorem fbFindMatchLoop_spec {args : FbFindMatchArgs} {w : ℕ} {s₀ : Memory.State}
    (hv : args.mp.Valid w) (hfr : args.mp.inFrontier s₀.frontier)
    (htl_le : args.tailLen ≤ 8 * args.mp.M * args.mp.K)
    (hex : ∃ j, args.dst ≤ j ∧ j < args.tailLen ∧
      (extractFallback args.mp s₀.mem).ownerTail j = args.bStar) :
    Memory.FramedTriple w s₀ (fbFindMatchLoopProg args)
      (3 * (args.tailLen - args.dst)) ∅ fun src t =>
        t = s₀ ∧ args.dst ≤ src ∧ src < args.tailLen ∧
        (extractFallback args.mp s₀.mem).ownerTail src = args.bStar := by
  rcases args with ⟨mp, tailLen, bStar, dst⟩
  dsimp only at *
  set ot := (extractFallback mp s₀.mem).ownerTail
  obtain ⟨j₀, hj₀_ge, hj₀_lt, hj₀_eq⟩ := hex
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold fbFindMatchLoopProg
  dsimp only
  rw [ite_eq_left (by omega)]
  refine (Memory.FramedTriple.iterate (body := fbFindMatchStepProg)
    (safe := FbFindMatchStepPre) (w := w) (s := s₀) (c := 3) (S := ∅)
    (d := ⟨mp, tailLen, bStar, dst⟩) (n := tailLen - dst) (a₀ := ⟨dst, 0, dst⟩)
    (Q := fun (r : FbFindMatchAcc) t => t = s₀ ∧ dst ≤ r.src ∧ r.src < tailLen ∧ ot r.src = bStar)
    (fun k (r : FbFindMatchAcc) t => t = s₀ ∧ r.cur = dst + k ∧ r.found ≤ 1 ∧
      (r.found = 1 → dst ≤ r.src ∧ r.src < dst + k ∧ ot r.src = bStar) ∧
      (r.found = 0 → dst + k ≤ j₀))
    ⟨rfl, (Nat.add_zero dst).symm, Nat.zero_le _, fun h => absurd h Nat.zero_ne_one,
      fun _ => by omega⟩
    (fun k hk ⟨idx, found, src⟩ t ⟨ht_s, hidx, hfle, hf1, hf0⟩ _ => by
      dsimp only at hidx hfle hf1 hf0
      subst hidx
      rw [ht_s]
      have hidx_lt : dst + k < tailLen := by omega
      have hidx_8 : dst + k < 8 * mp.M * mp.K := hidx_lt.trans_le htl_le
      refine ⟨⟨hv, hfr⟩, ?_⟩
      unfold fbFindMatchStepProg
      dsimp only
      refine (Memory.FramedTriple.read_bind (c := 2) (by omega) ?_).mono
        (by decide : 2 + 1 ≤ 3) fun _ _ h => h
      rw [ite_eq_left hidx_lt, ite_eq_left hidx_8]
      refine (ft_rdTailOwner hv hfr (BlockPoolLayout.tailOwner_idx_lt hidx_8).1).call_eq
        (c₂ := 0) (Set.empty_subset _) ?_
      rw [tailOwner_eq_extract hidx_8]
      split_ifs with hhit
      · refine Memory.FramedTriple.pure ⟨rfl, rfl, le_rfl, fun _ => ?_,
          fun h => absurd h Nat.one_ne_zero⟩
        dsimp only
        exact ⟨Nat.le_add_right dst k, by omega, hhit.2⟩
      · refine Memory.FramedTriple.pure ⟨rfl, rfl, hfle, fun hf => ?_, fun hf => ?_⟩
        · obtain ⟨h1, h2, h3⟩ := hf1 hf
          dsimp only at h2 ⊢
          exact ⟨h1, by omega, h3⟩
        · rcases Nat.eq_or_lt_of_le (hf0 hf) with heq | hlt
          · exact absurd ⟨hf, heq ▸ hj₀_eq⟩ hhit
          · exact hlt)
    fun r _ ⟨ht_s, _, hfle, hf1, hf0⟩ _ => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfle with h0 | h1
      · have := hf0 h0
        omega
      · obtain ⟨hlo, hhi, heq⟩ := hf1 h1
        exact ⟨ht_s, hlo, by omega, heq⟩).2.call (c₂ := 0) (Set.empty_subset _)
      fun _ _ h _ => Memory.FramedTriple.pure h

/-! ## Section 5: Simultaneous Tail-Slot Swap (`FbSwapTailArgs`, `fbSwapTailSlotsProg`) -/

/-- 30-word argument bundle for `fbSwapTailSlotsProg`. -/
structure FbSwapTailArgs where
  /-- Underlying fallback `BlockPoolSysLayout` (`27` words). -/
  sysL : BlockPoolSysLayout
  /-- Base virtual slot offset of the tail region (typically `fullBlocks * sysL.mp.K`). -/
  fbBase : ℕ
  /-- First tail offset to swap (`< 8 * sysL.mp.M * sysL.mp.K`). -/
  t₁ : ℕ
  /-- Second tail offset to swap (`< 8 * sysL.mp.M * sysL.mp.K`). -/
  t₂ : ℕ
  deriving DecidableEq

/-- Faithful 30-word register encoding of `FbSwapTailArgs`. -/
word_enc_structure encFbSwapTailArgs : FbSwapTailArgs where
  sysL : encBlockPoolSysLayout, fbBase : wordWords, t₁ : wordWords, t₂ : wordWords

instance : WordEncoding FbSwapTailArgs := ⟨30, encFbSwapTailArgs⟩

private theorem frontier_wrTailOwnerProg (mp : BlockPoolLayout) (idx val : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (wrTailOwnerProg (mp, (idx, val)))).frontier = s.frontier :=
  rfl

private theorem update_swap_eq_physSwap {α : Type*} (f : ℕ → α) (i j : ℕ) :
    Function.update (Function.update f i (f j)) j (f i) = (PhysSwap.mk i j).apply f := by
  ext x
  rw [physSwap_apply_eq_swapIdx]
  unfold swapIdx
  by_cases h2 : x = j
  · subst h2
    rw [Function.update_self]
    by_cases h1 : x = i
    · subst h1
      rw [ite_eq_left rfl]
    · rw [ite_eq_right h1, ite_eq_left rfl]
  · rw [Function.update_of_ne h2]
    by_cases h1 : x = i
    · subst h1
      rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne h1, ite_eq_right h1, ite_eq_right h2]

private theorem partner_eq_of_owned_eq {io : SlotIoLayout} {len slack : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hw : 0 < io.pgL.w) (hio : io.StateInvWithSlack m₁ len slack)
    (heq : ∀ a ∈ io.ownedSet, m₂ a = m₁ a) (hnz : io.usePaged ≠ 0) :
    extractPageUnperm io.pgL m₂ = extractPageUnperm io.pgL m₁ ∧
      ∀ idx < (extractPagePair io.pgL m₁).virtLen io.partner.side,
        slotIoPairAt io.partner m₂ idx = slotIoPairAt io.partner m₁ idx := by
  have hpg : ∀ a ∈ io.pgL.ownedSet, m₂ a = m₁ a := fun a ha => by
    apply heq a
    unfold SlotIoLayout.ownedSet
    rwa [ite_eq_right hnz]
  have hu : extractPageUnperm io.pgL m₂ = extractPageUnperm io.pgL m₁ :=
    extractPageUnperm_congr hw fun a ha => hpg a (Or.inl ha)
  refine ⟨hu, fun idx hidx => ?_⟩
  unfold SlotIoLayout.StateInvWithSlack at hio
  rw [ite_eq_right hnz] at hio
  obtain ⟨hperm, _, htot, _⟩ := hio
  have hp_lt := (hperm.toPhys_lt hidx).trans_le htot
  unfold slotIoPairAt
  rw [ite_eq_right (show io.partner.usePaged ≠ 0 from hnz),
    ite_eq_right (show io.partner.usePaged ≠ 0 from hnz), SlotIoLayout.partner_pgL, hu]
  exact arenaPairAt_congr hw (fun a ha => hpg a (Or.inr ha)) hp_lt

/-- Swap tail offsets `args.t₁` and `args.t₂` simultaneously in `args.sysL.io` (at
`args.fbBase + args.t₁`, `args.fbBase + args.t₂`) and in `ownerTail` (`tailOwnerReg` even lanes
`2 * args.t₁`, `2 * args.t₂`) (`¬ReadsWidth`, upper-bound cost `92`, modifies at most
`args.sysL.mp.tailOwnerReg ∪ args.sysL.io.ownedSet`). -/
def fbSwapTailSlotsProg : FbSwapTailArgs → Memory.Prog Unit
  | ⟨L, fbBase, t₁, t₂⟩ =>
    if t₁ < L.io.pgL.nCap then
      if t₂ < L.io.pgL.nCap then
        if t₁ < 8 * L.mp.M * L.mp.K then
          if t₂ < 8 * L.mp.M * L.mp.K then
            if fbBase < L.io.pgL.nCap - t₁ then
              if fbBase < L.io.pgL.nCap - t₂ then do
                let b₁ ← rdTailOwnerProg (L.mp, 2 * t₁)
                let b₂ ← rdTailOwnerProg (L.mp, 2 * t₂)
                slotIoSwapProg (L.io, (fbBase + t₁, fbBase + t₂))
                wrTailOwnerProg (L.mp, (2 * t₁, b₂))
                wrTailOwnerProg (L.mp, (2 * t₂, b₁))
              else pure ()
            else pure ()
          else pure ()
        else pure ()
      else pure ()
    else pure ()

/-- `fbSwapTailSlotsProg` preserves `s.frontier`. -/
theorem frontier_fbSwapTailSlotsProg (args : FbSwapTailArgs) (s : Memory.State)
    (hw : 0 < args.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbSwapTailSlotsProg args)).frontier = s.frontier := by
  rcases args with ⟨L, fbBase, t₁, t₂⟩
  unfold fbSwapTailSlotsProg
  dsimp only
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_rdTailOwnerProg,
      StateTransitionSpec.clientState_bind, clientState_rdTailOwnerProg,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      frontier_wrTailOwnerProg, frontier_wrTailOwnerProg]
    exact (rwConfined_slotIoSwapProg (L := L.io) hw Set.Subset.rfl Set.Subset.rfl).frontier_eq
      (w := 0)
  all_goals rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fbSwapTailSlotsProg` (`¬ReadsWidth`).
-/
theorem realizesBounded_fbSwapTailSlots :
    RealizesBounded .exact fbSwapTailSlotsProg
      (WordEncoding.encode (α := FbSwapTailArgs))
      (WordEncoding.encode (α := Unit))
      (fun w args s => args.sysL.Valid w ∧ args.sysL.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrt := realizesBounded_rdTailOwner
  have hsw := realizesBounded_slotIoSwap
  have hwt := realizesBounded_wrTailOwner
  realize
  all_goals
    rcases d with ⟨L, fbBase, t₁, t₂⟩
    obtain ⟨hv, hfr⟩ := h
    have hm := meta_tail_step_bounds hv.mp_valid hfr.1 hmem
    -- Word offsets inside the 30-word `FbSwapTailArgs` bundle.
    have hnc_w : L.io.pgL.nCap < 2 ^ w := hwords 21
    have hfb_w : fbBase < 2 ^ w := hwords 27
    have ht1_w : t₁ < 2 ^ w := hwords 28
    have ht2_w : t₂ < 2 ^ w := hwords 29
    dsimp only [Fits] at *
    try rw [clientState_rdTailOwnerProg] at *
    try rw [clientResult_rdTailOwnerProg] at *
    first | exact hv.mp_valid | exact hv.io_valid | exact hfr.2 |
      exact hv.mp_valid.fits_readPacked_ptr |
      exact (BlockPoolLayout.tailOwner_idx_lt ‹t₁ < 8 * L.mp.M * L.mp.K›).1 |
      exact (BlockPoolLayout.tailOwner_idx_lt ‹t₂ < 8 * L.mp.M * L.mp.K›).1 |
      omega

private theorem fbSwapTailSlots_wrTail {L : BlockPoolSysLayout} {w nSide slack fbBase t₁ t₂ : ℕ}
    {fb : FallbackState} {s₀ s₁ : Memory.State} (hv : L.Valid w) (hwf₁ : Memory.WellFormed w s₁)
    (hfr : L.inFrontier s₀.frontier) (hfr₁ : s₁.frontier = s₀.frontier)
    (ht₁ : t₁ < 8 * L.mp.M * L.mp.K) (ht₂ : t₂ < 8 * L.mp.M * L.mp.K)
    (hb₁ : fb.ownerTail t₁ < 2 ^ L.mp.ptrBits) (hb₂ : fb.ownerTail t₂ < 2 ^ L.mp.ptrBits)
    (hfb₁ : extractFallback L.mp s₁.mem = fb) (hio₁ : L.io.StateInvWithSlack s₁.mem nSide slack)
    (harr₁ : ∀ p < nSide, slotIoPairAt L.io s₁.mem p =
      (PhysSwap.mk (fbBase + t₁) (fbBase + t₂)).apply (slotIoPairAt L.io s₀.mem) p)
    (hpart₁ : L.io.usePaged ≠ 0 →
      extractPageUnperm L.io.pgL s₁.mem = extractPageUnperm L.io.pgL s₀.mem ∧
      ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
        slotIoPairAt L.io.partner s₁.mem idx = slotIoPairAt L.io.partner s₀.mem idx) :
    Memory.FramedTriple w s₁
      (wrTailOwnerProg (L.mp, (2 * t₁, fb.ownerTail t₂)) >>= fun _ =>
        wrTailOwnerProg (L.mp, (2 * t₂, fb.ownerTail t₁)))
      8 (L.mp.tailOwnerReg ∪ L.io.ownedSet) fun r t =>
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        extractFallback L.mp t.mem =
          { fb with ownerTail := (PhysSwap.mk t₁ t₂).apply fb.ownerTail } ∧
        L.io.StateInvWithSlack t.mem nSide slack ∧
        (∀ p < nSide, slotIoPairAt L.io t.mem p =
          (PhysSwap.mk (fbBase + t₁) (fbBase + t₂)).apply (slotIoPairAt L.io s₀.mem) p) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  obtain ⟨_, _, _, _, _, hto_fr⟩ := BlockPoolLayout.inFrontier_bounds (hfr₁ ▸ hfr.1)
  have hw1 := (ft_wrPacked hv.mp_valid hwf₁ hto_fr (BlockPoolLayout.tailOwner_idx_lt ht₁).1
    Set.Subset.rfl (val := fb.ownerTail t₂)).wellFormed hwf₁
  refine hw1.call (c₂ := 4) Set.subset_union_left fun _ s₂ ⟨⟨_, hs₂⟩, hwf₂⟩ hm₁ => ?_
  have hw2 := (ft_wrPacked hv.mp_valid hwf₂
    (by
      rw [hs₂]
      exact hto_fr)
    (BlockPoolLayout.tailOwner_idx_lt ht₂).1 Set.Subset.rfl
    (val := fb.ownerTail t₁)).wellFormed hwf₂
  refine hw2.weaken Set.subset_union_left fun r s₃ ⟨⟨hr, hs₃⟩, hwf₃⟩ hm₂ => ?_
  obtain ⟨_, _, _, _, _, htail_sub⟩ := L.mp.reg_sub_fp
  have hdisj := hv.disjoint.mono_left htail_sub
  have hio_eq : ∀ a ∈ L.io.ownedSet, s₃.mem a = s₁.mem a := fun a ha =>
    (hm₁.trans hm₂).2 a (hfr₁ ▸ hfr.2.mem_owned_lt ha) (Set.disjoint_right.mp hdisj ha)
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  obtain ⟨hio₃, harr₃⟩ := L.io.congr_of_outside hwIo hio₁ hio_eq
  have hfb₃ : extractFallback L.mp s₃.mem =
      { fb with ownerTail := (PhysSwap.mk t₁ t₂).apply fb.ownerTail } := by
    rw [hs₃, extractFallback_writeOwnerTail hv.mp_valid ht₂ hb₁,
      hs₂, extractFallback_writeOwnerTail hv.mp_valid ht₁ hb₂, hfb₁, update_swap_eq_physSwap]
  refine ⟨hr, hwf₃, (show s₃.frontier = s₁.frontier by rw [hs₃, hs₂]).trans hfr₁, hfb₃, hio₃,
    fun p hp => (harr₃ p hp).trans (harr₁ p hp), fun hnz => ?_⟩
  obtain ⟨hu₁, hp₁⟩ := hpart₁ hnz
  obtain ⟨hu₃, hp₃⟩ := partner_eq_of_owned_eq hwIo hio₁ hio_eq hnz
  have hvl := congrArg (fun u => u.st.virtLen L.io.partner.side) hu₁
  exact ⟨hu₃.trans hu₁, fun idx hi => (hp₃ idx (hvl.symm ▸ hi)).trans (hp₁ idx hi)⟩

/-- `Memory.FramedTriple` specification for `fbSwapTailSlotsProg` (upper-bound cost `92`, modifies
at most `args.sysL.mp.tailOwnerReg ∪ args.sysL.io.ownedSet`). -/
theorem fbSwapTailSlotsProg_spec {args : FbSwapTailArgs} {w nSide slack : ℕ}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : args.sysL.Valid w)
    (hfr : args.sysL.inFrontier s₀.frontier)
    (hio : args.sysL.io.StateInvWithSlack s₀.mem nSide slack)
    (ht₁ : args.t₁ < 8 * args.sysL.mp.M * args.sysL.mp.K)
    (ht₂ : args.t₂ < 8 * args.sysL.mp.M * args.sysL.mp.K)
    (hp₁ : args.fbBase + args.t₁ < nSide) (hp₂ : args.fbBase + args.t₂ < nSide) :
    let L := args.sysL
    let fb := extractFallback L.mp s₀.mem
    Memory.FramedTriple w s₀ (fbSwapTailSlotsProg args) 92
      (L.mp.tailOwnerReg ∪ L.io.ownedSet) fun r t =>
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        extractFallback L.mp t.mem =
          { fb with ownerTail := (PhysSwap.mk args.t₁ args.t₂).apply fb.ownerTail } ∧
        L.io.StateInvWithSlack t.mem nSide slack ∧
        (∀ p < nSide, slotIoPairAt L.io t.mem p =
          (PhysSwap.mk (args.fbBase + args.t₁) (args.fbBase + args.t₂)).apply
            (slotIoPairAt L.io s₀.mem) p) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  rcases args with ⟨L, fbBase, t₁, t₂⟩
  dsimp only at *
  set fb := extractFallback L.mp s₀.mem
  have hns_le := stateInvWithSlack_len_le hio
  have hb₁ : fb.ownerTail t₁ < 2 ^ L.mp.ptrBits :=
    tailOwner_eq_extract ht₁ ▸
      readPacked_lt L.mp.tailOwnerBase L.mp.ptrBits L.mp.w s₀.mem (2 * t₁)
  have hb₂ : fb.ownerTail t₂ < 2 ^ L.mp.ptrBits :=
    tailOwner_eq_extract ht₂ ▸
      readPacked_lt L.mp.tailOwnerBase L.mp.ptrBits L.mp.w s₀.mem (2 * t₂)
  unfold fbSwapTailSlotsProg
  dsimp only
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left ht₁, ite_eq_left ht₂,
    ite_eq_left (by omega), ite_eq_left (by omega)]
  have hr1 := ft_rdTailOwner hv.mp_valid hfr.1 (BlockPoolLayout.tailOwner_idx_lt ht₁).1
  have hr2 := ft_rdTailOwner hv.mp_valid hfr.1 (BlockPoolLayout.tailOwner_idx_lt ht₂).1
  have hsw := hv.io_valid.hwEq ▸ slotIoSwapProg_framedTriple (hv.io_valid.hwEq ▸ hwf)
    (hv.io_valid.hwEq ▸ hv.io_valid) hfr.2 hio hp₁ hp₂
  refine (hr1.call_eq (Set.empty_subset _) (hr2.call_eq (Set.empty_subset _)
    (hsw.call (c₂ := 8) Set.subset_union_right
      fun _ s₁ ⟨_, hwf₁, hfr₁, hio₁, harr₁, hpart₁⟩ hm₀ => ?_))).mono (by decide) fun _ _ h => h
  rw [tailOwner_eq_extract ht₁, tailOwner_eq_extract ht₂]
  have hfb₁ : extractFallback L.mp s₁.mem = fb :=
    extractFallback_congr hv.mp_valid.w_pos fun a ha =>
      hm₀.2 a (hfr.1 a ha) (Set.disjoint_left.mp hv.disjoint ha)
  exact fbSwapTailSlots_wrTail hv hwf₁ hfr hfr₁ ht₁ ht₂ hb₁ hb₂ hfb₁ hio₁ harr₁ hpart₁

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
