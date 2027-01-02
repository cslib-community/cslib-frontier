/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochAdvanceClearProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochDrainOldSlotProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochDrainTryStepProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochInitProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochDrainOldInsertProg
import CslibFrontier.Tactic.UpdateSimp

/-!
# Large-Epoch Drain Ticks and Sub-Epoch Advancement (`LargeEpochAdvanceProg`)

Word-RAM realization ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6) of the bundled
candidate salt-search and `BufOld` drain ticks together with the per-insertion sub-epoch clock
driver `advanceSubEpochProg`:

* `drainTryTickProg` runs `drainTryStepProg` when `tryAct = 1`, immediately followed by
  `drainOldSlotProg` if that step clears `tryAct` to `0`, and is a read-only no-op when
  `tryAct ≠ 1`. Each call raises `TrySlackAt` by `1` (for `k ≤ 4`) on every bucket with
  `bp.bktCount b < capMaxWhp fl.N`.
* `drainTrySteps5Prog` iterates `drainTryTickProg` five times to establish `TrySlackAt` with slack
  `5` on every bucket strictly below `capMaxWhp fl.N` before a foreground bucket append.
* `drainTickProg` dispatches to `drainTryTickProg` when `tryAct = 1` and `drainOldSlotProg`
  otherwise; `drainTicks16Prog` iterates `drainTickProg` sixteen times during the first half of a
  sub-epoch (`subStep < qEpochWhp N / 2`).
* `advanceSubEpochProg` steps `FastEpochInvGen 1` forward by one sub-epoch clock tick:
  * In the first half (`subStep < qEpochWhp N / 2`), it runs `drainTicks16Prog`. If
    `subStep + 1 < qEpochWhp N / 2`, or if `advanceMidDone` holds at the midpoint
    (`subStep + 1 = qEpochWhp N / 2`), it writes `subStep := subStep + 1` and restores
    `FastEpochInv`; otherwise it calls `fastEnterFallbackProg` and establishes
    `fl.fbL.StateInv`.
  * In the second half (`qEpochWhp N / 2 ≤ subStep`), it delegates to `advanceClearHalfProg` (from
    `LargeEpochAdvanceClearProg`) to clear `BufOld` and either increment `subStep` or roll over
    buffer roles, restoring `FastEpochInv`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.drainTryTickProg`,
  `drainTrySteps5Prog`, `drainTickProg`, `drainTicks16Prog`, `advanceSubEpochProg`: non-exposed
  `@[irreducible]` Word-RAM drain-tick, batched-drain, and sub-epoch advancement programs.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.drainTickCost`,
  `advanceSubEpochCost`, `advanceFallbackExtraCost`: explicit memory-cost bounds for drain ticks,
  fast-path sub-epoch advancement, and the extra midpoint fallback transition cost.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.advanceSubEpochFrame`: static
  memory footprint modified by `advanceSubEpochProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.advanceMidDone`,
  `TrySlackAt`: decidable midpoint drain-completion predicate and candidate salt-search
  work-budget slack predicate.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.DrainTickPost`,
  `DrainTryTickPost`, `AdvanceSubEpochHalf1Fast`, `AdvanceSubEpochFallback`,
  `AdvanceSubEpochPost`: named `Prop` postcondition structures.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.drainTryTickProg_framedTriple`,
  `drainTrySteps5Prog_framedTriple`, `drainTickProg_framedTriple`,
  `drainTicks16Prog_framedTriple`: `Memory.FramedTriple` specifications preserving
  `FastEpochInvGen` on all hash seeds, with exact state-transition equations for the single-tick
  dispatchers and `TrySlackAt` bounds for `drainTryTickProg` and `drainTrySteps5Prog`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.drainTrySteps5Prog_ind`,
  `drainTicks16Prog_ind`: forward step-indexed invariant induction across the five and sixteen
  iterated `clientState` steps without unfolding the `@[irreducible]` batch programs.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_drainTrySteps5`,
  `realizesBounded_advanceSubEpoch`: parameter-free `RealizesBounded .exact` certificates
  (`¬ReadsWidth`, `work = 0`) under `FastEpochInvPre`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.advanceSubEpochProg_framedTriple`:
  `Memory.FramedTriple` specification for `advanceSubEpochProg` from `FastEpochInvGen 1`,
  establishing `AdvanceSubEpochPost` with fast-path cost `advanceSubEpochCost fl.c` and midpoint
  fallback cost `advanceSubEpochCost fl.c + advanceFallbackExtraCost fl bp`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Programs, Costs, Frames, and Postcondition Structures -/

/-- Run one `drainTryStepProg` when `tryAct = 1`, followed by `drainOldSlotProg` if `tryAct`
becomes `0`; read-only no-op when `tryAct ≠ 1`
(`cost ≤ 31766 + 42 * dTabWhp c * (cTabWhp c + 2) + 2 * cTabWhp c`). -/
@[irreducible] def drainTryTickProg (pBase : ℕ) : Memory.Prog Unit := do
  let ta ← fastReadMetaProg (pBase, 6)
  if ta = 1 then do
    drainTryStepProg pBase
    let ta' ← fastReadMetaProg (pBase, 6)
    if ta' = 0 then
      drainOldSlotProg pBase
    else
      pure ()
  else
    pure ()

/-- Batch of five consecutive `drainTryTickProg` steps (`cost ≤ 5 * drainTickCost c`,
`¬ReadsWidth`). -/
@[irreducible] def drainTrySteps5Prog (pBase : ℕ) : Memory.Prog Unit :=
  iterate (fun (y, _) => drainTryTickProg y) pBase 5 ()

/-- Single first-half drain tick: runs `drainTryTickProg` when `tryAct = 1` and
`drainOldSlotProg` otherwise (`cost ≤ drainTickCost c`). -/
@[irreducible] def drainTickProg (pBase : ℕ) : Memory.Prog Unit := do
  let ta ← fastReadMetaProg (pBase, 6)
  if ta = 1 then
    drainTryTickProg pBase
  else
    drainOldSlotProg pBase

/-- Batch of sixteen consecutive `drainTickProg` steps (`cost ≤ 16 * drainTickCost c`). -/
@[irreducible] def drainTicks16Prog (pBase : ℕ) : Memory.Prog Unit :=
  iterate (fun (y, _) => drainTickProg y) pBase 16 ()

private def advanceMidProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, ss1) => do
    let curR ← fastReadMetaProg (pBase, 3)
    let ia ← fastBufItemAllocProg (pBase, 1 - curR)
    let dp ← fastReadMetaProg (pBase, 5)
    let ta ← fastReadMetaProg (pBase, 6)
    if ia ≤ dp ∧ ta = 0 then
      fastWriteMetaProg ((pBase, 4), ss1)
    else
      fastEnterFallbackProg pBase

/-- Advance the large-epoch sub-epoch clock by one step (`¬ReadsWidth`): drains sixteen ticks in
the first half (entering fallback at the midpoint if `BufOld` is not yet drained or `tryAct ≠ 0`),
and delegates to `advanceClearHalfProg` in the second half. -/
@[irreducible] def advanceSubEpochProg (pBase : ℕ) : Memory.Prog Unit := do
  let ss ← fastReadMetaProg (pBase, 4)
  let qMax ← Memory.read (pBase + 23)
  if ss < (qMax >>> 1) then do
    drainTicks16Prog pBase
    if ss + 1 < (qMax >>> 1) then
      fastWriteMetaProg ((pBase, 4), ss + 1)
    else
      advanceMidProg (pBase, ss + 1)
  else
    advanceClearHalfProg pBase

/-- Memory-cost upper bound for one `drainTickProg` (and one `drainTryTickProg`) execution. -/
@[expose] def drainTickCost (c : ℕ) : ℕ :=
  31768 + 42 * dTabWhp c * (cTabWhp c + 2) + 2 * cTabWhp c

/-- Fast-path memory-cost upper bound for `advanceSubEpochProg` (covering both halves whenever
midpoint fallback is not taken). -/
@[expose] def advanceSubEpochCost (c : ℕ) : ℕ :=
  16 * drainTickCost c + 60 * (cTabWhp c + 2) + 25

/-- Additional memory-cost upper bound incurred when `advanceSubEpochProg` invokes
`fastEnterFallbackProg` at an unfinished sub-epoch midpoint. -/
@[expose] def advanceFallbackExtraCost (fl : FastEpochLayout) (bp : BlockPoolState) : ℕ :=
  (if bp.topSwapAct = 1 then 81 * bp.topSwapCur + 6 else 1) +
    (81 * fl.mp.K + 39) * bp.bFull + 22 * bp.nSide + 31

/-- Static memory footprint modified by `advanceSubEpochProg`: `drainOldSlotFrame fl oldRole`,
`trieScalarSet fl oldRole`, and `fl.fbL.OwnsAddr`. -/
@[expose] def advanceSubEpochFrame (fl : FastEpochLayout) (oldRole : ℕ) : Set ℕ :=
  drainOldSlotFrame fl oldRole ∪ trieScalarSet fl oldRole ∪ fl.fbL.OwnsAddr

/-- Midpoint drain-completion condition checked in the state after `drainTicks16Prog fl.pBase`
from `s₀`: the stored `hdrIA` word of `fl.trieL.toBufRt (1 - curBufRole)` (using `s₀`'s
`curBufRole`) is at most `drainPos`, and `tryAct = 0`. -/
@[expose] def advanceMidDone (fl : FastEpochLayout) (s₀ : Memory.State) : Prop :=
  let sMid := (Memory.spec 0).clientState s₀ (drainTicks16Prog fl.pBase)
  let rt := fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)
  sMid.mem (rt.base + rt.hdrIA) ≤ (extractFastMeta fl sMid.mem).drainPos ∧
    (extractFastMeta fl sMid.mem).tryAct = 0

/-- Decidability instance for `advanceMidDone`. -/
instance instDecidableAdvanceMidDone (fl : FastEpochLayout) (s₀ : Memory.State) :
    Decidable (advanceMidDone fl s₀) :=
  let sMid := (Memory.spec 0).clientState s₀ (drainTicks16Prog fl.pBase)
  let rt := fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)
  inferInstanceAs (Decidable
    (sMid.mem (rt.base + rt.hdrIA) ≤ (extractFastMeta fl sMid.mem).drainPos ∧
      (extractFastMeta fl sMid.mem).tryAct = 0))

/-- Candidate salt-search work-budget slack `k` on bucket `b`: whenever `tryAct = 1` and
`tryBkt = b`, `4 * tryIns + 5 * (bp.bktCount b - tryPos) + k ≤ 20 * slabScale fl.N ^ 12`. -/
@[expose] def TrySlackAt (fl : FastEpochLayout) (bp : BlockPoolState) (b k : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  let fm := extractFastMeta fl mem
  fm.tryAct = 1 → fm.tryBkt = b →
    4 * fm.tryIns + 5 * (bp.bktCount b - fm.tryPos) + k ≤ 20 * slabScale fl.N ^ 12

/-- Shared postcondition for drain ticks and drain batches: records post-state `Memory.WellFormed`,
unchanged `frontier`, `FastEpochInvGen` (with the same `bp` and `s_abs`), preservation of every
`BufCur` `MemRep`, `fl.io.ownedSet`, allocated words below `s₀.frontier` outside
`fl.OwnsFastAddr`, and the `curBufRole` and `subStep` fields of `extractFastMeta`. -/
structure DrainTickPost (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (s₀ t : Memory.State) : Prop where
  /-- Post-state remains `w`-bit word well-formed. -/
  wellFormed : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Full 3-tier `FastEpochInvGen` invariant holds with the same `bp` and `s_abs`. -/
  inv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs
  /-- Every `BufCur` trie representation at `s₀` remains represented at `t`. -/
  cur_memRep :
    ∀ curTr : BufTrie,
      (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole).MemRep curTr s₀.mem →
      (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole).MemRep curTr t.mem
  /-- Slot I/O memory (`fl.io.ownedSet`) is unchanged. -/
  io_frame : ∀ addr ∈ fl.io.ownedSet, t.mem addr = s₀.mem addr
  /-- All allocated words below `s₀.frontier` outside `fl.OwnsFastAddr` are unchanged. -/
  outside_frame : ∀ addr < s₀.frontier, ¬fl.OwnsFastAddr addr → t.mem addr = s₀.mem addr
  /-- Active buffer role `curBufRole` is unchanged. -/
  curBufRole_eq : (extractFastMeta fl t.mem).curBufRole = (extractFastMeta fl s₀.mem).curBufRole
  /-- Sub-epoch step counter `subStep` is unchanged. -/
  subStep_eq : (extractFastMeta fl t.mem).subStep = (extractFastMeta fl s₀.mem).subStep

/-- Postcondition for `drainTryTickProg`: records `DrainTickPost`, the exact `clientState`
equation in terms of `drainTryStepProg` and `drainOldSlotProg`, and the `+1` `TrySlackAt` step for
every bucket `b` with `bp.bktCount b < capMaxWhp fl.N` and every `k ≤ 4`. -/
structure DrainTryTickPost (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (s₀ t : Memory.State) : Prop where
  /-- Shared drain-tick invariant and frame guarantees. -/
  core : DrainTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t
  /-- Exact realization-state equation in terms of `drainTryStepProg` and `drainOldSlotProg`. -/
  state_eq :
    let s₁ := (Memory.spec 0).clientState s₀ (drainTryStepProg fl.pBase)
    t = if (extractFastMeta fl s₀.mem).tryAct = 1 then
          if (extractFastMeta fl s₁.mem).tryAct = 0 then
            (Memory.spec 0).clientState s₁ (drainOldSlotProg fl.pBase)
          else s₁
        else s₀
  /-- One-step `TrySlackAt` increase up to slack `5` on buckets strictly below `capMaxWhp fl.N`. -/
  try_slack :
    ∀ b k, bp.bktCount b < capMaxWhp fl.N → k ≤ 4 →
      TrySlackAt fl bp b k s₀.mem → TrySlackAt fl bp b (k + 1) t.mem

/-- First-half fast-path outcome of `advanceSubEpochProg`: records `FastEpochInv` (with the same
`bp` and `s_abs`), preservation of `fl.io.ownedSet` from `s₀`, preservation of every
`BufRt.MemRep` (for all `r : ℕ`) from the post-`drainTicks16Prog` state `sMid`, and that
`extractFastMeta fl t.mem` equals `extractFastMeta fl sMid.mem` with `subStep` replaced by
`(extractFastMeta fl s₀.mem).subStep + 1`. -/
structure AdvanceSubEpochHalf1Fast (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (s₀ t : Memory.State) : Prop where
  /-- Steady-state `FastEpochInv` (`slackCur = 0`) holds with the same `bp` and `s_abs`. -/
  inv : FastEpochInv fl bp slack θ_bkt θ_fp t.mem s_abs
  /-- Slot I/O memory (`fl.io.ownedSet`) matches `s₀`. -/
  io_frame : ∀ addr ∈ fl.io.ownedSet, t.mem addr = s₀.mem addr
  /-- Every `BufRt.MemRep` in the post-`drainTicks16Prog` state persists in `t`. -/
  trie_memRep :
    ∀ (r : ℕ) (tr : BufTrie),
      (fl.trieL.toBufRt r).MemRep tr
        ((Memory.spec 0).clientState s₀ (drainTicks16Prog fl.pBase)).mem →
      (fl.trieL.toBufRt r).MemRep tr t.mem
  /-- Extracted metadata matches the post-`drainTicks16Prog` state except `subStep`. -/
  meta_eq :
    extractFastMeta fl t.mem =
      { extractFastMeta fl ((Memory.spec 0).clientState s₀ (drainTicks16Prog fl.pBase)).mem with
        subStep := (extractFastMeta fl s₀.mem).subStep + 1 }

/-- Midpoint fallback outcome of `advanceSubEpochProg`: records that the extracted fallback pool
has `nSide = bp.nSide` and that `fl.fbL.StateInv` holds for `s_abs` and the transported bucket
seed `hN ▸ θ_bkt`. -/
structure AdvanceSubEpochFallback (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (s_abs : Fin fl.U → Option (Fin fl.V))
    (hN : fl.fbL.N = fl.N) (t : Memory.State) : Prop where
  /-- Fallback item count equals `bp.nSide`. -/
  nSide_eq : (extractFallback fl.mp t.mem).nSide = bp.nSide
  /-- Fallback-mode layout invariant holds for `s_abs`. -/
  fb_inv : fl.fbL.StateInv slack (hN ▸ θ_bkt) t.mem s_abs

/-- Postcondition for `advanceSubEpochProg`: records `Memory.WellFormed`, unchanged `frontier`,
`fl.ParamTable`, preservation of allocated words below `s₀.frontier` outside `fl.OwnsFastAddr`,
preservation of `extractPageUnperm` and live partner pairs when `fl.io.usePaged ≠ 0`, and the
three conditional branch outcomes (`AdvanceSubEpochHalf1Fast`, `AdvanceSubEpochFallback`, and
`AdvanceSubEpochHalf2`). -/
structure AdvanceSubEpochPost (fl : FastEpochLayout) (bp : BlockPoolState) (w slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (hN : fl.fbL.N = fl.N)
    (s₀ t : Memory.State) : Prop where
  /-- Post-state remains `w`-bit word well-formed. -/
  wellFormed : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Static 64-word parameter table holds at `t`. -/
  param_table : fl.ParamTable t.mem
  /-- All allocated words below `s₀.frontier` outside `fl.OwnsFastAddr` are unchanged. -/
  outside_frame : ∀ addr < s₀.frontier, ¬fl.OwnsFastAddr addr → t.mem addr = s₀.mem addr
  /-- In paged mode (`usePaged ≠ 0`), `extractPageUnperm` and live partner pairs are unchanged. -/
  partner_frame :
    fl.io.usePaged ≠ 0 →
      extractPageUnperm fl.io.pgL t.mem = extractPageUnperm fl.io.pgL s₀.mem ∧
      ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
        slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx
  /-- First-half fast outcome when `subStep + 1 < Q / 2` or `advanceMidDone fl s₀`. -/
  half1_fast :
    (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2 →
    ((extractFastMeta fl s₀.mem).subStep + 1 < qEpochWhp fl.N / 2 ∨ advanceMidDone fl s₀) →
    AdvanceSubEpochHalf1Fast fl bp slack θ_bkt θ_fp s_abs s₀ t
  /-- Midpoint fallback outcome when `subStep + 1 = Q / 2` and `¬advanceMidDone fl s₀`. -/
  half1_fallback :
    (extractFastMeta fl s₀.mem).subStep + 1 = qEpochWhp fl.N / 2 →
    ¬advanceMidDone fl s₀ →
    AdvanceSubEpochFallback fl bp slack θ_bkt s_abs hN t
  /-- Second-half clearing and rollover outcome when `¬(subStep < Q / 2)`. -/
  half2 :
    ¬(extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2 →
    AdvanceSubEpochHalf2 fl bp slack θ_bkt θ_fp s_abs s₀ t

/-! ## Section 2: Drain-Tick Specifications, Induction Bridges, and Realizations -/

private theorem DrainTickPost.refl {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs) :
    DrainTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s s :=
  ⟨hwf, rfl, hinv, fun _ h => h, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

private theorem DrainTickPost.trans {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ s₁ s₂ : Memory.State}
    (h1 : DrainTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ s₁)
    (h2 : DrainTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s₁ s₂) :
    DrainTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ s₂ :=
  ⟨h2.wellFormed, h2.frontier_eq.trans h1.frontier_eq, h2.inv,
    fun tr h => by
      have h' := h2.cur_memRep tr
      rw [h1.curBufRole_eq] at h'
      exact h' (h1.cur_memRep tr h),
    fun a ha => (h2.io_frame a ha).trans (h1.io_frame a ha),
    fun a ha hno => (h2.outside_frame a (h1.frontier_eq.symm ▸ ha) hno).trans
      (h1.outside_frame a ha hno),
    h2.curBufRole_eq.trans h1.curBufRole_eq, h2.subStep_eq.trans h1.subStep_eq⟩

private theorem drainOldSlot_of_inv {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2)
    (hta0 : (extractFastMeta fl s.mem).tryAct = 0) :
    Memory.FramedTriple w s (drainOldSlotProg fl.pBase)
      (28615 + 36 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2 * cTabWhp fl.c)
      (drainOldSlotFrame fl (1 - (extractFastMeta fl s.mem).curBufRole)) fun _ t =>
        t = (Memory.spec 0).clientState s (drainOldSlotProg fl.pBase) ∧
        DrainTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s t ∧
        ∀ b, bp.bktCount b < capMaxWhp fl.N → TrySlackAt fl bp b 5 t.mem := by
  obtain ⟨_, oldTr, _, _, _, htiers⟩ := hinv.tiers
  have hv_old := ((ite_eq_left hsub).mp htiers.old_half).1
  refine (framedTriple_with_realization
    (drainOldSlotProg_framedTriple hwf hv hinv hsub hta0 htiers.old_mem_rep hv_old)).mono le_rfl
    fun _ t ⟨_, ht, hp⟩ => ⟨ht, ⟨hp.wellFormed, hp.frontier_eq, hp.inv, hp.cur_memRep,
      hp.io_frame, hp.outside_frame, hp.curBufRole_eq, hp.subStep_eq⟩, ?_⟩
  intro b hcnt hta' _
  by_cases hdp : (extractFastMeta fl s.mem).drainPos < oldTr.itemAlloc
  · rcases hp.active_cases hdp with hin | ⟨_, _, _, hins⟩ | ⟨_, _, _, _, hst⟩ |
        ⟨_, _, _, _, htr⟩
    · exact absurd (hta'.symm.trans hin.tryAct_zero) Nat.one_ne_zero
    · exact absurd (hta'.symm.trans hins.tryAct_zero) Nat.one_ne_zero
    · exact absurd (hta'.symm.trans hst.tryAct_zero) Nat.one_ne_zero
    · dsimp only [capMaxWhp] at hcnt
      rw [htr.tryIns_zero, htr.tryPos_zero]
      omega
  · rw [hp.exhausted_eq (Nat.not_lt.mp hdp)] at hta'
    exact absurd (hta'.symm.trans hta0) Nat.one_ne_zero

private theorem drainTryStepFrame_sub_oldSlot (fl : FastEpochLayout) (oldRole : ℕ) :
    drainTryStepFrame fl ⊆ drainOldSlotFrame fl oldRole
  | _, .inl h => .inl (.inl h)
  | _, .inr h => by
    rcases h with rfl | rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))

private theorem readTryAct_ite_ft {fl : FastEpochLayout} {w v c c' : ℕ} {s : Memory.State}
    {S : Set ℕ} {p₁ p₂ : Memory.Prog Unit} {Q : Unit → Memory.State → Prop}
    (hr : FastLayoutReady w fl s) (hc : 2 + c ≤ c')
    (h₁ : (extractFastMeta fl s.mem).tryAct = v → Memory.FramedTriple w s p₁ c S Q)
    (h₂ : (extractFastMeta fl s.mem).tryAct ≠ v → Memory.FramedTriple w s p₂ c S Q) :
    Memory.FramedTriple w s
      (fastReadMetaProg (fl.pBase, 6) >>= fun ta => if ta = v then p₁ else p₂) c' S Q :=
  (FramedTriple.call_eq (fastReadMetaProg_framedTriple hr (by decide : 6 < 18))
    (Set.empty_subset _) (FramedTriple.ite (cond := s.mem (fl.metaBase + 6) = v) h₁ h₂)).mono
    hc fun _ _ => id

/-- `Memory.FramedTriple` specification for `drainTryTickProg`
(`cost ≤ 31766 + 42 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2 * cTabWhp fl.c`,
`S = drainOldSlotFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)`): establishes
`DrainTryTickPost` on all hash seeds. -/
theorem drainTryTickProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs) :
    Memory.FramedTriple w s₀ (drainTryTickProg fl.pBase)
      (31766 + 42 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2 * cTabWhp fl.c)
      (drainOldSlotFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)) fun _ t =>
        DrainTryTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t := by
  unfold drainTryTickProg
  refine readTryAct_ite_ft (hinv.ready hv rfl)
    (c := (3147 + 6 * dTabWhp fl.c * (cTabWhp fl.c + 2)) +
      (2 + (28615 + 36 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2 * cTabWhp fl.c)))
    ?_ (fun hta => ?_) fun hta => ?_
  · simp only [Nat.mul_assoc]
    omega
  · refine FramedTriple.call
      (framedTriple_with_realization (drainTryStepProg_framedTriple hwf hv hinv))
      (drainTryStepFrame_sub_oldSlot fl _) fun _ s₁ ⟨_, hs₁, hout⟩ _ => ?_
    have hv₁ : fl.Valid w s₁.frontier := hout.frontier_eq.symm ▸ hv
    have hc₁ : DrainTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ s₁ :=
      ⟨hout.wf, hout.frontier_eq, hout.inv, hout.trie_pres _, hout.io_pres, hout.outside_pres,
        hout.curBufRole_eq, hout.subStep_eq⟩
    refine readTryAct_ite_ft (hout.inv.ready hv₁ rfl) le_rfl (fun hta₁ => ?_) fun hta₁ => ?_
    · obtain ⟨_, _, _, _, _, htiers₀⟩ := hinv.tiers
      have hsub₁ : (extractFastMeta fl s₁.mem).subStep < qEpochWhp fl.N / 2 :=
        hout.subStep_eq.symm ▸ (htiers₀.try_inv hta).subStep_lt
      refine (drainOldSlot_of_inv hout.wf hv₁ hout.inv hsub₁ hta₁).weaken
        (fun _ h => by rwa [← hout.curBufRole_eq])
        fun _ t ⟨ht, hc₂, hsl⟩ _ => ⟨hc₁.trans hc₂, ?_, fun b k hcnt hk _ hta' htb' => ?_⟩
      · dsimp only
        rw [← hs₁, ite_eq_left hta, ite_eq_left hta₁, ht]
      · have := hsl b hcnt hta' htb'
        omega
    · refine FramedTriple.pure ⟨hc₁, ?_, fun b k hcnt hk hin _ htb₁ => ?_⟩
      · dsimp only
        rw [← hs₁, ite_eq_left hta, ite_eq_right hta₁]
      · rcases hout.active_cases hta with hsc | hadv | hcm
        · have htb₀ : (extractFastMeta fl s₀.mem).tryBkt = b := hsc.tryBkt_eq.symm.trans htb₁
          have h0 := hin hta htb₀
          have hlt := hsc.tryPos_lt
          rw [htb₀] at hlt
          have := hsc.tryPos_eq
          have := hsc.tryIns_le
          omega
        · dsimp only [capMaxWhp] at hcnt
          rw [hadv.tryIns_eq, hadv.tryPos_eq]
          omega
        · exact absurd hcm.tryAct_eq hta₁
  · refine FramedTriple.pure ⟨DrainTickPost.refl hwf hinv, ?_,
      fun _ _ _ _ _ hta' _ => absurd hta' hta⟩
    dsimp only
    rw [ite_eq_right hta]

/-- `Memory.FramedTriple` specification for `drainTrySteps5Prog` (`cost ≤ 5 * drainTickCost fl.c`,
`S = drainOldSlotFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)`): establishes
`DrainTickPost` and `TrySlackAt fl bp b 5` for every bucket `b` with
`bp.bktCount b < capMaxWhp fl.N`. -/
theorem drainTrySteps5Prog_framedTriple {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs) :
    Memory.FramedTriple w s₀ (drainTrySteps5Prog fl.pBase) (5 * drainTickCost fl.c)
      (drainOldSlotFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)) fun _ t =>
        DrainTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t ∧
        ∀ b, bp.bktCount b < capMaxWhp fl.N → TrySlackAt fl bp b 5 t.mem := by
  unfold drainTrySteps5Prog
  refine ((Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (fun i _ t => DrainTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t ∧
      ∀ b, bp.bktCount b < capMaxWhp fl.N → TrySlackAt fl bp b i t.mem)
    ⟨DrainTickPost.refl hwf hinv, fun b _ hta1 htb => ?_⟩
    (fun i hi _ t ⟨hc, hsl⟩ _ => ⟨trivial, ?_⟩)
    fun _ _ h _ => h).2).mono (Nat.mul_comm (drainTickCost fl.c) 5).le fun _ _ => id
  · obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    have hwk := (htiers.try_inv hta1).work_le
    rw [htb] at hwk
    omega
  · have hft := drainTryTickProg_framedTriple hc.wellFormed (hc.frontier_eq.symm ▸ hv) hc.inv
    rw [hc.curBufRole_eq] at hft
    refine hft.mono ?_ fun _ _ hp =>
      ⟨hc.trans hp.core, fun b hcnt => hp.try_slack b i hcnt (by omega) (hsl b hcnt)⟩
    unfold drainTickCost
    omega

/-- `Memory.FramedTriple` specification for `drainTickProg` (`cost ≤ drainTickCost fl.c`,
`S = drainOldSlotFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)`): in the first half
`subStep < qEpochWhp fl.N / 2`, establishes `DrainTickPost` and the exact `clientState` dispatch
equation between `drainTryTickProg` and `drainOldSlotProg`. -/
theorem drainTickProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2) :
    Memory.FramedTriple w s₀ (drainTickProg fl.pBase) (drainTickCost fl.c)
      (drainOldSlotFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)) fun _ t =>
        DrainTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t ∧
        t = if (extractFastMeta fl s₀.mem).tryAct = 1 then
              (Memory.spec 0).clientState s₀ (drainTryTickProg fl.pBase)
            else
              (Memory.spec 0).clientState s₀ (drainOldSlotProg fl.pBase) := by
  unfold drainTickProg
  refine readTryAct_ite_ft (hinv.ready hv rfl)
    (c := 31766 + 42 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2 * cTabWhp fl.c)
    ?_ (fun hta => ?_) fun hta => ?_
  · unfold drainTickCost
    omega
  · exact (framedTriple_with_realization (drainTryTickProg_framedTriple hwf hv hinv)).mono le_rfl
      fun _ _ ⟨_, ht, hp⟩ => ⟨hp.core, by rw [ite_eq_left hta, ht]⟩
  · obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    have hta0 : (extractFastMeta fl s₀.mem).tryAct = 0 := by
      have := htiers.try_le
      omega
    refine (drainOldSlot_of_inv hwf hv hinv hsub hta0).mono ?_
      fun _ _ ⟨ht, hc, _⟩ => ⟨hc, by rw [ite_eq_right hta, ht]⟩
    simp only [Nat.mul_assoc]
    omega

/-- `Memory.FramedTriple` specification for `drainTicks16Prog` (`cost ≤ 16 * drainTickCost fl.c`,
`S = drainOldSlotFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)`): in the first half
`subStep < qEpochWhp fl.N / 2`, establishes `DrainTickPost`. -/
theorem drainTicks16Prog_framedTriple {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2) :
    Memory.FramedTriple w s₀ (drainTicks16Prog fl.pBase) (16 * drainTickCost fl.c)
      (drainOldSlotFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)) fun _ t =>
        DrainTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t := by
  unfold drainTicks16Prog
  refine ((Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (fun _ _ t => DrainTickPost slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t)
    (DrainTickPost.refl hwf hinv)
    (fun _ _ _ t hc _ => ⟨trivial, ?_⟩)
    fun _ _ h _ => h).2).mono (Nat.mul_comm (drainTickCost fl.c) 16).le fun _ _ => id
  exact (drainTickProg_framedTriple hc.wellFormed (hc.frontier_eq.symm ▸ hv) hc.inv
    (hc.subStep_eq.symm ▸ hsub)).weaken
    (fun _ h => by rwa [← hc.curBufRole_eq]) fun _ _ ⟨hp, _⟩ _ => hc.trans hp

private theorem iterate_unit_fwd_ind (step : ℕ → Memory.Prog Unit) (pBase n : ℕ)
    (s₀ : Memory.State) (P : ℕ → Memory.State → Prop) (h0 : P 0 s₀)
    (hstep : ∀ k < n, ∀ t, P k t → P (k + 1) ((Memory.spec 0).clientState t (step pBase))) :
    P n ((Memory.spec 0).clientState s₀ (iterate (fun (y, _) => step y) pBase n ())) :=
  (iterate_invariant_of (fun (y, _) => step y) pBase
    (fun j _ t => j ≤ n ∧ P (n - j) t)
    (fun j _ t ⟨hj, hp⟩ => ⟨by omega,
      (show n - (j + 1) + 1 = n - j by omega) ▸ hstep (n - (j + 1)) (by omega) t hp⟩)
    (n := n) (a := ()) ⟨le_rfl, (Nat.sub_self n).symm ▸ h0⟩).2

/-- Forward step-indexed invariant induction across the five `drainTryTickProg` steps of
`drainTrySteps5Prog`. -/
theorem drainTrySteps5Prog_ind (pBase : ℕ) (s₀ : Memory.State)
    (P : ℕ → Memory.State → Prop) (h0 : P 0 s₀)
    (hstep : ∀ k < 5, ∀ t, P k t →
      P (k + 1) ((Memory.spec 0).clientState t (drainTryTickProg pBase))) :
    P 5 ((Memory.spec 0).clientState s₀ (drainTrySteps5Prog pBase)) := by
  unfold drainTrySteps5Prog
  exact iterate_unit_fwd_ind drainTryTickProg pBase 5 s₀ P h0 hstep

/-- Forward step-indexed invariant induction across the sixteen `drainTickProg` steps of
`drainTicks16Prog`. -/
theorem drainTicks16Prog_ind (pBase : ℕ) (s₀ : Memory.State)
    (P : ℕ → Memory.State → Prop) (h0 : P 0 s₀)
    (hstep : ∀ k < 16, ∀ t, P k t →
      P (k + 1) ((Memory.spec 0).clientState t (drainTickProg pBase))) :
    P 16 ((Memory.spec 0).clientState s₀ (drainTicks16Prog pBase)) := by
  unfold drainTicks16Prog
  exact iterate_unit_fwd_ind drainTickProg pBase 16 s₀ P h0 hstep

private theorem realizesBounded_iterate_unit (step : ℕ → Memory.Prog Unit)
    {P : ℕ → ℕ → Memory.State → Prop}
    (hstep : RealizesBounded .exact step (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := Unit)) FastEpochInvPre (fun _ _ => 0))
    (hsub : ∀ {w d s}, P w d s → FastEpochInvPre w d s)
    (hpres : ∀ {w d s}, Memory.WellFormed w s → P w d s →
      P w d ((Memory.spec 0).clientState s (step d))) :
    ∀ n : ℕ, RealizesBounded .exact (fun d => iterate (fun (y, _) => step y) d n ())
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := Unit)) P (fun _ _ => 0)
  | 0 => by
    change RealizesBounded .exact (fun _ => pure ()) _ _ _ _
    realize
  | n + 1 =>
    have ih := realizesBounded_iterate_unit step hstep hsub hpres n
    have hseq : ∀ (rest : ℕ → Memory.Prog Unit),
        RealizesBounded .exact rest (WordEncoding.encode (α := ℕ))
          (WordEncoding.encode (α := Unit)) P (fun _ _ => 0) →
        RealizesBounded .exact (fun d => step d >>= fun _ => rest d)
          (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := Unit)) P (fun _ _ => 0) :=
      fun _ _ => by
        realize
        all_goals first | exact hsub h | exact hpres hmem h
    hseq _ ih

private theorem realizesBounded_drainTryTick :
    RealizesBounded .exact drainTryTickProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := Unit))
      FastEpochInvPre (fun _ _ => 0) := by
  unfold drainTryTickProg
  realize [realizesBounded_fastReadMeta, realizesBounded_drainTryStep,
    realizesBounded_drainOldSlot]
  all_goals
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    have hr := hinv.ready hv rfl
    have c6 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 6 < 18))
    obtain ⟨_, s₁, -, hs₁, -, -, hout⟩ := (drainTryStepProg_framedTriple hmem hv hinv).exists_eq
    have hv₁ : fl.Valid w s₁.frontier := hout.frontier_eq.symm ▸ hv
    have hr₁ := hout.inv.ready hv₁ rfl
    have c6' := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr₁ (by decide : 6 < 18))
    simp only [c6.2, hs₁, c6'.2] at *
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, rfl, hr₁⟩
    | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩
    | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv₁, hout.inv⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `drainTrySteps5Prog` (`¬ReadsWidth`,
`work = 0`) under `FastEpochInvPre`. -/
theorem realizesBounded_drainTrySteps5 :
    RealizesBounded .exact drainTrySteps5Prog
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := Unit))
      FastEpochInvPre (fun _ _ => 0) := by
  unfold drainTrySteps5Prog
  refine realizesBounded_iterate_unit drainTryTickProg realizesBounded_drainTryTick
    (fun h => h) ?_ 5
  rintro w _ s hwf ⟨sc, fl, bp, sl, θb, θf, sa, rfl, hv, hi⟩
  obtain ⟨_, _, -, hs, -, -, hp⟩ := (drainTryTickProg_framedTriple hwf hv hi).exists_eq
  rw [hs]
  exact ⟨sc, fl, bp, sl, θb, θf, sa, rfl, hp.core.frontier_eq.symm ▸ hv, hp.core.inv⟩

private theorem realizesBounded_drainTick :
    RealizesBounded .exact drainTickProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := Unit))
      FastEpochInvPre (fun _ _ => 0) := by
  unfold drainTickProg
  realize [realizesBounded_fastReadMeta, realizesBounded_drainTryTick,
    realizesBounded_drainOldSlot]
  all_goals
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    have hr := hinv.ready hv rfl
    have c6 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 6 < 18))
    simp only [c6.2] at *
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩

private def DrainHalfPre (w pBase : ℕ) (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)),
    fl.pBase = pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs ∧
    (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2

private theorem realizesBounded_drainTicks16 :
    RealizesBounded .exact drainTicks16Prog
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := Unit))
      DrainHalfPre (fun _ _ => 0) := by
  unfold drainTicks16Prog
  refine realizesBounded_iterate_unit drainTickProg realizesBounded_drainTick
    (fun ⟨sc, fl, bp, sl, θb, θf, sa, hp, hv, hi, _⟩ => ⟨sc, fl, bp, sl, θb, θf, sa, hp, hv, hi⟩)
    ?_ 16
  rintro w _ s hwf ⟨sc, fl, bp, sl, θb, θf, sa, rfl, hv, hi, hsub⟩
  obtain ⟨_, _, -, hs, -, -, hp, _⟩ := (drainTickProg_framedTriple hwf hv hi hsub).exists_eq
  rw [hs]
  exact ⟨sc, fl, bp, sl, θb, θf, sa, rfl, hp.frontier_eq.symm ▸ hv, hp.inv,
    hp.subStep_eq.symm ▸ hsub⟩

/-! ## Section 3: Sub-Epoch Advancement Specification and Realization -/

private theorem partner_of_io {fl : FastEpochLayout} {bp : BlockPoolState} {w slack : ℕ}
    {s₀ t : Memory.State} (hv : fl.Valid w s₀.frontier)
    (hbp : fl.sysL.StateInv bp slack s₀.mem)
    (hio : ∀ addr ∈ fl.io.ownedSet, t.mem addr = s₀.mem addr) :
    fl.io.usePaged ≠ 0 →
      extractPageUnperm fl.io.pgL t.mem = extractPageUnperm fl.io.pgL s₀.mem ∧
      ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
        slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx :=
  let ⟨_, _, hio_inv⟩ := hbp
  SlotIoLayout.partner_congr_of_outside (hv.w_eq_io ▸ (hv.w_eq ▸ hv.io_valid.hw : 0 < fl.w))
    hio_inv hio

private theorem oldItemAlloc_ft {fl : FastEpochLayout} {w : ℕ} {oldTr : BufTrie}
    {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hrep : (fl.trieL.toBufRt (1 - (extractFastMeta fl s.mem).curBufRole)).MemRep oldTr s.mem) :
    Memory.FramedTriple w s (fastBufItemAllocProg (fl.pBase, 1 - s.mem (fl.metaBase + 3))) 11 ∅
      fun r t => r = oldTr.itemAlloc ∧ t = s :=
  (fastBufItemAllocProg_framedTriple hr (role := 1 - s.mem (fl.metaBase + 3))
    ((Nat.sub_le 1 _).trans_lt (by decide)) hrep).mono le_rfl fun _ _ p => p.symm

private theorem advance_half1_write_ft {fl : FastEpochLayout} {bp : BlockPoolState} {w slack : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ sMid : Memory.State}
    (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen 1 fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hss_fit : Fits w ((extractFastMeta fl s₀.mem).subStep + 1))
    (hsMid : sMid = (Memory.spec 0).clientState s₀ (drainTicks16Prog fl.pBase))
    (hmid : DrainTickPost 1 fl bp w slack θ_bkt θ_fp s_abs s₀ sMid)
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (hcond : (extractFastMeta fl s₀.mem).subStep + 1 < qEpochWhp fl.N / 2 ∨
      advanceMidDone fl s₀) :
    Memory.FramedTriple w sMid
      (fastWriteMetaProg ((fl.pBase, 4), (extractFastMeta fl s₀.mem).subStep + 1)) 2
      (advanceSubEpochFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)) fun _ t =>
        AdvanceSubEpochPost fl bp w slack θ_bkt θ_fp s_abs (fastFbN_eq hv) s₀ t := by
  have hvMid : fl.Valid w sMid.frontier := hmid.frontier_eq.symm ▸ hv
  refine ((fastWriteMetaProg_framedTriple (hmid.inv.ready hvMid rfl) (off := 4)
    (val := (extractFastMeta fl s₀.mem).subStep + 1) ⟨by decide, by decide⟩
    hss_fit).wellFormed hmid.wellFormed).weaken
    (fun _ h => .inl (.inr (.inr (.inr (.inl (Set.mem_singleton_iff.mp h))))))
    fun _ t ⟨⟨_, ht, _⟩, hwf_t⟩ hmod => ?_
  have hf := trieScalar_frame hvMid hmid.inv
    (hmod.mono fun _ h => .inr (.inr (.inl (Set.mem_singleton_iff.mp h))))
  have htr := shadow_trie_congr hvMid
    (fun _ h => Set.mem_singleton_iff.mp h ▸ Or.inl ⟨by omega, by omega⟩) hmod
  have hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl sMid.mem with subStep := (extractFastMeta fl s₀.mem).subStep + 1 } := by
    rw [hf.meta_eq, ht]
    dsimp only [extractFastMeta]
    congr 1 <;> update_simp
  obtain ⟨_, oldTr, _, mapOld, _, htiers⟩ := hmid.inv.tiers
  obtain ⟨hv_old, hia_old, hna_old, hdp_old, hscan, hsnd⟩ :=
    (ite_eq_left (hmid.subStep_eq.symm ▸ hsub)).mp htiers.old_half
  have hinv_t : FastEpochInv fl bp slack θ_bkt θ_fp t.mem s_abs := by
    refine hf.mk_subStep_inv hmid.inv htiers hfm (by omega)
      (hmid.subStep_eq ▸ htiers.cur_item_le) (htr _ oldTr htiers.old_mem_rep) ?_
    by_cases hlt : (extractFastMeta fl s₀.mem).subStep + 1 < qEpochWhp fl.N / 2
    · simp only [hfm, hlt, ↓reduceIte]
      exact ⟨hv_old, hia_old, hna_old, hdp_old, hscan, fun rk b loc hm =>
        let ⟨hc, hb, hl, u, hrk, hk⟩ := hsnd rk b loc hm
        ⟨hc, hb, hl, u, hrk, (hf.key_eq b hb loc hl).trans hk⟩⟩
    · obtain ⟨hia_dp, hta0⟩ := hcond.resolve_left hlt
      obtain ⟨_, _, _, hia_eq, _⟩ := htiers.old_mem_rep
      rw [← hsMid, ← hmid.curBufRole_eq, hia_eq] at hia_dp
      rw [← hsMid] at hta0
      simp only [hfm, hlt, ↓reduceIte]
      refine ⟨funext fun rk => ?_, hta0, hv_old.toClearable, ?_⟩
      · cases hm : mapOld rk with
        | none => rfl
        | some _ =>
          obtain ⟨id, hid, hchk⟩ := hv_old.exists_checkSlot_of_map_some hm
          exact absurd (hchk.symm.trans (hscan id (Nat.lt_min.mpr ⟨hid.trans_le hia_dp, hid⟩)))
            (Option.some_ne_none _)
      · rw [show (extractFastMeta fl s₀.mem).subStep + 1 - qEpochWhp fl.N / 2 = 0 by omega,
          Nat.mul_zero, Nat.sub_zero]
        exact le_max_of_le_right hna_old
  have hio_tot : ∀ a ∈ fl.io.ownedSet, t.mem a = s₀.mem a :=
    fun a ha => (hf.io_frame a ha).trans (hmid.io_frame a ha)
  exact ⟨hwf_t, (by rw [ht] : t.frontier = sMid.frontier).trans hmid.frontier_eq, hf.param_table,
    fun a ha hno => (hf.outside_frame a (hmid.frontier_eq.symm ▸ ha) hno).trans
      (hmid.outside_frame a ha hno),
    partner_of_io hv hinv.bp_inv hio_tot, fun _ _ => ⟨hinv_t, hio_tot, hsMid ▸ htr, hsMid ▸ hfm⟩,
    fun heq hnd => absurd (hcond.resolve_left heq.not_lt) hnd, fun hn => absurd hsub hn⟩

private theorem advanceMidProg_ft {fl : FastEpochLayout} {bp : BlockPoolState} {w slack : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ sMid : Memory.State}
    (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen 1 fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hss_fit : Fits w ((extractFastMeta fl s₀.mem).subStep + 1))
    (hsMid : sMid = (Memory.spec 0).clientState s₀ (drainTicks16Prog fl.pBase))
    (hmid : DrainTickPost 1 fl bp w slack θ_bkt θ_fp s_abs s₀ sMid)
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (hnlt : ¬(extractFastMeta fl s₀.mem).subStep + 1 < qEpochWhp fl.N / 2) :
    Memory.FramedTriple w sMid
      (advanceMidProg (fl.pBase, (extractFastMeta fl s₀.mem).subStep + 1))
      (17 + if advanceMidDone fl s₀ then 2 else advanceFallbackExtraCost fl bp)
      (advanceSubEpochFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)) fun _ t =>
        AdvanceSubEpochPost fl bp w slack θ_bkt θ_fp s_abs (fastFbN_eq hv) s₀ t := by
  have hvMid : fl.Valid w sMid.frontier := hmid.frontier_eq.symm ▸ hv
  have hrMid := hmid.inv.ready hvMid rfl
  obtain ⟨_, oldTr, _, _, _, htiers⟩ := hmid.inv.tiers
  obtain ⟨_, _, _, hia_eq, _⟩ := htiers.old_mem_rep
  have h3 := fastReadMetaProg_framedTriple hrMid (by decide : 3 < 18)
  have hia := oldItemAlloc_ft hrMid htiers.old_mem_rep
  have h5 := fastReadMetaProg_framedTriple hrMid (by decide : 5 < 18)
  have h6 := fastReadMetaProg_framedTriple hrMid (by decide : 6 < 18)
  have hiff : (oldTr.itemAlloc ≤ sMid.mem (fl.metaBase + 5) ∧ sMid.mem (fl.metaBase + 6) = 0) ↔
      advanceMidDone fl s₀ := by
    dsimp only [advanceMidDone, extractFastMeta]
    rw [← hsMid, ← show sMid.mem (fl.metaBase + 3) = s₀.mem (fl.metaBase + 3) from
      hmid.curBufRole_eq, show sMid.mem ((fl.trieL.toBufRt (1 - sMid.mem (fl.metaBase + 3))).base +
        (fl.trieL.toBufRt (1 - sMid.mem (fl.metaBase + 3))).hdrIA) = oldTr.itemAlloc from hia_eq]
  unfold advanceMidProg
  dsimp only
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · iterate 4 framed_triple_step
    refine FramedTriple.mono
      (c := if advanceMidDone fl s₀ then 2 else advanceFallbackExtraCost fl bp) ?_ le_rfl
      fun _ _ => id
    by_cases hdone : advanceMidDone fl s₀
    · rw [ite_eq_left hdone, ite_eq_left (hiff.mpr hdone)]
      exact advance_half1_write_ft hv hinv hss_fit hsMid hmid hsub (Or.inr hdone)
    · rw [ite_eq_right hdone, ite_eq_right (mt hiff.mp hdone)]
      obtain ⟨hrep, hbal, hio_m⟩ := hmid.inv.bp_inv
      refine (fastEnterFallbackProg_framedTriple hmid.wellFormed hrMid hmid.inv.hdr_N
        hmid.inv.seed_bkt hbal.core hrep hio_m hmid.inv.refines).weaken Set.subset_union_right
        fun _ t ⟨hwf_t, hfr_t, hr_t, hns, hfb, hpg⟩ hmod => ?_
      obtain ⟨_, hpt_t, _, _⟩ := hr_t
      have hfb_owns : ∀ a ∈ fl.fbL.OwnsAddr, fl.OwnsFastAddr a := fun a ha => by
        dsimp only [FallbackLayout.OwnsAddr, FastEpochLayout.fbL] at ha
        rcases ha with he | hs
        · rw [Set.mem_singleton_iff.mp he]
          exact Or.inl ⟨by omega, by omega⟩
        · exact hvMid.sys_owns hs
      exact ⟨hwf_t, hfr_t.trans hmid.frontier_eq, hpt_t,
        fun a ha hno => (hmod.2 a (hmid.frontier_eq.symm ▸ ha)
          (fun hm => hno (hfb_owns a hm))).trans (hmid.outside_frame a ha hno),
        fun hnz => SlotIoLayout.partner_trans (partner_of_io hv hinv.bp_inv hmid.io_frame hnz)
          (hpg hnz),
        fun _ hc => absurd (hc.resolve_left hnlt) hdone, fun _ _ => ⟨hns, hfb⟩,
        fun hn => absurd hsub hn⟩
  · omega

/-- `Memory.FramedTriple` specification for `advanceSubEpochProg` from `FastEpochInvGen 1`:
establishes `AdvanceSubEpochPost` on all hash seeds within `advanceSubEpochFrame`, with cost at
most `advanceSubEpochCost fl.c` on every fast path and
`advanceSubEpochCost fl.c + advanceFallbackExtraCost fl bp` when
`subStep + 1 = qEpochWhp fl.N / 2 ∧ ¬advanceMidDone fl s₀`. -/
theorem advanceSubEpochProg_framedTriple {fl : FastEpochLayout} {bp : BlockPoolState} {w slack : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen 1 fl bp slack θ_bkt θ_fp s₀.mem s_abs) :
    Memory.FramedTriple w s₀ (advanceSubEpochProg fl.pBase)
      (if (extractFastMeta fl s₀.mem).subStep + 1 = qEpochWhp fl.N / 2 ∧
          ¬advanceMidDone fl s₀ then
        advanceSubEpochCost fl.c + advanceFallbackExtraCost fl bp
      else
        advanceSubEpochCost fl.c)
      (advanceSubEpochFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)) fun _ t =>
        AdvanceSubEpochPost fl bp w slack θ_bkt θ_fp s_abs (fastFbN_eq hv) s₀ t := by
  have hr₀ := hinv.ready hv rfl
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr₀⟩).2
  have h4 := fastReadMetaProg_framedTriple hr₀ (by decide : 4 < 18)
  let cTail := 22 + if (extractFastMeta fl s₀.mem).subStep + 1 = qEpochWhp fl.N / 2 ∧
      ¬advanceMidDone fl s₀ then advanceFallbackExtraCost fl bp else 0
  unfold advanceSubEpochProg
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · iterate 2 framed_triple_step
    simp only [hinv.param_table 23 (by decide), FastEpochLayout.paramWord, Nat.shiftRight_one]
    refine FramedTriple.mono (c := 16 * drainTickCost fl.c + 60 * (cTabWhp fl.c + 2) + cTail)
      ?_ le_rfl fun _ _ => id
    by_cases hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2
    · rw [ite_eq_left (c := s₀.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2) hsub]
      have hss_fit : Fits w ((extractFastMeta fl s₀.mem).subStep + 1) :=
        let ⟨_, _, _, _, _, _, hq, _⟩ := large_bounds_lt_n_max hv.thresh_le
        (Nat.succ_le_of_lt (hinv.subStep_lt.trans hq)).trans_lt (hv.fits_U.of_le hv.N_le_U)
      refine FramedTriple.mono (c := 16 * drainTickCost fl.c + cTail) ?_ (by omega) fun _ _ => id
      refine FramedTriple.call
        (framedTriple_with_realization (drainTicks16Prog_framedTriple hwf hv hinv hsub))
        (fun _ h => .inl (.inl h)) fun _ sMid ⟨_, hsMid, hmid⟩ _ => ?_
      by_cases hlt : (extractFastMeta fl s₀.mem).subStep + 1 < qEpochWhp fl.N / 2
      · rw [ite_eq_left (c := s₀.mem (fl.metaBase + 4) + 1 < qEpochWhp fl.N / 2) hlt]
        exact (advance_half1_write_ft hv hinv hss_fit hsMid hmid hsub (Or.inl hlt)).mono
          (Nat.le_trans (by decide : 2 ≤ 22) (Nat.le_add_right 22 _)) fun _ _ => id
      · rw [ite_eq_right (c := s₀.mem (fl.metaBase + 4) + 1 < qEpochWhp fl.N / 2) hlt]
        refine (advanceMidProg_ft hv hinv hss_fit hsMid hmid hsub hlt).mono ?_ fun _ _ => id
        dsimp only [cTail]
        have heq_h : (extractFastMeta fl s₀.mem).subStep + 1 = qEpochWhp fl.N / 2 := by omega
        by_cases hd : advanceMidDone fl s₀
        · simp only [hd, not_true_eq_false, and_false, ↓reduceIte]
          omega
        · rw [ite_eq_right hd, ite_eq_left (And.intro heq_h hd)]
          omega
    · rw [ite_eq_right (c := s₀.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2) hsub]
      refine FramedTriple.mono (c := 60 * (cTabWhp fl.c + 2) + 22) ?_ ?_ fun _ _ => id
      · exact (advanceClearHalfProg_framedTriple hwf hv hinv hsub).weaken
          (fun _ h => .inl (.inr h)) fun _ _ ⟨hwf_t, hfr_t, hout_t, h2⟩ _ =>
            ⟨hwf_t, hfr_t, h2.inv.param_table, hout_t, partner_of_io hv hinv.bp_inv h2.io_frame,
              fun h _ => absurd h hsub,
              fun h _ => absurd (by omega : (extractFastMeta fl s₀.mem).subStep <
                qEpochWhp fl.N / 2) hsub,
              fun _ => h2⟩
      · dsimp only [cTail]
        omega
  · dsimp only [cTail, advanceSubEpochCost]
    split_ifs <;> omega

private theorem realizesBounded_advanceMid :
    RealizesBounded .exact advanceMidProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (pBase, _) s => FastEpochInvPre w pBase s) (fun _ _ => 0) := by
  unfold advanceMidProg
  realize [realizesBounded_fastReadMeta, realizesBounded_fastBufItemAlloc,
    realizesBounded_fastWriteMeta, realizesBounded_fastEnterFallback]
  all_goals
    rcases d with ⟨pBase, _⟩
    obtain ⟨_, fl, _, _, _, _, _, rfl, hv, hinv⟩ := h
    have hr := hinv.ready hv rfl
    have hcr : s.mem (fl.metaBase + 3) < 2 := hinv.role_lt
    obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    have c3 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 3 < 18))
    have c5 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 5 < 18))
    have c6 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 6 < 18))
    have cia := client_of_load_framedTriple (oldItemAlloc_ft hr htiers.old_mem_rep)
    simp only [StateTransitionSpec.clientResult, c3.1, c3.2, cia.2, c5.2, c6.2] at *
    first | exact hv.fits_of_lt_2048 (by omega) | omega | exact ⟨fl, rfl, hr⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `advanceSubEpochProg` (`¬ReadsWidth`,
`work = 0`) under `FastEpochInvPre`. -/
theorem realizesBounded_advanceSubEpoch :
    RealizesBounded .exact advanceSubEpochProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := Unit))
      FastEpochInvPre (fun _ _ => 0) := by
  unfold advanceSubEpochProg
  realize [realizesBounded_fastReadMeta, realizesBounded_drainTicks16,
    realizesBounded_fastWriteMeta, realizesBounded_advanceMid, realizesBounded_advanceClearHalf]
  all_goals
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    have hr := hinv.ready hv rfl
    obtain ⟨_, _, _, _, _, _, hq, _⟩ := large_bounds_lt_n_max hv.thresh_le
    have c4 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 4 < 18))
    simp only [StateTransitionSpec.clientResult, c4.1, c4.2,
      hinv.param_table 23 (by decide), FastEpochLayout.paramWord, Nat.shiftRight_one] at *
    first
    | exact hv.fits_of_lt_2048 (by omega)
    | exact (Nat.succ_le_of_lt (hinv.subStep_lt.trans hq)).trans_lt (hv.fits_U.of_le hv.N_le_U)
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega)
        (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2)
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv,
        show ¬s.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2 by omega⟩
    | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv,
        show s.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2 by omega⟩
    | (have hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 :=
         show s.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2 by omega
       obtain ⟨_, sMid, -, hsMid, -, -, hmid⟩ :=
         (drainTicks16Prog_framedTriple hmem hv hinv hsub).exists_eq
       have hvMid : fl.Valid w sMid.frontier := hmid.frontier_eq.symm ▸ hv
       simp only [hsMid] at *
       first
       | exact ⟨fl, rfl, hmid.inv.ready hvMid rfl⟩
       | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hvMid, hmid.inv⟩)

/-! ## Section 4: Unconditional First-Half Non-Vacuity Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (θ_bkt : BktSeed fl.c fl.U fl.N)
      (θ_fp : FpSeed fl.c fl.U fl.N) (s_abs : Fin fl.U → Option (Fin fl.V))
      (s₀ s₁ : Memory.State),
      FastEpochInvPre w fl.pBase s₀ ∧
      (Memory.spec 0).clientState s₀ (drainTrySteps5Prog fl.pBase) = s₀ ∧
      (∀ b, bp.bktCount b < capMaxWhp fl.N → TrySlackAt fl bp b 5 s₀.mem) ∧
      s₁ = (Memory.spec 0).clientState s₀ (advanceSubEpochProg fl.pBase) ∧
      AdvanceSubEpochHalf1Fast fl bp 0 θ_bkt θ_fp s_abs s₀ s₁ ∧
      (extractFastMeta fl s₁.mem).subStep = 1 ∧
      (extractFastMeta fl s₁.mem).curBufRole = 0 := by
  obtain ⟨w, fl, bp, θ_bkt, θ_fp, s₀, s_abs, curTr, oldTr, _, _, hv, hwf, _, hinv, htiers,
    hcr, hss, _, hta, _, _, _, _⟩ := FastEpochInv.exists_one_old_buf_witness
  have hsub1 : (extractFastMeta fl s₀.mem).subStep + 1 < qEpochWhp fl.N / 2 := by
    have hq := two_mul_rIndepWhp_lt_qEpochWhp hv.thresh_le
    have hs : 4 ≤ sMaxWhp fl.c fl.N :=
      (Nat.le_add_left 4 (cEff fl.c)).trans (Nat.le_mul_of_pos_right _ (slabScale_pos fl.N))
    omega
  have hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2 := by omega
  have hinv₁ : FastEpochInvGen 1 fl bp 0 θ_bkt θ_fp s₀.mem s_abs :=
    { hinv with tiers := ⟨curTr, oldTr, _, _, _,
        { htiers with cur_item_le := htiers.cur_item_le.trans (Nat.le_succ _) }⟩ }
  have htry_eq : (Memory.spec 0).clientState s₀ (drainTrySteps5Prog fl.pBase) = s₀ :=
    drainTrySteps5Prog_ind fl.pBase s₀ (fun _ t => t = s₀) rfl fun _ _ t ht => by
      subst t
      obtain ⟨_, _, -, hs, -, -, hp⟩ := (drainTryTickProg_framedTriple hwf hv hinv).exists_eq
      have hst := hp.state_eq
      dsimp only at hst
      rw [hs, hst, ite_eq_right (show (extractFastMeta fl s₀.mem).tryAct ≠ 1 by omega)]
  obtain ⟨_, sTry, -, hsTry, -, -, _, hsl5⟩ :=
    (drainTrySteps5Prog_framedTriple hwf hv hinv).exists_eq
  have hsTry_eq : sTry = s₀ := hsTry.symm.trans htry_eq
  obtain ⟨_, sMid, -, hsMid, -, -, hmid⟩ :=
    (drainTicks16Prog_framedTriple hwf hv hinv₁ hsub).exists_eq
  have hft_adv := advanceSubEpochProg_framedTriple hwf hv hinv₁
  rw [ite_eq_right (fun h : _ ∧ _ => hsub1.ne h.1)] at hft_adv
  obtain ⟨_, s₁, -, hs₁, -, -, hpost⟩ := hft_adv.exists_eq
  have hf1 := hpost.half1_fast hsub (Or.inl hsub1)
  refine ⟨w, fl, bp, θ_bkt, θ_fp, s_abs, s₀, s₁,
    ⟨1, fl, bp, 0, θ_bkt, θ_fp, s_abs, rfl, hv, hinv₁⟩,
    htry_eq, hsTry_eq ▸ hsl5, hs₁.symm, hf1, ?_, ?_⟩
  · rw [hf1.meta_eq]
    dsimp only
    rw [hss]
  · rw [hf1.meta_eq]
    dsimp only
    rw [hsMid, hmid.curBufRole_eq, hcr]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
