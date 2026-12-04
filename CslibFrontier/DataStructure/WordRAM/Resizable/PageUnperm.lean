/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild

/-!
# Deamortized 4-Stage In-Place Page-Arena Unpermutation (`PageUnpermState`)

This module is an **intermediate step** toward `#3167` and `#5356` (not the full resizable dynamic
dictionary endpoint); all definitions and theorems in this module are **original**. They extend
`PagePairState` with the 4-stage in-place unpermuter (`PageUnpermState`, `unpermStep`,
`appendSlot`, `popBackSlot`) and its Lyapunov-rank convergence theorems (`unpermStep_spec`,
`unpermRank_lt_of_unpermStep`, `runUnpermSteps_rank_le`, `runUnpermSteps_restores_valid`,
`appendSlot_spec`, `popBackSlot_spec`) for the dual-epoch resizing layer on the word-granular
**Resizable Word RAM** (`Cslib.WordRAM.Resizable`, [KuszmaulLiangZhou2026], Section 5.1; motivated
by resizable succinct dynamic dictionaries as in [BenderFarachColtonKuszmaulKuszmaul2024] and
[BenderFarachColtonKuszmaulKuszmaulLiu2022]).

Once the source epoch drains (`virtLen false = 0`), `PageUnpermState.beginUnperm` leaves active
migration (`cleanPhase = 0`) and enters the 4-stage unpermutation sequence while continuing to
serve virtual reads, writes, `appendSlot`, and `popBackSlot` operations on the destination epoch
(`side = true`) with bounded physical swap counts per call:

1. `cleanPhase = 1`: drains any in-flight `PageJob` via `PagePairState.tick`.
2. `cleanPhase = 2`: walks `cleanVp = 0 .. fullPages true - 1`, swapping each displaced full page
   `pageOf true cleanVp` with physical page `cleanVp` one slot per step (`cleanOff = 0 .. B`) via
   `effCleanPage` and re-entering `cleanPhase = 1` if `maybeStartJob` launches a job at commit.
3. `cleanPhase = 3`: walks `cleanVp = 0 .. tailCount true - 1`, swapping each tail slot into its
   identity position `fullPages true * pageSize + cleanVp` via `PagePairState.swapTailSlots`.
4. `cleanPhase = 4`: achieves the exact identity layout `toPhys true idx = idx` for every
   `idx < virtLen true`.

Each elementary `unpermStep` emits at most `1` `PhysSwap`, preserves `InvWithSlack slack` and
`virtAt`, and strictly decreases the natural-number Lyapunov rank `unpermRank` while
`0 < cleanPhase < 4`, so `iterSwaps unpermStep u.unpermRank u` reaches `cleanPhase = 4` with exact
identity layout. Starting from resting `Valid` (`slack = 0`) with `cleanPhase < 4`, concurrent
`appendSlot` / `popBackSlot` operations yield `InvWithSlack (if cleanPhase = 0 then 0 else 24)`
with at most `16` / `17` physical swaps, and `iterSwaps unpermStep 512` restores resting `Valid`.

## Scope

This module proves the pure combinatorial 4-stage unpermutation state machine, slack and bijection
invariants, bounded physical swap counts (`≤ 1` per `unpermStep`, `≤ 16` per `appendSlot`, `≤ 17`
per `popBackSlot`), `512`-step slack restoration, and strict `unpermRank` descent; Word-RAM program
realizations, running-time bounds, and end-to-end resizable dictionary schedules live in downstream
modules tracked by `#3167` and `#5356`.

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.PageUnpermState`: 4-stage unpermutation state extending
  `PagePairState` with `(cleanPhase, cleanVp, cleanOff)`.
* `PageUnpermState.ofPagePair`, `PageUnpermState.effCleanPage`, `PageUnpermState.toPhys`,
  `PageUnpermState.virtAt`: initial embedding, active page-swap involution, virtual-to-physical
  address translation, and logical read view.
* `PageUnpermState.beginUnperm`, `PageUnpermState.unpermStep`, `PageUnpermState.appendSlot`,
  `PageUnpermState.popBackSlot`: unpermutation entry, elementary single-swap step (iterated via
  `iterSwaps`), and concurrent bounded-swap append/pop transitions.
* `PageUnpermState.InvWithSlack`, `PageUnpermState.Valid`: drift-slack invariant (`slack ≤ 24`)
  and resting validity (`slack = 0`) across all five stages `cleanPhase ∈ {0, 1, 2, 3, 4}`.
* `PageUnpermState.unpermRank`: strict natural-number termination rank for `0 < cleanPhase < 4`.

## Main results

* `PageUnpermState.effCleanPage_involutive`, `PageUnpermState.valid_ofPagePair`,
  `PageUnpermState.InvWithSlack.toPhys_lt`, `PageUnpermState.InvWithSlack.toPhys_inj`: involution,
  initial validity, and bijection bounds for `toPhys`.
* `PageUnpermState.beginUnperm_spec`, `PageUnpermState.unpermStep_spec`,
  `PageUnpermState.runUnpermSteps_restores_valid`: exact invariant and virtual-array preservation
  across entry, single steps (composable via `iterSwaps_spec`), and `512`-step slack restoration.
* `PageUnpermState.appendSlot_spec`, `PageUnpermState.popBackSlot_spec`: virtual-array semantics,
  bounded physical swaps (`≤ 16` per append, `≤ 17` per pop), and transition from resting `Valid`
  (with `cleanPhase < 4`) to `InvWithSlack (if cleanPhase = 0 then 0 else 24)` under concurrent
  updates.
* `PageUnpermState.unpermRank_lt_of_unpermStep`, `PageUnpermState.runUnpermSteps_rank_le`: strict
  unit descent of `unpermRank` on every `unpermStep` while `0 < cleanPhase < 4`, and end-to-end
  convergence to `cleanPhase = 4` with exact identity layout.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022]
* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul,
  *Modern Hashing Made Simple*][BenderFarachColtonKuszmaulKuszmaul2024]
* [W. Kuszmaul, J. Liang, and R. Zhou, *Succinct Dynamic Rank/Select: Bypassing the Tree-Structure
  Bottleneck*, Section 5.1][KuszmaulLiangZhou2026]
-/

public section

namespace Cslib.DataStructure.WordRAM.Resizable

open Cslib.DataStructure

/-! ## State, Address Translation, and Transitions -/

/-- Extended paged-pair state supporting both active two-epoch migration (`cleanPhase = 0`) and
4-stage deamortized in-place unpermutation (`cleanPhase ∈ {1, 2, 3, 4}`) once `virtLen false = 0`.
-/
structure PageUnpermState where
  /-- Underlying `PagePairState`. -/
  st : PagePairState
  /-- Unpermutation stage (`0`: active migration, `1`: draining active job, `2`: unpermuting full
  pages `0 .. Q - 1`, `3`: unpermuting tail `0 .. r - 1`, `4`: identity layout achieved). -/
  cleanPhase : ℕ
  /-- Page index `≤ Q` in `cleanPhase ∈ {1, 2}` (strictly `< Q` while `cleanPhase = 2 ∧
  0 < cleanOff`), tail index `≤ r` in `cleanPhase = 3`, and unconstrained/unused in
  `cleanPhase = 4`. -/
  cleanVp : ℕ
  /-- Intra-page swap cursor `0 .. B` while `cleanPhase = 2` is swapping `pageOf true cleanVp` with
  physical page `cleanVp`. -/
  cleanOff : ℕ

namespace PageUnpermState

/-- Embed an initial `PagePairState` at `cleanPhase = 0`. -/
@[expose] def ofPagePair (st : PagePairState) : PageUnpermState :=
  ⟨st, 0, 0, 0⟩

/-- Effective physical page during `cleanPhase = 2` when `0 < cleanOff` is swapping
`P_cur = st.pageOf true cleanVp` with `cleanVp` on offsets `0 .. cleanOff - 1`. -/
@[expose] def effCleanPage (u : PageUnpermState) (P off : ℕ) : ℕ :=
  if u.cleanPhase = 2 ∧ 0 < u.cleanOff then
    let P_cur := u.st.pageOf true u.cleanVp
    if off < u.cleanOff then
      if P = P_cur then u.cleanVp
      else if P = u.cleanVp then P_cur
      else P
    else P
  else
    u.st.effPage P off

/-- `effCleanPage` is an involution on physical page numbers for every fixed intra-page offset. -/
theorem effCleanPage_involutive (u : PageUnpermState) (P off : ℕ) :
    u.effCleanPage (u.effCleanPage P off) off = P := by
  unfold effCleanPage
  by_cases hc : u.cleanPhase = 2 ∧ 0 < u.cleanOff
  · simp only [hc, and_self, ↓reduceIte]
    by_cases ho : off < u.cleanOff
    · simp only [ho, ↓reduceIte, ← Equiv.swap_apply_def, Equiv.swap_apply_self]
    · simp [ho]
  · simp only [hc, ↓reduceIte]
    exact PagePairState.effPage_involutive u.st P off

/-- Virtual-to-physical slot translation accounting for an in-flight `cleanPhase = 2` page swap. -/
@[expose] def toPhys (u : PageUnpermState) (side : Bool) (idx : ℕ) : ℕ :=
  u.st.toPhysWith u.effCleanPage side idx

/-- Logical read at `(side, idx)` from physical array `arr : ℕ → α`. -/
@[expose] def virtAt {α : Type*} (u : PageUnpermState) (arr : ℕ → α) (side : Bool) (idx : ℕ) : α :=
  arr (u.toPhys side idx)

private theorem toPhys_of_not_cleanSwap (u : PageUnpermState)
    (h : ¬(u.cleanPhase = 2 ∧ 0 < u.cleanOff)) (side : Bool) (idx : ℕ) :
    u.toPhys side idx = u.st.toPhys side idx := by
  unfold toPhys PagePairState.toPhys PagePairState.toPhysWith effCleanPage
  simp [h]

private theorem toPhys_of_cleanOff_zero (st : PagePairState) (ph vp : ℕ) (side : Bool) (idx : ℕ) :
    (⟨st, ph, vp, 0⟩ : PageUnpermState).toPhys side idx = st.toPhys side idx :=
  toPhys_of_not_cleanSwap ⟨st, ph, vp, 0⟩ (fun h => Nat.not_lt_zero 0 h.2) side idx

/-- Transition from `cleanPhase = 0` into the 4-stage unpermutation sequence once
`virtLen false = 0`. -/
def beginUnperm (u : PageUnpermState) : PageUnpermState :=
  if u.cleanPhase = 0 ∧ u.st.virtLen false = 0 then
    ⟨u.st, if u.st.job = .idle then 2 else 1, 0, 0⟩
  else
    u

/-- Elementary unpermutation step performing a fixed number of state updates and emitting at most
`1` physical swap. -/
def unpermStep (u : PageUnpermState) : PageUnpermState × List PhysSwap :=
  let st := u.st
  let B := st.pageSize
  let Q := st.fullPages true
  if u.cleanPhase = 1 then
    if st.job = .idle then
      (⟨st, 2, min u.cleanVp Q, 0⟩, [])
    else
      let (st', sws) := st.tick
      (⟨st', 1, min u.cleanVp (st'.fullPages true), 0⟩, sws)
  else if u.cleanPhase = 2 then
    if u.cleanOff = 0 then
      if Q ≤ u.cleanVp then
        (⟨st, 3, 0, 0⟩, [])
      else
        let P_cur := st.pageOf true u.cleanVp
        if P_cur = u.cleanVp then
          (⟨st, 2, u.cleanVp + 1, 0⟩, [])
        else
          (⟨st, 2, u.cleanVp, 1⟩, [⟨P_cur * B, u.cleanVp * B⟩])
    else if u.cleanOff < B then
      let P_cur := st.pageOf true u.cleanVp
      (⟨st, 2, u.cleanVp, u.cleanOff + 1⟩,
        [⟨P_cur * B + u.cleanOff, u.cleanVp * B + u.cleanOff⟩])
    else
      let st_ms := (st.swapPhysPages (st.pageOf true u.cleanVp) u.cleanVp).maybeStartJob
      let ph' := if st_ms.job = .idle then 2 else 1
      (⟨st_ms, ph', min (u.cleanVp + 1) (st_ms.fullPages true), 0⟩, [])
  else if u.cleanPhase = 3 then
    if st.tailCount true ≤ u.cleanVp then
      (⟨st, 4, u.cleanVp, 0⟩, [])
    else
      let (st', sws) := st.swapTailSlots (st.tailPhys true u.cleanVp) (Q * B + u.cleanVp)
      (⟨st', 3, u.cleanVp + 1, 0⟩, sws)
  else
    (u, [])

private def slotOp (u : PageUnpermState) (wbRes : PagePairState × List PhysSwap)
    (actRes : PageUnpermState × List PhysSwap) : PageUnpermState × List PhysSwap :=
  if u.cleanPhase = 0 then
    (⟨wbRes.1, 0, 0, 0⟩, wbRes.2)
  else if u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0) then
    let ph' := if wbRes.1.job = .idle then 2 else 1
    (⟨wbRes.1, ph', min u.cleanVp (wbRes.1.fullPages true), 0⟩, wbRes.2)
  else
    actRes

/-- Deamortized virtual append across both active migration (`cleanPhase = 0`) and in-place
unpermutation (`0 < cleanPhase < 4`), emitting at most `16` physical swaps. -/
def appendSlot (u : PageUnpermState) (side : Bool) : PageUnpermState × List PhysSwap :=
  u.slotOp (u.st.stepAppend side) (⟨u.st.rawAppend side, u.cleanPhase, u.cleanVp, u.cleanOff⟩, [])

/-- Deamortized virtual popBack across both active migration (`cleanPhase = 0`) and in-place
unpermutation (`0 < cleanPhase < 4`), emitting at most `17` physical swaps. -/
def popBackSlot (u : PageUnpermState) (side : Bool) : PageUnpermState × List PhysSwap :=
  u.slotOp (u.st.stepPopBack side)
    (let (st', sws) := u.st.rawPopBack side
      if u.cleanPhase = 2 then (⟨st', 2, u.cleanVp, u.cleanOff⟩, sws)
      else (⟨st', u.cleanPhase, min u.cleanVp (st'.tailCount true), 0⟩, sws))

/-! ## Drift-Slack Invariant and Bijection Bounds -/

/-- State-local invariant parameterized by drift slack `slack ∈ [0, 24]` (`0` between operations,
`24` immediately after a single `appendSlot true` or `popBackSlot true` before
`iterSwaps unpermStep 512`). -/
structure InvWithSlack (u : PageUnpermState) (slack : ℕ) : Prop where
  /-- Underlying paged-arena bijection invariant (`u.st.Valid`). -/
  valid : u.st.Valid
  /-- Minimum page size `32 ≤ u.st.pageSize` keeping hysteresis and slack arithmetic bounded. -/
  pageSize_ge : 32 ≤ u.st.pageSize
  /-- Unpermutation stage lies in `{0, 1, 2, 3, 4}`. -/
  phase_le : u.cleanPhase ≤ 4
  /-- Drift slack `slack ≤ 24` accumulated since the last resting `Valid` state. -/
  slack_le : slack ≤ 24
  /-- In active migration (`cleanPhase = 0`), `u.st` is `WellBalanced` and cursors are `0`. -/
  phase0_wb : u.cleanPhase = 0 → u.st.WellBalanced ∧ u.cleanVp = 0 ∧ u.cleanOff = 0
  /-- Once unpermutation begins (`0 < cleanPhase`), the source epoch (`side = false`) is empty. -/
  src_empty : 0 < u.cleanPhase → u.st.fullPages false = 0 ∧ u.st.tailCount false = 0
  /-- All virtual pages of side `true` before the page cursor (`cleanVp` in stages `1..2`, or all
  `fullPages true` in stages `3..4`) sit at identity physical page indices. -/
  prefix_fixed : 0 < u.cleanPhase →
    ∀ vp < (if u.cleanPhase ≤ 2 then u.cleanVp else u.st.fullPages true),
      u.st.pageOf true vp = vp
  /-- In stage `1` (draining an active `PageJob`), `u.st` is `WellBalanced`, `cleanVp ≤ Q`, and
  `cleanOff = 0`. -/
  phase1_wb : u.cleanPhase = 1 →
    u.st.WellBalanced ∧ u.cleanVp ≤ u.st.fullPages true ∧ u.cleanOff = 0
  /-- At page boundaries in stage `2` (`cleanOff = 0`), `u.st` is `WellBalanced`, `job = .idle`,
  and `cleanVp ≤ Q`. -/
  phase2_zero : u.cleanPhase = 2 → u.cleanOff = 0 →
    u.st.WellBalanced ∧ u.st.job = .idle ∧ u.cleanVp ≤ u.st.fullPages true
  /-- Mid-page swap invariant (`cleanPhase = 2`, `0 < cleanOff`): `job = .idle`, `cleanVp < Q`,
  `cleanOff ≤ B`, the page is genuinely displaced (`pageOf true cleanVp ≠ cleanVp`), and the
  potential-plus-remaining-work bound `16 * phi + (B - cleanOff) / 16 ≤ 25 * B + slack` holds. -/
  phase2_pos : u.cleanPhase = 2 → 0 < u.cleanOff →
    u.st.job = .idle ∧ u.cleanVp < u.st.fullPages true ∧ u.cleanOff ≤ u.st.pageSize ∧
      u.st.pageOf true u.cleanVp ≠ u.cleanVp ∧
      16 * u.st.phi + (u.st.pageSize - u.cleanOff) / 16 ≤ 25 * u.st.pageSize + slack
  /-- Tail-unpermutation invariant (`cleanPhase = 3`): `job = .idle`, `cleanOff = 0`,
  `cleanVp ≤ tailCount true`, tail prefix `[0, cleanVp)` is already at identity physical slots
  `Q * B + t`, and `16 * phi + (tailCount true - cleanVp) / 16 ≤ 25 * B + slack` holds. -/
  phase3_inv : u.cleanPhase = 3 →
    u.st.job = .idle ∧ u.cleanOff = 0 ∧ u.cleanVp ≤ u.st.tailCount true ∧
      (∀ t < u.cleanVp, u.st.tailPhys true t = u.st.fullPages true * u.st.pageSize + t) ∧
      16 * u.st.phi + (u.st.tailCount true - u.cleanVp) / 16 ≤ 25 * u.st.pageSize + slack
  /-- Completion invariant (`cleanPhase = 4`): `job = .idle`, `cleanOff = 0`, and every virtual
  index `idx < virtLen true` maps to its exact identity physical slot `toPhys true idx = idx`. -/
  phase4_id : u.cleanPhase = 4 →
    u.st.job = .idle ∧ u.cleanOff = 0 ∧
      ∀ idx < u.st.virtLen true, u.toPhys true idx = idx

/-- Resting validity invariant (`slack = 0`) maintained across operations. -/
abbrev Valid (u : PageUnpermState) : Prop := u.InvWithSlack 0

/-- Embedding a `WellBalanced` `PagePairState` yields a resting `Valid` `PageUnpermState`. -/
theorem valid_ofPagePair {st : PagePairState} (hw : st.WellBalanced) :
    (ofPagePair st).Valid where
  valid := hw.valid
  pageSize_ge := hw.pageSize_ge
  phase_le := Nat.zero_le 4
  slack_le := Nat.zero_le _
  phase0_wb := fun _ => ⟨hw, rfl, rfl⟩
  src_empty := fun h => absurd h (Nat.lt_irrefl 0)
  prefix_fixed := fun h => absurd h (Nat.lt_irrefl 0)
  phase1_wb := fun h => by cases h
  phase2_zero := fun h => by cases h
  phase2_pos := fun h => by cases h
  phase3_inv := fun h => by cases h
  phase4_id := fun h => by cases h

private theorem InvWithSlack.totalPages_eq_true {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) (hpos : 0 < u.cleanPhase) :
    u.st.totalPages = u.st.fullPages true := by
  unfold PagePairState.totalPages
  rw [(hi.src_empty hpos).1, Nat.zero_add]

private theorem InvWithSlack.prefix_fixed_le2 {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) (hpos : 0 < u.cleanPhase) (hle2 : u.cleanPhase ≤ 2)
    {vp : ℕ} (hvp : vp < u.cleanVp) : u.st.pageOf true vp = vp := by
  have hp := hi.prefix_fixed hpos vp
  rw [ite_eq_left hle2] at hp
  exact hp hvp

private theorem InvWithSlack.prefix_fixed_ge3 {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) (hge3 : 3 ≤ u.cleanPhase)
    {vp : ℕ} (hvp : vp < u.st.fullPages true) : u.st.pageOf true vp = vp := by
  have hp := hi.prefix_fixed (by omega) vp
  rw [ite_eq_right (by omega)] at hp
  exact hp hvp

private theorem InvWithSlack.mk_phase12 {st : PagePairState} {ph vp slack : ℕ}
    (hwb : st.WellBalanced) (hsl : slack ≤ 24)
    (hph : ph = 1 ∨ (ph = 2 ∧ st.job = .idle))
    (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hvp_le : vp ≤ st.fullPages true) (hpref : ∀ v < vp, st.pageOf true v = v) :
    (⟨st, ph, vp, 0⟩ : PageUnpermState).InvWithSlack slack where
  valid := hwb.valid
  pageSize_ge := hwb.pageSize_ge
  phase_le := by rcases hph with rfl | ⟨rfl, _⟩ <;> dsimp only <;> decide
  slack_le := hsl
  phase0_wb := fun h => by rcases hph with rfl | ⟨rfl, _⟩ <;> cases h
  src_empty := fun _ => ⟨hf0, ht0⟩
  prefix_fixed := fun _ v hv => by
    dsimp only at hv
    have hle2 : ph ≤ 2 := by rcases hph with rfl | ⟨rfl, _⟩ <;> decide
    rw [ite_eq_left hle2] at hv
    exact hpref v hv
  phase1_wb := fun _ => ⟨hwb, hvp_le, rfl⟩
  phase2_zero := fun h2 _ => by
    rcases hph with rfl | ⟨_, hj⟩
    · cases h2
    · exact ⟨hwb, hj, hvp_le⟩
  phase2_pos := fun _ hp => absurd hp (Nat.lt_irrefl 0)
  phase3_inv := fun h => by rcases hph with rfl | ⟨rfl, _⟩ <;> cases h
  phase4_id := fun h => by rcases hph with rfl | ⟨rfl, _⟩ <;> cases h

private theorem InvWithSlack.mk_phase12_auto {st : PagePairState} {vp slack : ℕ}
    (hwb : st.WellBalanced) (hsl : slack ≤ 24)
    (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hvp_le : vp ≤ st.fullPages true) (hpref : ∀ v < vp, st.pageOf true v = v) :
    (⟨st, if st.job = .idle then 2 else 1, vp, 0⟩ : PageUnpermState).InvWithSlack slack := by
  refine InvWithSlack.mk_phase12 hwb hsl ?_ hf0 ht0 hvp_le hpref
  split_ifs with hj
  · exact Or.inr ⟨rfl, hj⟩
  · exact Or.inl rfl

private theorem InvWithSlack.mk_active_tail {st : PagePairState} {ph vp off slack : ℕ}
    (hv : st.Valid) (hB32 : 32 ≤ st.pageSize) (hph : ph = 2 ∧ 0 < off ∨ ph = 3 ∧ off = 0)
    (hsl : slack ≤ 24) (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hpref : ∀ v < if ph ≤ 2 then vp else st.fullPages true, st.pageOf true v = v)
    (hp2 : ph = 2 → 0 < off → st.job = .idle ∧ vp < st.fullPages true ∧ off ≤ st.pageSize ∧
      st.pageOf true vp ≠ vp ∧ 16 * st.phi + (st.pageSize - off) / 16 ≤ 25 * st.pageSize + slack)
    (hp3 : ph = 3 → st.job = .idle ∧ off = 0 ∧ vp ≤ st.tailCount true ∧
      (∀ t < vp, st.tailPhys true t = st.fullPages true * st.pageSize + t) ∧
      16 * st.phi + (st.tailCount true - vp) / 16 ≤ 25 * st.pageSize + slack) :
    (⟨st, ph, vp, off⟩ : PageUnpermState).InvWithSlack slack where
  valid := hv
  pageSize_ge := hB32
  phase_le := by rcases hph with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> dsimp only <;> decide
  slack_le := hsl
  phase0_wb := fun h => by rcases hph with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases h
  src_empty := fun _ => ⟨hf0, ht0⟩
  prefix_fixed := fun _ v hv' => hpref v hv'
  phase1_wb := fun h => by rcases hph with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases h
  phase2_zero := fun h2 h0 => by
    dsimp only at h2 h0
    rcases hph with ⟨_, hpos⟩ | ⟨rfl, _⟩ <;> omega
  phase2_pos := hp2
  phase3_inv := hp3
  phase4_id := fun h => by rcases hph with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases h

private theorem InvWithSlack.mk_phase2_pos {st : PagePairState} {vp off slack : ℕ}
    (hv : st.Valid) (hB32 : 32 ≤ st.pageSize) (hsl : slack ≤ 24)
    (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hpref : ∀ v < vp, st.pageOf true v = v)
    (hj : st.job = .idle) (hvp_lt : vp < st.fullPages true)
    (hoff_pos : 0 < off) (hoff_le : off ≤ st.pageSize)
    (hP_ne : st.pageOf true vp ≠ vp)
    (hpot : 16 * st.phi + (st.pageSize - off) / 16 ≤ 25 * st.pageSize + slack) :
    (⟨st, 2, vp, off⟩ : PageUnpermState).InvWithSlack slack :=
  InvWithSlack.mk_active_tail hv hB32 (Or.inl ⟨rfl, hoff_pos⟩) hsl hf0 ht0
    (fun v hv' => hpref v (by simpa using hv'))
    (fun _ _ => ⟨hj, hvp_lt, hoff_le, hP_ne, hpot⟩) (fun h => by cases h)

private theorem InvWithSlack.mk_phase3 {st : PagePairState} {vp slack : ℕ}
    (hv : st.Valid) (hB32 : 32 ≤ st.pageSize) (hsl : slack ≤ 24)
    (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hpref : ∀ v < st.fullPages true, st.pageOf true v = v)
    (hj : st.job = .idle) (hvp_le : vp ≤ st.tailCount true)
    (htail : ∀ t < vp, st.tailPhys true t = st.fullPages true * st.pageSize + t)
    (hpot : 16 * st.phi + (st.tailCount true - vp) / 16 ≤ 25 * st.pageSize + slack) :
    (⟨st, 3, vp, 0⟩ : PageUnpermState).InvWithSlack slack :=
  InvWithSlack.mk_active_tail hv hB32 (Or.inr ⟨rfl, rfl⟩) hsl hf0 ht0
    (fun v hv' => hpref v (by simpa using hv'))
    (fun h => by cases h) (fun _ => ⟨hj, rfl, hvp_le, htail, hpot⟩)

private theorem InvWithSlack.phase2_pos_step {u : PageUnpermState} {st' : PagePairState}
    (hv : u.Valid) (hp2 : u.cleanPhase = 2) (hoff_pos : 0 < u.cleanOff)
    (hv' : st'.Valid) (hps : st'.pageSize = u.st.pageSize)
    (hfp : st'.fullPages = u.st.fullPages) (htc0 : st'.tailCount false = u.st.tailCount false)
    (hpo : st'.pageOf = u.st.pageOf) (hj : st'.job = u.st.job)
    (hphi : st'.phi ≤ u.st.phi + 1) :
    (⟨st', 2, u.cleanVp, u.cleanOff⟩ : PageUnpermState).InvWithSlack 24 := by
  obtain ⟨hf0, ht0⟩ := hv.src_empty (by omega)
  obtain ⟨hj0, hvp_lt, hoff_le, hP_ne, hpot⟩ := hv.phase2_pos hp2 hoff_pos
  refine InvWithSlack.mk_phase2_pos hv' (hps ▸ hv.pageSize_ge) (by decide)
    (hfp.symm ▸ hf0) (htc0.trans ht0) ?_ (hj.trans hj0)
    (hfp.symm ▸ hvp_lt) hoff_pos (hps.symm ▸ hoff_le) (hpo.symm ▸ hP_ne) ?_
  · intro v h
    rw [hpo]
    exact hv.prefix_fixed_le2 (by omega) (by omega) h
  · rw [hps]
    omega

private theorem InvWithSlack.phase3_step {u : PageUnpermState} {st' : PagePairState}
    {vp' slack slack' : ℕ} (hi : u.InvWithSlack slack) (hp3 : u.cleanPhase = 3)
    (hsl' : slack' ≤ 24) (hv' : st'.Valid) (hps : st'.pageSize = u.st.pageSize)
    (hfp : st'.fullPages = u.st.fullPages) (htc0 : st'.tailCount false = u.st.tailCount false)
    (hpo : st'.pageOf = u.st.pageOf) (hj : st'.job = u.st.job)
    (hvp_le : vp' ≤ st'.tailCount true)
    (htail : ∀ t < vp', st'.tailPhys true t = u.st.fullPages true * u.st.pageSize + t)
    (hpot : 16 * st'.phi + (st'.tailCount true - vp') / 16 ≤ 25 * u.st.pageSize + slack') :
    (⟨st', 3, vp', 0⟩ : PageUnpermState).InvWithSlack slack' := by
  obtain ⟨hf0, ht0⟩ := hi.src_empty (by omega)
  obtain ⟨hj0, _, _, _, _⟩ := hi.phase3_inv hp3
  refine InvWithSlack.mk_phase3 hv' (hps ▸ hi.pageSize_ge) hsl'
    (hfp.symm ▸ hf0) (htc0.trans ht0)
    (fun v hv => hpo ▸ hi.prefix_fixed_ge3 (by omega) (hfp ▸ hv))
    (hj.trans hj0) hvp_le ?_ ?_
  · intro t ht
    rw [hfp, hps]
    exact htail t ht
  · rw [hps]
    exact hpot

private theorem prefix_succ_of_swap {f f' g : ℕ → ℕ} {k : ℕ}
    (hstep : ∀ i < k + 1, f' i = if f i = f k then g k else if f i = g k then f k else f i)
    (hprev : ∀ i < k, f i = g i) (hinj : ∀ i < k, f i ≠ f k) (hg_ne : ∀ i < k, g i ≠ g k) :
    ∀ i < k + 1, f' i = g i := by
  intro i hi
  rw [hstep i hi]
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
  · exact ite_eq_left rfl
  · rw [ite_eq_right (hinj i hlt), hprev i hlt, ite_eq_right (hg_ne i hlt)]

private theorem InvWithSlack.phase2_commit {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) (hp2 : u.cleanPhase = 2) (hoff : u.cleanOff = u.st.pageSize) :
    let st_ms := (u.st.swapPhysPages (u.st.pageOf true u.cleanVp) u.cleanVp).maybeStartJob
    let u' : PageUnpermState :=
      ⟨st_ms, if st_ms.job = .idle then 2 else 1,
        min (u.cleanVp + 1) (st_ms.fullPages true), 0⟩
    u'.InvWithSlack slack ∧ ∀ side idx, u'.toPhys side idx = u.toPhys side idx := by
  have hB32 := hi.pageSize_ge
  have hsl := hi.slack_le
  obtain ⟨hf0, ht0⟩ := hi.src_empty (by omega)
  obtain ⟨hj, hvp_lt, _, _, hpot⟩ := hi.phase2_pos hp2 (hoff.symm ▸ hi.valid.pageSize_pos)
  set st_c := u.st.swapPhysPages (u.st.pageOf true u.cleanVp) u.cleanVp
  obtain ⟨hv_c, hpo_c, _, _, _, _, _, _, htp_c⟩ := hi.valid.swapPhysPages_spec
    (hi.valid.page_lt true u.cleanVp hvp_lt) (hi.totalPages_eq_true (by omega) ▸ hvp_lt)
  obtain ⟨_, hms_fp, hms_tc, hms_po, _, _⟩ := st_c.maybeStartJob_meta
  refine ⟨InvWithSlack.mk_phase12_auto
      (PagePairState.maybeStartJob_wellBalanced hv_c hi.pageSize_ge hj
        (show 16 * u.st.phi ≤ 26 * u.st.pageSize - 2 by omega))
      hi.slack_le (hms_fp.symm ▸ hf0) (hms_tc.symm ▸ ht0) (min_le_right _ _)
      (fun v hv => prefix_succ_of_swap (fun i hi' => hms_po ▸ hpo_c true i (by omega))
        (fun i hi' => hi.prefix_fixed_le2 (by omega) (by omega) hi')
        (fun i hi' h => Nat.ne_of_lt hi' (hi.valid.pageOf_inj (by omega) hvp_lt h).2)
        (fun _ => Nat.ne_of_lt) v (lt_of_lt_of_le hv (min_le_left _ _))),
    fun side idx => by
      rw [toPhys_of_cleanOff_zero, PagePairState.maybeStartJob_toPhys]
      exact htp_c _ u.effCleanPage
        (fun _ _ _ _ => by simp [PagePairState.effPage, show st_c.job = .idle from hj])
        (fun _ _ _ hoff' => by simp [effCleanPage, hp2, hoff, hi.valid.pageSize_pos, hoff'])
        side idx⟩

private theorem InvWithSlack.phase3_done {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) (hp3 : u.cleanPhase = 3) (hdone : u.st.tailCount true ≤ u.cleanVp) :
    (⟨u.st, 4, u.cleanVp, 0⟩ : PageUnpermState).InvWithSlack slack := by
  obtain ⟨hf0, ht0⟩ := hi.src_empty (by omega)
  obtain ⟨hj, _, _, htail_id, _⟩ := hi.phase3_inv hp3
  refine ⟨hi.valid, hi.pageSize_ge, le_rfl, hi.slack_le, nofun, fun _ => ⟨hf0, ht0⟩,
    fun _ _ hvp => hi.prefix_fixed_ge3 (by omega) (by simpa using hvp),
    nofun, nofun, nofun, nofun, fun _ => ⟨hj, rfl, fun idx hidx => ?_⟩⟩
  simp only [toPhys_of_cleanOff_zero, PagePairState.toPhys, PagePairState.toPhysWith,
    PagePairState.effPage, hj]
  split_ifs with hlt
  · rw [hi.prefix_fixed_ge3 (by omega)
        ((Nat.div_lt_iff_lt_mul hi.valid.pageSize_pos).mpr hlt), Nat.div_add_mod']
  · exact (htail_id _ (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt)
        (lt_of_lt_of_le hidx (Nat.add_le_add_left hdone _)))).trans
      (Nat.add_sub_of_le (Nat.le_of_not_lt hlt))

private theorem effCleanPage_lt {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) (hcs : u.cleanPhase = 2 ∧ 0 < u.cleanOff)
    {P : ℕ} (hP : P < u.st.totalPages) (off : ℕ) :
    u.effCleanPage P off < u.st.totalPages := by
  obtain ⟨_, hvp_lt, _, _, _⟩ := hi.phase2_pos hcs.1 hcs.2
  have htotP := hi.totalPages_eq_true (by omega)
  have hp_c := hi.valid.page_lt true u.cleanVp hvp_lt
  unfold effCleanPage
  simp only [hcs.1, hcs.2, and_self, ↓reduceIte]
  split_ifs <;> omega

/-- Every valid virtual coordinate maps into `[0, u.st.totalItems)`. -/
theorem InvWithSlack.toPhys_lt {u : PageUnpermState} {slack : ℕ} (hi : u.InvWithSlack slack)
    {side : Bool} {idx : ℕ} (hidx : idx < u.st.virtLen side) :
    u.toPhys side idx < u.st.totalItems := by
  by_cases hcs : u.cleanPhase = 2 ∧ 0 < u.cleanOff
  · exact hi.valid.toPhysWith_lt u.effCleanPage
      (fun _ hP off _ => effCleanPage_lt hi hcs hP off) hidx
  · rw [toPhys_of_not_cleanSwap u hcs]
    exact hi.valid.toPhys_lt hidx

/-- `toPhys` is injective across both virtual arrays under `InvWithSlack`. -/
theorem InvWithSlack.toPhys_inj {u : PageUnpermState} {slack : ℕ} (hi : u.InvWithSlack slack)
    {side₁ side₂ : Bool} {idx₁ idx₂ : ℕ}
    (h₁ : idx₁ < u.st.virtLen side₁) (h₂ : idx₂ < u.st.virtLen side₂)
    (heq : u.toPhys side₁ idx₁ = u.toPhys side₂ idx₂) :
    side₁ = side₂ ∧ idx₁ = idx₂ := by
  by_cases hcs : u.cleanPhase = 2 ∧ 0 < u.cleanOff
  · exact hi.valid.toPhysWith_inj u.effCleanPage
      (fun _ hP off _ => effCleanPage_lt hi hcs hP off)
      (fun _ _ _ _ off _ h => by
        simpa only [effCleanPage_involutive] using congrArg (fun P => u.effCleanPage P off) h)
      h₁ h₂ heq
  · rw [toPhys_of_not_cleanSwap u hcs, toPhys_of_not_cleanSwap u hcs] at heq
    exact hi.valid.toPhys_inj h₁ h₂ heq

/-- `beginUnperm` leaves `u.st` unchanged, preserves `InvWithSlack slack`, enters
`0 < cleanPhase ∧ cleanPhase ≤ 2` when `cleanPhase = 0` and `virtLen false = 0` (acting as a
no-op otherwise), and leaves `toPhys` identical on every coordinate. -/
theorem beginUnperm_spec {u : PageUnpermState} {slack : ℕ} (hi : u.InvWithSlack slack) :
    let u' := u.beginUnperm
    u'.st = u.st ∧
    u'.InvWithSlack slack ∧
    (u.cleanPhase = 0 ∧ u.st.virtLen false = 0 → 0 < u'.cleanPhase ∧ u'.cleanPhase ≤ 2) ∧
    (¬(u.cleanPhase = 0 ∧ u.st.virtLen false = 0) → u' = u) ∧
    (∀ side idx, u'.toPhys side idx = u.toPhys side idx) := by
  dsimp only
  unfold beginUnperm
  by_cases hc : u.cleanPhase = 0 ∧ u.st.virtLen false = 0
  · rw [ite_eq_left hc]
    obtain ⟨hwb, _, _⟩ := hi.phase0_wb hc.1
    have hB_pos := hi.valid.pageSize_pos
    have hvl0 := hc.2
    unfold PagePairState.virtLen at hvl0
    have hf0 : u.st.fullPages false = 0 := by
      by_contra hnz
      have : 1 * u.st.pageSize ≤ u.st.fullPages false * u.st.pageSize :=
        Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hnz)
      omega
    have ht0 : u.st.tailCount false = 0 := by
      rw [hf0, Nat.zero_mul, Nat.zero_add] at hvl0
      exact hvl0
    have hnot1 : ¬((if u.st.job = .idle then 2 else 1) = 2 ∧ 0 < (0 : ℕ)) := by simp
    have hnot0 : ¬(u.cleanPhase = 2 ∧ 0 < u.cleanOff) := by omega
    refine ⟨rfl, InvWithSlack.mk_phase12_auto hwb hi.slack_le hf0 ht0 (Nat.zero_le _)
        (fun _ h => absurd h (Nat.not_lt_zero _)),
      fun _ => by
        dsimp only
        split_ifs <;> decide,
      fun h => absurd hc h,
      fun side idx => by rw [toPhys_of_not_cleanSwap _ hnot1, toPhys_of_not_cleanSwap u hnot0]⟩
  · rw [ite_eq_right hc]
    exact ⟨rfl, hi, fun h => absurd h hc, fun _ => rfl, fun _ _ => rfl⟩

/-! ## Unpermutation Step, Iteration, and Slack Restoration -/

private abbrev UnpermStepPost.{u} (w : PageUnpermState) (slack : ℕ)
    (res : PageUnpermState × List PhysSwap) : Prop :=
  res.1.InvWithSlack slack ∧
  res.1.st.pageSize = w.st.pageSize ∧
  res.1.st.virtLen = w.st.virtLen ∧
  res.1.st.totalItems = w.st.totalItems ∧
  res.2.length ≤ 1 ∧
  (∀ sw ∈ res.2, sw.p₁ < w.st.totalItems ∧ sw.p₂ < w.st.totalItems) ∧
  (∀ {α : Type u} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < w.st.virtLen side →
    res.1.virtAt (applySwaps res.2 arr) side idx = w.virtAt arr side idx)

private theorem unpermStep_lift_spec.{u} {w : PageUnpermState}
    {res : PagePairState × List PhysSwap} {slack ph' vp' : ℕ}
    (hnot : ¬(w.cleanPhase = 2 ∧ 0 < w.cleanOff))
    (hi' : (⟨res.1, ph', vp', 0⟩ : PageUnpermState).InvWithSlack slack)
    (hps : res.1.pageSize = w.st.pageSize) (hvl : res.1.virtLen = w.st.virtLen)
    (hti : res.1.totalItems = w.st.totalItems) (hlen : res.2.length ≤ 1)
    (hsw : ∀ sw ∈ res.2, sw.p₁ < w.st.totalItems ∧ sw.p₂ < w.st.totalItems)
    (hvirt : ∀ {α : Type u} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < w.st.virtLen side →
      res.1.virtAt (applySwaps res.2 arr) side idx = w.st.virtAt arr side idx) :
    UnpermStepPost.{u} w slack (⟨res.1, ph', vp', 0⟩, res.2) :=
  ⟨hi', hps, hvl, hti, hlen, hsw, fun arr side idx hidx => by
    simpa only [virtAt, PagePairState.virtAt, toPhys_of_cleanOff_zero,
      toPhys_of_not_cleanSwap w hnot] using hvirt arr side idx hidx⟩

private theorem unpermStep_noop_spec.{u} {w : PageUnpermState} {slack ph' vp' : ℕ}
    (hnot : ¬(w.cleanPhase = 2 ∧ 0 < w.cleanOff))
    (hi' : (⟨w.st, ph', vp', 0⟩ : PageUnpermState).InvWithSlack slack) :
    UnpermStepPost.{u} w slack (⟨w.st, ph', vp', 0⟩, []) :=
  unpermStep_lift_spec (res := (w.st, [])) hnot hi' rfl rfl rfl (Nat.zero_le 1) (by simp)
    (fun _ _ _ _ => rfl)

private theorem unpermStep_phase2_swap_spec.{u} {w : PageUnpermState} {slack : ℕ}
    (hi : w.InvWithSlack slack) (hp2 : w.cleanPhase = 2) (hj : w.st.job = .idle)
    (hvp_lt : w.cleanVp < w.st.fullPages true) (hoff_lt : w.cleanOff < w.st.pageSize)
    (hP_ne : w.st.pageOf true w.cleanVp ≠ w.cleanVp)
    (hpot : 16 * w.st.phi + (w.st.pageSize - w.cleanOff) / 16 ≤ 25 * w.st.pageSize + slack) :
    UnpermStepPost.{u} w slack
      (⟨w.st, 2, w.cleanVp, w.cleanOff + 1⟩,
        [⟨w.st.pageOf true w.cleanVp * w.st.pageSize + w.cleanOff,
          w.cleanVp * w.st.pageSize + w.cleanOff⟩]) := by
  obtain ⟨hf0, ht0⟩ := hi.src_empty (by omega)
  obtain ⟨hsw, hvirt⟩ := w.st.pageSwapSlot_virtAt w.effCleanPage
    (⟨w.st, 2, w.cleanVp, w.cleanOff + 1⟩ : PageUnpermState).effCleanPage
    (hi.valid.page_lt true w.cleanVp hvp_lt) (hi.totalPages_eq_true (by omega) ▸ hvp_lt) hoff_lt
    (fun P => by
      unfold effCleanPage PagePairState.effPage
      simp only [hp2, hj, Nat.lt_irrefl, ↓reduceIte]
      split_ifs <;> rfl)
    (fun P => by
      unfold effCleanPage
      simp only [Nat.succ_pos, and_self, Nat.lt_succ_self, ↓reduceIte])
    (fun P off hoff => by
      unfold effCleanPage PagePairState.effPage
      simp only [hp2, hj, Nat.succ_pos, and_self, true_and, ↓reduceIte]
      have hiff : off < w.cleanOff + 1 ↔ off < w.cleanOff := by omega
      by_cases h0 : 0 < w.cleanOff
      · simp only [h0, ↓reduceIte, hiff]
      · simp only [h0, ↓reduceIte, ite_eq_right (by omega : ¬off < w.cleanOff + 1)])
  have := Nat.div_le_div_right (c := 16)
    (Nat.sub_le_sub_left (Nat.le_succ w.cleanOff) w.st.pageSize)
  refine ⟨InvWithSlack.mk_phase2_pos hi.valid hi.pageSize_ge hi.slack_le hf0 ht0
      (fun v hv => hi.prefix_fixed_le2 (by omega) (by omega) hv) hj hvp_lt (Nat.succ_pos _)
      hoff_lt hP_ne (by omega),
    rfl, rfl, rfl, le_rfl, fun sw hm => (List.mem_singleton.mp hm) ▸ hsw,
    fun arr side idx _ => by
      simpa only [applySwaps_cons, applySwaps_nil, virtAt, toPhys] using hvirt arr side idx⟩

/-- Single `unpermStep` preserves `InvWithSlack slack`, emits `≤ 1` swap strictly inside
`[0, u.st.totalItems)`, preserves `virtAt` on both sides, and acts as the no-op `(u, [])` when
`u.cleanPhase = 0 ∨ u.cleanPhase = 4`. -/
theorem unpermStep_spec {u : PageUnpermState} {slack : ℕ} (hi : u.InvWithSlack slack) :
    let res := u.unpermStep
    let u' := res.1
    let sws := res.2
    u'.InvWithSlack slack ∧
    u'.st.pageSize = u.st.pageSize ∧
    u'.st.virtLen = u.st.virtLen ∧
    u'.st.totalItems = u.st.totalItems ∧
    sws.length ≤ 1 ∧
    (∀ sw ∈ sws, sw.p₁ < u.st.totalItems ∧ sw.p₂ < u.st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < u.st.virtLen side →
      u'.virtAt (applySwaps sws arr) side idx = u.virtAt arr side idx) ∧
    (u.cleanPhase = 0 ∨ u.cleanPhase = 4 → u' = u ∧ sws = []) := by
  have ⟨_, hB32, hle4, hsl, _, _, _, _, _, _, _, _⟩ := hi
  by_cases h04 : u.cleanPhase = 0 ∨ u.cleanPhase = 4
  · rcases h04 with hp | hp <;> simp [unpermStep, hp, hi]
  · suffices hpost : UnpermStepPost u slack u.unpermStep by
      obtain ⟨a, b, c, d, e, f, g⟩ := hpost
      exact ⟨a, b, c, d, e, f, g, fun h => absurd h h04⟩
    obtain ⟨hf0, ht0⟩ := hi.src_empty (by omega)
    have hpf : u.cleanPhase ≤ 2 → ∀ v < u.cleanVp, u.st.pageOf true v = v :=
      fun h _ => hi.prefix_fixed_le2 (by omega) h
    unfold unpermStep
    dsimp only
    match hp : u.cleanPhase with
    | 1 =>
      obtain ⟨hwb, hvp_le, _⟩ := hi.phase1_wb hp
      rw [ite_eq_left rfl]
      split_ifs with hj
      · exact unpermStep_noop_spec (by omega) (InvWithSlack.mk_phase12 hwb hsl (Or.inr ⟨rfl, hj⟩)
          hf0 ht0 (min_le_right _ _) fun v hv =>
            hpf (by omega) v (lt_of_lt_of_le hv (min_le_left _ _)))
      · obtain ⟨hwb', hps', hvl', hti', hlen', hsw', hvirt'⟩ := PagePairState.tick_driftInv hwb
        obtain ⟨hf0', ht0', hpref'⟩ := PagePairState.tick_prefix_fixed hi.valid hwb.jobValid hf0 ht0
          (fun v hv => hpf (by omega) v (lt_of_lt_of_le hv (min_le_left _ _)))
        exact unpermStep_lift_spec (by omega)
          (InvWithSlack.mk_phase12 hwb' hsl (Or.inl rfl) hf0' ht0' (min_le_right _ _) hpref')
          hps' hvl' hti' hlen' hsw' hvirt'
    | 2 =>
      rw [ite_eq_right (by decide), ite_eq_left rfl]
      split
      next hoff0 =>
        obtain ⟨hwb, hj, _⟩ := hi.phase2_zero hp hoff0
        have hpot_idle : 16 * u.st.phi ≤ 24 * u.st.pageSize - 8 := by simpa [hj] using hwb.pot_bound
        split_ifs with hdone hP_eq
        · have htc_lt := hi.valid.tailCount_lt true
          exact unpermStep_noop_spec (by omega) (InvWithSlack.mk_phase3 hi.valid hB32 hsl hf0 ht0
            (fun v hv => hpf (by omega) v (lt_of_lt_of_le hv hdone))
            hj (Nat.zero_le _) (fun _ ht => absurd ht (Nat.not_lt_zero _)) (by omega))
        · exact unpermStep_noop_spec (by omega) (InvWithSlack.mk_phase12 hwb hsl (Or.inr ⟨rfl, hj⟩)
            hf0 ht0 (Nat.lt_of_not_ge hdone) fun v hv =>
              (Nat.lt_succ_iff.mp hv).eq_or_lt.elim (· ▸ hP_eq) (hpf (by omega) v))
        · simpa only [UnpermStepPost, hoff0, Nat.add_zero, Nat.zero_add] using
            unpermStep_phase2_swap_spec hi hp hj (Nat.lt_of_not_ge hdone)
              (hoff0.symm ▸ hi.valid.pageSize_pos) hP_eq (by omega)
      next hoff0 =>
        obtain ⟨hj, hvp_lt, hoff_le, hP_ne, hpot⟩ := hi.phase2_pos hp (Nat.pos_of_ne_zero hoff0)
        split
        next hoff_lt => exact unpermStep_phase2_swap_spec hi hp hj hvp_lt hoff_lt hP_ne hpot
        next hoff_lt =>
          obtain ⟨hi_c, htp_c⟩ := hi.phase2_commit hp (by omega)
          obtain ⟨hps, _, _, _, hvl, hti⟩ :=
            (u.st.swapPhysPages (u.st.pageOf true u.cleanVp) u.cleanVp).maybeStartJob_meta
          exact ⟨hi_c, hps, hvl, hti, Nat.zero_le 1, by simp, fun arr side idx _ => by
            rw [applySwaps_nil, virtAt, virtAt, htp_c]⟩
    | 3 =>
      obtain ⟨_, _, _, htail_id, hpot⟩ := hi.phase3_inv hp
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      split_ifs with hdone_t
      · exact unpermStep_noop_spec (by omega) (hi.phase3_done hp hdone_t)
      · have hvp_lt_tc : u.cleanVp < u.st.tailCount true := Nat.lt_of_not_ge hdone_t
        have hti := hi.totalPages_eq_true (by omega) ▸ u.st.totalItems_eq
        obtain ⟨hv1, hps1, hfp1, htc1, _, hpo1, _, _, hj1, hsw_len, hsw_lt', htp_f, hvirt_sw⟩ :=
          PagePairState.swapTailSlots_spec (p₁ := u.st.tailPhys true u.cleanVp)
            (p₂ := u.st.fullPages true * u.st.pageSize + u.cleanVp) hi.valid
            (denseOfCirc_ge _ _ _) (hi.valid.tail_lt true u.cleanVp hvp_lt_tc)
            (hi.totalPages_eq_true (by omega) ▸ Nat.le_add_right _ _) (by omega)
        exact unpermStep_lift_spec (by omega) (hi.phase3_step hp hsl hv1 hps1 hfp1
            (congrFun htc1 false) hpo1 hj1 (htc1.symm ▸ by omega)
            (prefix_succ_of_swap (fun t ht => htp_f true t (by omega)) htail_id
              (fun t ht h => ht.ne (hi.valid.tailPhys_inj (by omega) hvp_lt_tc h).2)
              (fun _ ht => (Nat.add_lt_add_left ht _).ne))
            ((PagePairState.swapTailSlots_phi ..).symm ▸ htc1.symm ▸ (Nat.add_le_add_left
              (Nat.div_le_div_right (Nat.sub_le_sub_left (Nat.le_succ _) _)) _).trans hpot))
          hps1 (funext fun _ => by simp only [PagePairState.virtLen, hfp1, hps1, htc1])
          (by simp only [PagePairState.totalItems, PagePairState.virtLen, hfp1, hps1, htc1])
          hsw_len hsw_lt' hvirt_sw
    | 0 | _ + 4 => omega

private theorem iterUnperm_inv_vl (k : ℕ) {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) :
    (iterSwaps unpermStep k u).1.InvWithSlack slack ∧
    (iterSwaps unpermStep k u).1.st.virtLen = u.st.virtLen := by
  obtain ⟨hi', _, hvl', _, _, _, _⟩ := iterSwaps_spec.{0} unpermStep InvWithSlack id
    (fun w => w.st.pageSize) (fun w => w.st.virtLen) (fun w => w.st.totalItems)
    (fun w arr side idx => w.virtAt arr side idx)
    (fun h =>
      let ⟨a, b, c, d, e, f, g, _⟩ := unpermStep_spec h
      ⟨a, b, c, d, e, f, g⟩) k hi
  exact ⟨by simpa only [Function.iterate_id, id_eq] using hi', hvl'⟩

private theorem iterUnperm_phase2_adv {slack : ℕ} : ∀ m (w : PageUnpermState),
    w.InvWithSlack slack → w.cleanPhase = 2 → 0 < w.cleanOff →
    w.cleanOff + m ≤ w.st.pageSize →
    let w' := (iterSwaps unpermStep m w).1
    w'.InvWithSlack slack ∧ w'.cleanPhase = 2 ∧ w'.cleanOff = w.cleanOff + m ∧
    w'.st.phi = w.st.phi ∧ w'.st.pageSize = w.st.pageSize
  | 0, w, hw, hp2w, _, _ => ⟨hw, hp2w, (Nat.add_zero _).symm, rfl, rfl⟩
  | m + 1, w, hw, hp2w, hposw, hlew => by
    dsimp only [iterSwaps]
    have hw1_spec := (unpermStep_spec.{0} hw).1
    have hltB : w.cleanOff < w.st.pageSize := by omega
    have hunp : w.unpermStep.1 = ⟨w.st, 2, w.cleanVp, w.cleanOff + 1⟩ := by
      unfold unpermStep
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_left hp2w, ite_eq_right (by omega), ite_eq_left hltB]
    rw [hunp] at hw1_spec ⊢
    obtain ⟨hi_m, hp2_m, hoff_m, hphi_m, hps_m⟩ :=
      iterUnperm_phase2_adv m ⟨w.st, 2, w.cleanVp, w.cleanOff + 1⟩ hw1_spec rfl
        (Nat.succ_pos _) (show w.cleanOff + 1 + m ≤ w.st.pageSize by omega)
    dsimp only at hoff_m
    exact ⟨hi_m, hp2_m, by omega, hphi_m, hps_m⟩

private theorem iterUnperm_phase3_adv {slack : ℕ} : ∀ m (w : PageUnpermState),
    w.InvWithSlack slack → w.cleanPhase = 3 → w.cleanVp + m ≤ w.st.tailCount true →
    let w' := (iterSwaps unpermStep m w).1
    w'.InvWithSlack slack ∧ w'.cleanPhase = 3 ∧ w'.cleanVp = w.cleanVp + m ∧
    w'.st.tailCount true = w.st.tailCount true ∧
    w'.st.phi = w.st.phi ∧ w'.st.pageSize = w.st.pageSize
  | 0, w, hw, hp3w, _ => ⟨hw, hp3w, (Nat.add_zero _).symm, rfl, rfl, rfl⟩
  | m + 1, w, hw, hp3w, hlew => by
    dsimp only [iterSwaps]
    have hw1_spec := (unpermStep_spec.{0} hw).1
    obtain ⟨hps_eq, _, htc_eq, _, _, _, _, _⟩ :=
      PagePairState.swapTailSlots_meta_eq w.st (w.st.tailPhys true w.cleanVp)
        (w.st.fullPages true * w.st.pageSize + w.cleanVp)
    have hunp : w.unpermStep.1 =
        ⟨(w.st.swapTailSlots (w.st.tailPhys true w.cleanVp)
          (w.st.fullPages true * w.st.pageSize + w.cleanVp)).1, 3, w.cleanVp + 1, 0⟩ := by
      unfold unpermStep
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hp3w,
        ite_eq_right (by omega)]
    rw [hunp] at hw1_spec ⊢
    have hphi_eq := PagePairState.swapTailSlots_phi w.st (w.st.tailPhys true w.cleanVp)
      (w.st.fullPages true * w.st.pageSize + w.cleanVp)
    have hle_m : w.cleanVp + 1 + m ≤ (w.st.swapTailSlots (w.st.tailPhys true w.cleanVp)
        (w.st.fullPages true * w.st.pageSize + w.cleanVp)).1.tailCount true := by
      rw [congrFun htc_eq true]
      omega
    obtain ⟨hi_m, hp3_m, hvp_m, htc_m, hphi_m, hps_m⟩ :=
      iterUnperm_phase3_adv m _ hw1_spec rfl hle_m
    dsimp only at hvp_m
    exact ⟨hi_m, hp3_m, by omega,
      htc_m.trans (congrFun htc_eq true), hphi_m.trans hphi_eq, hps_m.trans hps_eq⟩

private theorem div16_add_32_le {a b : ℕ} (h : a + 512 ≤ b) : a / 16 + 32 ≤ b / 16 := by
  have hd := Nat.div_le_div_right (c := 16) (show a + 16 * 32 ≤ b by omega)
  rwa [Nat.add_mul_div_left _ _ (by decide : 0 < 16)] at hd

private theorem valid_of_no_slack {w : PageUnpermState} {slack : ℕ} (hw : w.InvWithSlack slack)
    (h2 : ¬(w.cleanPhase = 2 ∧ 0 < w.cleanOff)) (h3 : w.cleanPhase ≠ 3) : w.Valid :=
  ⟨hw.valid, hw.pageSize_ge, hw.phase_le, Nat.zero_le _, hw.phase0_wb, hw.src_empty,
    hw.prefix_fixed, hw.phase1_wb, hw.phase2_zero, fun a b => absurd ⟨a, b⟩ h2,
    fun a => absurd a h3, hw.phase4_id⟩

/-- Running `512` `unpermStep`s via `iterSwaps` always restores resting `Valid` (`slack = 0`) from
any `InvWithSlack slack` state. -/
theorem runUnpermSteps_restores_valid {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) :
    (iterSwaps unpermStep 512 u).1.Valid := by
  have hsl := hi.slack_le
  have hfinish (m : ℕ) (hm : m + 1 ≤ 512) (hw : (iterSwaps unpermStep m u).1.InvWithSlack slack)
      (hno : (iterSwaps unpermStep m u).1.unpermStep.1.cleanOff = 0 ∧
        (iterSwaps unpermStep m u).1.unpermStep.1.cleanPhase ≠ 3) :
      (iterSwaps unpermStep 512 u).1.Valid := by
    rw [show (512 : ℕ) = m + (1 + (512 - 1 - m)) by omega, iterSwaps_add_fst, iterSwaps_add_fst]
    exact (iterUnperm_inv_vl (512 - 1 - m)
      (valid_of_no_slack (unpermStep_spec.{0} hw).1 (by omega) hno.2)).1
  by_cases hp2 : u.cleanPhase = 2 ∧ 0 < u.cleanOff
  · obtain ⟨_, _, hoff_le, _, hpot⟩ := hi.phase2_pos hp2.1 hp2.2
    by_cases hsum : u.cleanOff + 512 ≤ u.st.pageSize
    · obtain ⟨hi_f, hp2_f, hoff_f, hphi_f, hps_f⟩ :=
        iterUnperm_phase2_adv 512 u hi hp2.1 hp2.2 hsum
      have hdiv32 := div16_add_32_le (a := u.st.pageSize - (u.cleanOff + 512))
        (b := u.st.pageSize - u.cleanOff) (by omega)
      refine ⟨hi_f.valid, hi_f.pageSize_ge, hi_f.phase_le, Nat.zero_le _, hi_f.phase0_wb,
        hi_f.src_empty, hi_f.prefix_fixed, hi_f.phase1_wb, hi_f.phase2_zero, fun h2 hp => ?_,
        fun h3 => absurd h3 (by omega), hi_f.phase4_id⟩
      obtain ⟨h1, h2', h3, h4, _⟩ := hi_f.phase2_pos h2 hp
      refine ⟨h1, h2', h3, h4, ?_⟩
      rw [hphi_f, hps_f, hoff_f]
      omega
    · obtain ⟨hi_B, hp2_B, hoff_B, _, hps_B⟩ :=
        iterUnperm_phase2_adv (u.st.pageSize - u.cleanOff) u hi hp2.1 hp2.2 (by omega)
      refine hfinish _ (by omega) hi_B ?_
      set wB := (iterSwaps unpermStep (u.st.pageSize - u.cleanOff) u).1
      have hB_pos := hi_B.valid.pageSize_pos
      simp only [unpermStep, hp2_B, Nat.reduceEqDiff, ↓reduceIte,
        ite_eq_right (by omega : wB.cleanOff ≠ 0),
        ite_eq_right (by omega : ¬wB.cleanOff < wB.st.pageSize)]
      refine ⟨trivial, ?_⟩
      split_ifs <;> decide
  · by_cases hp3 : u.cleanPhase = 3
    · obtain ⟨_, _, hvp_le, _, hpot⟩ := hi.phase3_inv hp3
      by_cases hsum : u.cleanVp + 512 ≤ u.st.tailCount true
      · obtain ⟨hi_f, hp3_f, hvp_f, htc_f, hphi_f, hps_f⟩ :=
          iterUnperm_phase3_adv 512 u hi hp3 hsum
        have hdiv32 := div16_add_32_le (a := u.st.tailCount true - (u.cleanVp + 512))
          (b := u.st.tailCount true - u.cleanVp) (by omega)
        refine ⟨hi_f.valid, hi_f.pageSize_ge, hi_f.phase_le, Nat.zero_le _, hi_f.phase0_wb,
          hi_f.src_empty, hi_f.prefix_fixed, hi_f.phase1_wb, hi_f.phase2_zero,
          fun h2 => absurd h2 (by omega), fun h3 => ?_, hi_f.phase4_id⟩
        obtain ⟨h1, h2, h3', h4, _⟩ := hi_f.phase3_inv h3
        refine ⟨h1, h2, h3', h4, ?_⟩
        rw [hphi_f, htc_f, hvp_f, hps_f]
        omega
      · obtain ⟨hi_T, hp3_T, hvp_T, htc_T, _, _⟩ :=
          iterUnperm_phase3_adv (u.st.tailCount true - u.cleanVp) u hi hp3 (by omega)
        refine hfinish _ (by omega) hi_T ?_
        set wT := (iterSwaps unpermStep (u.st.tailCount true - u.cleanVp) u).1
        simp only [unpermStep, hp3_T, Nat.reduceEqDiff, ↓reduceIte,
          ite_eq_left (by omega : wT.st.tailCount true ≤ wT.cleanVp)]
        decide
    · exact (iterUnperm_inv_vl 512 (valid_of_no_slack hi hp2 hp3)).1

/-! ## Concurrent Append and PopBack Specifications -/

private abbrev SlotOpPost.{u} (w : PageUnpermState) (side : Bool)
    (vl_s ti' maxSw swLim : ℕ)
    (rhs : ∀ {α : Type u}, (ℕ → α) → Bool → ℕ → (ℕ → α) → α)
    (res : PageUnpermState × List PhysSwap) : Prop :=
  res.1.InvWithSlack (if w.cleanPhase = 0 then 0 else 24) ∧
  (w.cleanPhase = 0 → res.1.cleanPhase = 0) ∧
  (0 < w.cleanPhase → 0 < res.1.cleanPhase) ∧
  res.1.cleanPhase < 4 ∧
  res.1.st.pageSize = w.st.pageSize ∧
  res.1.st.virtLen side = vl_s ∧
  (∀ s ≠ side, res.1.st.virtLen s = w.st.virtLen s) ∧
  res.1.st.totalItems = ti' ∧
  res.2.length ≤ maxSw ∧
  (∀ sw ∈ res.2, sw.p₁ < swLim ∧ sw.p₂ < swLim) ∧
  ∀ {α : Type u} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < res.1.st.virtLen s →
    res.1.virtAt (applySwaps res.2 arr) s idx = rhs arr s idx (w.virtAt arr s)

private theorem slotOp_spec.{u} {w : PageUnpermState} {side : Bool}
    (hv : w.Valid) (hside : 0 < w.cleanPhase → side = true) (hph_lt : w.cleanPhase < 4)
    (wbRes : PagePairState × List PhysSwap) (actRes : PageUnpermState × List PhysSwap)
    {vl_s ti' maxSw swLim : ℕ}
    (rhs : ∀ {α : Type u}, (ℕ → α) → Bool → ℕ → (ℕ → α) → α)
    (hwb_spec : w.st.WellBalanced →
      wbRes.1.WellBalanced ∧ wbRes.1.pageSize = w.st.pageSize ∧ wbRes.1.virtLen side = vl_s ∧
      (∀ s ≠ side, wbRes.1.virtLen s = w.st.virtLen s) ∧ wbRes.1.totalItems = ti' ∧
      wbRes.2.length ≤ maxSw ∧ (∀ sw ∈ wbRes.2, sw.p₁ < swLim ∧ sw.p₂ < swLim) ∧
      ∀ {α : Type u} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < wbRes.1.virtLen s →
        wbRes.1.virtAt (applySwaps wbRes.2 arr) s idx = rhs arr s idx (w.st.virtAt arr s))
    (hpref_spec : ∀ {k}, 0 < w.cleanPhase → w.st.JobValid → w.st.fullPages false = 0 →
      w.st.tailCount false = 0 → (∀ vp < min k (w.st.fullPages true), w.st.pageOf true vp = vp) →
      wbRes.1.fullPages false = 0 ∧ wbRes.1.tailCount false = 0 ∧
        ∀ vp < min k (wbRes.1.fullPages true), wbRes.1.pageOf true vp = vp)
    (hactive_case : (hp0 : w.cleanPhase ≠ 0) → 0 < w.cleanPhase → side = true →
      ((w.cleanPhase = 2 ∧ 0 < w.cleanOff) ∨ w.cleanPhase = 3) →
      16 * w.st.phi ≤ 25 * w.st.pageSize →
      SlotOpPost.{u} w side vl_s ti' maxSw swLim rhs actRes) :
    SlotOpPost.{u} w side vl_s ti' maxSw swLim rhs (w.slotOp wbRes actRes) := by
  have hlift (ph' vp' : ℕ) (hnot : ¬(w.cleanPhase = 2 ∧ 0 < w.cleanOff))
      (hwb : w.st.WellBalanced)
      (hi' : wbRes.1.WellBalanced →
        (⟨wbRes.1, ph', vp', 0⟩ : PageUnpermState).InvWithSlack
          (if w.cleanPhase = 0 then 0 else 24))
      (hph0 : w.cleanPhase = 0 → ph' = 0) (hph_pos : 0 < w.cleanPhase → 0 < ph')
      (hph_lt4 : ph' < 4) :
      SlotOpPost.{u} w side vl_s ti' maxSw swLim rhs (⟨wbRes.1, ph', vp', 0⟩, wbRes.2) := by
    obtain ⟨hwb', hps', hvl_s, hvl_o, hti', hlen', hsw', hvirt'⟩ := hwb_spec hwb
    have hvirt_eq : ∀ {α : Type u} (arr : ℕ → α) (s : Bool), w.virtAt arr s = w.st.virtAt arr s :=
      fun arr s => funext fun idx => by
        simp only [virtAt, PagePairState.virtAt, toPhys_of_not_cleanSwap w hnot]
    refine ⟨hi' hwb', hph0, hph_pos, hph_lt4, hps', hvl_s, hvl_o, hti', hlen', hsw',
      fun arr s idx hidx => ?_⟩
    dsimp only
    rw [hvirt_eq, ← hvirt' arr s idx hidx]
    simp only [virtAt, PagePairState.virtAt, toPhys_of_cleanOff_zero]
  unfold slotOp
  by_cases hp0 : w.cleanPhase = 0
  · rw [ite_eq_left hp0]
    obtain ⟨hwb, _, _⟩ := hv.phase0_wb hp0
    exact hlift 0 0 (by omega) hwb (fun hwb' => (ite_eq_left hp0).symm ▸ valid_ofPagePair hwb')
      (fun _ => rfl) (fun h => absurd h (by omega)) (by decide)
  · have hp_pos : 0 < w.cleanPhase := Nat.pos_of_ne_zero hp0
    rw [ite_eq_right hp0]
    by_cases hwb_br : w.cleanPhase = 1 ∨ (w.cleanPhase = 2 ∧ w.cleanOff = 0)
    · rw [ite_eq_left hwb_br]
      obtain ⟨hf0, ht0⟩ := hv.src_empty hp_pos
      have h12 : w.st.WellBalanced ∧ w.cleanVp ≤ w.st.fullPages true ∧
          ¬(w.cleanPhase = 2 ∧ 0 < w.cleanOff) ∧ ∀ v < w.cleanVp, w.st.pageOf true v = v := by
        rcases hwb_br with h1 | ⟨h2, h0⟩
        · obtain ⟨hwb, hvp_le, _⟩ := hv.phase1_wb h1
          exact ⟨hwb, hvp_le, by omega, fun v h => hv.prefix_fixed_le2 (by omega) (by omega) h⟩
        · obtain ⟨hwb, _, hvp_le⟩ := hv.phase2_zero h2 h0
          exact ⟨hwb, hvp_le, by omega, fun v h => hv.prefix_fixed_le2 (by omega) (by omega) h⟩
      obtain ⟨hwb, _, hnot_w, hpref⟩ := h12
      obtain ⟨hf0', ht0', hpref'⟩ := hpref_spec hp_pos hwb.jobValid hf0 ht0
        (fun v hv => hpref v (lt_of_lt_of_le hv (min_le_left _ _)))
      exact hlift _ _ hnot_w hwb (fun hwb' => by
          rw [ite_eq_right hp0]
          exact InvWithSlack.mk_phase12_auto hwb' (by decide) hf0' ht0' (min_le_right _ _) hpref')
        (fun h => absurd h hp0) (fun _ => by split_ifs <;> decide) (by split_ifs <;> decide)
    · rw [ite_eq_right hwb_br]
      have hactive : (w.cleanPhase = 2 ∧ 0 < w.cleanOff) ∨ w.cleanPhase = 3 := by omega
      have hphi25 : 16 * w.st.phi ≤ 25 * w.st.pageSize := by
        rcases hactive with ⟨h2, ho⟩ | h3
        · obtain ⟨_, _, _, _, hpot⟩ := hv.phase2_pos h2 ho
          omega
        · obtain ⟨_, _, _, _, hpot⟩ := hv.phase3_inv h3
          omega
      exact hactive_case hp0 hp_pos (hside hp_pos) hactive hphi25

/-- **`appendSlot` Preservation & Virtual-Array Specification (`appendSlot_spec`).**
When `u.Valid` (`slack = 0`) and `(0 < u.cleanPhase → side = true) ∧ u.cleanPhase < 4`,
`appendSlot u side` yields `u'.InvWithSlack (if u.cleanPhase = 0 then 0 else 24)`, preserves
`cleanPhase = 0`, `0 < cleanPhase`, and `cleanPhase < 4`, emits `≤ 16` swaps inside
`[0, u.st.totalItems + 1)`, maps `(side, u.st.virtLen side)` to `arr u.st.totalItems`, and
preserves every existing coordinate `(s, idx)`. -/
theorem appendSlot_spec {u : PageUnpermState} {side : Bool} (hv : u.Valid)
    (hside : 0 < u.cleanPhase → side = true) (hph_lt : u.cleanPhase < 4) :
    let res := u.appendSlot side
    let u' := res.1
    let sws := res.2
    u'.InvWithSlack (if u.cleanPhase = 0 then 0 else 24) ∧
    (u.cleanPhase = 0 → u'.cleanPhase = 0) ∧
    (0 < u.cleanPhase → 0 < u'.cleanPhase) ∧
    u'.cleanPhase < 4 ∧
    u'.st.pageSize = u.st.pageSize ∧
    u'.st.virtLen side = u.st.virtLen side + 1 ∧
    (∀ s ≠ side, u'.st.virtLen s = u.st.virtLen s) ∧
    u'.st.totalItems = u.st.totalItems + 1 ∧
    sws.length ≤ 16 ∧
    (∀ sw ∈ sws, sw.p₁ < u.st.totalItems + 1 ∧ sw.p₂ < u.st.totalItems + 1) ∧
    (∀ {α : Type*} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < u'.st.virtLen s →
      u'.virtAt (applySwaps sws arr) s idx =
        if s = side ∧ idx = u.st.virtLen side then arr u.st.totalItems
        else u.virtAt arr s idx) := by
  unfold appendSlot
  refine slotOp_spec hv hside hph_lt (u.st.stepAppend side)
    (⟨u.st.rawAppend side, u.cleanPhase, u.cleanVp, u.cleanOff⟩, [])
    (fun arr s idx f => if s = side ∧ idx = u.st.virtLen side then arr u.st.totalItems else f idx)
    (fun hwb => PagePairState.stepAppend_spec hwb side)
    (fun {k} hpos hjv hf0 ht0 hpref => by
      obtain rfl := hside hpos
      exact PagePairState.stepAppend_prefix_fixed hv.valid hjv hf0 ht0 hpref)
    (fun hp0 hp_pos hs hactive hphi25 => ?_)
  subst hs
  have hr_add_lt : u.st.tailCount true + 1 < 4 * u.st.pageSize := by
    have hB32 := hv.pageSize_ge
    unfold PagePairState.phi PagePairState.dev at hphi25
    omega
  obtain ⟨hv_r, hphi_r, hps_r, hfp_r, htc_t, htc_o, hpo_r, hj_r, hvl_t, hvl_o, hti_r,
    _, htp_old⟩ := PagePairState.rawAppend_valid_spec hv.valid hr_add_lt
  dsimp only [SlotOpPost]
  rw [ite_eq_right hp0]
  refine ⟨?_, fun h => absurd h hp0, fun _ => hp_pos, hph_lt, hps_r, hvl_t, hvl_o, hti_r,
    Nat.zero_le _, by simp, fun arr s idx hidx => ?_⟩
  · rcases hactive with ⟨h2, ho⟩ | h3
    · exact h2.symm ▸ hv.phase2_pos_step h2 ho hv_r hps_r hfp_r (htc_o false (by decide))
        hpo_r hj_r hphi_r
    · obtain ⟨_, hoff0, hvp_le, htail_id, hpot⟩ := hv.phase3_inv h3
      refine h3.symm ▸ hoff0.symm ▸ hv.phase3_step h3 (by decide) hv_r hps_r hfp_r
        (htc_o false (by decide)) hpo_r hj_r (by omega) ?_ ?_
      · intro t ht
        rw [htp_old true t (ht.trans_le hvp_le)]
        exact htail_id t ht
      · rw [htc_t]
        omega
  · simp only [applySwaps_nil, virtAt, toPhys]
    rw [hv.valid.rawAppend_toPhysWith hr_add_lt _ u.effCleanPage
      (fun P _ off _ => by
        unfold effCleanPage PagePairState.effPage PagePairState.totalPages
        dsimp only
        rw [hpo_r, hj_r, hfp_r])
      s idx hidx]
    split_ifs <;> rfl

/-- **`popBackSlot` Preservation & Virtual-Array Specification (`popBackSlot_spec`).**
When `u.Valid` (`slack = 0`), `0 < u.st.virtLen side`, and `u.cleanPhase < 4`, `popBackSlot u side`
yields `u'.InvWithSlack (if u.cleanPhase = 0 then 0 else 24)`, preserves `cleanPhase = 0`,
`0 < cleanPhase`, and `cleanPhase < 4`, emits `≤ 17` swaps inside `[0, u.st.totalItems)`, and
preserves every surviving coordinate `(s, idx)` (`idx < u'.st.virtLen s`). -/
theorem popBackSlot_spec {u : PageUnpermState} {side : Bool} (hv : u.Valid)
    (hpos : 0 < u.st.virtLen side) (hph_lt : u.cleanPhase < 4) :
    let res := u.popBackSlot side
    let u' := res.1
    let sws := res.2
    u'.InvWithSlack (if u.cleanPhase = 0 then 0 else 24) ∧
    (u.cleanPhase = 0 → u'.cleanPhase = 0) ∧
    (0 < u.cleanPhase → 0 < u'.cleanPhase) ∧
    u'.cleanPhase < 4 ∧
    u'.st.pageSize = u.st.pageSize ∧
    u'.st.virtLen side = u.st.virtLen side - 1 ∧
    (∀ s ≠ side, u'.st.virtLen s = u.st.virtLen s) ∧
    u'.st.totalItems = u.st.totalItems - 1 ∧
    sws.length ≤ 17 ∧
    (∀ sw ∈ sws, sw.p₁ < u.st.totalItems ∧ sw.p₂ < u.st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < u'.st.virtLen s →
      u'.virtAt (applySwaps sws arr) s idx = u.virtAt arr s idx) := by
  have hside : 0 < u.cleanPhase → side = true := fun hph => by
    cases side
    · obtain ⟨hf0, ht0⟩ := hv.src_empty hph
      simp [PagePairState.virtLen, hf0, ht0] at hpos
    · rfl
  unfold popBackSlot
  refine slotOp_spec hv hside hph_lt (u.st.stepPopBack side)
    (let (st', sws) := u.st.rawPopBack side
      if u.cleanPhase = 2 then (⟨st', 2, u.cleanVp, u.cleanOff⟩, sws)
      else (⟨st', u.cleanPhase, min u.cleanVp (st'.tailCount true), 0⟩, sws))
    (fun _ _ idx f => f idx)
    (fun hwb => PagePairState.stepPopBack_spec hwb hpos)
    (fun {k} hpos' hjv hf0 ht0 hpref => by
      obtain rfl := hside hpos'
      exact PagePairState.stepPopBack_prefix_fixed hv.valid hjv hf0 ht0 hpref)
    (fun hp0 hp_pos hs _ hphi25 => ?_)
  subst hs
  obtain ⟨hf0, ht0⟩ := hv.src_empty hp_pos
  have hr_pos : 0 < u.st.tailCount true := by
    have hB32 := hv.pageSize_ge
    simp only [PagePairState.phi, PagePairState.dev, hf0, Nat.lt_irrefl, ↓reduceIte] at hphi25
    unfold PagePairState.virtLen at hpos
    split_ifs at hphi25
    · omega
    · simp_all
  dsimp only [SlotOpPost]
  rw [ite_eq_right hp0]
  rcases hrb : u.st.rawPopBack true with ⟨st_r, sws₀⟩
  have hraw := PagePairState.rawPopBack_valid_spec hv.valid hr_pos
  rw [hrb] at hraw
  dsimp only at hraw ⊢
  obtain ⟨hv_r, hphi_r, hps_r, hfp_r, htc_t, htc_o, _, hpo_r, hj_r, hvl_t, hvl_o, hti_r,
    hlen_r, hsw_r, htp_r, hvirt_r⟩ := hraw
  have hsw_lt : ∀ sw ∈ sws₀, sw.p₁ < u.st.totalItems ∧ sw.p₂ < u.st.totalItems :=
    fun sw hsw => ⟨(hsw_r sw hsw).2.1, (hsw_r sw hsw).2.2.2⟩
  by_cases hp2 : u.cleanPhase = 2
  · rw [ite_eq_left hp2]
    dsimp only
    have hoff_pos : 0 < u.cleanOff := by omega
    refine ⟨hv.phase2_pos_step hp2 hoff_pos hv_r hps_r hfp_r (htc_o false (by decide))
        hpo_r hj_r hphi_r,
      fun h => absurd h hp0, fun _ => Nat.zero_lt_two, by decide,
      hps_r, hvl_t, hvl_o, hti_r, by omega, hsw_lt, fun arr s idx hidx => ?_⟩
    by_cases hlt_full : idx < st_r.fullPages s * st_r.pageSize
    · have hlt_u : idx < u.st.fullPages s * u.st.pageSize := by rwa [hfp_r, hps_r] at hlt_full
      have hp_lt_QB := hv.valid.toPhysWith_fullSlot_lt u.effCleanPage
        (fun _ hP off _ => effCleanPage_lt hv ⟨hp2, hoff_pos⟩ hP off) hlt_u
      have heff_r : (⟨st_r, 2, u.cleanVp, u.cleanOff⟩ : PageUnpermState).effCleanPage
          (st_r.pageOf s (idx / u.st.pageSize)) (idx % u.st.pageSize) =
          u.effCleanPage (u.st.pageOf s (idx / u.st.pageSize)) (idx % u.st.pageSize) := by
        simp only [effCleanPage, hp2, hoff_pos, and_self, ↓reduceIte, hpo_r]
      simp only [virtAt, toPhys, PagePairState.toPhysWith, hps_r, hfp_r, hlt_u, ↓reduceIte, heff_r]
      rcases h : sws₀ with _ | ⟨sw, _ | ⟨_, _⟩⟩
      · rfl
      · obtain ⟨h1, _, h2, _⟩ := hsw_r sw (h ▸ List.mem_cons_self)
        exact PhysSwap.apply_of_ne sw arr
          (Nat.ne_of_lt (hp_lt_QB.trans_le h1)) (Nat.ne_of_lt (hp_lt_QB.trans_le h2))
      · simp only [h, List.length_cons] at hlen_r
        omega
    · have hlt_u : ¬(idx < u.st.fullPages s * u.st.pageSize) := by rwa [hfp_r, hps_r] at hlt_full
      simpa only [virtAt, toPhys, PagePairState.virtAt, PagePairState.toPhys,
        PagePairState.toPhysWith, hlt_full, hlt_u, ↓reduceIte] using hvirt_r arr s idx hidx
  · rw [ite_eq_right hp2]
    dsimp only
    have hp3 : u.cleanPhase = 3 := by omega
    obtain ⟨_, _, _, htail_id, hpot⟩ := hv.phase3_inv hp3
    have htot_val : u.st.totalItems =
        u.st.fullPages true * u.st.pageSize + u.st.tailCount true := by
      simp [PagePairState.totalItems, PagePairState.virtLen, hf0, ht0]
    have hdiv_le := Nat.div_le_div_right (c := 16)
      (show u.st.tailCount true - 1 - min u.cleanVp (u.st.tailCount true - 1) ≤
        u.st.tailCount true - u.cleanVp by omega)
    refine ⟨?_, fun h => absurd h hp0, fun _ => hp_pos, hph_lt, hps_r, hvl_t, hvl_o, hti_r,
      by omega, hsw_lt, fun arr s idx hidx => ?_⟩
    · refine hp3.symm ▸ hv.phase3_step hp3 (by decide) hv_r hps_r hfp_r
        (htc_o false (by decide)) hpo_r hj_r (min_le_right _ _) ?_ ?_
      · intro t ht
        have ht_u : t < u.st.tailCount true - 1 := htc_t ▸ lt_of_lt_of_le ht (min_le_right _ _)
        have htid := htail_id t (lt_of_lt_of_le ht (min_le_left _ _))
        rw [htp_r true t (lt_of_lt_of_le ht (min_le_right _ _))]
        have hne1 : u.st.tailPhys true t ≠ u.st.tailPhys true (u.st.tailCount true - 1) :=
          fun heq => Nat.ne_of_lt ht_u (hv.valid.tailPhys_inj (by omega) (by omega) heq).2
        rw [ite_eq_right hne1, ite_eq_right (htid ▸ by omega), htid]
      · rw [htc_t]
        omega
    · simp only [virtAt, toPhys_of_cleanOff_zero, toPhys_of_not_cleanSwap u (by omega)]
      exact hvirt_r arr s idx hidx

/-! ## Lyapunov Termination Rank and Convergence -/

/-- Monotone natural-number termination rank for 4-stage unpermutation (`cleanPhase ∈ {1..4}`):
equals `0` when `cleanPhase = 0 ∨ 4 ≤ cleanPhase`, and strictly decreases by `≥ 1` on **every**
`unpermStep` while `0 < cleanPhase < 4`. -/
@[expose] def unpermRank (u : PageUnpermState) : ℕ :=
  let B := u.st.pageSize
  let Q := u.st.fullPages true
  if u.cleanPhase = 0 ∨ 4 ≤ u.cleanPhase then
    0
  else if u.cleanPhase = 3 then
    u.st.tailCount true - min u.cleanVp (u.st.tailCount true) + 1
  else
    4 * B + 2 + 2 * u.st.jobPot + (Q - min u.cleanVp Q) * (B + 2) - u.cleanOff +
      if u.cleanPhase = 1 then 1 else 0

/-- Every `unpermStep` while `0 < u.cleanPhase < 4` strictly decreases `unpermRank` by `≥ 1`. -/
theorem unpermRank_lt_of_unpermStep {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) (hpos : 0 < u.cleanPhase) (hlt4 : u.cleanPhase < 4) :
    unpermRank u.unpermStep.1 + 1 ≤ unpermRank u := by
  have hB32 := hi.pageSize_ge
  dsimp only [unpermStep]
  match hp : u.cleanPhase with
  | 1 =>
    obtain ⟨hwb, hvp_le, hoff0⟩ := hi.phase1_wb hp
    rw [ite_eq_left rfl]
    split_ifs with hj
    · simp only [unpermRank, hp, hoff0, Nat.min_eq_left hvp_le,
        Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte]
      omega
    · obtain ⟨hps', hcases⟩ :=
        PagePairState.tick_job_progress hwb.jobValid hwb.side_bound (by omega) hj
      simp only [unpermRank, hp, hoff0, Nat.min_eq_left hvp_le, Nat.min_eq_left (min_le_right _ _),
        hps', Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte]
      rcases hcases with ⟨hfp_le, hjp_lt⟩ | ⟨hfp_inc, hjp_drop⟩
      · have hmul_le := Nat.mul_le_mul_right (u.st.pageSize + 2)
          (show u.st.tick.1.fullPages true - min u.cleanVp (u.st.tick.1.fullPages true) ≤
            u.st.fullPages true - u.cleanVp by omega)
        omega
      · rw [hfp_inc, Nat.min_eq_left (by omega : u.cleanVp ≤ u.st.fullPages true + 1),
          show u.st.fullPages true + 1 - u.cleanVp = (u.st.fullPages true - u.cleanVp) + 1 by omega]
        have hmul_eq : (u.st.fullPages true - u.cleanVp + 1) * (u.st.pageSize + 2) =
            (u.st.fullPages true - u.cleanVp) * (u.st.pageSize + 2) + (u.st.pageSize + 2) :=
          Nat.add_one_mul _ _
        omega
  | 2 =>
    have hmul_step : ∀ {a b : ℕ}, a < b →
        (b - (a + 1)) * (u.st.pageSize + 2) + (u.st.pageSize + 2) =
          (b - a) * (u.st.pageSize + 2) := fun {a b} hab => by
      rw [← Nat.add_one_mul, show b - (a + 1) + 1 = b - a by omega]
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    split
    next hoff0 =>
      obtain ⟨_, _, hvp_le⟩ := hi.phase2_zero hp hoff0
      split_ifs with hdone_p hP_eq
      · have htc_lt := hi.valid.tailCount_lt true
        simp only [unpermRank, hp, hoff0, Nat.zero_min, Nat.sub_zero,
          Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte]
        omega
      · have hms := hmul_step (Nat.lt_of_not_ge hdone_p)
        simp only [unpermRank, hp, hoff0, Nat.min_eq_left hvp_le,
          Nat.min_eq_left (by omega : u.cleanVp + 1 ≤ u.st.fullPages true),
          Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte]
        omega
      · have hms := hmul_step (Nat.lt_of_not_ge hdone_p)
        simp only [unpermRank, hp, hoff0, Nat.min_eq_left hvp_le,
          Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte]
        omega
    next hoff0 =>
      obtain ⟨_, hvp_lt, hoff_le, _, _⟩ := hi.phase2_pos hp (Nat.pos_of_ne_zero hoff0)
      have hms := hmul_step hvp_lt
      split
      next hoff_lt =>
        simp only [unpermRank, hp, Nat.min_eq_left hvp_lt.le,
          Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte]
        omega
      next hoff_lt =>
        have hoff_eq : u.cleanOff = u.st.pageSize := by omega
        set st_c := u.st.swapPhysPages (u.st.pageOf true u.cleanVp) u.cleanVp
        have hjp_c : st_c.maybeStartJob.jobPot ≤ u.st.jobPot := st_c.maybeStartJob_jobPot_le
        obtain ⟨hms_ps, hms_fp, _, _, _, _⟩ := PagePairState.maybeStartJob_meta st_c
        set ph' := if st_c.maybeStartJob.job = .idle then 2 else 1
        have hph' : ¬(ph' = 0 ∨ 4 ≤ ph') ∧ ph' ≠ 3 := by
          dsimp only [ph']
          split_ifs <;> decide
        have hph1 : (if ph' = 1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
        unfold unpermRank
        dsimp only
        rw [hms_ps, hms_fp, show st_c.pageSize = u.st.pageSize from rfl,
          show st_c.fullPages = u.st.fullPages from rfl, ite_eq_right hph'.1, ite_eq_right hph'.2]
        simp only [hp, hoff_eq, Nat.min_eq_left hvp_lt.le,
          Nat.min_eq_left (by omega : u.cleanVp + 1 ≤ u.st.fullPages true),
          Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte]
        omega
  | 3 =>
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    split_ifs with hdone_t
    · simp [unpermRank, hp]
    · have hlt_tc : u.cleanVp < u.st.tailCount true := Nat.lt_of_not_ge hdone_t
      obtain ⟨_, _, htc1, _, _, _, _, _⟩ :=
        PagePairState.swapTailSlots_meta_eq u.st (u.st.tailPhys true u.cleanVp)
          (u.st.fullPages true * u.st.pageSize + u.cleanVp)
      simp only [unpermRank, htc1, hp, Nat.min_eq_left hlt_tc.le,
        Nat.min_eq_left (by omega : u.cleanVp + 1 ≤ u.st.tailCount true),
        Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte]
      omega
  | 0 | _ + 4 => omega

/-- Running `k` unpermutation steps via `iterSwaps` from an active (`0 < u.cleanPhase`)
`InvWithSlack` state preserves `0 < u'.cleanPhase` and lowers `unpermRank` to at most
`u.unpermRank - k`. Once `u.unpermRank ≤ k`, the unpermuter reaches `cleanPhase = 4` with exact
identity layout `u'.toPhys true idx = idx` for all `idx < u.st.virtLen true`. -/
theorem runUnpermSteps_rank_le (k : ℕ) {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) (hpos : 0 < u.cleanPhase) :
    let u' := (iterSwaps unpermStep k u).1
    0 < u'.cleanPhase ∧
    u'.unpermRank ≤ u.unpermRank - k ∧
    (u.unpermRank ≤ k → u'.cleanPhase = 4 ∧
      ∀ idx < u.st.virtLen true, u'.toPhys true idx = idx) := by
  have hcore : ∀ (m : ℕ) {w : PageUnpermState}, w.InvWithSlack slack → 0 < w.cleanPhase →
      0 < (iterSwaps unpermStep m w).1.cleanPhase ∧
      (iterSwaps unpermStep m w).1.unpermRank ≤ w.unpermRank - m := by
    intro m
    induction m with
    | zero =>
      intro w _ hpw
      exact ⟨hpw, le_rfl⟩
    | succ m ih =>
      intro w hw hpw
      dsimp only [iterSwaps]
      have hpw1 : 0 < w.unpermStep.1.cleanPhase := by
        unfold unpermStep
        dsimp only
        split_ifs <;> dsimp only <;> omega
      obtain ⟨hpos', hrk'⟩ := ih (unpermStep_spec.{0} hw).1 hpw1
      refine ⟨hpos', ?_⟩
      by_cases hlt4 : w.cleanPhase < 4
      · have hdec := unpermRank_lt_of_unpermStep hw hpw hlt4
        omega
      · have h4 : w.cleanPhase = 4 := by
          have := hw.phase_le
          omega
        have hstep4 : w.unpermStep.1 = w := by
          unfold unpermStep
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hr0 : w.unpermRank = 0 := by
          unfold unpermRank
          simp [h4]
        rw [hstep4, hr0] at hrk' ⊢
        omega
  obtain ⟨hpos', hrk'⟩ := hcore k hi hpos
  refine ⟨hpos', hrk', fun hle => ?_⟩
  obtain ⟨hi', hvl'⟩ := iterUnperm_inv_vl k hi
  have h4 : (iterSwaps unpermStep k u).1.cleanPhase = 4 := by
    by_contra hne4
    have hlt4 : (iterSwaps unpermStep k u).1.cleanPhase < 4 := by
      have := hi'.phase_le
      omega
    have hdec := unpermRank_lt_of_unpermStep hi' hpos' hlt4
    omega
  obtain ⟨_, _, hid⟩ := hi'.phase4_id h4
  refine ⟨h4, fun idx hidx => hid idx ?_⟩
  rw [hvl']
  exact hidx

end PageUnpermState

end Cslib.DataStructure.WordRAM.Resizable

end
