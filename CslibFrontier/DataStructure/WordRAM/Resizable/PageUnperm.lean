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
# Fixed-Length 4-Stage In-Place Page-Arena Unpermutation (`PageUnpermState`)

This module is an **intermediate step** toward `#3167` and `#5356` (not the full resizable dynamic
dictionary endpoint); all definitions and theorems in this module are **original**. They extend
`PagePairState` with the fixed-length 4-stage in-place unpermuter (`PageUnpermState`, `beginUnperm`,
`unpermStep`), its invariant (`Valid`), and its Lyapunov-rank convergence theorems
(`beginUnperm_spec`, `unpermStep_spec`, `unpermRank_lt_of_unpermStep`, `runUnpermSteps_rank_le`) for
the dual-epoch resizing layer on the word-granular **Resizable Word RAM**
(`Cslib.WordRAM.Resizable`, [KuszmaulLiangZhou2026], Section 5.1; motivated by resizable succinct
dynamic dictionaries as in [BenderFarachColtonKuszmaulKuszmaul2024] and
[BenderFarachColtonKuszmaulKuszmaulLiu2022]).

Once the source epoch drains (`virtLen false = 0`), `PageUnpermState.beginUnperm` leaves active
migration (`cleanPhase = 0`) and enters the 4-stage unpermutation sequence while preserving virtual
reads on the destination epoch (`side = true`) with at most `1` physical swap per step:

1. `cleanPhase = 1`: drains any in-flight `PageJob` via `PagePairState.tick`.
2. `cleanPhase = 2`: walks `cleanVp = 0 .. fullPages true - 1`, swapping each displaced full page
   `pageOf true cleanVp` with physical page `cleanVp` one slot per step (`cleanOff = 0 .. B`) via
   `effCleanPage` and re-entering `cleanPhase = 1` if `maybeStartJob` launches a job at commit.
3. `cleanPhase = 3`: walks `cleanVp = 0 .. tailCount true - 1`, swapping each tail slot into its
   identity position `fullPages true * pageSize + cleanVp` via `PagePairState.swapTailSlots`.
4. `cleanPhase = 4`: achieves the exact identity layout `toPhys true idx = idx` for every
   `idx < virtLen true`.

Each elementary `unpermStep` emits at most `1` `PhysSwap`, preserves `Valid` and `virtAt`, and
strictly decreases the natural-number Lyapunov rank `unpermRank` while `0 < cleanPhase < 4`, so
`iterSwaps unpermStep u.unpermRank u` reaches `cleanPhase = 4` with exact identity layout.

## Scope

This module proves the pure combinatorial fixed-length 4-stage unpermutation state machine,
well-balancedness and bijection invariants (`Valid`), bounded physical swap count (`≤ 1` per
`unpermStep`), virtual-array preservation, and strict `unpermRank` descent to the identity layout.
Concurrent updates during unpermutation, drift-slack recovery, Word-RAM program realizations,
running-time bounds, and end-to-end resizable dictionary schedules live in downstream modules
tracked by `#3167` and `#5356`.

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.PageUnpermState`: 4-stage unpermutation state extending
  `PagePairState` with `(cleanPhase, cleanVp, cleanOff)`.
* `PageUnpermState.ofPagePair`, `PageUnpermState.effCleanPage`, `PageUnpermState.toPhys`,
  `PageUnpermState.virtAt`: initial embedding, active page-swap involution, virtual-to-physical
  address translation, and logical read view.
* `PageUnpermState.beginUnperm`, `PageUnpermState.unpermStep`: unpermutation entry and elementary
  single-swap step (iterated via `iterSwaps`).
* `PageUnpermState.Valid`: state-local well-balancedness, cursor, prefix-identity, and completion
  invariant across all five stages `cleanPhase ∈ {0, 1, 2, 3, 4}`.
* `PageUnpermState.unpermRank`: strict natural-number termination rank for `0 < cleanPhase < 4`.

## Main results

* `PageUnpermState.effCleanPage_involutive`, `PageUnpermState.valid_ofPagePair`,
  `PageUnpermState.Valid.toPhys_lt`, `PageUnpermState.Valid.toPhys_inj`: involution, initial
  validity, and bijection bounds for `toPhys`.
* `PageUnpermState.beginUnperm_spec`, `PageUnpermState.unpermStep_spec`: exact invariant,
  virtual-array, and bounded-swap (`≤ 1` per step) preservation across entry and single steps
  (composable via `iterSwaps_spec`).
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
4-stage in-place unpermutation (`cleanPhase ∈ {1, 2, 3, 4}`) once `virtLen false = 0`. -/
structure PageUnpermState where
  /-- Underlying `PagePairState`. -/
  st : PagePairState
  /-- Unpermutation stage (`0`: active migration, `1`: draining active job, `2`: unpermuting full
  pages `0 .. Q - 1`, `3`: unpermuting tail `0 .. r - 1`, `4`: identity layout achieved). -/
  cleanPhase : ℕ
  /-- Page index `≤ Q` in `cleanPhase ∈ {1, 2}` (strictly `< Q` while `cleanPhase = 2 ∧
  0 < cleanOff`), tail index `≤ r` in `cleanPhase = 3`, and unused in `cleanPhase ∈ {0, 4}`. -/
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

/-! ## Invariant and Bijection Bounds -/

/-- State-local invariant across all five stages `cleanPhase ∈ {0, 1, 2, 3, 4}` of fixed-length
in-place unpermutation. -/
structure Valid (u : PageUnpermState) : Prop where
  /-- Underlying paged-arena well-balancedness invariant (`u.st.WellBalanced`). -/
  wb : u.st.WellBalanced
  /-- Unpermutation stage lies in `{0, 1, 2, 3, 4}`. -/
  phase_le : u.cleanPhase ≤ 4
  /-- Outside `cleanPhase = 2`, the intra-page swap cursor is `0`. -/
  cleanOff_zero : u.cleanPhase ≠ 2 → u.cleanOff = 0
  /-- Once unpermutation begins (`0 < cleanPhase`), the source epoch (`side = false`) is empty. -/
  src_empty : 0 < u.cleanPhase → u.st.fullPages false = 0 ∧ u.st.tailCount false = 0
  /-- From stage `2` onward (`2 ≤ cleanPhase`), no background `PageJob` is active. -/
  job_idle : 2 ≤ u.cleanPhase → u.st.job = .idle
  /-- All virtual pages of side `true` before the page cursor (`cleanVp` in stages `1..2`, or all
  `fullPages true` in stages `3..4`) sit at identity physical page indices. -/
  prefix_fixed : 0 < u.cleanPhase →
    ∀ vp < (if u.cleanPhase ≤ 2 then u.cleanVp else u.st.fullPages true),
      u.st.pageOf true vp = vp
  /-- In stages `1..2`, the page cursor stays within `fullPages true`. -/
  phase12_vp : 0 < u.cleanPhase → u.cleanPhase ≤ 2 → u.cleanVp ≤ u.st.fullPages true
  /-- Mid-page swap invariant (`cleanPhase = 2`, `0 < cleanOff`): `cleanVp < fullPages true`,
  `cleanOff ≤ pageSize`, and the active page is genuinely displaced (`pageOf true cleanVp ≠
  cleanVp`). -/
  phase2_pos : u.cleanPhase = 2 → 0 < u.cleanOff →
    u.cleanVp < u.st.fullPages true ∧ u.cleanOff ≤ u.st.pageSize ∧
      u.st.pageOf true u.cleanVp ≠ u.cleanVp
  /-- Tail-unpermutation invariant (`cleanPhase = 3`): `cleanVp ≤ tailCount true` and tail prefix
  `[0, cleanVp)` already sits at identity physical slots `fullPages true * pageSize + t`. -/
  phase3_tail : u.cleanPhase = 3 →
    u.cleanVp ≤ u.st.tailCount true ∧
      ∀ t < u.cleanVp, u.st.tailPhys true t = u.st.fullPages true * u.st.pageSize + t
  /-- Completion invariant (`cleanPhase = 4`): every virtual index `idx < virtLen true` maps to its
  exact identity physical slot `toPhys true idx = idx`. -/
  phase4_id : u.cleanPhase = 4 →
    ∀ idx < u.st.virtLen true, u.toPhys true idx = idx

/-- Embedding a `WellBalanced` `PagePairState` yields a `Valid` `PageUnpermState`. -/
theorem valid_ofPagePair {st : PagePairState} (hw : st.WellBalanced) :
    (ofPagePair st).Valid where
  wb := hw
  phase_le := Nat.zero_le 4
  cleanOff_zero := fun _ => rfl
  src_empty := fun h => absurd h (Nat.lt_irrefl 0)
  job_idle := fun h => absurd h (show ¬(2 ≤ 0) by decide)
  prefix_fixed := fun h => absurd h (Nat.lt_irrefl 0)
  phase12_vp := fun h => absurd h (Nat.lt_irrefl 0)
  phase2_pos := fun h => by cases h
  phase3_tail := fun h => by cases h
  phase4_id := fun h => by cases h

private theorem Valid.totalPages_eq_true {u : PageUnpermState}
    (hv : u.Valid) (hpos : 0 < u.cleanPhase) :
    u.st.totalPages = u.st.fullPages true := by
  unfold PagePairState.totalPages
  rw [(hv.src_empty hpos).1, Nat.zero_add]

private theorem Valid.prefix_fixed_le2 {u : PageUnpermState}
    (hv : u.Valid) (hpos : 0 < u.cleanPhase) (hle2 : u.cleanPhase ≤ 2)
    {vp : ℕ} (hvp : vp < u.cleanVp) : u.st.pageOf true vp = vp := by
  have hp := hv.prefix_fixed hpos vp
  rw [ite_eq_left hle2] at hp
  exact hp hvp

private theorem Valid.prefix_fixed_ge3 {u : PageUnpermState}
    (hv : u.Valid) (hge3 : 3 ≤ u.cleanPhase)
    {vp : ℕ} (hvp : vp < u.st.fullPages true) : u.st.pageOf true vp = vp := by
  have hp := hv.prefix_fixed (by omega) vp
  rw [ite_eq_right (by omega)] at hp
  exact hp hvp

private theorem Valid.mk_phase12 {st : PagePairState} {ph vp : ℕ}
    (hwb : st.WellBalanced) (hph : ph = 1 ∨ (ph = 2 ∧ st.job = .idle))
    (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hvp_le : vp ≤ st.fullPages true) (hpref : ∀ v < vp, st.pageOf true v = v) :
    (⟨st, ph, vp, 0⟩ : PageUnpermState).Valid where
  wb := hwb
  phase_le := by rcases hph with rfl | ⟨rfl, _⟩ <;> dsimp only <;> decide
  cleanOff_zero := fun _ => rfl
  src_empty := fun _ => ⟨hf0, ht0⟩
  job_idle := fun h => by
    rcases hph with rfl | ⟨rfl, hj⟩
    · exact absurd h (show ¬(2 ≤ 1) by decide)
    · exact hj
  prefix_fixed := fun _ v hv => by
    dsimp only at hv
    have hle2 : ph ≤ 2 := by rcases hph with rfl | ⟨rfl, _⟩ <;> decide
    rw [ite_eq_left hle2] at hv
    exact hpref v hv
  phase12_vp := fun _ _ => hvp_le
  phase2_pos := fun _ hp => absurd hp (Nat.lt_irrefl 0)
  phase3_tail := fun h => by rcases hph with rfl | ⟨rfl, _⟩ <;> cases h
  phase4_id := fun h => by rcases hph with rfl | ⟨rfl, _⟩ <;> cases h

private theorem Valid.mk_phase12_auto {st : PagePairState} {vp : ℕ}
    (hwb : st.WellBalanced) (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hvp_le : vp ≤ st.fullPages true) (hpref : ∀ v < vp, st.pageOf true v = v) :
    (⟨st, if st.job = .idle then 2 else 1, vp, 0⟩ : PageUnpermState).Valid := by
  refine Valid.mk_phase12 hwb ?_ hf0 ht0 hvp_le hpref
  split_ifs with hj
  · exact Or.inr ⟨rfl, hj⟩
  · exact Or.inl rfl

private theorem Valid.mk_phase3 {st : PagePairState} {vp : ℕ}
    (hwb : st.WellBalanced) (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hpref : ∀ v < st.fullPages true, st.pageOf true v = v) (hj : st.job = .idle)
    (hvp_le : vp ≤ st.tailCount true)
    (htail : ∀ t < vp, st.tailPhys true t = st.fullPages true * st.pageSize + t) :
    (⟨st, 3, vp, 0⟩ : PageUnpermState).Valid where
  wb := hwb
  phase_le := show 3 ≤ 4 by decide
  cleanOff_zero := fun _ => rfl
  src_empty := fun _ => ⟨hf0, ht0⟩
  job_idle := fun _ => hj
  prefix_fixed := fun _ v hv => hpref v (by simpa using hv)
  phase12_vp := fun _ h => absurd h (show ¬(3 ≤ 2) by decide)
  phase2_pos := fun h => by cases h
  phase3_tail := fun _ => ⟨hvp_le, htail⟩
  phase4_id := fun h => by cases h

private theorem prefix_succ_of_swap {f f' g : ℕ → ℕ} {k : ℕ}
    (hstep : ∀ i < k + 1, f' i = if f i = f k then g k else if f i = g k then f k else f i)
    (hprev : ∀ i < k, f i = g i) (hinj : ∀ i < k, f i ≠ f k) (hg_ne : ∀ i < k, g i ≠ g k) :
    ∀ i < k + 1, f' i = g i := by
  intro i hi
  rw [hstep i hi]
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
  · exact ite_eq_left rfl
  · rw [ite_eq_right (hinj i hlt), hprev i hlt, ite_eq_right (hg_ne i hlt)]

private theorem Valid.phase2_commit {u : PageUnpermState}
    (hv : u.Valid) (hp2 : u.cleanPhase = 2) (hoff : u.cleanOff = u.st.pageSize) :
    let st_ms := (u.st.swapPhysPages (u.st.pageOf true u.cleanVp) u.cleanVp).maybeStartJob
    let u' : PageUnpermState :=
      ⟨st_ms, if st_ms.job = .idle then 2 else 1,
        min (u.cleanVp + 1) (st_ms.fullPages true), 0⟩
    u'.Valid ∧ ∀ side idx, u'.toPhys side idx = u.toPhys side idx := by
  have hB32 := hv.wb.pageSize_ge
  have hj : u.st.job = .idle := hv.job_idle (by omega)
  have hpot : 16 * u.st.phi ≤ 24 * u.st.pageSize - 8 := by simpa [hj] using hv.wb.pot_bound
  obtain ⟨hf0, ht0⟩ := hv.src_empty (by omega)
  obtain ⟨hvp_lt, _, _⟩ := hv.phase2_pos hp2 (hoff.symm ▸ hv.wb.valid.pageSize_pos)
  set st_c := u.st.swapPhysPages (u.st.pageOf true u.cleanVp) u.cleanVp
  obtain ⟨hv_c, hpo_c, _, _, _, _, _, _, htp_c⟩ := hv.wb.valid.swapPhysPages_spec
    (hv.wb.valid.page_lt true u.cleanVp hvp_lt) (hv.totalPages_eq_true (by omega) ▸ hvp_lt)
  obtain ⟨_, hms_fp, hms_tc, hms_po, _, _⟩ := st_c.maybeStartJob_meta
  refine ⟨Valid.mk_phase12_auto
      (PagePairState.maybeStartJob_wellBalanced hv_c hB32 hj
        (show 16 * u.st.phi ≤ 26 * u.st.pageSize - 2 by omega))
      (hms_fp.symm ▸ hf0) (hms_tc.symm ▸ ht0) (min_le_right _ _)
      (fun v hv' => prefix_succ_of_swap (fun i hi' => hms_po ▸ hpo_c true i (by omega))
        (fun i hi' => hv.prefix_fixed_le2 (by omega) (by omega) hi')
        (fun i hi' h => Nat.ne_of_lt hi' (hv.wb.valid.pageOf_inj (by omega) hvp_lt h).2)
        (fun _ => Nat.ne_of_lt) v (lt_of_lt_of_le hv' (min_le_left _ _))),
    fun side idx => by
      rw [toPhys_of_cleanOff_zero, PagePairState.maybeStartJob_toPhys]
      exact htp_c _ u.effCleanPage
        (fun _ _ _ _ => by simp [PagePairState.effPage, show st_c.job = .idle from hj])
        (fun _ _ _ hoff' => by simp [effCleanPage, hp2, hoff, hv.wb.valid.pageSize_pos, hoff'])
        side idx⟩

private theorem Valid.phase3_done {u : PageUnpermState}
    (hv : u.Valid) (hp3 : u.cleanPhase = 3) (hdone : u.st.tailCount true ≤ u.cleanVp) :
    (⟨u.st, 4, u.cleanVp, 0⟩ : PageUnpermState).Valid := by
  have hj : u.st.job = .idle := hv.job_idle (by omega)
  obtain ⟨hf0, ht0⟩ := hv.src_empty (by omega)
  obtain ⟨_, htail_id⟩ := hv.phase3_tail hp3
  refine ⟨hv.wb, le_rfl, fun _ => rfl, fun _ => ⟨hf0, ht0⟩, fun _ => hj,
    fun _ _ hvp => hv.prefix_fixed_ge3 (by omega) (by simpa using hvp),
    fun _ h => absurd h (show ¬(4 ≤ 2) by decide), nofun, nofun, fun _ idx hidx => ?_⟩
  simp only [toPhys_of_cleanOff_zero, PagePairState.toPhys, PagePairState.toPhysWith,
    PagePairState.effPage, hj]
  split_ifs with hlt
  · rw [hv.prefix_fixed_ge3 (by omega)
        ((Nat.div_lt_iff_lt_mul hv.wb.valid.pageSize_pos).mpr hlt), Nat.div_add_mod']
  · exact (htail_id _ (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt)
        (lt_of_lt_of_le hidx (Nat.add_le_add_left hdone _)))).trans
      (Nat.add_sub_of_le (Nat.le_of_not_lt hlt))

private theorem effCleanPage_lt {u : PageUnpermState}
    (hv : u.Valid) (hcs : u.cleanPhase = 2 ∧ 0 < u.cleanOff)
    {P : ℕ} (hP : P < u.st.totalPages) (off : ℕ) :
    u.effCleanPage P off < u.st.totalPages := by
  obtain ⟨hvp_lt, _, _⟩ := hv.phase2_pos hcs.1 hcs.2
  have htotP := hv.totalPages_eq_true (by omega)
  have hp_c := hv.wb.valid.page_lt true u.cleanVp hvp_lt
  unfold effCleanPage
  simp only [hcs.1, hcs.2, and_self, ↓reduceIte]
  split_ifs <;> omega

/-- Every valid virtual coordinate maps into `[0, u.st.totalItems)`. -/
theorem Valid.toPhys_lt {u : PageUnpermState} (hv : u.Valid)
    {side : Bool} {idx : ℕ} (hidx : idx < u.st.virtLen side) :
    u.toPhys side idx < u.st.totalItems := by
  by_cases hcs : u.cleanPhase = 2 ∧ 0 < u.cleanOff
  · exact hv.wb.valid.toPhysWith_lt u.effCleanPage
      (fun _ hP off _ => effCleanPage_lt hv hcs hP off) hidx
  · rw [toPhys_of_not_cleanSwap u hcs]
    exact hv.wb.valid.toPhys_lt hidx

/-- `toPhys` is injective across both virtual arrays under `Valid`. -/
theorem Valid.toPhys_inj {u : PageUnpermState} (hv : u.Valid)
    {side₁ side₂ : Bool} {idx₁ idx₂ : ℕ}
    (h₁ : idx₁ < u.st.virtLen side₁) (h₂ : idx₂ < u.st.virtLen side₂)
    (heq : u.toPhys side₁ idx₁ = u.toPhys side₂ idx₂) :
    side₁ = side₂ ∧ idx₁ = idx₂ := by
  by_cases hcs : u.cleanPhase = 2 ∧ 0 < u.cleanOff
  · exact hv.wb.valid.toPhysWith_inj u.effCleanPage
      (fun _ hP off _ => effCleanPage_lt hv hcs hP off)
      (fun _ _ _ _ off _ h => by
        simpa only [effCleanPage_involutive] using congrArg (fun P => u.effCleanPage P off) h)
      h₁ h₂ heq
  · rw [toPhys_of_not_cleanSwap u hcs, toPhys_of_not_cleanSwap u hcs] at heq
    exact hv.wb.valid.toPhys_inj h₁ h₂ heq

/-- `beginUnperm` leaves `u.st` unchanged, preserves `Valid`, enters
`0 < cleanPhase ∧ cleanPhase ≤ 2` when `cleanPhase = 0` and `virtLen false = 0` (acting as a
no-op otherwise), and leaves `toPhys` identical on every coordinate. -/
theorem beginUnperm_spec {u : PageUnpermState} (hv : u.Valid) :
    let u' := u.beginUnperm
    u'.st = u.st ∧
    u'.Valid ∧
    (u.cleanPhase = 0 ∧ u.st.virtLen false = 0 → 0 < u'.cleanPhase ∧ u'.cleanPhase ≤ 2) ∧
    (¬(u.cleanPhase = 0 ∧ u.st.virtLen false = 0) → u' = u) ∧
    (∀ side idx, u'.toPhys side idx = u.toPhys side idx) := by
  dsimp only
  unfold beginUnperm
  by_cases hc : u.cleanPhase = 0 ∧ u.st.virtLen false = 0
  · rw [ite_eq_left hc]
    have hB_pos := hv.wb.valid.pageSize_pos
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
    refine ⟨rfl, Valid.mk_phase12_auto hv.wb hf0 ht0 (Nat.zero_le _)
        (fun _ h => absurd h (Nat.not_lt_zero _)),
      fun _ => by
        dsimp only
        split_ifs <;> decide,
      fun h => absurd hc h,
      fun side idx => by rw [toPhys_of_not_cleanSwap _ hnot1, toPhys_of_not_cleanSwap u hnot0]⟩
  · rw [ite_eq_right hc]
    exact ⟨rfl, hv, fun h => absurd h hc, fun _ => rfl, fun _ _ => rfl⟩

/-! ## Unpermutation Step and Lyapunov Convergence -/

private abbrev UnpermStepPost.{u} (w : PageUnpermState)
    (res : PageUnpermState × List PhysSwap) : Prop :=
  res.1.Valid ∧
  res.1.st.pageSize = w.st.pageSize ∧
  res.1.st.virtLen = w.st.virtLen ∧
  res.1.st.totalItems = w.st.totalItems ∧
  res.2.length ≤ 1 ∧
  (∀ sw ∈ res.2, sw.p₁ < w.st.totalItems ∧ sw.p₂ < w.st.totalItems) ∧
  (∀ {α : Type u} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < w.st.virtLen side →
    res.1.virtAt (applySwaps res.2 arr) side idx = w.virtAt arr side idx)

private theorem unpermStep_lift_spec.{u} {w : PageUnpermState}
    {res : PagePairState × List PhysSwap} {ph' vp' : ℕ}
    (hnot : ¬(w.cleanPhase = 2 ∧ 0 < w.cleanOff))
    (hv' : (⟨res.1, ph', vp', 0⟩ : PageUnpermState).Valid)
    (hps : res.1.pageSize = w.st.pageSize) (hvl : res.1.virtLen = w.st.virtLen)
    (hti : res.1.totalItems = w.st.totalItems) (hlen : res.2.length ≤ 1)
    (hsw : ∀ sw ∈ res.2, sw.p₁ < w.st.totalItems ∧ sw.p₂ < w.st.totalItems)
    (hvirt : ∀ {α : Type u} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < w.st.virtLen side →
      res.1.virtAt (applySwaps res.2 arr) side idx = w.st.virtAt arr side idx) :
    UnpermStepPost.{u} w (⟨res.1, ph', vp', 0⟩, res.2) :=
  ⟨hv', hps, hvl, hti, hlen, hsw, fun arr side idx hidx => by
    simpa only [virtAt, PagePairState.virtAt, toPhys_of_cleanOff_zero,
      toPhys_of_not_cleanSwap w hnot] using hvirt arr side idx hidx⟩

private theorem unpermStep_noop_spec.{u} {w : PageUnpermState} {ph' vp' : ℕ}
    (hnot : ¬(w.cleanPhase = 2 ∧ 0 < w.cleanOff))
    (hv' : (⟨w.st, ph', vp', 0⟩ : PageUnpermState).Valid) :
    UnpermStepPost.{u} w (⟨w.st, ph', vp', 0⟩, []) :=
  unpermStep_lift_spec (res := (w.st, [])) hnot hv' rfl rfl rfl (Nat.zero_le 1) (by simp)
    (fun _ _ _ _ => rfl)

private theorem unpermStep_phase2_swap_spec.{u} {w : PageUnpermState}
    (hv : w.Valid) (hp2 : w.cleanPhase = 2) (hj : w.st.job = .idle)
    (hvp_lt : w.cleanVp < w.st.fullPages true) (hoff_lt : w.cleanOff < w.st.pageSize)
    (hP_ne : w.st.pageOf true w.cleanVp ≠ w.cleanVp) :
    UnpermStepPost.{u} w
      (⟨w.st, 2, w.cleanVp, w.cleanOff + 1⟩,
        [⟨w.st.pageOf true w.cleanVp * w.st.pageSize + w.cleanOff,
          w.cleanVp * w.st.pageSize + w.cleanOff⟩]) := by
  obtain ⟨hf0, ht0⟩ := hv.src_empty (by omega)
  obtain ⟨hsw, hvirt⟩ := w.st.pageSwapSlot_virtAt w.effCleanPage
    (⟨w.st, 2, w.cleanVp, w.cleanOff + 1⟩ : PageUnpermState).effCleanPage
    (hv.wb.valid.page_lt true w.cleanVp hvp_lt) (hv.totalPages_eq_true (by omega) ▸ hvp_lt) hoff_lt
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
  have hv' : (⟨w.st, 2, w.cleanVp, w.cleanOff + 1⟩ : PageUnpermState).Valid :=
    ⟨hv.wb, show 2 ≤ 4 by decide, fun h => absurd rfl h, fun _ => ⟨hf0, ht0⟩, fun _ => hj,
      fun _ v hv' => hv.prefix_fixed_le2 (by omega) (by omega) (by simpa using hv'),
      fun _ _ => hvp_lt.le, fun _ _ => ⟨hvp_lt, hoff_lt, hP_ne⟩, nofun, nofun⟩
  refine ⟨hv', rfl, rfl, rfl, le_rfl, fun sw hm => (List.mem_singleton.mp hm) ▸ hsw,
    fun arr side idx _ => by
      simpa only [applySwaps_cons, applySwaps_nil, virtAt, toPhys] using hvirt arr side idx⟩

/-- Single `unpermStep` preserves `Valid`, emits `≤ 1` swap strictly inside `[0, u.st.totalItems)`,
preserves `virtAt` on both sides, and acts as the no-op `(u, [])` when
`u.cleanPhase = 0 ∨ u.cleanPhase = 4`. -/
theorem unpermStep_spec {u : PageUnpermState} (hv : u.Valid) :
    let res := u.unpermStep
    let u' := res.1
    let sws := res.2
    u'.Valid ∧
    u'.st.pageSize = u.st.pageSize ∧
    u'.st.virtLen = u.st.virtLen ∧
    u'.st.totalItems = u.st.totalItems ∧
    sws.length ≤ 1 ∧
    (∀ sw ∈ sws, sw.p₁ < u.st.totalItems ∧ sw.p₂ < u.st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < u.st.virtLen side →
      u'.virtAt (applySwaps sws arr) side idx = u.virtAt arr side idx) ∧
    (u.cleanPhase = 0 ∨ u.cleanPhase = 4 → u' = u ∧ sws = []) := by
  have hle4 := hv.phase_le
  by_cases h04 : u.cleanPhase = 0 ∨ u.cleanPhase = 4
  · rcases h04 with hp | hp <;> simp [unpermStep, hp, hv]
  · suffices hpost : UnpermStepPost u u.unpermStep by
      obtain ⟨a, b, c, d, e, f, g⟩ := hpost
      exact ⟨a, b, c, d, e, f, g, fun h => absurd h h04⟩
    obtain ⟨hf0, ht0⟩ := hv.src_empty (by omega)
    have hpf : u.cleanPhase ≤ 2 → ∀ v < u.cleanVp, u.st.pageOf true v = v :=
      fun h _ => hv.prefix_fixed_le2 (by omega) h
    unfold unpermStep
    dsimp only
    match hp : u.cleanPhase with
    | 1 =>
      rw [ite_eq_left rfl]
      split_ifs with hj
      · exact unpermStep_noop_spec (by omega) (Valid.mk_phase12 hv.wb (Or.inr ⟨rfl, hj⟩)
          hf0 ht0 (min_le_right _ _) fun v hv' =>
            hpf (by omega) v (lt_of_lt_of_le hv' (min_le_left _ _)))
      · obtain ⟨hwb', hps', hvl', hti', hlen', hsw', hvirt'⟩ := PagePairState.tick_driftInv hv.wb
        obtain ⟨hf0', ht0', hpref'⟩ := PagePairState.tick_prefix_fixed hv.wb.valid hv.wb.jobValid
          hf0 ht0 (fun v hv' => hpf (by omega) v (lt_of_lt_of_le hv' (min_le_left _ _)))
        exact unpermStep_lift_spec (by omega)
          (Valid.mk_phase12 hwb' (Or.inl rfl) hf0' ht0' (min_le_right _ _) hpref')
          hps' hvl' hti' hlen' hsw' hvirt'
    | 2 =>
      have hj : u.st.job = .idle := hv.job_idle (by omega)
      rw [ite_eq_right (by decide), ite_eq_left rfl]
      split
      next hoff0 =>
        split_ifs with hdone hP_eq
        · exact unpermStep_noop_spec (by omega) (Valid.mk_phase3 hv.wb hf0 ht0
            (fun v hv' => hpf (by omega) v (lt_of_lt_of_le hv' hdone))
            hj (Nat.zero_le _) (fun _ ht => absurd ht (Nat.not_lt_zero _)))
        · exact unpermStep_noop_spec (by omega) (Valid.mk_phase12 hv.wb (Or.inr ⟨rfl, hj⟩)
            hf0 ht0 (Nat.lt_of_not_ge hdone) fun v hv' =>
              (Nat.lt_succ_iff.mp hv').eq_or_lt.elim (· ▸ hP_eq) (hpf (by omega) v))
        · simpa only [UnpermStepPost, hoff0, Nat.add_zero, Nat.zero_add] using
            unpermStep_phase2_swap_spec hv hp hj (Nat.lt_of_not_ge hdone)
              (hoff0.symm ▸ hv.wb.valid.pageSize_pos) hP_eq
      next hoff0 =>
        obtain ⟨hvp_lt, hoff_le, hP_ne⟩ := hv.phase2_pos hp (Nat.pos_of_ne_zero hoff0)
        split
        next hoff_lt => exact unpermStep_phase2_swap_spec hv hp hj hvp_lt hoff_lt hP_ne
        next hoff_lt =>
          obtain ⟨hv_c, htp_c⟩ := hv.phase2_commit hp (by omega)
          obtain ⟨hps, _, _, _, hvl, hti⟩ :=
            (u.st.swapPhysPages (u.st.pageOf true u.cleanVp) u.cleanVp).maybeStartJob_meta
          exact ⟨hv_c, hps, hvl, hti, Nat.zero_le 1, by simp, fun arr side idx _ => by
            rw [applySwaps_nil, virtAt, virtAt, htp_c]⟩
    | 3 =>
      have hj0 : u.st.job = .idle := hv.job_idle (by omega)
      obtain ⟨_, htail_id⟩ := hv.phase3_tail hp
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      split_ifs with hdone_t
      · exact unpermStep_noop_spec (by omega) (hv.phase3_done hp hdone_t)
      · have hvp_lt_tc : u.cleanVp < u.st.tailCount true := Nat.lt_of_not_ge hdone_t
        have hti := hv.totalPages_eq_true (by omega) ▸ u.st.totalItems_eq
        obtain ⟨hv1, hps1, hfp1, htc1, _, hpo1, _, _, hj1, hsw_len, hsw_lt', htp_f, hvirt_sw⟩ :=
          PagePairState.swapTailSlots_spec (p₁ := u.st.tailPhys true u.cleanVp)
            (p₂ := u.st.fullPages true * u.st.pageSize + u.cleanVp) hv.wb.valid
            (denseOfCirc_ge _ _ _) (hv.wb.valid.tail_lt true u.cleanVp hvp_lt_tc)
            (hv.totalPages_eq_true (by omega) ▸ Nat.le_add_right _ _) (by omega)
        have hj1' := hj1.trans hj0
        have hwb1 : (u.st.swapTailSlots (u.st.tailPhys true u.cleanVp)
            (u.st.fullPages true * u.st.pageSize + u.cleanVp)).1.WellBalanced := by
          refine ⟨hv1, ?_, ?_, Nat.zero_le _, ?_, ?_⟩
          · rw [hps1]
            exact hv.wb.pageSize_ge
          · unfold PagePairState.JobValid
            rw [hj1']
            trivial
          · rw [ite_eq_left hj1']
            unfold PagePairState.phi
            rw [hps1, hfp1, htc1]
            simpa [PagePairState.phi, hj0] using hv.wb.pot_bound
          · unfold PagePairState.ActiveSideBound
            rw [hj1']
            trivial
        exact unpermStep_lift_spec (by omega) (Valid.mk_phase3 hwb1 (hfp1.symm ▸ hf0)
            ((congrFun htc1 false).trans ht0)
            (fun v hv' => hpo1 ▸ hv.prefix_fixed_ge3 (by omega) (hfp1 ▸ hv')) hj1'
            (htc1.symm ▸ by omega) (fun t ht => by
              rw [hfp1, hps1]
              exact prefix_succ_of_swap (fun t' ht' => htp_f true t' (by omega)) htail_id
                (fun t' ht' h => ht'.ne (hv.wb.valid.tailPhys_inj (by omega) hvp_lt_tc h).2)
                (fun _ ht' => (Nat.add_lt_add_left ht' _).ne) t ht))
          hps1 (funext fun _ => by simp only [PagePairState.virtLen, hfp1, hps1, htc1])
          (by simp only [PagePairState.totalItems, PagePairState.virtLen, hfp1, hps1, htc1])
          hsw_len hsw_lt' hvirt_sw
    | 0 | _ + 4 => omega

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
theorem unpermRank_lt_of_unpermStep {u : PageUnpermState}
    (hv : u.Valid) (hpos : 0 < u.cleanPhase) (hlt4 : u.cleanPhase < 4) :
    unpermRank u.unpermStep.1 + 1 ≤ unpermRank u := by
  have hB32 := hv.wb.pageSize_ge
  dsimp only [unpermStep]
  match hp : u.cleanPhase with
  | 1 =>
    have hvp_le := hv.phase12_vp (by omega) (by omega)
    have hoff0 := hv.cleanOff_zero (by omega)
    rw [ite_eq_left rfl]
    split_ifs with hj
    · simp only [unpermRank, hp, hoff0, Nat.min_eq_left hvp_le,
        Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte]
      omega
    · obtain ⟨hps', hcases⟩ :=
        PagePairState.tick_job_progress hv.wb.jobValid hv.wb.side_bound (by omega) hj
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
      have hvp_le := hv.phase12_vp (by omega) (by omega)
      split_ifs with hdone_p hP_eq
      · have htc_lt := hv.wb.valid.tailCount_lt true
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
      obtain ⟨hvp_lt, hoff_le, _⟩ := hv.phase2_pos hp (Nat.pos_of_ne_zero hoff0)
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

/-- Running `k` unpermutation steps via `iterSwaps` from an active (`0 < u.cleanPhase`) `Valid`
state preserves `0 < u'.cleanPhase` and lowers `unpermRank` to at most `u.unpermRank - k`. Once
`u.unpermRank ≤ k`, the unpermuter reaches `cleanPhase = 4` with exact identity layout
`u'.toPhys true idx = idx` for all `idx < u.st.virtLen true`. -/
theorem runUnpermSteps_rank_le (k : ℕ) {u : PageUnpermState}
    (hv : u.Valid) (hpos : 0 < u.cleanPhase) :
    let u' := (iterSwaps unpermStep k u).1
    0 < u'.cleanPhase ∧
    u'.unpermRank ≤ u.unpermRank - k ∧
    (u.unpermRank ≤ k → u'.cleanPhase = 4 ∧
      ∀ idx < u.st.virtLen true, u'.toPhys true idx = idx) := by
  have hcore : ∀ (m : ℕ) {w : PageUnpermState}, w.Valid → 0 < w.cleanPhase →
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
  obtain ⟨hpos', hrk'⟩ := hcore k hv hpos
  refine ⟨hpos', hrk', fun hle => ?_⟩
  obtain ⟨hv', _, hvl', _, _, _, _⟩ := iterSwaps_spec.{0} unpermStep
    (fun w (_ : Unit) => w.Valid) id
    (fun w => w.st.pageSize) (fun w => w.st.virtLen) (fun w => w.st.totalItems)
    (fun w arr side idx => w.virtAt arr side idx)
    (fun h =>
      let ⟨a, b, c, d, e, f, g, _⟩ := unpermStep_spec h
      ⟨a, b, c, d, e, f, g⟩) k (i := ()) hv
  have h4 : (iterSwaps unpermStep k u).1.cleanPhase = 4 := by
    by_contra hne4
    have hlt4 : (iterSwaps unpermStep k u).1.cleanPhase < 4 := by
      have := hv'.phase_le
      omega
    have hdec := unpermRank_lt_of_unpermStep hv' hpos' hlt4
    omega
  refine ⟨h4, fun idx hidx => hv'.phase4_id h4 idx ?_⟩
  rw [hvl']
  exact hidx

end PageUnpermState

end Cslib.DataStructure.WordRAM.Resizable

end
