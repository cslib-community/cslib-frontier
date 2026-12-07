/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Loop
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Layout
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# Bit-Packed Word-RAM `Memory.Prog` Subroutines and Realizations for `k`-Kick Tree Slots

This module implements bit-packed Word-RAM `Memory.Prog` slot subroutines over the parameterized
`Layout.lean` arrays (`Quotients`, `Values`, `Occupancy`, `Elevated`, `SlotMeta`), certifies each
subroutine with a uniform width-free `Realizes .exact` (`¬ReadsWidth`) certificate via `realize`,
and proves exact pure array-level specifications:

1. **Zeroed Table Allocation (`allocKickTableGenProg`, `allocKickTableProg`)**: allocates
   `totalSpace p` zeroed words at the memory frontier, frames memory outside `[base, base +
   totalSpace p)`, zeroes `[base, base + totalSpace p)`, and establishes `quotAt = 0`, `valAt = 0`,
   `occAt = 0`, `elevAt = 0`, and `metaAt = 0` (`allocKickTableProg_spec`).
2. **Bit-Packed Slot Query (`querySlotGenProg`, `querySlotProg`)**: inspects 1-bit `Occupancy`
   before comparing `Quotients[slot]` against target quotient `q`, returning `Option ℕ` (`some val`
   on a hit, `none` on an empty or mismatched slot so stored value `0` and `none` stay distinct;
   `querySlotProg_spec`).
3. **Bit-Packed Sparse `SlotMeta` Accessors (`readMetaGenProg`, `readMetaProg`, `writeMetaGenProg`,
   `writeMetaProg`)**: bit-packed `metaBits p`-wide reads and writes into `SlotMeta[idx]` (`idx <
   metaLen p`) for sparse auxiliary bin/router/cubby metadata (`readMetaProg_spec`,
   `writeMetaProg_spec`).
4. **Bounded Bit-Packed Kick Displacement Loop (`kickStepGenProg`, `kickLoopIterGenProg`,
   `kickLoopProg`)**: steps along a caller-supplied switching-path buffer `[pathBase, pathBase +
   p.kickLimit)` using `Realization.iterate` (`p.kickLimit = k + 1` per Section 3.1 / Theorem 2),
   checking vacancy via 1-bit `Occupancy` (so zero quotients are preserved) and displacing
   `(quot, val, elevated)` atomically using the local formalization adaptation's 1-bit per-slot
   `Elevated` indicator (`elevated < 2 ^ 1`, preserving priority-depth status under kicks without
   multi-bit tag truncation; `kickStepProg_vacant_spec`, `kickStepProg_displace_spec`,
   `kickStepProg_inactive_spec`, `kickLoopProg_spec`, `validHistory_kickStepProg`,
   `validHistory_kickLoopProg`).
5. **Bit-Packed Slot Vacating & Unindexed Tail-Cubby Compaction (`clearSlotGenProg`,
   `clearSlotProg`, `popUnindexedSlotGenProg`, `popUnindexedSlotProg`)**: for Section 5.2 deletion,
   `clearSlotProg` vacates a deleted slot in a hashed kick-tree without overwriting hashed bins in
   place (`clearSlotProg_spec`), while `popUnindexedSlotProg` is a local formalization adaptation
   that pops and swap-compacts an item from an unindexed `[0, len)` tail-cubby slot array
   (`Facility.TailCubby`, reusing `clearSlotGenProg` to clear `lastSlot` and handling both
   `slot ≠ lastSlot` and `slot = lastSlot`) and returns its `((quot, val), elevated)` payload for
   subsequent `kickLoopProg` re-insertion (`popUnindexedSlotProg_spec`).

## Source attribution and formalization adaptations

* **Primary source** — [BenderFarachColtonKuszmaulKuszmaulLiu2022] (`arXiv:2111.00602v2`):
  - Section 3.1 (printed pp. 8–12 / PDF pp. 9–13) and Theorem 2 (printed p. 12 / PDF p. 13):
    `k`-kick tree priority displacement chains of length at most `k + 1` and kick-depth invariance.
  - Section 5.1–5.2 (printed pp. 27–32 / PDF pp. 28–33): occupancy/free-slot bitmaps, sparse
    `SlotMeta` (`O(n_max log^(k + 1) n_max)` bits), and full-cubby deletion refilled by popping an
    item from a tail cubby.
  - Section 5.3 and Theorem 21 (printed pp. 33–35 / PDF pp. 34–36): bit-packed quotiented slot
    payloads (`quotAt`, `valAt`, `querySlotGenProg`).
* **Local formalization adaptations**:
  - Dedicated 1-bit per-slot `Elevated` (`depth ≥ 1`) bitmap (`elevAt`, `KickStepState.elevated`)
    carried across displacements to track elevated priority status per primary slot alongside
    sparse `SlotMeta`.
  - Unindexed `[0, len)` swap-compacted tail-cubby array (`popUnindexedSlotGenProg`,
    `popUnindexedSlotProg`), pairing `Facility.TailCubby` with `clearSlotProg` and `kickLoopProg`
    re-insertion.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.KickRuntimeParams`, `mkKickRuntimeParams`,
  `KickEnv`, `KickEnvGen`: 12-word runtime layout parameter record and safety envelope.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.allocKickTableGenProg`, `allocKickTableProg`:
  zeroed `totalSpace` block allocation.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.KickQueryInput`, `querySlotGenProg`,
  `querySlotProg`: bit-packed slot lookup returning `Option ℕ`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.KickMetaReadInput`, `readMetaGenProg`,
  `readMetaProg`, `KickMetaWriteInput`, `writeMetaGenProg`, `writeMetaProg`: bit-packed sparse
  `SlotMeta` accessors.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.KickStepEnv`, `KickStepState`,
  `kickStepGenProg`, `kickStepProg`, `kickLoopIterGenProg`, `kickLoopProg`: bounded bit-packed
  switching-path displacement step and `p.kickLimit`-bounded `iterate` loop.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.KickClearInput`, `clearSlotGenProg`,
  `clearSlotProg`, `KickPopInput`, `popUnindexedSlotGenProg`, `popUnindexedSlotProg`: bit-packed
  hashed-slot clear and unindexed tail-cubby pop/compaction subroutines.

## Main results

* `fits_one_of_env`, `slot_lt_occLen`, `readPacked_quot_safe`, `readPacked_val_safe`,
  `readPacked_occ_safe`, `array_ends_le_frontier`: shared `KickEnvGen` / frontier safety helpers
  for bit-packed slot subroutines.
* `allocKickTableProg_spec`, `validHistory_allocKickTableProg`,
  `memoryCost_allocKickTableProg`, `realizes_allocKickTableGen`: zero-initialized array and frame
  specification, admissibility, memory charge, and `Realizes .exact` certificate for
  `allocKickTableGenProg`.
* `querySlotProg_spec`, `validHistory_querySlotProg`,
  `memoryCost_querySlotProg_le`, `one_le_memoryCost_querySlotGenProg`, `realizes_querySlotGen`:
  `Option ℕ` lookup specification, admissibility, memory-charge bounds, and `Realizes .exact`
  certificate for `querySlotGenProg`.
* `readMetaProg_spec`, `validHistory_readMetaProg`, `memoryCost_readMetaProg`,
  `realizes_readMetaGen`, `writeMetaProg_spec`, `validHistory_writeMetaProg`,
  `memoryCost_writeMetaProg`, `realizes_writeMetaGen`: `SlotMeta` accessor specifications,
  admissibility, memory charges, and `Realizes .exact` certificates.
* `kickStepProg_inactive_spec`, `kickStepProg_vacant_spec`, `kickStepProg_displace_spec`,
  `validHistory_kickStepProg`, `memoryCost_kickStepProg_le`, `kickLoopProg_spec`,
  `validHistory_kickLoopProg`, `memoryCost_kickLoopProg_le`, `realizes_kickStepGen`,
  `realizes_kickLoopGen`: pure array-update and parametric bounded-loop
  (`Memory.FramedTriple.iterate`) specifications, admissibility, memory-charge bounds, and
  `Realizes .exact` certificates for `kickStepGenProg` and `kickLoopIterGenProg`.
* `clearSlotProg_spec`, `validHistory_clearSlotProg`, `memoryCost_clearSlotProg`,
  `realizes_clearSlotGen`, `popUnindexedSlotProg_spec`, `validHistory_popUnindexedSlotProg`,
  `memoryCost_popUnindexedSlotProg`, `realizes_popUnindexedSlotGen`: pure array-update
  specifications, admissibility, memory charges, and `Realizes .exact` certificates for
  `clearSlotGenProg` and `popUnindexedSlotGenProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ### 1. Runtime layout parameter record and safety envelope -/

/-- 12-word precomputed runtime parameter record for bit-packed kick-tree `Memory.Prog` methods. -/
structure KickRuntimeParams where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Primary slot capacity `nMax`. -/
  nMax : ℕ
  /-- Word offset `offQuot p`. -/
  offQuot : ℕ
  /-- Quotient bit width `quotBits p`. -/
  quotBits : ℕ
  /-- Word offset `offVal p`. -/
  offVal : ℕ
  /-- Value bit width `valBits p.V`. -/
  valBits : ℕ
  /-- Word offset `offOcc p`. -/
  offOcc : ℕ
  /-- Word offset `offElev p`. -/
  offElev : ℕ
  /-- Word offset `offMeta p`. -/
  offMeta : ℕ
  /-- Metadata bit width `metaBits p`. -/
  metaBits : ℕ
  /-- Metadata entry count `metaLen p`. -/
  metaLen : ℕ
  /-- Total word footprint `totalSpace p`. -/
  totalSpace : ℕ
deriving Repr, DecidableEq

/-- Faithful 12-word encoding of `KickRuntimeParams`. -/
word_enc_structure encKickRuntimeParams : KickRuntimeParams where
  w : wordWords, nMax : wordWords, offQuot : wordWords, quotBits : wordWords,
  offVal : wordWords, valBits : wordWords, offOcc : wordWords, offElev : wordWords,
  offMeta : wordWords, metaBits : wordWords, metaLen : wordWords, totalSpace : wordWords

instance : WordEncoding KickRuntimeParams := ⟨12, encKickRuntimeParams⟩

/-- Populate `KickRuntimeParams` from a layout configuration `p : KickTreeParams`. -/
@[expose] def mkKickRuntimeParams (p : KickTreeParams) : KickRuntimeParams where
  w := p.w
  nMax := p.nMax
  offQuot := offQuot p
  quotBits := quotBits p
  offVal := offVal p
  valBits := valBits p.V
  offOcc := offOcc p
  offElev := offElev p
  offMeta := offMeta p
  metaBits := metaBits p
  metaLen := metaLen p
  totalSpace := totalSpace p

/-- Word-width, bit-width, and address-fit invariant for `p` at `base`. -/
@[expose] def KickEnv (p : KickTreeParams) (w' base : ℕ) : Prop :=
  w' = p.w ∧
    0 < p.w ∧
    quotBits p ≤ p.w ∧
    valBits p.V ≤ p.w ∧
    metaBits p ≤ p.w ∧
    Fits p.w (base + totalSpace p)

/-- Parameter-free runtime envelope pairing `rp : KickRuntimeParams` with `KickTreeParams`. -/
@[expose] def KickEnvGen (w' : ℕ) (rp : KickRuntimeParams) (base : ℕ) : Prop :=
  ∃ p : KickTreeParams, rp = mkKickRuntimeParams p ∧ KickEnv p w' base

/-- Every encoded word of `mkKickRuntimeParams p` fits in `w` bits under `KickEnv p w base`,
`Fits w p.nMax`, and `Fits w (metaLen p)`. -/
theorem fits_encode_mkKickRuntimeParams {w base : ℕ} (p : KickTreeParams)
    (henv : KickEnv p w base) (hn : Fits w p.nMax) (hm : Fits w (metaLen p)) :
    ∀ i, Fits w (WordEncoding.encode (mkKickRuntimeParams p) i) := by
  obtain ⟨rfl, _, hq, hv, hmb, hfit⟩ := henv
  have hw_fit : Fits p.w p.w := Nat.lt_two_pow_self
  have hQ := quot_end_le_totalSpace p
  have hV := val_end_le_totalSpace p
  have hO := occ_end_le_totalSpace p
  have hE := elev_end_le_totalSpace p
  have hM := meta_end_le_totalSpace p
  refine encKickRuntimeParams_fits (a := mkKickRuntimeParams p)
    hw_fit hn ?_ (hw_fit.of_le hq) ?_ (hw_fit.of_le hv) ?_ ?_ ?_ (hw_fit.of_le hmb) hm ?_
  all_goals exact hfit.of_le (by dsimp only [mkKickRuntimeParams]; omega)

private theorem fits_one_of_pos {w : ℕ} (hw : 0 < w) : Fits w 1 :=
  Nat.one_lt_two_pow (by omega)

/-- Under `KickEnvGen w' rp base`, the scalar `1` fits in `w'` bits. -/
theorem fits_one_of_env {w' base : ℕ} {rp : KickRuntimeParams}
    (henv : KickEnvGen w' rp base) : Fits w' 1 := by
  obtain ⟨_, _, rfl, hw, _⟩ := henv
  exact fits_one_of_pos hw

/-- Every primary slot `< p.nMax` lies within `occLen p = 4 * p.nMax`. -/
theorem slot_lt_occLen {p : KickTreeParams} {slot : ℕ} (hs : slot < p.nMax) :
    slot < occLen p := by wram_omega

/-- Safety precondition for bit-packed `Quotients` access at `slot < rp.nMax` under `KickEnvGen`. -/
theorem readPacked_quot_safe {w' base slot : ℕ} {rp : KickRuntimeParams}
    (henv : KickEnvGen w' rp base) (hslot : slot < rp.nMax) :
    ∃ N, w' = rp.w ∧ 0 < w' ∧ rp.quotBits ≤ w' ∧ slot < N ∧
      Fits w' (base + rp.offQuot + packedWords N rp.quotBits w') := by
  obtain ⟨p, rfl, rfl, hw, hq, _, _, hfit⟩ := henv
  refine ⟨p.nMax, rfl, hw, hq, hslot, hfit.of_le ?_⟩
  have := quot_end_le_totalSpace p
  dsimp [mkKickRuntimeParams, quotWords] at this ⊢
  omega

/-- Safety precondition for bit-packed `Values` access at `slot < rp.nMax` under `KickEnvGen`. -/
theorem readPacked_val_safe {w' base slot : ℕ} {rp : KickRuntimeParams}
    (henv : KickEnvGen w' rp base) (hslot : slot < rp.nMax) :
    ∃ N, w' = rp.w ∧ 0 < w' ∧ rp.valBits ≤ w' ∧ slot < N ∧
      Fits w' (base + rp.offVal + packedWords N rp.valBits w') := by
  obtain ⟨p, rfl, rfl, hw, _, hv, _, hfit⟩ := henv
  refine ⟨p.nMax, rfl, hw, hv, hslot, hfit.of_le ?_⟩
  have := val_end_le_totalSpace p
  dsimp [mkKickRuntimeParams, valWords] at this ⊢
  omega

/-- Safety precondition for bit-packed `Occupancy` access at `slot < rp.nMax` under
`KickEnvGen`. -/
theorem readPacked_occ_safe {w' base slot : ℕ} {rp : KickRuntimeParams}
    (henv : KickEnvGen w' rp base) (hslot : slot < rp.nMax) :
    ∃ N, w' = rp.w ∧ 0 < w' ∧ 1 ≤ w' ∧ slot < N ∧
      Fits w' (base + rp.offOcc + packedWords N 1 w') := by
  obtain ⟨p, rfl, rfl, hw, _, _, _, hfit⟩ := henv
  refine ⟨occLen p, rfl, hw, hw, slot_lt_occLen hslot, hfit.of_le ?_⟩
  have := occ_end_le_totalSpace p
  dsimp [mkKickRuntimeParams, occWords] at this ⊢
  omega

private theorem readPacked_elev_safe {w' base slot : ℕ} {rp : KickRuntimeParams}
    (henv : KickEnvGen w' rp base) (hslot : slot < rp.nMax) :
    ∃ N, w' = rp.w ∧ 0 < w' ∧ 1 ≤ w' ∧ slot < N ∧
      Fits w' (base + rp.offElev + packedWords N 1 w') := by
  obtain ⟨p, rfl, rfl, hw, _, _, _, hfit⟩ := henv
  refine ⟨p.nMax, rfl, hw, hw, hslot, hfit.of_le ?_⟩
  have := elev_end_le_totalSpace p
  dsimp [mkKickRuntimeParams, elevWords] at this ⊢
  omega

private theorem readPacked_meta_safe {w' base idx : ℕ} {rp : KickRuntimeParams}
    (henv : KickEnvGen w' rp base) (hidx : idx < rp.metaLen) :
    ∃ N, w' = rp.w ∧ 0 < w' ∧ rp.metaBits ≤ w' ∧ idx < N ∧
      Fits w' (base + rp.offMeta + packedWords N rp.metaBits w') := by
  obtain ⟨p, rfl, rfl, hw, _, _, hm, hfit⟩ := henv
  refine ⟨metaLen p, rfl, hw, hm, hidx, hfit.of_le ?_⟩
  have := meta_end_le_totalSpace p
  dsimp [mkKickRuntimeParams, metaWords] at this ⊢
  omega

private theorem not_in_quot_of_outside {p : KickTreeParams} {base a : ℕ}
    (ha : ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p)) :
    ¬(base + offQuot p ≤ a ∧ a < base + offQuot p + quotWords p) := by
  have hle := quot_end_le_totalSpace p
  wram_omega [hle]

private theorem not_in_val_of_outside {p : KickTreeParams} {base a : ℕ}
    (ha : ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p)) :
    ¬(base + offVal p ≤ a ∧ a < base + offVal p + valWords p) := by
  have hle := val_end_le_totalSpace p
  wram_omega [hle]

private theorem not_in_occ_of_outside {p : KickTreeParams} {base a : ℕ}
    (ha : ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p)) :
    ¬(base + offOcc p ≤ a ∧ a < base + offOcc p + occWords p) := by
  have hle := occ_end_le_totalSpace p
  wram_omega [hle]

private theorem not_in_elev_of_outside {p : KickTreeParams} {base a : ℕ}
    (ha : ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p)) :
    ¬(base + offElev p ≤ a ∧ a < base + offElev p + elevWords p) := by
  have hle := elev_end_le_totalSpace p
  wram_omega [hle]

private theorem not_in_meta_of_outside {p : KickTreeParams} {base a : ℕ}
    (ha : ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p)) :
    ¬(base + offMeta p ≤ a ∧ a < base + offMeta p + metaWords p) := by
  have hle := meta_end_le_totalSpace p
  wram_omega [hle]

/-! ### 2. Zeroed Table Allocation Subroutine -/

/-- Parameter-free `Memory.Prog` subroutine allocating `rp.totalSpace` zeroed words. -/
def allocKickTableGenProg (rp : KickRuntimeParams) : Memory.Prog ℕ :=
  Memory.alloc rp.totalSpace

/-- Allocate `totalSpace p` zeroed words for `p : KickTreeParams`. -/
abbrev allocKickTableProg (p : KickTreeParams) : Memory.Prog ℕ :=
  allocKickTableGenProg (mkKickRuntimeParams p)

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `allocKickTableGenProg`. -/
theorem realizes_allocKickTableGen :
    Realizes .exact allocKickTableGenProg
      (WordEncoding.encode (α := KickRuntimeParams))
      (WordEncoding.encode (α := ℕ))
      (fun _ _ _ => True)
      (fun _ _ => 0) := by
  unfold allocKickTableGenProg
  realize

/-- Admissible memory history for `allocKickTableProg` when `s.frontier + totalSpace p` fits in
`w` bits. -/
theorem validHistory_allocKickTableProg {w : ℕ} (p : KickTreeParams) {s : Memory.State}
    (hfit : Fits w (s.frontier + totalSpace p)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (allocKickTableProg p)) :=
  ⟨hfit, trivial⟩

/-- Exact memory charge of `allocKickTableProg` (`totalSpace p + 1`). -/
theorem memoryCost_allocKickTableProg (p : KickTreeParams) (s : Memory.State) :
    memoryCost (allocKickTableProg p) s = totalSpace p + 1 := by
  unfold allocKickTableProg allocKickTableGenProg
  exact Nat.add_zero _

/-- Allocating a kick-tree table returns `base = s.frontier`, advances the frontier by
`totalSpace p`, zeroes `[base, base + totalSpace p)`, frames memory outside `[base, base +
totalSpace p)`, and zero-initializes all five bit-packed arrays (`quotAt`, `valAt`, `occAt`,
`elevAt`, `metaAt`). -/
theorem allocKickTableProg_spec (p : KickTreeParams) (hw : 0 < p.w) (s : Memory.State) :
    let base := (Memory.spec 0).clientResult s (allocKickTableProg p)
    let s' := (Memory.spec 0).clientState s (allocKickTableProg p)
    base = s.frontier ∧
      s'.frontier = s.frontier + totalSpace p ∧
      (∀ a, base ≤ a ∧ a < base + totalSpace p → s'.mem a = 0) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + totalSpace p) → s'.mem a = s.mem a) ∧
      quotAt base p s'.mem = (fun _ => 0) ∧
      valAt base p s'.mem = (fun _ => 0) ∧
      occAt base p s'.mem = (fun _ => 0) ∧
      elevAt base p s'.mem = (fun _ => 0) ∧
      metaAt base p s'.mem = (fun _ => 0) := by
  have hzero : ∀ a, s.frontier + p.hSpace ≤ a → a < s.frontier + totalSpace p →
      clear s.mem s.frontier (totalSpace p) a = 0 := fun _ ha1 ha2 =>
    clear_of_owns ⟨Nat.le_of_add_right_le ha1, ha2⟩
  exact ⟨rfl, rfl, fun _ ha => clear_of_owns ha, fun _ ha => clear_of_not_owns ha,
    quotAt_zero_of_init p hw hzero, valAt_zero_of_init p hw hzero, occAt_zero_of_init p hw hzero,
    elevAt_zero_of_init p hw hzero, metaAt_zero_of_init p hw hzero⟩

/-! ### 3. Bit-Packed Slot Query Subroutine (`Option ℕ`) -/

/-- Input record for `querySlotGenProg`. -/
structure KickQueryInput where
  /-- Runtime layout parameters. -/
  rp : KickRuntimeParams
  /-- Base word address of the kick-tree table. -/
  base : ℕ
  /-- Primary slot index `slot < rp.nMax`. -/
  slot : ℕ
  /-- Target quotient `q`. -/
  q : ℕ

/-- Faithful 15-word encoding of `KickQueryInput`. -/
word_enc_structure encKickQueryInput : KickQueryInput where
  rp : encKickRuntimeParams, base : wordWords, slot : wordWords, q : wordWords

instance : WordEncoding KickQueryInput := ⟨15, encKickQueryInput⟩

/-- Parameter-free bit-packed slot lookup returning `Option ℕ`. Checks `Occupancy[slot]` first so
that an empty slot (`none`) and a stored value `0` (`some 0`, even at quotient `0`) are distinct. -/
def querySlotGenProg (d : KickQueryInput) : Memory.Prog (Option ℕ) := do
  let occ ← readPackedGenProg (((d.base, d.rp.offOcc), (1, d.rp.w)), d.slot)
  if occ = 0 then
    pure none
  else do
    let sq ← readPackedGenProg (((d.base, d.rp.offQuot), (d.rp.quotBits, d.rp.w)), d.slot)
    if sq = d.q then do
      let v ← readPackedGenProg (((d.base, d.rp.offVal), (d.rp.valBits, d.rp.w)), d.slot)
      pure (some v)
    else
      pure none

/-- Bit-packed slot lookup for `p : KickTreeParams` at `base`. -/
abbrev querySlotProg (p : KickTreeParams) (base slot q : ℕ) : Memory.Prog (Option ℕ) :=
  querySlotGenProg ⟨mkKickRuntimeParams p, base, slot, q⟩

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `querySlotGenProg`. -/
theorem realizes_querySlotGen :
    Realizes .exact querySlotGenProg
      (WordEncoding.encode (α := KickQueryInput))
      (WordEncoding.encode (α := Option ℕ))
      (fun w d _ => KickEnvGen w d.rp d.base ∧ d.slot < d.rp.nMax)
      (fun _ _ => 0) := by
  unfold querySlotGenProg
  realize [realizes_readPackedGen]
  · exact fits_one_of_env h.1
  · exact readPacked_occ_safe h.1 h.2
  · exact readPacked_quot_safe h.1 h.2
  · exact readPacked_val_safe h.1 h.2
  · exact fits_one_of_env h.1

/-- Allocation of `[base, base + totalSpace p)` implies each of the four primary bit-packed
arrays (`Quotients`, `Values`, `Elevated`, `Occupancy`) ends at or below `frontier`. -/
theorem array_ends_le_frontier {base frontier : ℕ} (p : KickTreeParams)
    (ha : base + totalSpace p ≤ frontier) :
    base + offQuot p + packedWords p.nMax (quotBits p) p.w ≤ frontier ∧
      base + offVal p + packedWords p.nMax (valBits p.V) p.w ≤ frontier ∧
      base + offElev p + packedWords p.nMax 1 p.w ≤ frontier ∧
      base + offOcc p + packedWords (occLen p) 1 p.w ≤ frontier := by
  have hq := quot_end_le_totalSpace p
  have hv := val_end_le_totalSpace p
  have he := elev_end_le_totalSpace p
  have ho := occ_end_le_totalSpace p
  dsimp only [quotWords, valWords, elevWords, occWords] at hq hv he ho
  omega

private theorem slotRegions_subset (p : KickTreeParams) (base : ℕ) :
    Set.Ico (base + offQuot p) (base + offQuot p + packedWords p.nMax (quotBits p) p.w) ⊆
      Set.Ico (base + p.hSpace) (base + totalSpace p) ∧
    Set.Ico (base + offVal p) (base + offVal p + packedWords p.nMax (valBits p.V) p.w) ⊆
      Set.Ico (base + p.hSpace) (base + totalSpace p) ∧
    Set.Ico (base + offElev p) (base + offElev p + packedWords p.nMax 1 p.w) ⊆
      Set.Ico (base + p.hSpace) (base + totalSpace p) ∧
    Set.Ico (base + offOcc p) (base + offOcc p + packedWords (occLen p) 1 p.w) ⊆
      Set.Ico (base + p.hSpace) (base + totalSpace p) := by
  have hq := quot_end_le_totalSpace p
  have hv := val_end_le_totalSpace p
  have he := elev_end_le_totalSpace p
  have ho := occ_end_le_totalSpace p
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a ha <;> simp only [Set.mem_Ico] at ha ⊢ <;>
    wram_omega [hq, hv, he, ho]

/-- Admissible memory history for `querySlotProg` when `[base, base + totalSpace p)` lies below
`s.frontier`. -/
theorem validHistory_querySlotProg {w base slot q : ℕ} (p : KickTreeParams)
    (hw_eq : w = p.w) (hw : 0 < p.w) (hslot : slot < p.nMax) {s : Memory.State}
    (ha : base + totalSpace p ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (querySlotProg p base slot q)) := by
  subst hw_eq
  refine (?_ : Memory.FramedTriple p.w s (querySlotProg p base slot q) 6 ∅
    fun _ _ => True).validHistory
  obtain ⟨hQ, hV, _, hO⟩ := array_ends_le_frontier p ha
  have ho := framedTriple_readPackedGen (s := s) hw (slot_lt_occLen hslot) hO
  have hq := framedTriple_readPackedGen (s := s) hw hslot hQ
  have hv := framedTriple_readPackedGen (s := s) hw hslot hV
  unfold querySlotProg querySlotGenProg
  dsimp only [mkKickRuntimeParams]
  framed_triple

/-- `querySlotProg` issues at most three bit-packed reads (`memoryCost ≤ 6`). -/
theorem memoryCost_querySlotProg_le (p : KickTreeParams) (base slot q : ℕ) (s : Memory.State) :
    memoryCost (querySlotProg p base slot q) s ≤ 6 := by
  simp only [querySlotProg, querySlotGenProg, readPackedGenProg, memoryCost_bind', memoryCost_ite,
    memoryCost_readPackedProg, memoryCost_pure]
  split_ifs <;> decide

/-- `querySlotGenProg` always issues at least one memory read (`Occupancy[slot]`). -/
theorem one_le_memoryCost_querySlotGenProg (d : KickQueryInput) (s : Memory.State) :
    1 ≤ memoryCost (querySlotGenProg d) s := by
  unfold querySlotGenProg readPackedGenProg
  rw [memoryCost_bind', memoryCost_readPackedProg]
  omega

/-- Pure array-level specification for `querySlotProg`: preserves memory state and returns
`some (valAt base p s.mem slot)` iff `occAt base p s.mem slot ≠ 0` and
`quotAt base p s.mem slot = q`. -/
theorem querySlotProg_spec (p : KickTreeParams) {base slot q : ℕ} (hslot : slot < p.nMax)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (querySlotProg p base slot q) = s ∧
      (Memory.spec 0).clientResult s (querySlotProg p base slot q) =
        if occAt base p s.mem slot = 0 then none
        else if quotAt base p s.mem slot = q then some (valAt base p s.mem slot)
        else none := by
  have hocc_lt : slot < occLen p := slot_lt_occLen hslot
  unfold querySlotProg querySlotGenProg readPackedGenProg
  dsimp only [mkKickRuntimeParams]
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
    clientState_readPackedProg, clientResult_readPackedProg,
    show readPacked (base + offOcc p) 1 p.w s.mem slot = occAt base p s.mem slot by
      simp [occAt, hocc_lt]]
  by_cases ho : occAt base p s.mem slot = 0
  · simp only [ho, ↓reduceIte]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right ho, ite_eq_right ho, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientResult_bind, clientState_readPackedProg,
      clientResult_readPackedProg,
      show readPacked (base + offQuot p) (quotBits p) p.w s.mem slot = quotAt base p s.mem slot by
        simp [quotAt, hslot]]
    by_cases hqe : quotAt base p s.mem slot = q
    · rw [ite_eq_left hqe, ite_eq_left hqe, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientResult_bind, clientState_readPackedProg,
        clientResult_readPackedProg]
      exact ⟨rfl, by simp only [valAt, hslot, ↓reduceIte]; rfl⟩
    · simp only [hqe, ↓reduceIte]
      exact ⟨rfl, rfl⟩

/-! ### 4. Bit-Packed Sparse `SlotMeta` Accessors -/

/-- Input record for `readMetaGenProg`. -/
structure KickMetaReadInput where
  /-- Runtime layout parameters. -/
  rp : KickRuntimeParams
  /-- Base word address of the kick-tree table. -/
  base : ℕ
  /-- Metadata index `idx < rp.metaLen`. -/
  idx : ℕ

/-- Faithful 14-word encoding of `KickMetaReadInput`. -/
word_enc_structure encKickMetaReadInput : KickMetaReadInput where
  rp : encKickRuntimeParams, base : wordWords, idx : wordWords

instance : WordEncoding KickMetaReadInput := ⟨14, encKickMetaReadInput⟩

/-- Parameter-free bit-packed read from `SlotMeta[d.idx]`. -/
def readMetaGenProg (d : KickMetaReadInput) : Memory.Prog ℕ :=
  readPackedGenProg (((d.base, d.rp.offMeta), (d.rp.metaBits, d.rp.w)), d.idx)

/-- Typed wrapper reading `SlotMeta[idx]` for `p : KickTreeParams` at `base`. -/
abbrev readMetaProg (p : KickTreeParams) (base idx : ℕ) : Memory.Prog ℕ :=
  readMetaGenProg ⟨mkKickRuntimeParams p, base, idx⟩

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `readMetaGenProg`. -/
theorem realizes_readMetaGen :
    Realizes .exact readMetaGenProg
      (WordEncoding.encode (α := KickMetaReadInput))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => KickEnvGen w d.rp d.base ∧ d.idx < d.rp.metaLen)
      (fun _ _ => 0) := by
  unfold readMetaGenProg
  realize [realizes_readPackedGen]
  exact readPacked_meta_safe h.1 h.2

/-- Admissible memory history for `readMetaProg` when `[base, base + totalSpace p)` lies below
`s.frontier`. -/
theorem validHistory_readMetaProg {w base idx : ℕ} (p : KickTreeParams)
    (hw_eq : w = p.w) (hw : 0 < p.w) (hidx : idx < metaLen p) {s : Memory.State}
    (ha : base + totalSpace p ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readMetaProg p base idx)) := by
  subst hw_eq
  have hM : base + offMeta p + packedWords (metaLen p) (metaBits p) p.w ≤ s.frontier := by
    have := meta_end_le_totalSpace p
    wram_omega [this]
  exact (framedTriple_readPackedGen (s := s) hw hidx hM).validHistory

/-- Exact memory charge of `readMetaProg` (`2` word reads). -/
theorem memoryCost_readMetaProg (p : KickTreeParams) (base idx : ℕ) (s : Memory.State) :
    memoryCost (readMetaProg p base idx) s = 2 := by
  unfold readMetaProg readMetaGenProg readPackedGenProg
  exact memoryCost_readPackedProg ..

/-- Pure array-level specification for `readMetaProg`. -/
theorem readMetaProg_spec (p : KickTreeParams) {base idx : ℕ} (hidx : idx < metaLen p)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (readMetaProg p base idx) = s ∧
      (Memory.spec 0).clientResult s (readMetaProg p base idx) = metaAt base p s.mem idx :=
  ⟨by unfold readMetaProg readMetaGenProg readPackedGenProg; rfl,
    by simp [readMetaProg, readMetaGenProg, readPackedGenProg, mkKickRuntimeParams, metaAt, hidx]⟩

/-- Input record for `writeMetaGenProg`. -/
structure KickMetaWriteInput where
  /-- Runtime layout parameters. -/
  rp : KickRuntimeParams
  /-- Base word address of the kick-tree table. -/
  base : ℕ
  /-- Metadata index `idx < rp.metaLen`. -/
  idx : ℕ
  /-- Metadata entry value `val < 2 ^ rp.metaBits`. -/
  val : ℕ

/-- Faithful 15-word encoding of `KickMetaWriteInput`. -/
word_enc_structure encKickMetaWriteInput : KickMetaWriteInput where
  rp : encKickRuntimeParams, base : wordWords, idx : wordWords, val : wordWords

instance : WordEncoding KickMetaWriteInput := ⟨15, encKickMetaWriteInput⟩

/-- Parameter-free bit-packed write to `SlotMeta[d.idx]`. -/
def writeMetaGenProg (d : KickMetaWriteInput) : Memory.Prog Unit :=
  writePackedGenProg ((((d.base, d.rp.offMeta), (d.rp.metaBits, d.rp.w)), d.idx), d.val)

/-- Typed wrapper writing `val` into `SlotMeta[idx]` for `p : KickTreeParams` at `base`. -/
abbrev writeMetaProg (p : KickTreeParams) (base idx val : ℕ) : Memory.Prog Unit :=
  writeMetaGenProg ⟨mkKickRuntimeParams p, base, idx, val⟩

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `writeMetaGenProg`. -/
theorem realizes_writeMetaGen :
    Realizes .exact writeMetaGenProg
      (WordEncoding.encode (α := KickMetaWriteInput))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => KickEnvGen w d.rp d.base ∧ d.idx < d.rp.metaLen)
      (fun _ _ => 0) := by
  unfold writeMetaGenProg
  realize [realizes_writePackedGen]
  exact readPacked_meta_safe h.1 h.2

/-- Admissible memory history for `writeMetaProg` on a well-formed machine state with
`[base, base + totalSpace p)` below `s.frontier`. -/
theorem validHistory_writeMetaProg {w base idx val : ℕ} (p : KickTreeParams)
    (henv : KickEnv p w base) (hidx : idx < metaLen p) {s : Memory.State}
    (hwf : Memory.WellFormed w s) (ha : base + totalSpace p ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (writeMetaProg p base idx val)) := by
  obtain ⟨rfl, hw, _, _, hm, _⟩ := henv
  have hM : base + offMeta p + packedWords (metaLen p) (metaBits p) p.w ≤ s.frontier := by
    have := meta_end_le_totalSpace p
    wram_omega [this]
  exact (framedTriple_writePackedGen hw hm hidx hwf hM (Set.subset_univ _)).validHistory

/-- Exact memory charge of `writeMetaProg` (`2` reads and `2` writes). -/
theorem memoryCost_writeMetaProg (p : KickTreeParams) (base idx val : ℕ)
    (s : Memory.State) :
    memoryCost (writeMetaProg p base idx val) s = 4 := by
  unfold writeMetaProg writeMetaGenProg writePackedGenProg
  exact memoryCost_writePackedProg ..

/-- Pure array-update specification for `writeMetaProg`. -/
theorem writeMetaProg_spec (p : KickTreeParams) (hw : 0 < p.w) {base idx val : ℕ}
    (hidx : idx < metaLen p) (hval : val < 2 ^ metaBits p) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (writeMetaProg p base idx val)
    s'.frontier = s.frontier ∧
      (∀ a, ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p) → s'.mem a = s.mem a) ∧
      quotAt base p s'.mem = quotAt base p s.mem ∧
      valAt base p s'.mem = valAt base p s.mem ∧
      occAt base p s'.mem = occAt base p s.mem ∧
      elevAt base p s'.mem = elevAt base p s.mem ∧
      metaAt base p s'.mem = Function.update (metaAt base p s.mem) idx val := by
  intro s'
  have hs' : s' = ⟨writeMetaMem base p s.mem idx val, s.frontier⟩ := by
    unfold s' writeMetaProg writeMetaGenProg writePackedGenProg
    exact clientState_writePackedProg ..
  rw [hs']
  have heM := writeMetaMem_effects (base := base) p hw s.mem hidx hval
  exact ⟨rfl, fun a ha => heM.2.2.2.2.2 a (not_in_meta_of_outside ha),
    heM.1, heM.2.1, heM.2.2.1, heM.2.2.2.1, heM.2.2.2.2.1⟩

/-! ### 5. Bounded Bit-Packed Kick Displacement Loop -/

/-- Loop-invariant environment for `kickStepGenProg`. -/
structure KickStepEnv where
  /-- Runtime layout parameters. -/
  rp : KickRuntimeParams
  /-- Base word address of the kick-tree table. -/
  base : ℕ
  /-- Base word address of the switching-path buffer `[pathBase, pathBase + fuel)`. -/
  pathBase : ℕ

/-- Faithful 14-word encoding of `KickStepEnv`. -/
word_enc_structure encKickStepEnv : KickStepEnv where
  rp : encKickRuntimeParams, base : wordWords, pathBase : wordWords

instance : WordEncoding KickStepEnv := ⟨14, encKickStepEnv⟩

/-- Loop state carried across bounded kick displacement steps (`active > 0` while an item remains
in flight; `active = 0` once placed into a vacant slot). -/
structure KickStepState where
  /-- Current index into the switching-path buffer `pathBase`. -/
  stepIdx : ℕ
  /-- Quotient of the item currently being placed. -/
  quot : ℕ
  /-- Value of the item currently being placed. -/
  val : ℕ
  /-- 1-bit per-slot priority-depth indicator (`0` = priority depth `0`, `1` = elevated priority
  depth `≥ 1`; local formalization adaptation), preserved by kick-depth invariance. -/
  elevated : ℕ
  /-- Activity flag (`1` = active displacement in progress, `0` = item placed). -/
  active : ℕ
deriving Repr, DecidableEq

/-- Faithful five-word encoding of `KickStepState`. -/
word_enc_structure encKickStepState : KickStepState where
  stepIdx : wordWords, quot : wordWords, val : wordWords, elevated : wordWords, active : wordWords

instance : WordEncoding KickStepState := ⟨5, encKickStepState⟩

/-- Precondition for one step of `kickStepGenProg`. -/
@[expose] def KickStepSafe (w : ℕ) (d : KickStepEnv × KickStepState) (s : Memory.State) : Prop :=
  let env := d.1
  let st := d.2
  KickEnvGen w env.rp env.base ∧
    (0 < st.active →
      Fits w (env.pathBase + st.stepIdx) ∧
        Fits w (st.stepIdx + 1) ∧
        s.mem (env.pathBase + st.stepIdx) < env.rp.nMax)

/-- Single bit-packed displacement step along `env.pathBase`:
checks 1-bit `Occupancy[slot]` (never confusing zero quotients with empty slots). If vacant, writes
`(quot, val, elevated)` into `(Quotients[slot], Values[slot], Elevated[slot])` and sets
`Occupancy[slot] := 1`, terminating (`active := 0`). If occupied, atomically reads incumbent
`(oldQuot, oldVal, oldElev)`, writes `(quot, val, elevated)` into `slot`, and advances to
`stepIdx + 1` carrying `(oldQuot, oldVal, oldElev)`. -/
def kickStepGenProg (d : KickStepEnv × KickStepState) : Memory.Prog KickStepState := do
  let env := d.1
  let st := d.2
  if 0 < st.active then do
    let slot ← Memory.read (env.pathBase + st.stepIdx)
    let occ ← readPackedGenProg (((env.base, env.rp.offOcc), (1, env.rp.w)), slot)
    if occ = 0 then do
      writePackedGenProg ((((env.base, env.rp.offQuot), (env.rp.quotBits, env.rp.w)), slot),
        st.quot)
      writePackedGenProg ((((env.base, env.rp.offVal), (env.rp.valBits, env.rp.w)), slot),
        st.val)
      writePackedGenProg ((((env.base, env.rp.offElev), (1, env.rp.w)), slot),
        st.elevated)
      writePackedGenProg ((((env.base, env.rp.offOcc), (1, env.rp.w)), slot), 1)
      pure ⟨st.stepIdx + 1, 0, 0, 0, 0⟩
    else do
      let oldQuot ← readPackedGenProg (((env.base, env.rp.offQuot), (env.rp.quotBits, env.rp.w)),
        slot)
      let oldVal ← readPackedGenProg (((env.base, env.rp.offVal), (env.rp.valBits, env.rp.w)),
        slot)
      let oldElev ← readPackedGenProg (((env.base, env.rp.offElev), (1, env.rp.w)), slot)
      writePackedGenProg ((((env.base, env.rp.offQuot), (env.rp.quotBits, env.rp.w)), slot),
        st.quot)
      writePackedGenProg ((((env.base, env.rp.offVal), (env.rp.valBits, env.rp.w)), slot),
        st.val)
      writePackedGenProg ((((env.base, env.rp.offElev), (1, env.rp.w)), slot),
        st.elevated)
      pure ⟨st.stepIdx + 1, oldQuot, oldVal, oldElev, 1⟩
  else
    pure st

/-- Typed wrapper for `kickStepGenProg`. -/
abbrev kickStepProg (p : KickTreeParams) (base pathBase : ℕ) (st : KickStepState) :
    Memory.Prog KickStepState :=
  kickStepGenProg (⟨mkKickRuntimeParams p, base, pathBase⟩, st)

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `kickStepGenProg`. -/
theorem realizes_kickStepGen :
    Realizes .exact kickStepGenProg
      (WordEncoding.encode (α := KickStepEnv × KickStepState))
      (WordEncoding.encode (α := KickStepState))
      KickStepSafe
      (fun _ _ => 0) := by
  unfold kickStepGenProg
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    obtain ⟨henv, hact⟩ := h
  all_goals first
    | exact (hact (by assumption)).1
    | exact (hact (by assumption)).2.1
    | exact readPacked_occ_safe henv (hact (by assumption)).2.2
    | exact readPacked_quot_safe henv (hact (by assumption)).2.2
    | exact readPacked_val_safe henv (hact (by assumption)).2.2
    | exact readPacked_elev_safe henv (hact (by assumption)).2.2
    | exact fits_one_of_env henv

/-- Bounded bit-packed kick displacement loop executing `fuel` steps via `Realization.iterate`
(`fuel ≤ k + 1` per Section 3.1 / Theorem 2). -/
def kickLoopIterGenProg : (KickStepEnv × KickStepState) × ℕ → Memory.Prog KickStepState
  | ((env, st), fuel) => iterate kickStepGenProg env fuel st

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `kickLoopIterGenProg`. -/
theorem realizes_kickLoopGen :
    Realizes .exact kickLoopIterGenProg
      (WordEncoding.encode (α := (KickStepEnv × KickStepState) × ℕ))
      (WordEncoding.encode (α := KickStepState))
      (fun w ((env, st), fuel) s =>
        iterationSafe kickStepGenProg KickStepSafe w env fuel st s)
      (fun ((env, st), fuel) s =>
        iterationWork kickStepGenProg (fun _ _ => 0) env fuel st s) :=
  Realizes.iterateRuntime (WordEncoding.encode (α := KickStepEnv))
    (WordEncoding.encode (α := KickStepState)) realizes_kickStepGen

/-- Bounded bit-packed kick loop executing `p.kickLimit` steps starting from step `0` with active
item `(quot, val, elevated)`. -/
abbrev kickLoopProg (p : KickTreeParams) (base pathBase quot val elevated : ℕ) :
    Memory.Prog KickStepState :=
  kickLoopIterGenProg
    ((⟨mkKickRuntimeParams p, base, pathBase⟩, ⟨0, quot, val, elevated, 1⟩), p.kickLimit)

/-- `kickStepProg` issues at most one path-word read, four bit-packed reads, and three bit-packed
writes (`memoryCost ≤ 21`; the vacant branch costs `19` and the inactive branch costs `0`). -/
theorem memoryCost_kickStepProg_le (p : KickTreeParams) (base pathBase : ℕ)
    (st : KickStepState) (s : Memory.State) :
    memoryCost (kickStepProg p base pathBase st) s ≤ 21 := by
  simp only [kickStepProg, kickStepGenProg, readPackedGenProg, writePackedGenProg, memoryCost_bind',
    memoryCost_ite, memoryCost_read, memoryCost_readPackedProg, memoryCost_writePackedProg,
    memoryCost_pure]
  split_ifs <;> decide

/-- When `st.active = 0`, `kickStepProg` is a no-op returning `st` and preserving `s`. -/
theorem kickStepProg_inactive_spec (p : KickTreeParams) {base pathBase : ℕ} {st : KickStepState}
    (hact : st.active = 0) (s : Memory.State) :
    (Memory.spec 0).clientResult s (kickStepProg p base pathBase st) = st ∧
      (Memory.spec 0).clientState s (kickStepProg p base pathBase st) = s := by
  unfold kickStepProg kickStepGenProg
  dsimp only
  rw [ite_eq_right (by omega)]
  exact ⟨rfl, rfl⟩

private theorem framedTriple_writeThreeSlotFields {w base slot q v e : ℕ} (p : KickTreeParams)
    (henv : KickEnv p w base) (hslot : slot < p.nMax) {s : Memory.State}
    (hwf : Memory.WellFormed w s) (ha : base + totalSpace p ≤ s.frontier) :
    Memory.FramedTriple w s
      (writePackedGenProg ((((base, offQuot p), (quotBits p, p.w)), slot), q) >>= fun _ =>
        writePackedGenProg ((((base, offVal p), (valBits p.V, p.w)), slot), v) >>= fun _ =>
          writePackedGenProg ((((base, offElev p), (1, p.w)), slot), e))
      12 (Set.Ico (base + p.hSpace) (base + totalSpace p)) fun r t =>
        r = () ∧ t = ⟨writeElevMem base p
          (writeValMem base p (writeQuotMem base p s.mem slot q) slot v) slot e, s.frontier⟩ := by
  obtain ⟨rfl, hw, hq, hv, _, _⟩ := henv
  obtain ⟨hQ, hV, hE, _⟩ := array_ends_le_frontier p ha
  obtain ⟨hsQ, hsV, hsE, _⟩ := slotRegions_subset p base
  let s1 : Memory.State := ⟨writeQuotMem base p s.mem slot q, s.frontier⟩
  have hwf1 : Memory.WellFormed p.w s1 :=
    ⟨hwf.frontier_fits, writePacked_lt_two_pow hq hwf.mem_fits slot q⟩
  let s2 : Memory.State := ⟨writeValMem base p s1.mem slot v, s.frontier⟩
  have hwf2 : Memory.WellFormed p.w s2 :=
    ⟨hwf.frontier_fits, writePacked_lt_two_pow hv hwf1.mem_fits slot v⟩
  have hw1 := framedTriple_writePackedGen hw hq hslot hwf hQ hsQ (val := q)
  have hw2 := framedTriple_writePackedGen hw hv hslot hwf1 hV hsV (val := v)
  have hw3 := framedTriple_writePackedGen hw hw hslot hwf2 hE hsE (val := e)
  framed_triple

private theorem framedTriple_writeFourSlotFields {w base slot q v e o : ℕ} (p : KickTreeParams)
    (henv : KickEnv p w base) (hslot : slot < p.nMax) {s : Memory.State}
    (hwf : Memory.WellFormed w s) (ha : base + totalSpace p ≤ s.frontier) :
    Memory.FramedTriple w s
      (writePackedGenProg ((((base, offQuot p), (quotBits p, p.w)), slot), q) >>= fun _ =>
        writePackedGenProg ((((base, offVal p), (valBits p.V, p.w)), slot), v) >>= fun _ =>
          writePackedGenProg ((((base, offElev p), (1, p.w)), slot), e) >>= fun _ =>
            writePackedGenProg ((((base, offOcc p), (1, p.w)), slot), o))
      16 (Set.Ico (base + p.hSpace) (base + totalSpace p)) fun r t =>
        r = () ∧ t = ⟨writeOccMem base p (writeElevMem base p
          (writeValMem base p (writeQuotMem base p s.mem slot q) slot v) slot e) slot o,
          s.frontier⟩ := by
  have hw3 := framedTriple_writeThreeSlotFields (q := q) (v := v) (e := e) p henv hslot hwf ha
  obtain ⟨rfl, hw, hq_le, hv_le, _⟩ := henv
  let s3 : Memory.State :=
    ⟨writeElevMem base p (writeValMem base p (writeQuotMem base p s.mem slot q) slot v) slot e,
      s.frontier⟩
  have hwf3 : Memory.WellFormed p.w s3 :=
    ⟨hwf.frontier_fits, writePacked_lt_two_pow hw
      (writePacked_lt_two_pow hv_le
        (writePacked_lt_two_pow hq_le hwf.mem_fits slot q) slot v) slot e⟩
  obtain ⟨_, _, _, hO⟩ := array_ends_le_frontier p ha
  have hw4 := framedTriple_writePackedGen (k := 1) hw hw (slot_lt_occLen hslot) hwf3 hO
    (slotRegions_subset p base).2.2.2 (val := o)
  rw [← bind_assoc, ← bind_assoc]
  exact hw3.call_eq (c₂ := 4) subset_rfl hw4

private theorem framedTriple_kickStepProg {w base pathBase : ℕ} (p : KickTreeParams)
    (henv : KickEnv p w base) {st : KickStepState} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (ha : base + totalSpace p ≤ s.frontier)
    (hact : 0 < st.active →
      pathBase + st.stepIdx < s.frontier ∧ s.mem (pathBase + st.stepIdx) < p.nMax) :
    Memory.FramedTriple w s (kickStepProg p base pathBase st) 21
      (Set.Ico (base + p.hSpace) (base + totalSpace p)) fun st' s' =>
        s'.frontier = s.frontier ∧
          (0 < st'.active → 0 < st.active ∧ st'.stepIdx = st.stepIdx + 1) := by
  have henv' := henv
  obtain ⟨rfl, hw, _⟩ := henv
  obtain ⟨hQ, hV, hE, hO⟩ := array_ends_le_frontier p ha
  unfold kickStepProg kickStepGenProg
  dsimp only [mkKickRuntimeParams]
  by_cases ha_pos : 0 < st.active
  · rw [ite_eq_left ha_pos]
    obtain ⟨hp_lt, hslot⟩ := hact ha_pos
    have hocc_lt := slot_lt_occLen hslot
    have hrO := framedTriple_readPackedGen (s := s) hw hocc_lt hO
    have hrQ := framedTriple_readPackedGen (s := s) hw hslot hQ
    have hrV := framedTriple_readPackedGen (s := s) hw hslot hV
    have hrE := framedTriple_readPackedGen (s := s) hw hslot hE
    have hw3 := framedTriple_writeThreeSlotFields
      (q := st.quot) (v := st.val) (e := st.elevated) p henv' hslot hwf ha
    have hw4 := framedTriple_writeFourSlotFields
      (q := st.quot) (v := st.val) (e := st.elevated) (o := 1) p henv' hslot hwf ha
    refine Memory.FramedTriple.read_bind (c := 20) hp_lt
      (hrO.call_eq (c₂ := 18) (Set.empty_subset _) ?_)
    by_cases hocc0 : readPacked (base + offOcc p) 1 p.w s.mem (s.mem (pathBase + st.stepIdx)) = 0
    · rw [ite_eq_left hocc0, ← bind_assoc, ← bind_assoc, ← bind_assoc]
      exact hw4.call_eq (c₂ := 2) subset_rfl
        (Memory.FramedTriple.pure (c := 2) ⟨rfl, fun h => nomatch h⟩)
    · rw [ite_eq_right hocc0]
      refine hrQ.call_eq (c₂ := 16) (Set.empty_subset _)
        (hrV.call_eq (c₂ := 14) (Set.empty_subset _)
          (hrE.call_eq (c₂ := 12) (Set.empty_subset _) ?_))
      rw [← bind_assoc, ← bind_assoc]
      exact hw3.call_eq (c₂ := 0) subset_rfl
        (Memory.FramedTriple.pure (c := 0) ⟨rfl, fun _ => ⟨ha_pos, rfl⟩⟩)
  · rw [ite_eq_right ha_pos]
    exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, fun h => (ha_pos h).elim⟩).mono (by omega)
      fun _ _ => id

/-- Admissible memory history for `kickStepProg` on a well-formed machine state when
`[base, base + totalSpace p)` lies below `s.frontier` and, if `0 < st.active`, the path entry
`pathBase + st.stepIdx` is allocated and holds a slot `< p.nMax`. -/
theorem validHistory_kickStepProg {w base pathBase : ℕ} (p : KickTreeParams)
    (henv : KickEnv p w base) {st : KickStepState} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (ha : base + totalSpace p ≤ s.frontier)
    (hact : 0 < st.active →
      pathBase + st.stepIdx < s.frontier ∧ s.mem (pathBase + st.stepIdx) < p.nMax) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (kickStepProg p base pathBase st)) :=
  (framedTriple_kickStepProg p henv hwf ha hact).validHistory

private theorem writeThreeSlotFields_effects (p : KickTreeParams) (hw : 0 < p.w)
    {base slot q v e : ℕ} (m : ℕ → ℕ) (hslot : slot < p.nMax)
    (hq : q < 2 ^ quotBits p) (hv : v < 2 ^ valBits p.V) (he : e < 2 ^ 1) :
    let m' := writeElevMem base p (writeValMem base p (writeQuotMem base p m slot q) slot v) slot e
    quotAt base p m' = Function.update (quotAt base p m) slot q ∧
      valAt base p m' = Function.update (valAt base p m) slot v ∧
      occAt base p m' = occAt base p m ∧
      elevAt base p m' = Function.update (elevAt base p m) slot e ∧
      metaAt base p m' = metaAt base p m ∧
      ∀ a, ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p) → m' a = m a := by
  let m1 := writeQuotMem base p m slot q
  let m2 := writeValMem base p m1 slot v
  have heQ := writeQuotMem_effects (base := base) p hw m hslot hq
  have heV := writeValMem_effects (base := base) p hw m1 hslot hv
  have heE := writeElevMem_effects (base := base) p hw m2 hslot he
  refine ⟨heE.1.trans (heV.1.trans heQ.1),
    heE.2.1.trans (heV.2.1.trans (by rw [heQ.2.1])),
    heE.2.2.1.trans (heV.2.2.1.trans heQ.2.2.1),
    heE.2.2.2.1.trans (by rw [heV.2.2.2.1, heQ.2.2.2.1]),
    heE.2.2.2.2.1.trans (heV.2.2.2.2.1.trans heQ.2.2.2.2.1),
    fun a ha => (heE.2.2.2.2.2 a (not_in_elev_of_outside ha)).trans
      ((heV.2.2.2.2.2 a (not_in_val_of_outside ha)).trans
        (heQ.2.2.2.2.2 a (not_in_quot_of_outside ha)))⟩

private theorem writeFourSlotFields_effects (p : KickTreeParams) (hw : 0 < p.w)
    {base slot q v e o : ℕ} (m : ℕ → ℕ) (hslot : slot < p.nMax)
    (hq : q < 2 ^ quotBits p) (hv : v < 2 ^ valBits p.V) (he : e < 2 ^ 1) (ho : o < 2 ^ 1) :
    let m' := writeOccMem base p
      (writeElevMem base p (writeValMem base p (writeQuotMem base p m slot q) slot v) slot e)
      slot o
    quotAt base p m' = Function.update (quotAt base p m) slot q ∧
      valAt base p m' = Function.update (valAt base p m) slot v ∧
      occAt base p m' = Function.update (occAt base p m) slot o ∧
      elevAt base p m' = Function.update (elevAt base p m) slot e ∧
      metaAt base p m' = metaAt base p m ∧
      ∀ a, ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p) → m' a = m a := by
  let m3 := writeElevMem base p (writeValMem base p (writeQuotMem base p m slot q) slot v) slot e
  obtain ⟨hQ, hV, hO3, hE, hM, hOut3⟩ := writeThreeSlotFields_effects p hw m hslot hq hv he
  have heO := writeOccMem_effects (base := base) p hw m3 (slot_lt_occLen hslot) ho
  exact ⟨heO.1.trans hQ, heO.2.1.trans hV, heO.2.2.1.trans (by rw [hO3]),
    heO.2.2.2.1.trans hE, heO.2.2.2.2.1.trans hM,
    fun a ha => (heO.2.2.2.2.2 a (not_in_occ_of_outside ha)).trans (hOut3 a ha)⟩

/-- Parametric bounded-loop specification for `kickLoopIterGenProg` / `kickLoopProg` across
arbitrary `fuel` (including `fuel = p.kickLimit` at `st₀ = ⟨0, quot, val, elevated, 1⟩`), proved
via `Memory.FramedTriple.iterate`. Establishes `iterationSafe`, `ValidHistory`, `memoryCost ≤
21 * fuel`, frontier preservation, memory frame outside `[base + p.hSpace, base + totalSpace p)`,
and any step invariant `inv` along `[pathBase + st₀.stepIdx, pathBase + st₀.stepIdx + fuel)`. -/
theorem kickLoopProg_spec {w base pathBase fuel : ℕ} (p : KickTreeParams)
    (henv : KickEnv p w base) {st₀ : KickStepState}
    (inv : ℕ → KickStepState → Memory.State → Prop)
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀)
    (ha : base + totalSpace p ≤ s₀.frontier)
    (hpath_lt : pathBase + st₀.stepIdx + fuel ≤ s₀.frontier)
    (hpath_disj : ∀ i < fuel,
      ¬(base + p.hSpace ≤ pathBase + (st₀.stepIdx + i) ∧
        pathBase + (st₀.stepIdx + i) < base + totalSpace p))
    (hpath_slots : ∀ i < fuel, s₀.mem (pathBase + (st₀.stepIdx + i)) < p.nMax)
    (h₀ : inv 0 st₀ s₀)
    (hstep : ∀ i < fuel, ∀ st s,
      (0 < st.active → st.stepIdx = st₀.stepIdx + i) →
      (∀ a, ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p) → s.mem a = s₀.mem a) →
      inv i st s →
      inv (i + 1)
        ((Memory.spec 0).clientResult s (kickStepProg p base pathBase st))
        ((Memory.spec 0).clientState s (kickStepProg p base pathBase st))) :
    let prog := kickLoopIterGenProg ((⟨mkKickRuntimeParams p, base, pathBase⟩, st₀), fuel)
    let s' := (Memory.spec 0).clientState s₀ prog
    iterationSafe kickStepGenProg KickStepSafe w
      ⟨mkKickRuntimeParams p, base, pathBase⟩ fuel st₀ s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    memoryCost prog s₀ ≤ 21 * fuel ∧
    s'.frontier = s₀.frontier ∧
    (∀ a, ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p) → s'.mem a = s₀.mem a) ∧
    inv fuel ((Memory.spec 0).clientResult s₀ prog) s' := by
  let S := Set.Ico (base + p.hSpace) (base + totalSpace p)
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate
    (body := kickStepGenProg) (safe := KickStepSafe)
    (d := (⟨mkKickRuntimeParams p, base, pathBase⟩ : KickStepEnv)) (n := fuel) (a₀ := st₀)
    (c := 21) (S := S)
    (Q := fun r s' => s'.frontier = s₀.frontier ∧
      (∀ a, ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p) → s'.mem a = s₀.mem a) ∧
      inv fuel r s')
    (fun i st s => Memory.WellFormed w s ∧ s.frontier = s₀.frontier ∧
      (∀ a, ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p) → s.mem a = s₀.mem a) ∧
      (0 < st.active → st.stepIdx = st₀.stepIdx + i) ∧ inv i st s)
    ⟨hwf, rfl, fun _ _ => rfl, fun _ => (Nat.add_zero _).symm, h₀⟩
    (fun i hi st s ⟨hwf_s, hfr_s, hout_s, hidx_s, hinv_s⟩ _ => by
      have hp_info : 0 < st.active →
          pathBase + st.stepIdx < s.frontier ∧ s.mem (pathBase + st.stepIdx) < p.nMax :=
        fun ha_pos => by
          have hidx := hidx_s ha_pos
          have hmem_eq := hout_s (pathBase + (st₀.stepIdx + i)) (hpath_disj i hi)
          have hsl := hpath_slots i hi
          exact ⟨by omega, by rw [hidx]; omega⟩
      have hft_step := framedTriple_kickStepProg p henv hwf_s (hfr_s.symm ▸ ha) hp_info
      refine ⟨⟨⟨p, rfl, henv⟩, fun ha_pos => by
          obtain ⟨hp_lt, hsl⟩ := hp_info ha_pos
          have := hidx_s ha_pos
          dsimp only at *
          exact ⟨hwf_s.fits_of_lt_frontier hp_lt, hwf_s.frontier_fits.of_le (by omega), hsl⟩⟩,
        (framedTriple_with_realization hft_step).mono le_rfl
          fun _ _ ⟨hr_eq, hs_eq, hfr_step, hact_step⟩ => by
            subst hr_eq; subst hs_eq
            have hfr_cl :
                ((Memory.spec w).clientState s (kickStepProg p base pathBase st)).frontier =
                  s.frontier := by rw [clientState_width]; exact hfr_step
            have hmem_step := hft_step.mem_eq_of_frontier_eq hfr_cl
            rw [clientState_width] at hmem_step
            exact ⟨wellFormed_clientState hwf_s hft_step.validHistory,
              hfr_step.trans hfr_s,
              fun a ha_out =>
                (hmem_step a (by simpa only [S, Set.mem_Ico] using ha_out)).trans (hout_s a ha_out),
              fun ha_next => by
                obtain ⟨ha_prev, hstep_eq⟩ := hact_step ha_next
                rw [hstep_eq, hidx_s ha_prev, Nat.add_assoc],
              hstep i hi st s hidx_s hout_s hinv_s⟩⟩)
    fun _ _ ⟨_, hfr_end, hout_end, _, hinv_end⟩ _ => ⟨hfr_end, hout_end, hinv_end⟩
  obtain ⟨hv, hcost, hfr, _, hout_f, hinv_f⟩ := hft.realization_of_frontier_eq
  exact ⟨hsafe, hv, hcost, hfr, hout_f, hinv_f⟩

/-- Admissibility and `iterationSafe` certificate for `kickLoopProg` from static entry bounds on
`s₀`. -/
theorem validHistory_kickLoopProg {w base pathBase quot val elevated : ℕ} (p : KickTreeParams)
    (henv : KickEnv p w base) {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀)
    (ha : base + totalSpace p ≤ s₀.frontier)
    (hpath_lt : pathBase + p.kickLimit ≤ s₀.frontier)
    (hpath_disj : ∀ i < p.kickLimit,
      ¬(base + p.hSpace ≤ pathBase + i ∧ pathBase + i < base + totalSpace p))
    (hpath_slots : ∀ i < p.kickLimit, s₀.mem (pathBase + i) < p.nMax) :
    iterationSafe kickStepGenProg KickStepSafe w ⟨mkKickRuntimeParams p, base, pathBase⟩
      p.kickLimit ⟨0, quot, val, elevated, 1⟩ s₀ ∧
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (kickLoopProg p base pathBase quot val elevated)) := by
  obtain ⟨hsafe, hv, _⟩ := kickLoopProg_spec p henv (st₀ := ⟨0, quot, val, elevated, 1⟩)
    (fuel := p.kickLimit) (fun _ _ _ => True) hwf ha
    (by simpa only [Nat.add_zero] using hpath_lt)
    (fun i hi => by simpa only [Nat.zero_add] using hpath_disj i hi)
    (fun i hi => by simpa only [Nat.zero_add] using hpath_slots i hi)
    trivial (fun _ _ _ _ _ _ _ => trivial)
  exact ⟨hsafe, hv⟩

/-- Unconditional memory-charge bound for `kickLoopIterGenProg` / `kickLoopProg` (`≤ 21 * fuel`). -/
theorem memoryCost_kickLoopProg_le (p : KickTreeParams) (base pathBase : ℕ)
    (st₀ : KickStepState) (fuel : ℕ) (s : Memory.State) :
    memoryCost (kickLoopIterGenProg ((⟨mkKickRuntimeParams p, base, pathBase⟩, st₀), fuel)) s ≤
      21 * fuel :=
  memoryCost_iterate_le_of kickStepGenProg 21 ⟨mkKickRuntimeParams p, base, pathBase⟩
    (fun a t => memoryCost_kickStepProg_le p base pathBase a t) fuel st₀ s

/-- Pure array-update specification for `kickStepProg` when the candidate slot `slot` is vacant
(`occAt base p s.mem slot = 0`): places `(quot, val, elevated)` into `slot`, sets
`occAt ... slot = 1`, preserves `metaAt` and memory outside `[base + p.hSpace, base +
totalSpace p)`, and terminates (`active = 0`). -/
theorem kickStepProg_vacant_spec (p : KickTreeParams) (hw : 0 < p.w)
    {base pathBase : ℕ} {st : KickStepState} {s : Memory.State}
    (hact : 0 < st.active)
    (hslot : s.mem (pathBase + st.stepIdx) < p.nMax)
    (hq : st.quot < 2 ^ quotBits p)
    (hv : st.val < 2 ^ valBits p.V)
    (he : st.elevated < 2 ^ 1)
    (hvac : occAt base p s.mem (s.mem (pathBase + st.stepIdx)) = 0) :
    let slot := s.mem (pathBase + st.stepIdx)
    let s' := (Memory.spec 0).clientState s (kickStepProg p base pathBase st)
    (Memory.spec 0).clientResult s (kickStepProg p base pathBase st) =
        ⟨st.stepIdx + 1, 0, 0, 0, 0⟩ ∧
      s'.frontier = s.frontier ∧
      (∀ a, ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p) → s'.mem a = s.mem a) ∧
      quotAt base p s'.mem = Function.update (quotAt base p s.mem) slot st.quot ∧
      valAt base p s'.mem = Function.update (valAt base p s.mem) slot st.val ∧
      elevAt base p s'.mem = Function.update (elevAt base p s.mem) slot st.elevated ∧
      occAt base p s'.mem = Function.update (occAt base p s.mem) slot 1 ∧
      metaAt base p s'.mem = metaAt base p s.mem := by
  intro slot s'
  have hocc_read : readPacked (base + offOcc p) 1 p.w s.mem slot = 0 := by
    simpa [occAt, slot_lt_occLen hslot] using hvac
  have hrun : (Memory.spec 0).clientResult s (kickStepProg p base pathBase st) =
      ⟨st.stepIdx + 1, 0, 0, 0, 0⟩ ∧
      s' = ⟨writeOccMem base p (writeElevMem base p
        (writeValMem base p (writeQuotMem base p s.mem slot st.quot) slot st.val)
        slot st.elevated) slot 1, s.frontier⟩ := by
    change _ ∧ (Memory.spec 0).clientState s (kickStepProg p base pathBase st) = _
    unfold kickStepProg kickStepGenProg readPackedGenProg writePackedGenProg
    dsimp only [mkKickRuntimeParams]
    rw [ite_eq_left hact,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      clientResult_read, clientState_read,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      clientResult_readPackedProg, clientState_readPackedProg,
      ite_eq_left hocc_read]
    iterate 4 rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      clientState_writePackedProg]
    exact ⟨rfl, rfl⟩
  obtain ⟨hQ, hV, hO, hE, hM, hOut⟩ :=
    writeFourSlotFields_effects p hw s.mem hslot hq hv he (by decide : 1 < 2 ^ 1)
  rw [hrun.2]
  exact ⟨hrun.1, rfl, hOut, hQ, hV, hE, hO, hM⟩

/-- Pure array-update specification for `kickStepProg` when the candidate slot `slot` is occupied
(`occAt base p s.mem slot ≠ 0`): atomically displaces `(oldQuot, oldVal, oldElev)`, writes
`(quot, val, elevated)` into `slot`, preserves `occAt`, `metaAt`, and memory outside
`[base + p.hSpace, base + totalSpace p)`, and advances to `stepIdx + 1` with `active = 1`. -/
theorem kickStepProg_displace_spec (p : KickTreeParams) (hw : 0 < p.w)
    {base pathBase : ℕ} {st : KickStepState} {s : Memory.State}
    (hact : 0 < st.active)
    (hslot : s.mem (pathBase + st.stepIdx) < p.nMax)
    (hq : st.quot < 2 ^ quotBits p)
    (hv : st.val < 2 ^ valBits p.V)
    (he : st.elevated < 2 ^ 1)
    (hocc_ne : occAt base p s.mem (s.mem (pathBase + st.stepIdx)) ≠ 0) :
    let slot := s.mem (pathBase + st.stepIdx)
    let s' := (Memory.spec 0).clientState s (kickStepProg p base pathBase st)
    (Memory.spec 0).clientResult s (kickStepProg p base pathBase st) =
        ⟨st.stepIdx + 1, quotAt base p s.mem slot, valAt base p s.mem slot,
          elevAt base p s.mem slot, 1⟩ ∧
      s'.frontier = s.frontier ∧
      (∀ a, ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p) → s'.mem a = s.mem a) ∧
      quotAt base p s'.mem = Function.update (quotAt base p s.mem) slot st.quot ∧
      valAt base p s'.mem = Function.update (valAt base p s.mem) slot st.val ∧
      elevAt base p s'.mem = Function.update (elevAt base p s.mem) slot st.elevated ∧
      occAt base p s'.mem = occAt base p s.mem ∧
      metaAt base p s'.mem = metaAt base p s.mem := by
  intro slot s'
  have hocc_read : readPacked (base + offOcc p) 1 p.w s.mem slot ≠ 0 := by
    simpa [occAt, slot_lt_occLen hslot] using hocc_ne
  have hrun : (Memory.spec 0).clientResult s (kickStepProg p base pathBase st) =
      ⟨st.stepIdx + 1, quotAt base p s.mem slot, valAt base p s.mem slot,
        elevAt base p s.mem slot, 1⟩ ∧
      s' = ⟨writeElevMem base p
        (writeValMem base p (writeQuotMem base p s.mem slot st.quot) slot st.val)
        slot st.elevated, s.frontier⟩ := by
    change _ ∧ (Memory.spec 0).clientState s (kickStepProg p base pathBase st) = _
    unfold kickStepProg kickStepGenProg readPackedGenProg writePackedGenProg
    dsimp only [mkKickRuntimeParams]
    rw [ite_eq_left hact,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      clientResult_read, clientState_read,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      clientResult_readPackedProg, clientState_readPackedProg,
      ite_eq_right hocc_read]
    iterate 3 rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      clientResult_readPackedProg, clientState_readPackedProg]
    iterate 3 rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      clientState_writePackedProg]
    exact ⟨by dsimp only [slot, quotAt, valAt, elevAt]; simp only [hslot, ↓reduceIte]; rfl, rfl⟩
  obtain ⟨hQ, hV, hO, hE, hM, hOut⟩ := writeThreeSlotFields_effects p hw s.mem hslot hq hv he
  rw [hrun.2]
  exact ⟨hrun.1, rfl, hOut, hQ, hV, hE, hO, hM⟩

/-! ### 6. Bit-Packed Hashed-Slot Vacating and Unindexed Tail-Cubby Compaction Subroutines -/

/-- Input record for `clearSlotGenProg` (vacating a deleted slot in a hashed kick-tree). -/
structure KickClearInput where
  /-- Runtime layout parameters. -/
  rp : KickRuntimeParams
  /-- Base word address of the kick-tree table. -/
  base : ℕ
  /-- Primary slot index `slot < rp.nMax` being vacated. -/
  slot : ℕ

/-- Faithful 14-word encoding of `KickClearInput`. -/
word_enc_structure encKickClearInput : KickClearInput where
  rp : encKickRuntimeParams, base : wordWords, slot : wordWords

instance : WordEncoding KickClearInput := ⟨14, encKickClearInput⟩

/-- Parameter-free bit-packed slot-vacating subroutine: zeroes `Quotients[slot]`, `Values[slot]`,
`Elevated[slot]`, and `Occupancy[slot]` at `slot` without moving other hashed items out of their
assigned bins. For Section 5.2 full-cubby deletion, callers pair `clearSlotProg` on the hashed
cubby with the local formalization adaptation `popUnindexedSlotProg` on the unindexed tail cubby
followed by `kickLoopProg` re-insertion along the popped item's own hashed switching path. -/
def clearSlotGenProg (d : KickClearInput) : Memory.Prog Unit := do
  writePackedGenProg ((((d.base, d.rp.offQuot), (d.rp.quotBits, d.rp.w)), d.slot), 0)
  writePackedGenProg ((((d.base, d.rp.offVal), (d.rp.valBits, d.rp.w)), d.slot), 0)
  writePackedGenProg ((((d.base, d.rp.offElev), (1, d.rp.w)), d.slot), 0)
  writePackedGenProg ((((d.base, d.rp.offOcc), (1, d.rp.w)), d.slot), 0)

/-- Typed wrapper for `clearSlotGenProg`. -/
abbrev clearSlotProg (p : KickTreeParams) (base slot : ℕ) : Memory.Prog Unit :=
  clearSlotGenProg ⟨mkKickRuntimeParams p, base, slot⟩

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `clearSlotGenProg`. -/
theorem realizes_clearSlotGen :
    Realizes .exact clearSlotGenProg
      (WordEncoding.encode (α := KickClearInput))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => KickEnvGen w d.rp d.base ∧ d.slot < d.rp.nMax)
      (fun _ _ => 0) := by
  unfold clearSlotGenProg
  realize [realizes_writePackedGen]
  all_goals first
    | exact readPacked_quot_safe h.1 h.2
    | exact readPacked_val_safe h.1 h.2
    | exact readPacked_elev_safe h.1 h.2
    | exact readPacked_occ_safe h.1 h.2
    | exact fits_one_of_env h.1

/-- Admissible memory history for `clearSlotProg` on a well-formed machine state with
`[base, base + totalSpace p)` below `s.frontier`. -/
theorem validHistory_clearSlotProg {w base slot : ℕ} (p : KickTreeParams)
    (henv : KickEnv p w base) (hslot : slot < p.nMax) {s : Memory.State}
    (hwf : Memory.WellFormed w s) (ha : base + totalSpace p ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (clearSlotProg p base slot)) :=
  (framedTriple_writeFourSlotFields (q := 0) (v := 0) (e := 0) (o := 0)
    p henv hslot hwf ha).validHistory

/-- Exact memory charge of `clearSlotProg` (`4` bit-packed writes = `16`). -/
theorem memoryCost_clearSlotProg (p : KickTreeParams) (base slot : ℕ) (s : Memory.State) :
    memoryCost (clearSlotProg p base slot) s = 16 := by
  unfold clearSlotProg clearSlotGenProg writePackedGenProg
  dsimp only [mkKickRuntimeParams]
  iterate 3 rw [memoryCost_bind', memoryCost_writePackedProg, clientState_writePackedProg]
  rw [memoryCost_writePackedProg]

/-- Exact pure array-update specification for `clearSlotProg`: clears all four per-slot bit-packed
fields at `slot` (`quotAt`, `valAt`, `elevAt`, and `occAt`, so `querySlotProg` returns `none` at
`slot` for every key) while preserving all other slots, `metaAt`, and memory outside `[base +
p.hSpace, base + totalSpace p)`. -/
theorem clearSlotProg_spec (p : KickTreeParams) (hw : 0 < p.w)
    {base slot : ℕ} (hslot : slot < p.nMax) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (clearSlotProg p base slot)
    s'.frontier = s.frontier ∧
      (∀ a, ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p) → s'.mem a = s.mem a) ∧
      quotAt base p s'.mem = Function.update (quotAt base p s.mem) slot 0 ∧
      valAt base p s'.mem = Function.update (valAt base p s.mem) slot 0 ∧
      elevAt base p s'.mem = Function.update (elevAt base p s.mem) slot 0 ∧
      occAt base p s'.mem = Function.update (occAt base p s.mem) slot 0 ∧
      metaAt base p s'.mem = metaAt base p s.mem := by
  intro s'
  have hs' : s' = ⟨writeOccMem base p (writeElevMem base p
      (writeValMem base p (writeQuotMem base p s.mem slot 0) slot 0) slot 0) slot 0,
      s.frontier⟩ := by
    unfold s' clearSlotProg clearSlotGenProg writePackedGenProg
    dsimp only [mkKickRuntimeParams]
    iterate 3 rw [StateTransitionSpec.clientState_bind, clientState_writePackedProg]
    exact clientState_writePackedProg ..
  rw [hs']
  obtain ⟨hQ, hV, hO, hE, hM, hOut⟩ := writeFourSlotFields_effects (q := 0) (v := 0) (e := 0)
    (o := 0) p hw s.mem hslot (by positivity) (by positivity) (by positivity) (by positivity)
  exact ⟨rfl, hOut, hQ, hV, hE, hO, hM⟩

/-- Input record for `popUnindexedSlotGenProg` (local formalization adaptation swap-removing an
entry from an unindexed `[0, len)` `TailCubby` slot array). -/
structure KickPopInput where
  /-- Runtime layout parameters of the unindexed tail-cubby array. -/
  rp : KickRuntimeParams
  /-- Base word address of the unindexed tail-cubby array. -/
  base : ℕ
  /-- Selected index `slot < rp.nMax` to pop. -/
  slot : ℕ
  /-- Last active index `lastSlot < rp.nMax` compacted into `slot`. -/
  lastSlot : ℕ

/-- Faithful 15-word encoding of `KickPopInput`. -/
word_enc_structure encKickPopInput : KickPopInput where
  rp : encKickRuntimeParams, base : wordWords, slot : wordWords, lastSlot : wordWords

instance : WordEncoding KickPopInput := ⟨15, encKickPopInput⟩

/-- Local formalization adaptation: parameter-free bit-packed pop-and-compact subroutine strictly
for an **unindexed** `[0, len)` slot array (`Facility.TailCubby`, where entries occupy `[0, len)`
sequentially without hash-bin or bucket-prefix placement invariants): reads
`((quot, val), elevated)` at `d.slot`, compacts `d.lastSlot`'s `(quot, val, elevated, occ)` into
`d.slot`, delegates clearing of `d.lastSlot` to `clearSlotGenProg` (handling both
`slot ≠ lastSlot` and `slot = lastSlot`), and returns the popped item's `((quot, val), elevated)`
for subsequent re-hashing and `kickLoopProg` re-insertion. -/
def popUnindexedSlotGenProg (d : KickPopInput) : Memory.Prog ((ℕ × ℕ) × ℕ) := do
  let poppedQuot ← readPackedGenProg (((d.base, d.rp.offQuot), (d.rp.quotBits, d.rp.w)), d.slot)
  let poppedVal ← readPackedGenProg (((d.base, d.rp.offVal), (d.rp.valBits, d.rp.w)), d.slot)
  let poppedElev ← readPackedGenProg (((d.base, d.rp.offElev), (1, d.rp.w)), d.slot)
  let lastQuot ← readPackedGenProg (((d.base, d.rp.offQuot), (d.rp.quotBits, d.rp.w)), d.lastSlot)
  let lastVal ← readPackedGenProg (((d.base, d.rp.offVal), (d.rp.valBits, d.rp.w)), d.lastSlot)
  let lastElev ← readPackedGenProg (((d.base, d.rp.offElev), (1, d.rp.w)), d.lastSlot)
  let lastOcc ← readPackedGenProg (((d.base, d.rp.offOcc), (1, d.rp.w)), d.lastSlot)
  writePackedGenProg ((((d.base, d.rp.offQuot), (d.rp.quotBits, d.rp.w)), d.slot), lastQuot)
  writePackedGenProg ((((d.base, d.rp.offVal), (d.rp.valBits, d.rp.w)), d.slot), lastVal)
  writePackedGenProg ((((d.base, d.rp.offElev), (1, d.rp.w)), d.slot), lastElev)
  writePackedGenProg ((((d.base, d.rp.offOcc), (1, d.rp.w)), d.slot), lastOcc)
  clearSlotGenProg ⟨d.rp, d.base, d.lastSlot⟩
  pure ((poppedQuot, poppedVal), poppedElev)

/-- Typed wrapper for `popUnindexedSlotGenProg`. -/
abbrev popUnindexedSlotProg (p : KickTreeParams) (base slot lastSlot : ℕ) :
    Memory.Prog ((ℕ × ℕ) × ℕ) :=
  popUnindexedSlotGenProg ⟨mkKickRuntimeParams p, base, slot, lastSlot⟩

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `popUnindexedSlotGenProg`. -/
theorem realizes_popUnindexedSlotGen :
    Realizes .exact popUnindexedSlotGenProg
      (WordEncoding.encode (α := KickPopInput))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (fun w d _ => KickEnvGen w d.rp d.base ∧ d.slot < d.rp.nMax ∧ d.lastSlot < d.rp.nMax)
      (fun _ _ => 0) := by
  unfold popUnindexedSlotGenProg
  realize [realizes_readPackedGen, realizes_writePackedGen, realizes_clearSlotGen]
  all_goals first
    | exact h.1
    | exact h.2.2
    | exact readPacked_quot_safe h.1 h.2.1
    | exact readPacked_val_safe h.1 h.2.1
    | exact readPacked_elev_safe h.1 h.2.1
    | exact readPacked_occ_safe h.1 h.2.1
    | exact readPacked_quot_safe h.1 h.2.2
    | exact readPacked_val_safe h.1 h.2.2
    | exact readPacked_elev_safe h.1 h.2.2
    | exact readPacked_occ_safe h.1 h.2.2
    | exact fits_one_of_env h.1

/-- Admissible memory history for `popUnindexedSlotProg` on a well-formed machine state with
`[base, base + totalSpace p)` below `s.frontier`. -/
theorem validHistory_popUnindexedSlotProg {w base slot lastSlot : ℕ} (p : KickTreeParams)
    (henv : KickEnv p w base) (hslot : slot < p.nMax) (hlast : lastSlot < p.nMax)
    {s : Memory.State} (hwf : Memory.WellFormed w s) (ha : base + totalSpace p ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (popUnindexedSlotProg p base slot lastSlot)) := by
  have henv' := henv
  obtain ⟨rfl, hw, hq_le, hv_le, _⟩ := henv
  refine (?_ : Memory.FramedTriple p.w s (popUnindexedSlotProg p base slot lastSlot) 46
    (Set.Ico (base + p.hSpace) (base + totalSpace p)) fun _ _ => True).validHistory
  obtain ⟨hQ, hV, hE, hO⟩ := array_ends_le_frontier p ha
  have hrQ_s := framedTriple_readPackedGen (s := s) hw hslot hQ
  have hrV_s := framedTriple_readPackedGen (s := s) hw hslot hV
  have hrE_s := framedTriple_readPackedGen (s := s) hw hslot hE
  have hrQ_l := framedTriple_readPackedGen (s := s) hw hlast hQ
  have hrV_l := framedTriple_readPackedGen (s := s) hw hlast hV
  have hrE_l := framedTriple_readPackedGen (s := s) hw hlast hE
  have hrO_l := framedTriple_readPackedGen (s := s) hw (slot_lt_occLen hlast) hO
  let lQ := readPacked (base + offQuot p) (quotBits p) p.w s.mem lastSlot
  let lV := readPacked (base + offVal p) (valBits p.V) p.w s.mem lastSlot
  let lE := readPacked (base + offElev p) 1 p.w s.mem lastSlot
  let lO := readPacked (base + offOcc p) 1 p.w s.mem lastSlot
  have hw4 := framedTriple_writeFourSlotFields
    (q := lQ) (v := lV) (e := lE) (o := lO) p henv' hslot hwf ha
  let s4 : Memory.State := ⟨writeOccMem base p (writeElevMem base p
    (writeValMem base p (writeQuotMem base p s.mem slot lQ) slot lV) slot lE) slot lO, s.frontier⟩
  have hwf4 : Memory.WellFormed p.w s4 :=
    ⟨hwf.frontier_fits, writePacked_lt_two_pow hw
      (writePacked_lt_two_pow hw
        (writePacked_lt_two_pow hv_le
          (writePacked_lt_two_pow hq_le hwf.mem_fits slot lQ) slot lV) slot lE) slot lO⟩
  have hclr := framedTriple_writeFourSlotFields
    (q := 0) (v := 0) (e := 0) (o := 0) p henv' hlast (s := s4) hwf4 ha
  unfold popUnindexedSlotProg popUnindexedSlotGenProg clearSlotGenProg
  dsimp only [mkKickRuntimeParams]
  refine hrQ_s.call_eq (c₂ := 44) (Set.empty_subset _)
    (hrV_s.call_eq (c₂ := 42) (Set.empty_subset _)
      (hrE_s.call_eq (c₂ := 40) (Set.empty_subset _)
        (hrQ_l.call_eq (c₂ := 38) (Set.empty_subset _)
          (hrV_l.call_eq (c₂ := 36) (Set.empty_subset _)
            (hrE_l.call_eq (c₂ := 34) (Set.empty_subset _)
              (hrO_l.call_eq (c₂ := 32) (Set.empty_subset _) ?_))))))
  rw [← bind_assoc, ← bind_assoc, ← bind_assoc]
  exact hw4.call_eq (c₂ := 16) subset_rfl
    (hclr.call_eq (c₂ := 0) subset_rfl (Memory.FramedTriple.pure (c := 0) trivial))

/-- Exact memory charge of `popUnindexedSlotProg` (`7` bit-packed reads + `8` bit-packed writes =
`46`). -/
theorem memoryCost_popUnindexedSlotProg (p : KickTreeParams) (base slot lastSlot : ℕ)
    (s : Memory.State) :
    memoryCost (popUnindexedSlotProg p base slot lastSlot) s = 46 := by
  have hclr : ∀ t, memoryCost (clearSlotGenProg ⟨mkKickRuntimeParams p, base, lastSlot⟩) t = 16 :=
    memoryCost_clearSlotProg p base lastSlot
  dsimp only [mkKickRuntimeParams] at hclr
  unfold popUnindexedSlotProg popUnindexedSlotGenProg readPackedGenProg writePackedGenProg
  dsimp only [mkKickRuntimeParams]
  iterate 7 rw [memoryCost_bind', memoryCost_readPackedProg, clientState_readPackedProg]
  iterate 4 rw [memoryCost_bind', memoryCost_writePackedProg, clientState_writePackedProg]
  rw [memoryCost_bind', hclr, memoryCost_pure]

/-- Exact pure array-update specification for `popUnindexedSlotProg` (valid for both
`slot ≠ lastSlot` and `slot = lastSlot`): returns `((quotAt ... slot, valAt ... slot),
elevAt ... slot)`, compacts `lastSlot`'s fields into `slot`, and clears all four per-slot fields at
`lastSlot` via `clearSlotProg_spec` while preserving `metaAt`. -/
theorem popUnindexedSlotProg_spec (p : KickTreeParams) (hw : 0 < p.w)
    {base slot lastSlot : ℕ} (hslot : slot < p.nMax) (hlast : lastSlot < p.nMax)
    (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (popUnindexedSlotProg p base slot lastSlot)
    (Memory.spec 0).clientResult s (popUnindexedSlotProg p base slot lastSlot) =
        ((quotAt base p s.mem slot, valAt base p s.mem slot), elevAt base p s.mem slot) ∧
      s'.frontier = s.frontier ∧
      (∀ a, ¬(base + p.hSpace ≤ a ∧ a < base + totalSpace p) → s'.mem a = s.mem a) ∧
      quotAt base p s'.mem =
        Function.update
          (Function.update (quotAt base p s.mem) slot (quotAt base p s.mem lastSlot))
          lastSlot 0 ∧
      valAt base p s'.mem =
        Function.update
          (Function.update (valAt base p s.mem) slot (valAt base p s.mem lastSlot))
          lastSlot 0 ∧
      elevAt base p s'.mem =
        Function.update
          (Function.update (elevAt base p s.mem) slot (elevAt base p s.mem lastSlot))
          lastSlot 0 ∧
      occAt base p s'.mem =
        Function.update
          (Function.update (occAt base p s.mem) slot (occAt base p s.mem lastSlot))
          lastSlot 0 ∧
      metaAt base p s'.mem = metaAt base p s.mem := by
  intro s'
  have hlO : lastSlot < occLen p := slot_lt_occLen hlast
  let m4 := writeOccMem base p
    (writeElevMem base p
      (writeValMem base p (writeQuotMem base p s.mem slot (quotAt base p s.mem lastSlot))
        slot (valAt base p s.mem lastSlot))
      slot (elevAt base p s.mem lastSlot))
    slot (occAt base p s.mem lastSlot)
  have hrun : (Memory.spec 0).clientResult s (popUnindexedSlotProg p base slot lastSlot) =
      ((quotAt base p s.mem slot, valAt base p s.mem slot), elevAt base p s.mem slot) ∧
      s' = (Memory.spec 0).clientState ⟨m4, s.frontier⟩ (clearSlotProg p base lastSlot) := by
    change _ ∧ (Memory.spec 0).clientState s (popUnindexedSlotProg p base slot lastSlot) = _
    unfold popUnindexedSlotProg popUnindexedSlotGenProg readPackedGenProg writePackedGenProg
    dsimp only [mkKickRuntimeParams]
    iterate 7 rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      clientResult_readPackedProg, clientState_readPackedProg]
    iterate 4 rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      clientState_writePackedProg]
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]
    exact ⟨by simp [quotAt, valAt, elevAt, hslot]; rfl,
      by simp only [clearSlotProg, m4, quotAt, valAt, elevAt, occAt, hlast, hlO, ↓reduceIte]; rfl⟩
  obtain ⟨hQ, hV, hO, hE, hM, hOut⟩ := writeFourSlotFields_effects p hw s.mem hslot
    (quotAt_lt base p s.mem lastSlot) (valAt_lt base p s.mem lastSlot)
    (elevAt_lt base p s.mem lastSlot) (occAt_lt base p s.mem lastSlot)
  obtain ⟨hc_fr, hc_out, hc_q, hc_v, hc_e, hc_o, hc_m⟩ :=
    clearSlotProg_spec p hw (base := base) hlast ⟨m4, s.frontier⟩
  rw [hrun.2]
  exact ⟨hrun.1, hc_fr, fun a ha => (hc_out a ha).trans (hOut a ha),
    hc_q.trans (congrArg (Function.update · lastSlot 0) hQ),
    hc_v.trans (congrArg (Function.update · lastSlot 0) hV),
    hc_e.trans (congrArg (Function.update · lastSlot 0) hE),
    hc_o.trans (congrArg (Function.update · lastSlot 0) hO),
    hc_m.trans hM⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
