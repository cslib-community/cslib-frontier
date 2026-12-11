/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.ScanAct
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Reindex
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Ring

/-!
# Shared `Minimap` Per-Subset Dynamic-Matching Rounds on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024, Section 3.4 and
Lemma 3.7], [arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1)), compiling and verifying
Stage 4b (`BaseSubtables` single-round matching and commit loops) over `MinimapBaseSubEnv`:
matching a subset's active balls in round `roundIdx` into `subTab[subIdx]` and scratch buffer
`bufTab` (`matchRoundLoopProg`), and committing matched balls and bins out of the active bitmask
(`commitRoundLoopProg`). The multi-round loop (`runRoundLoopProg`) and outer `subTab`
initialization loop (`initBaseSubtablesGenProg`) are realized in `MinimapInit.BaseSubtablesBuild`;
transition/relocation stages and the full dynamic dictionary tree remain open under `#5349`. The
`WordEncoding` wrapper, validity bundle, and Word-RAM realizations here are original formalization
infrastructure.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapBaseSubEnv`: `21`-word
  layout descriptor extending `MinimapScanEnv` with scratch buffer offset `bufOff`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.encMinimapBaseSubEnv`: faithful
  `21`-word embedding for `WordEncoding MinimapBaseSubEnv`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapBaseSubEnv.writeRegion`:
  memory-word footprint modified during Stage 4b.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapBaseSubEnv.Valid`: layout,
  bit-width, and pairwise slice-disjointness validity extending `MinimapScanEnv.Valid`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.matchRoundStepProg`,
  `MatchRoundStepPre`, `matchRoundLoopProg`: single-round ball-matching step and bounded loop.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.commitRoundStepProg`,
  `CommitRoundStepPre`, `commitRoundLoopProg`: active-bitmask commit step and bounded loop.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_matchRoundLoop`,
  `matchRoundLoopProg_ft`, `frontier_matchRoundStep`, `memoryCost_matchRoundStep_pos`,
  `clientResult_matchRoundStep`, `clientState_matchRoundStep_wf_elem`: `Realizes .exact`,
  `Memory.FramedTriple`, frontier/element-table invariance, cost positivity, and return-value
  specs for single-round matching (`matchRoundStepProg` / `matchRoundLoopProg`).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_commitRoundLoop`,
  `commitRoundLoopProg_ft`, `frontier_commitRoundStep`, `clientResult_commitRoundStep`,
  `clientState_commitRoundStep_wf_elem`: `Realizes .exact`, `Memory.FramedTriple`, and
  frontier/element-table/return-value invariance for committing a round (`commitRoundStepProg` /
  `commitRoundLoopProg`).
* `MinimapBaseSubEnv.Valid.mmTabBitOff_le_subTabOff`,
  `MinimapBaseSubEnv.Valid.subTab_entry_in_tables`, `MinimapBaseSubEnv.Valid.subTab_entry_lt`,
  `MinimapBaseSubEnv.bufEndBit_le_writeEnd`, `MinimapBaseSubEnv.writeEndBit_le_endBit`,
  `MinimapBaseSubEnv.Valid.frontier_writeEnd`, `strided_entry_lt`,
  `MinimapBaseSubEnv.Valid.elem_entry_lt`,
  `MinimapBaseSubEnv.scheme_entry_lt`, `MinimapBaseSubEnv.Valid.buf_entry_lt`,
  `MinimapBaseSubEnv.act_entry_lt`, `MinimapBaseSubEnv.Valid.slotBits_le_w`,
  `MinimapBaseSubEnv.actEndBit_le_writeEnd`, `MinimapBaseSubEnv.Valid.roundFacts`,
  `readBitsAt_base_ft`, `writeBitsAt_base_ft`, `scanCircle_at_round`,
  `preserve_elem_of_disj`, `MinimapBaseSubEnv.preserve_scheme_of_disj`:
  shared layout bounds, framed bit-access wrappers, circular-scan round equation, and
  disjoint-write preservation lemmas over `MinimapBaseSubEnv`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.Tactic
open Finset

/-! ### 1. Environment wrapper, layout validity, and shared framed helpers -/

/-- Runtime descriptor extending `MinimapScanEnv` with scratch round-buffer offset `bufOff`
(`nLeaf` entries of `slotBits` bits) for Stage 4b (`BaseSubtables`). -/
structure MinimapBaseSubEnv where
  /-- Circle-scan and active-mask environment (`20` words). -/
  scan : MinimapScanEnv
  /-- Bit offset of scratch `nLeaf` slot/target buffer (`slotBits` bits/entry). -/
  bufOff : ℕ
  deriving DecidableEq

/-- Faithful `21`-word encoding of `MinimapBaseSubEnv`. -/
word_enc_structure encMinimapBaseSubEnv : MinimapBaseSubEnv where
  scan : encMinimapScanEnv, bufOff : wordWords

instance : WordEncoding MinimapBaseSubEnv := ⟨21, encMinimapBaseSubEnv⟩

/-- Underlying minimap parameter record (`mm`). -/
abbrev MinimapBaseSubEnv.mm (env : MinimapBaseSubEnv) : MinimapEnv :=
  env.scan.elem.base.ctx.env
/-- Bit-packed table layout (`rep`). -/
abbrev MinimapBaseSubEnv.rep (env : MinimapBaseSubEnv) : MinimapReplaceLayout :=
  env.scan.elem.base.ctx.layout
/-- Bit-width of `choose` table entries. -/
abbrev MinimapBaseSubEnv.chooseUn (env : MinimapBaseSubEnv) : ℕ := env.scan.elem.base.chooseUn
/-- Bit-width of `elem` table entries. -/
abbrev MinimapBaseSubEnv.idBits (env : MinimapBaseSubEnv) : ℕ := env.scan.elem.idBits
/-- Bit offset of the `elem` lookup table. -/
abbrev MinimapBaseSubEnv.elemOff (env : MinimapBaseSubEnv) : ℕ := env.scan.elem.elemOff
/-- Bit offset of the active-item bitmask `act`. -/
abbrev MinimapBaseSubEnv.actOff (env : MinimapBaseSubEnv) : ℕ := env.scan.actOff
/-- Bit offset of the sampled `scheme` array. -/
abbrev MinimapBaseSubEnv.schemeOff (env : MinimapBaseSubEnv) : ℕ := env.scan.schemeOff
/-- End bit offset of the scratch round buffer `bufTab`. -/
@[expose] def MinimapBaseSubEnv.bufEndBit (env : MinimapBaseSubEnv) : ℕ :=
  env.bufOff + env.scan.elem.base.ctx.env.nLeaf * env.scan.elem.base.ctx.layout.slotBits
/-- Highest bit offset written during Stage 4b (`ScanAct` writable slices plus `bufTab`). -/
@[expose] def MinimapBaseSubEnv.writeEndBit (env : MinimapBaseSubEnv) : ℕ :=
  max env.scan.writeEndBit env.bufEndBit
/-- Highest bit offset touched (read or written, including `schemeSlice`) during Stage 4b. -/
@[expose] def MinimapBaseSubEnv.endBit (env : MinimapBaseSubEnv) : ℕ :=
  max env.writeEndBit env.scan.schemeEndBit

attribute [local wram_arith] MinimapBaseSubEnv.bufEndBit MinimapBaseSubEnv.writeEndBit
  MinimapBaseSubEnv.endBit MinimapScanEnv.schemeEndBit MinimapScanEnv.actEndBit
  MinimapScanEnv.writeEndBit MinimapScanEnv.endBit MinimapElemEnv.writeEndBit
  MinimapElemEnv.elemEndBit MinimapInitEnv.writeEndBit mmTablesEndOff mmRelocOff
  mmTransMetaOff mmLookupEndOff mmSubTabOff DisjointIntervals
  MinimapBaseSubEnv.chooseUn MinimapBaseSubEnv.idBits MinimapBaseSubEnv.elemOff
  MinimapBaseSubEnv.actOff MinimapBaseSubEnv.schemeOff MinimapBaseSubEnv.bufOff
/-- Conservative word footprint (`Set.Ico streamBase (streamBase + packedWords writeEndBit 1 w)`)
covering Stage 4b writes (leaving bits in `[writeEndBit, endBit)` untouched; word-level
disjointness from `schemeSlice` additionally requires `packedWords env.writeEndBit 1 w * w ≤
env.schemeOff`). -/
@[expose] def MinimapBaseSubEnv.writeRegion (env : MinimapBaseSubEnv) : Set ℕ :=
  Set.Ico env.mm.streamBase (env.mm.streamBase + packedWords env.writeEndBit 1 env.mm.w)

/-- Complete pairwise slice-disjointness and memory-bound validity predicate extending
`MinimapScanEnv.Valid` for Stage 4b and downstream base-subtable construction. -/
structure MinimapBaseSubEnv.Valid (env : MinimapBaseSubEnv) (X : ℕ) (frontier : ℕ) : Prop extends
    toScanValid : env.scan.Valid X frontier where
  /-- Sampled `scheme` and lookup/transition/relocation tables occupy disjoint bit intervals. -/
  scheme_tables_disjoint : DisjointIntervals env.schemeOff env.scan.schemeEndBit
    env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep)
  /-- Sampled `scheme` and persistent `chooseTab` occupy disjoint bit intervals. -/
  scheme_choose_disjoint : DisjointIntervals env.schemeOff env.scan.schemeEndBit
    env.scan.elem.base.chooseOff env.scan.elem.base.chooseEndBit
  /-- Sampled `scheme` and scratch `elemTab` occupy disjoint bit intervals. -/
  scheme_elem_disjoint : DisjointIntervals env.schemeOff env.scan.schemeEndBit
    env.elemOff env.scan.elem.elemEndBit
  /-- Sampled `scheme` and scratch `actTab` occupy disjoint bit intervals. -/
  scheme_act_disjoint :
    DisjointIntervals env.schemeOff env.scan.schemeEndBit env.actOff env.scan.actEndBit
  /-- Sampled `scheme` and scratch `bufTab` occupy disjoint bit intervals. -/
  scheme_buf_disjoint :
    DisjointIntervals env.schemeOff env.scan.schemeEndBit env.bufOff env.bufEndBit
  /-- Lookup/transition/relocation tables and scratch `elemTab` occupy disjoint bit intervals. -/
  tables_elem_disjoint : DisjointIntervals env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep)
    env.elemOff env.scan.elem.elemEndBit
  /-- Lookup/transition/relocation tables and scratch `bufTab` occupy disjoint bit intervals. -/
  tables_buf_disjoint : DisjointIntervals env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep)
    env.bufOff env.bufEndBit
  /-- Persistent `chooseTab` and scratch `actTab` occupy disjoint bit intervals. -/
  choose_act_disjoint : DisjointIntervals env.scan.elem.base.chooseOff
    env.scan.elem.base.chooseEndBit env.actOff env.scan.actEndBit
  /-- Persistent `chooseTab` and scratch `bufTab` occupy disjoint bit intervals. -/
  choose_buf_disjoint : DisjointIntervals env.scan.elem.base.chooseOff
    env.scan.elem.base.chooseEndBit env.bufOff env.bufEndBit
  /-- Scratch `elemTab` and scratch `bufTab` occupy disjoint bit intervals. -/
  elem_buf_disjoint :
    DisjointIntervals env.elemOff env.scan.elem.elemEndBit env.bufOff env.bufEndBit
  /-- Scratch `actTab` and scratch `bufTab` occupy disjoint bit intervals. -/
  act_buf_disjoint : DisjointIntervals env.actOff env.scan.actEndBit env.bufOff env.bufEndBit
  /-- Total Stage 4b bit length (including `schemeSlice`) fits in a machine word. -/
  baseEndBit_fits : Fits env.mm.w env.endBit
  /-- Allocated bitstream words (including `schemeSlice`) lie strictly below `frontier`. -/
  baseFrontier_le : env.mm.streamBase + packedWords env.endBit 1 env.mm.w ≤ frontier

private theorem MinimapBaseSubEnv.scan_writeEnd_le (env : MinimapBaseSubEnv) :
    env.scan.writeEndBit ≤ env.writeEndBit := le_max_left _ _

/-- Bit-region upper bound `bufEndBit ≤ writeEndBit`. -/
theorem MinimapBaseSubEnv.bufEndBit_le_writeEnd (env : MinimapBaseSubEnv) :
    env.bufEndBit ≤ env.writeEndBit := le_max_right _ _

/-- Bit-region upper bound `writeEndBit ≤ endBit`. -/
theorem MinimapBaseSubEnv.writeEndBit_le_endBit (env : MinimapBaseSubEnv) :
    env.writeEndBit ≤ env.endBit := le_max_left _ _

/-- Allocated frontier bound covering `writeEndBit` words. -/
theorem MinimapBaseSubEnv.Valid.frontier_writeEnd {env : MinimapBaseSubEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : env.mm.streamBase + packedWords env.writeEndBit 1 env.mm.w ≤ fr :=
  (Nat.add_le_add_left
    (BitPackedArray.packedWords_mono env.writeEndBit_le_endBit (le_refl 1)) _).trans
    hv.baseFrontier_le

/-- Two-dimensional strided bit-index bound below `bnd`. -/
theorem strided_entry_lt {base n₁ n₂ w bnd i₁ i₂ : ℕ} (hi₁ : i₁ < n₁) (hi₂ : i₂ < n₂)
    (hw : 0 < w) (hb : base + n₁ * n₂ * w ≤ bnd) : base + (i₁ * n₂ + i₂) * w < bnd := by
  have := StrideOmega.mul_add_le_of_lt (s := n₂) hi₁
  have := StrideOmega.mul_add_le_of_lt (s := w) (by omega : i₁ * n₂ + i₂ < n₁ * n₂)
  omega

/-- Lower offset bound from `mmTabBitOff` to `subTabOff` for a valid base-subtables layout. -/
theorem MinimapBaseSubEnv.Valid.mmTabBitOff_le_subTabOff {env : MinimapBaseSubEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : env.mm.mmTabBitOff ≤ env.mm.subTabOff := by
  rw [hv.subTabOff_eq]
  exact Nat.le_add_right _ _

/-- Bit-range containment of `subTab[subIdx, a]` inside `[mmTabBitOff, mmTablesEndOff)`. -/
theorem MinimapBaseSubEnv.Valid.subTab_entry_in_tables {env : MinimapBaseSubEnv}
    {X fr subIdx a : ℕ} (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn)
    (ha : a < env.mm.uLeaf) :
    env.mm.mmTabBitOff ≤ env.mm.subTabOff + (subIdx * env.mm.uLeaf + a) * env.mm.subEntryBits ∧
    env.mm.subTabOff + (subIdx * env.mm.uLeaf + a) * env.mm.subEntryBits +
      env.mm.subEntryBits ≤ mmTablesEndOff env.mm env.rep := by
  have ⟨_, hhi⟩ := hv.toScanValid.subTab_hi_le_tables hsub
  have hm := StrideOmega.mul_add_le_of_lt (s := env.mm.subEntryBits) ha
  have hlo_tab := hv.mmTabBitOff_le_subTabOff
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hm hhi hlo_tab ⊢
  rw [Nat.add_mul]
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hhi
  exact ⟨by omega, by omega⟩

/-- Subtable bit position `(subIdx, u)` lies strictly below `writeEndBit`. -/
theorem MinimapBaseSubEnv.Valid.subTab_entry_lt {env : MinimapBaseSubEnv}
    {X fr subIdx u : ℕ} (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn)
    (hu : u < env.mm.uLeaf) : env.mm.subTabOff + (subIdx * env.mm.uLeaf + u) *
        env.mm.subEntryBits < env.writeEndBit := by
  have h1 := StrideOmega.mul_add_le_of_lt (s := env.mm.subEntryBits) hu
  have h2 := (hv.toScanValid.subTab_hi_le_tables hsub).2
  have := hv.toScanValid.subEntryBits_pos
  have := env.scan_writeEnd_le
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [Nat.add_mul]
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at h2
  wram_omega [le_max_left (mmTablesEndOff env.scan.elem.base.ctx.env env.scan.elem.base.ctx.layout)
      env.scan.elem.base.chooseEndBit,
    le_max_left env.scan.elem.base.writeEndBit env.scan.elem.elemEndBit,
    le_max_left env.scan.elem.writeEndBit env.scan.actEndBit]

/-- Element-table bit position `(subIdx, r)` lies strictly below `endBit`. -/
theorem MinimapBaseSubEnv.Valid.elem_entry_lt {env : MinimapBaseSubEnv}
    {X fr subIdx r : ℕ} (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn)
    (hr : r < env.mm.nLeaf) : env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits <
      env.endBit :=
  strided_entry_lt hsub hr hv.idBits_pos
    (((le_max_right _ _).trans (le_max_left _ _)).trans
      (env.scan_writeEnd_le.trans env.writeEndBit_le_endBit))

/-- Scheme-slice bit position `(rnd, z)` lies strictly below `endBit`. -/
theorem MinimapBaseSubEnv.scheme_entry_lt (env : MinimapBaseSubEnv)
    {rnd z : ℕ} (hrnd : rnd < env.mm.uLeaf) (hz : z < env.mm.uLeaf + env.mm.nLeaf) :
    env.schemeOff + (rnd * (env.mm.uLeaf + env.mm.nLeaf) + z) * (env.idBits + 1) < env.endBit :=
  strided_entry_lt hrnd hz (Nat.succ_pos _) (le_max_right _ _)

/-- Scratch-buffer bit position `r` lies strictly below `writeEndBit`. -/
theorem MinimapBaseSubEnv.Valid.buf_entry_lt {env : MinimapBaseSubEnv}
    {X fr r : ℕ} (hv : env.Valid X fr) (hr : r < env.mm.nLeaf) :
    env.bufOff + r * env.rep.slotBits < env.writeEndBit := by
  have := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hr
  have := hv.two_le_slotBits hv.nLeaf_pos
  have := env.bufEndBit_le_writeEnd
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  wram_omega

/-- Active-bitmask entry `z` lies strictly below `endBit`. -/
theorem MinimapBaseSubEnv.act_entry_lt (env : MinimapBaseSubEnv)
    {z : ℕ} (hz : z < env.mm.uLeaf + env.mm.nLeaf) : env.actOff + z < env.endBit :=
  (Nat.add_lt_add_left hz env.actOff).trans_le
    ((le_max_right _ _).trans (env.scan_writeEnd_le.trans env.writeEndBit_le_endBit))

/-- Buffer slot width `slotBits` fits inside machine word width `w`. -/
theorem MinimapBaseSubEnv.Valid.slotBits_le_w {env : MinimapBaseSubEnv}
    {X fr : ℕ} (hv : env.Valid X fr) : env.rep.slotBits ≤ env.mm.w :=
  hv.three_slotBits_le_w.trans' (Nat.le_mul_of_pos_left _ (by decide))

/-- Bit-region upper bound `actEndBit ≤ writeEndBit`. -/
theorem MinimapBaseSubEnv.actEndBit_le_writeEnd (env : MinimapBaseSubEnv) :
    env.scan.actEndBit ≤ env.writeEndBit :=
  (le_max_right env.scan.elem.writeEndBit env.scan.actEndBit).trans
    (le_max_left env.scan.writeEndBit env.bufEndBit)

/-- Framed triple for reading `width` bits at `bitPos < env.endBit`. -/
theorem readBitsAt_base_ft {env : MinimapBaseSubEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) {bitPos width : ℕ} (hpos : bitPos < env.endBit) :
    Memory.FramedTriple env.mm.w s (readBitsAtGenProg ⟨env.mm.streamBase, bitPos, width, env.mm.w⟩)
      2 ∅ fun r t => r = readBitsAt env.mm.streamBase bitPos width env.mm.w s.mem ∧ t = s :=
  readBitsAtGenProg_framedTriple rfl hv.w_pos hpos hv.baseFrontier_le

/-- Framed triple for writing `val` across `width` bits at `bitPos < env.writeEndBit`. -/
theorem writeBitsAt_base_ft {env : MinimapBaseSubEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    {bitPos width val : ℕ} (hkw : width ≤ env.mm.w) (hpos : bitPos < env.writeEndBit) :
    Memory.FramedTriple env.mm.w s
      (writeBitsAtGenProg (⟨env.mm.streamBase, bitPos, width, env.mm.w⟩, val)) 4 env.writeRegion
      fun r t =>
        r = () ∧ t = ⟨writeBitsAt env.mm.streamBase bitPos width env.mm.w s.mem val, s.frontier⟩ :=
  writeBitsAtGenProg_framedTriple_unit hkw hpos hwf hv.frontier_writeEnd

/-- Derived machine-word and bit-width inequalities from `MinimapBaseSubEnv.Valid`. -/
theorem MinimapBaseSubEnv.Valid.roundFacts {env : MinimapBaseSubEnv}
    {X fr : ℕ} (hv : env.Valid X fr) :
    1 < 2 ^ env.mm.w ∧ 0 < 2 ^ env.mm.w ∧ env.mm.uLeaf < 2 ^ env.mm.w ∧
    env.mm.nLeaf < 2 ^ env.mm.w ∧ env.mm.uLeaf + env.mm.nLeaf < 2 ^ env.mm.w ∧
    env.chooseUn < 2 ^ env.mm.w ∧ 1 ≤ env.idBits ∧ 1 ≤ env.mm.subEntryBits ∧
    2 ≤ env.rep.slotBits ∧ env.rep.slotBits ≤ env.mm.w ∧ Fits env.mm.w env.endBit ∧
    env.mm.w < 2 ^ env.mm.w ∧ 2 * env.mm.nLeaf ≤ env.mm.uLeaf ∧ 1 ≤ env.mm.nLeaf ∧
    env.idBits + 1 ≤ env.mm.w ∧ 6 ≤ env.mm.w :=
  ⟨(by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right two_pos hv.w_pos), Nat.pow_pos two_pos,
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv.uLeaf_add_nLeaf_lt_pow,
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hv.uLeaf_add_nLeaf_lt_pow,
    hv.uLeaf_add_nLeaf_lt_pow, hv.chooseUn_lt_pow_w,
    hv.idBits_pos, hv.toScanValid.subEntryBits_pos, hv.two_le_slotBits hv.nLeaf_pos,
    hv.slotBits_le_w, hv.baseEndBit_fits, Nat.lt_two_pow_self, hv.two_mul_nLeaf_le_uLeaf,
    hv.nLeaf_pos, hv.idBits_succ_le_w, hv.six_le_w⟩

private theorem readBitsAt_base_ft_val {env : MinimapBaseSubEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) {bitPos width val : ℕ} (hpos : bitPos < env.endBit)
    (heq : readBitsAt env.mm.streamBase bitPos width env.mm.w s.mem = val) :
    Memory.FramedTriple env.mm.w s (readBitsAtGenProg ⟨env.mm.streamBase, bitPos, width, env.mm.w⟩)
      2 ∅ fun r t => r = val ∧ t = s :=
  (readBitsAt_base_ft hv hpos).mono le_rfl fun _ _ h => ⟨h.1.trans heq, h.2⟩

private def reindexLeftIx {m₁ m₂ n : ℕ} (ix : Fin m₁ → Fin m₂) : Fin (m₁ + n) → Fin (m₂ + n) :=
  Fin.addCases (fun i => (ix i).castAdd n) (fun j => Fin.natAdd m₂ j)

private theorem encode_reindexLeft {ε δ γ : Type} [WordEncoding ε] [WordEncoding δ] [WordEncoding γ]
    (g : ε → δ) {ix : Fin (WordEncoding.width δ) → Fin (WordEncoding.width ε)}
    (hg : ∀ e i, WordEncoding.encode (g e) i = WordEncoding.encode e (ix i))
    (ec : ε × γ) (i : Fin (WordEncoding.width (δ × γ))) :
    WordEncoding.encode (g ec.1, ec.2) i = WordEncoding.encode ec (reindexLeftIx ix i) := by
  rcases ec with ⟨e, c⟩
  change appendWords WordEncoding.encode WordEncoding.encode (g e, c) i =
    appendWords WordEncoding.encode WordEncoding.encode (e, c) (reindexLeftIx ix i)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [reindexLeftIx, appendWords_castAdd, hg e j]
  · simp [reindexLeftIx, appendWords_natAdd]

private theorem realizes_pullbackWords {δ₁ δ₂ α : Type}
    [WordEncoding δ₁] [WordEncoding δ₂] [WordEncoding α] {p : δ₁ → Memory.Prog α} (g : δ₂ → δ₁)
    (ix : Fin (WordEncoding.width δ₁) → Fin (WordEncoding.width δ₂))
    {safe₁ : ℕ → δ₁ → Memory.State → Prop} {safe₂ : ℕ → δ₂ → Memory.State → Prop}
    (hp : Realizes .exact p WordEncoding.encode WordEncoding.encode safe₁ (fun _ _ => 0))
    (hw : ∀ d i, WordEncoding.encode (g d) i = WordEncoding.encode d (ix i))
    (hsafe : ∀ w d s, safe₂ w d s → safe₁ w (g d) s) :
    Realizes .exact (fun d => p (g d)) WordEncoding.encode WordEncoding.encode
      safe₂ (fun _ _ => 0) :=
  (hp.reindex g WordEncoding.encode ix hw).consequence_valid fun w d s _ _ _ h => hsafe w d s h

private abbrev SchemeRep (env : MinimapBaseSubEnv)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf) (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase (env.schemeOff +
    i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1))) (env.idBits + 1) env.mm.w
    (env.mm.uLeaf + env.mm.nLeaf) (scheme i) mem

private abbrev ActARep (env : MinimapBaseSubEnv) (A : Finset (Fin env.mm.uLeaf))
    (mem : ℕ → ℕ) : Prop :=
  ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w mem =
    if u ∈ A then 1 else 0

private abbrev ActBRep (env : MinimapBaseSubEnv) (B : Finset (Fin env.mm.nLeaf))
    (mem : ℕ → ℕ) : Prop :=
  ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
    env.mm.w mem = if b ∈ B then 1 else 0

private abbrev BufRmRep (env : MinimapBaseSubEnv)
    (rm : Fin env.mm.nLeaf → Option (Fin env.mm.nLeaf)) (mem : ℕ → ℕ) : Prop :=
  ∀ r : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.bufOff + r.val * env.rep.slotBits)
    env.rep.slotBits env.mm.w mem = match rm r with | none => 0 | some b => 1 + b.val

private abbrev SubTabWriteAt (env : MinimapBaseSubEnv)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf) {X fr subIdx roundIdx k : ℕ}
    (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (hk : k < env.mm.nLeaf) (mem : ℕ → ℕ) : Prop :=
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
    ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
  let a := S.val.orderEmbOfFin S.property ⟨k, hk⟩
  ∀ b : Fin env.mm.nLeaf, DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩)
      (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).1
      (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).2 a = some b →
    readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val) *
      env.mm.subEntryBits) env.mm.subEntryBits env.mm.w mem = 1 + k + env.mm.nLeaf * b.val

private abbrev StepDisjFrom (env : MinimapBaseSubEnv)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf) {X fr subIdx roundIdx k : ℕ}
    (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (hk : k < env.mm.nLeaf) (t t' : Memory.State) : Prop :=
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
    ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
  let a := S.val.orderEmbOfFin S.property ⟨k, hk⟩
  ∀ off width, (off + width ≤ env.bufOff + k * env.rep.slotBits ∨
    env.bufOff + (k + 1) * env.rep.slotBits ≤ off) →
    ((DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩)
      (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).1
      (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).2 a).isSome →
      off + width ≤ env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val) * env.mm.subEntryBits ∨
      env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val + 1) * env.mm.subEntryBits ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t'.mem =
      readBitsAt env.mm.streamBase off width env.mm.w t.mem

/-! ### 2. Single-round ball-matching loop (`matchRoundLoopProg`) -/

private structure RoundStepEnv where
  w : ℕ
  streamBase : ℕ
  uLeaf : ℕ
  nLeaf : ℕ
  idBits : ℕ
  subEntryBits : ℕ
  subTabOff : ℕ
  slotBits : ℕ
  elemOff : ℕ
  actOff : ℕ
  schemeOff : ℕ
  bufOff : ℕ
  deriving DecidableEq

private word_enc_structure encRoundStepEnv : RoundStepEnv where
  w : wordWords, streamBase : wordWords, uLeaf : wordWords, nLeaf : wordWords,
  idBits : wordWords, subEntryBits : wordWords, subTabOff : wordWords, slotBits : wordWords,
  elemOff : wordWords, actOff : wordWords, schemeOff : wordWords, bufOff : wordWords

private instance : WordEncoding RoundStepEnv := ⟨12, encRoundStepEnv⟩

private abbrev MinimapBaseSubEnv.toRoundStepEnv (env : MinimapBaseSubEnv) : RoundStepEnv :=
  ⟨env.mm.w, env.mm.streamBase, env.mm.uLeaf, env.mm.nLeaf, env.idBits, env.mm.subEntryBits,
    env.mm.subTabOff, env.rep.slotBits, env.elemOff, env.actOff, env.schemeOff, env.bufOff⟩

private def RoundStepHeadPre (w : ℕ) : (RoundStepEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((re, subIdx, roundIdx), r), s =>
    ∃ (env : MinimapBaseSubEnv) (X : ℕ), env.toRoundStepEnv = re ∧ env.mm.w = w ∧
      env.Valid X s.frontier ∧ subIdx < env.chooseUn ∧ roundIdx < env.mm.uLeaf ∧ r < env.mm.nLeaf

private def matchRoundHeadProg : (RoundStepEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((re, subIdx, roundIdx), r) => do
    let a ← readBitsAtGenProg
      ⟨re.streamBase, re.elemOff + (subIdx * re.nLeaf + r) * re.idBits, re.idBits, re.w⟩
    let actA ← readBitsAtGenProg ⟨re.streamBase, re.actOff + a, 1, re.w⟩
    if actA = 1 then do
      let pa ← readBitsAtGenProg ⟨re.streamBase,
        re.schemeOff + (roundIdx * (re.uLeaf + re.nLeaf) + a) * (re.idBits + 1),
        re.idBits + 1, re.w⟩
      if pa < re.uLeaf + re.nLeaf then pure (1, a, pa) else pure (0, a, 0)
    else pure (0, a, 0)

private theorem realizes_matchRoundHead :
    Realizes .exact matchRoundHeadProg WordEncoding.encode WordEncoding.encode
      RoundStepHeadPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨re, subIdx, roundIdx⟩, r⟩
    obtain ⟨env, X, hre, hew, hv, hsub, hrnd, hr⟩ := h
    subst hre hew
    obtain ⟨hw1, h0w, _, _, _, _, _, _, _, _, _, hw_pow, _, _, _, _⟩ := hv.roundFacts
    have ha_lt : readBitsAt env.mm.streamBase (env.elemOff + (subIdx * env.mm.nLeaf + r) *
        env.idBits) env.idBits env.mm.w s.mem < env.mm.uLeaf :=
      hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _
    have hel_bd := hv.elem_entry_lt hsub hr
    have ha_bd := env.act_entry_lt (ha_lt.trans_le (Nat.le_add_right _ _))
    have hsc_bd := env.scheme_entry_lt hrnd (ha_lt.trans_le (Nat.le_add_right _ _))
    have := Nat.le_mul_of_pos_right (subIdx * env.mm.nLeaf + r) hv.idBits_pos
    have := Nat.le_mul_of_pos_right (roundIdx * (env.mm.uLeaf + env.mm.nLeaf) +
      readBitsAt env.mm.streamBase (env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits)
        env.idBits env.mm.w s.mem) (Nat.succ_pos env.idBits)
    repeat rw [clientState_readBitsAtGenProg] at *
    simp only [clientResult_readBitsAtGenProg, Nat.succ_eq_add_one] at *
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.toRoundStepEnv, MinimapBaseSubEnv.mm,
      MinimapBaseSubEnv.rep, MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.idBits,
      MinimapBaseSubEnv.elemOff, MinimapBaseSubEnv.actOff, MinimapBaseSubEnv.schemeOff,
      MinimapBaseSubEnv.bufOff] at *
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, Nat.le_of_succ_le hv.idBits_succ_le_w, hel_bd,
          hv.baseFrontier_le⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, hv.w_pos, ha_bd, hv.baseFrontier_le⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, hv.idBits_succ_le_w, hsc_bd, hv.baseFrontier_le⟩
      | omega

private def matchRoundZeroBufProg : RoundStepEnv × ℕ → Memory.Prog ℕ
  | (re, r) => do
    writeBitsAtGenProg (⟨re.streamBase, re.bufOff + r * re.slotBits, re.slotBits, re.w⟩, 0)
    pure (r + 1)

private def RoundZeroPre (w : ℕ) : RoundStepEnv × ℕ → Memory.State → Prop
  | (re, r), s => ∃ (env : MinimapBaseSubEnv) (X : ℕ), env.toRoundStepEnv = re ∧ env.mm.w = w ∧
      env.Valid X s.frontier ∧ r < env.mm.nLeaf

private theorem realizes_matchRoundZeroBuf :
    Realizes .exact matchRoundZeroBufProg WordEncoding.encode WordEncoding.encode
      RoundZeroPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨re, r⟩
    obtain ⟨env, X, hre, hew, hv, hr⟩ := h
    subst hre hew
    obtain ⟨_, h0w, _, _, _, _, _, _, h2sb, hsb_w, _, _, _, _, _, _⟩ := hv.roundFacts
    have hbuf_end := (hv.buf_entry_lt hr).trans_le env.writeEndBit_le_endBit
    have := Nat.le_mul_of_pos_right r (Nat.lt_of_lt_of_le Nat.zero_lt_two h2sb)
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.toRoundStepEnv, MinimapBaseSubEnv.mm,
      MinimapBaseSubEnv.rep, MinimapBaseSubEnv.bufOff] at *
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, hsb_w, hbuf_end, hv.baseFrontier_le⟩
      | (have hlt := hv.two_nLeaf_lt_slotBits.trans_le (Nat.pow_le_pow_right two_pos hsb_w)
         omega)

private def matchRoundFinishProg : ((RoundStepEnv × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((re, subIdx), (r, a)), nextZ) =>
    if re.uLeaf ≤ nextZ ∧ nextZ < re.uLeaf + re.nLeaf then do
      writeBitsAtGenProg (⟨re.streamBase, re.subTabOff + (subIdx * re.uLeaf + a) * re.subEntryBits,
          re.subEntryBits, re.w⟩, 1 + r + re.nLeaf * (nextZ - re.uLeaf))
      writeBitsAtGenProg (⟨re.streamBase, re.bufOff + r * re.slotBits, re.slotBits, re.w⟩,
          1 + (nextZ - re.uLeaf))
      pure (r + 1)
    else matchRoundZeroBufProg (re, r)

private def RoundFinishPre (w : ℕ) : ((RoundStepEnv × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((re, subIdx), (r, a)), _), s =>
    ∃ (env : MinimapBaseSubEnv) (X : ℕ), env.toRoundStepEnv = re ∧ env.mm.w = w ∧
      env.Valid X s.frontier ∧ subIdx < env.chooseUn ∧ r < env.mm.nLeaf ∧ a < env.mm.uLeaf

private theorem matchRoundStep_val_lt {X : ℕ} {env : MinimapBaseSubEnv} {fr r b : ℕ}
    (hv : env.Valid X fr) (hr : r < env.mm.nLeaf) (hb : b < env.mm.nLeaf) :
    1 + r + env.mm.nLeaf * b < 2 ^ env.mm.w :=
  (by nlinarith : 1 + r + env.mm.nLeaf * b ≤ env.mm.nLeaf * env.mm.nLeaf).trans_lt
    (hv.subEntry_lt_pow.trans_le (Nat.pow_le_pow_right two_pos hv.subEntryBits_le_w))

private theorem realizes_matchRoundFinish :
    Realizes .exact matchRoundFinishProg WordEncoding.encode WordEncoding.encode
      RoundFinishPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen, realizes_matchRoundZeroBuf]
  all_goals
    clear hwords
    rcases d with ⟨⟨⟨re, subIdx⟩, r, a⟩, nextZ⟩
    obtain ⟨env, X, hre, hew, hv, hsub, hr, ha⟩ := h
    subst hre hew
    obtain ⟨_, h0w, _, _, _, _, _, _, h2sb, hsb_w, _, _, _, _, _, _⟩ := hv.roundFacts
    have hst_bd := (hv.subTab_entry_lt hsub ha).trans_le env.writeEndBit_le_endBit
    have hbuf_end := (hv.buf_entry_lt hr).trans_le env.writeEndBit_le_endBit
    have := Nat.le_mul_of_pos_right (subIdx * env.mm.uLeaf + a) hv.toScanValid.subEntryBits_pos
    have := Nat.le_mul_of_pos_right r (Nat.lt_of_lt_of_le Nat.zero_lt_two h2sb)
    try rw [clientState_writeBitsAtGenProg] at *
    dsimp only [BitAccessPre, RoundZeroPre, Fits, MinimapBaseSubEnv.toRoundStepEnv,
      MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.bufOff] at *
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, hv.subEntryBits_le_w, hst_bd, hv.baseFrontier_le⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, hsb_w, hbuf_end, hv.baseFrontier_le⟩
      | (have hval := matchRoundStep_val_lt (b := nextZ - env.mm.uLeaf) hv hr
           (by
             dsimp only [MinimapBaseSubEnv.mm] at *
             omega)
         dsimp only [MinimapBaseSubEnv.mm] at hval
         omega)
      | exact ⟨env, X, rfl, rfl, hv, hr⟩
      | (have hlt := hv.two_nLeaf_lt_slotBits.trans_le (Nat.pow_le_pow_right two_pos hsb_w)
         omega)

private def roundStepEnvIdx (i : Fin 12) : Fin 21 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 16 | 5 => 6
  | 6 => 8 | 7 => 10 | 8 => 17 | 9 => 19 | 10 => 18 | _ => 20

private theorem encode_toRoundStepEnv (env : MinimapBaseSubEnv)
    (i : Fin (WordEncoding.width RoundStepEnv)) : WordEncoding.encode env.toRoundStepEnv i =
      WordEncoding.encode env (roundStepEnvIdx i) := by
  fin_cases i
  all_goals rfl

private theorem encode_toRoundStep_1 (d : MinimapBaseSubEnv × ℕ)
    (i : Fin (WordEncoding.width (RoundStepEnv × ℕ))) :
    WordEncoding.encode (d.1.toRoundStepEnv, d.2) i =
      WordEncoding.encode d (reindexLeftIx roundStepEnvIdx i) :=
  encode_reindexLeft MinimapBaseSubEnv.toRoundStepEnv encode_toRoundStepEnv d i

private abbrev matchRoundHeadBase : (MinimapBaseSubEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((e, sr), r) => matchRoundHeadProg ((e.toRoundStepEnv, sr), r)

private abbrev matchRoundZeroBufBase : MinimapBaseSubEnv × ℕ → Memory.Prog ℕ :=
  fun d => matchRoundZeroBufProg (d.1.toRoundStepEnv, d.2)

private abbrev matchRoundFinishBase : ((MinimapBaseSubEnv × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((e, s), ra), nz) => matchRoundFinishProg (((e.toRoundStepEnv, s), ra), nz)

private abbrev scanCircleNextBase : MinimapBaseSubEnv × (ℕ × ℕ) → Memory.Prog ℕ :=
  fun d => scanCircleNextProg (d.1.scan, d.2)

/-- Word-RAM step matching active ball `r` of subset `subIdx` in round `roundIdx`, writing
`1 + r + n' * b` into `subTab[subIdx * U' + a]` and `1 + b` (or `0` if unmatched) into `buf[r]`. -/
def matchRoundStepProg : (MinimapBaseSubEnv × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | ((env, subIdx, roundIdx), r) => do
    let (ok, a, pa) ← matchRoundHeadBase ((env, subIdx, roundIdx), r)
    if ok = 1 then do
      let nextZ ← scanCircleNextBase (env, roundIdx, pa)
      matchRoundFinishBase (((env, subIdx), (r, a)), nextZ)
    else matchRoundZeroBufBase (env, r)

/-- Safety precondition for `matchRoundStepProg` at machine word width `w`. -/
@[expose] def MatchRoundStepPre (w : ℕ) : (MinimapBaseSubEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((env, subIdx, roundIdx), r), s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧
      subIdx < env.chooseUn ∧ roundIdx < env.mm.uLeaf ∧ r < env.mm.nLeaf

private theorem realizes_matchRoundHeadBase :
    Realizes .exact matchRoundHeadBase WordEncoding.encode WordEncoding.encode
      MatchRoundStepPre (fun _ _ => 0) :=
  (realizes_pullbackWords (fun d : (MinimapBaseSubEnv × (ℕ × ℕ)) × ℕ =>
      ((d.1.1.toRoundStepEnv, d.1.2), d.2)) (reindexLeftIx (reindexLeftIx roundStepEnvIdx))
    realizes_matchRoundHead (encode_reindexLeft
      (fun d : MinimapBaseSubEnv × (ℕ × ℕ) => (d.1.toRoundStepEnv, d.2))
      (encode_reindexLeft MinimapBaseSubEnv.toRoundStepEnv encode_toRoundStepEnv))
    fun _ ⟨⟨_, _, _⟩, _⟩ _ ⟨X, hw, hv, hs, hrnd, hr⟩ =>
      ⟨_, X, rfl, hw, hv, hs, hrnd, hr⟩).congr fun ⟨⟨_, _⟩, _⟩ => rfl

private theorem realizes_scanCircleNextBase :
    Realizes .exact scanCircleNextBase WordEncoding.encode WordEncoding.encode
      (fun w (env, roundIdx, pa) s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧
          roundIdx < env.mm.uLeaf ∧ pa < env.mm.uLeaf + env.mm.nLeaf) (fun _ _ => 0) :=
  realizes_pullbackWords (fun d : MinimapBaseSubEnv × (ℕ × ℕ) => (d.1.scan, d.2))
    (reindexLeftIx (Fin.castAdd 1)) realizes_scanCircleNext
    (encode_reindexLeft MinimapBaseSubEnv.scan fun e i => (encMinimapBaseSubEnv_scan e i).symm)
    fun _ ⟨_, _, _⟩ _ ⟨X, hw, hv, hrnd, hpa⟩ => ⟨X, hw, hv.toScanValid, hrnd, hpa⟩

private theorem realizes_matchRoundZeroBufBase :
    Realizes .exact matchRoundZeroBufBase WordEncoding.encode WordEncoding.encode
      (fun w (env, r) s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ r < env.mm.nLeaf)
      (fun _ _ => 0) :=
  realizes_pullbackWords (fun d : MinimapBaseSubEnv × ℕ => (d.1.toRoundStepEnv, d.2))
    (reindexLeftIx roundStepEnvIdx) realizes_matchRoundZeroBuf encode_toRoundStep_1
    fun _ ⟨_, _⟩ _ ⟨X, hw, hv, hr⟩ => ⟨_, X, rfl, hw, hv, hr⟩

private theorem realizes_matchRoundFinishBase :
    Realizes .exact matchRoundFinishBase WordEncoding.encode WordEncoding.encode
      (fun w (((env, subIdx), r, a), _) s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧
          subIdx < env.chooseUn ∧ r < env.mm.nLeaf ∧ a < env.mm.uLeaf) (fun _ _ => 0) :=
  (realizes_pullbackWords (fun d : ((MinimapBaseSubEnv × ℕ) × (ℕ × ℕ)) × ℕ =>
      (((d.1.1.1.toRoundStepEnv, d.1.1.2), d.1.2), d.2))
    (reindexLeftIx (reindexLeftIx (reindexLeftIx roundStepEnvIdx))) realizes_matchRoundFinish
    (encode_reindexLeft (fun d : (MinimapBaseSubEnv × ℕ) × (ℕ × ℕ) =>
        ((d.1.1.toRoundStepEnv, d.1.2), d.2))
      (encode_reindexLeft (fun d : MinimapBaseSubEnv × ℕ => (d.1.toRoundStepEnv, d.2))
        encode_toRoundStep_1))
    fun _ ⟨⟨⟨_, _⟩, _, _⟩, _⟩ _ ⟨X, hw, hv, hs, hr, ha⟩ =>
      ⟨_, X, rfl, hw, hv, hs, hr, ha⟩).congr fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl

private theorem clientState_matchRoundHeadProg (d : (RoundStepEnv × (ℕ × ℕ)) × ℕ)
    (s : Memory.State) : (Memory.spec 0).clientState s (matchRoundHeadProg d) = s := by
  rcases d with ⟨⟨re, subIdx, roundIdx⟩, r⟩
  dsimp only [matchRoundHeadProg]
  rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
    StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
    split_ifs
    all_goals rw [StateTransitionSpec.clientState_pure]
  · rw [StateTransitionSpec.clientState_pure]

private theorem matchRoundHead_result (env : MinimapBaseSubEnv) (subIdx roundIdx r : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (matchRoundHeadBase ((env, subIdx, roundIdx), r)) =
      let a := readBitsAt env.mm.streamBase
        (env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits) env.idBits env.mm.w s.mem
      if readBitsAt env.mm.streamBase (env.actOff + a) 1 env.mm.w s.mem = 1 then
        let pa := readBitsAt env.mm.streamBase (env.schemeOff + (roundIdx *
          (env.mm.uLeaf + env.mm.nLeaf) + a) * (env.idBits + 1)) (env.idBits + 1) env.mm.w s.mem
        if pa < env.mm.uLeaf + env.mm.nLeaf then (1, a, pa) else (0, a, 0)
      else (0, a, 0) := by
  dsimp only [matchRoundHeadBase, matchRoundHeadProg, MinimapBaseSubEnv.toRoundStepEnv]
  rw [StateTransitionSpec.clientResult_bind, clientResult_readBitsAtGenProg,
    clientState_readBitsAtGenProg, StateTransitionSpec.clientResult_bind,
    clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg]
  dsimp only
  split_ifs with hact hpa
  all_goals first
    | exact StateTransitionSpec.clientResult_pure _ _
    | (rw [StateTransitionSpec.clientResult_bind, clientResult_readBitsAtGenProg, ite_eq_left hpa]
       exact StateTransitionSpec.clientResult_pure _ _)
    | (rw [StateTransitionSpec.clientResult_bind, clientResult_readBitsAtGenProg, ite_eq_right hpa]
       exact StateTransitionSpec.clientResult_pure _ _)

private theorem realizes_matchRoundStep :
    Realizes .exact matchRoundStepProg WordEncoding.encode WordEncoding.encode
      MatchRoundStepPre (fun _ _ => 0) := by
  realize [realizes_matchRoundHeadBase, realizes_scanCircleNextBase,
    realizes_matchRoundFinishBase, realizes_matchRoundZeroBufBase]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, subIdx, roundIdx⟩, r⟩
    obtain ⟨X, hew, hv, hsub, hrnd, hr⟩ := h
    subst hew
    have ha_lt : readBitsAt env.mm.streamBase (env.elemOff + (subIdx * env.mm.nLeaf + r) *
        env.idBits) env.idBits env.mm.w s.mem < env.mm.uLeaf :=
      hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _
    try rw [show matchRoundHeadBase ((env, subIdx, roundIdx), r) =
        matchRoundHeadProg ((env.toRoundStepEnv, subIdx, roundIdx), r) from rfl,
      clientState_matchRoundHeadProg] at *
    try rw [matchRoundHead_result] at *
    try rw [show scanCircleNextBase (env, roundIdx, _) =
        scanCircleNextProg (env.scan, roundIdx, _) from rfl,
      clientState_scanCircleNextProg] at *
    dsimp only at *
    try split_ifs at *
    all_goals first
      | exact Nat.one_lt_pow hv.w_pos.ne' (by decide)
      | exact ⟨X, rfl, hv, hsub, hrnd, hr⟩
      | exact ⟨X, rfl, hv, hrnd, by assumption⟩
      | exact ⟨X, rfl, hv, hsub, hr, ha_lt⟩
      | exact ⟨X, rfl, hv, hr⟩

/-- Bounded loop running `fuel` steps of `matchRoundStepProg` from index `r₀`. -/
@[expose] def matchRoundLoopProg : ((MinimapBaseSubEnv × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | ((esr, r₀), fuel) => iterate matchRoundStepProg esr fuel r₀

/-- `matchRoundStepProg` executes at least one memory step. -/
theorem memoryCost_matchRoundStep_pos (d : MinimapBaseSubEnv × (ℕ × ℕ)) (r : ℕ)
    (s : Memory.State) : 1 ≤ memoryCost (matchRoundStepProg (d, r)) s := by
  prog_cost [matchRoundStepProg, matchRoundHeadBase, matchRoundHeadProg,
    memoryCost_readBitsAtGenProg]

/-- Uniform `Realizes .exact` certificate for `matchRoundLoopProg`. -/
theorem realizes_matchRoundLoop :
    Realizes .exact matchRoundLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((esr, r₀), fuel) s =>
        iterationSafe matchRoundStepProg MatchRoundStepPre w esr fuel r₀ s) (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_matchRoundStep
    fun _ _ => memoryCost_matchRoundStep_pos _ _ _

/-- `matchRoundStepProg` preserves the memory frontier. -/
theorem frontier_matchRoundStep {d a t} :
    ((Memory.spec 0).clientState t (matchRoundStepProg (d, a))).frontier = t.frontier := by
  rcases d with ⟨env, subIdx, roundIdx⟩
  dsimp only [matchRoundStepProg, matchRoundHeadBase, scanCircleNextBase,
    matchRoundFinishBase, matchRoundFinishProg, matchRoundZeroBufBase, matchRoundZeroBufProg]
  rw [StateTransitionSpec.clientState_bind, clientState_matchRoundHeadProg]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_scanCircleNextProg]
    split_ifs
    all_goals repeat rw [StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg]
    all_goals rw [StateTransitionSpec.clientState_pure]
  · rw [StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg,
      StateTransitionSpec.clientState_pure]

/-- `matchRoundStepProg` always returns `k + 1`. -/
theorem clientResult_matchRoundStep (d : MinimapBaseSubEnv × (ℕ × ℕ)) (k : ℕ)
    (t : Memory.State) :
    (Memory.spec 0).clientResult t (matchRoundStepProg (d, k)) = k + 1 := by
  rcases d with ⟨env, subIdx, roundIdx⟩
  dsimp only [matchRoundStepProg, matchRoundHeadBase, scanCircleNextBase,
    matchRoundFinishBase, matchRoundFinishProg, matchRoundZeroBufBase, matchRoundZeroBufProg]
  rw [StateTransitionSpec.clientResult_bind]
  split_ifs
  · rw [StateTransitionSpec.clientResult_bind]
    split_ifs
    · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_pure]
    · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]

private abbrev MatchStepPost (env : MinimapBaseSubEnv) (subIdx r : ℕ) (a : Fin env.mm.uLeaf)
    (rm : Option (Fin env.mm.nLeaf)) (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop :=
  res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
  readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits)
    env.rep.slotBits env.mm.w s'.mem = (match rm with | none => 0 | some b => 1 + b.val) ∧
  (∀ b : Fin env.mm.nLeaf, rm = some b → readBitsAt env.mm.streamBase
    (env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val) * env.mm.subEntryBits)
    env.mm.subEntryBits env.mm.w s'.mem = 1 + r + env.mm.nLeaf * b.val) ∧
  (∀ off width, (off + width ≤ env.bufOff + r * env.rep.slotBits ∨
    env.bufOff + (r + 1) * env.rep.slotBits ≤ off) → (rm.isSome →
    off + width ≤ env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val) * env.mm.subEntryBits ∨
    env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val + 1) * env.mm.subEntryBits ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem)

private theorem matchRoundLoop_subTab_disj_buf {X fr subIdx : ℕ} {env : MinimapBaseSubEnv}
    (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn)
    (u : Fin env.mm.uLeaf) : env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
        env.mm.subEntryBits + env.mm.subEntryBits ≤ env.bufOff ∨
    env.bufEndBit ≤ env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
        env.mm.subEntryBits := by
  obtain ⟨_, hhi⟩ := hv.toScanValid.subTab_hi_le_tables hsub
  have hm := StrideOmega.mul_add_le_of_lt (s := env.mm.subEntryBits) u.isLt
  have hlo : env.mm.mmTabBitOff ≤ env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
      env.mm.subEntryBits := by
    have := hv.subTabOff_eq
    dsimp only [MinimapBaseSubEnv.mm] at *
    wram_omega
  have hdb := hv.tables_buf_disjoint
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  simp only [Nat.add_mul, Nat.one_mul] at hhi hlo hm ⊢
  wram_omega

private theorem matchRoundStepProg_ft_writeSub {X subIdx r : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hr : r < env.mm.nLeaf) (a : Fin env.mm.uLeaf)
    (b : Fin env.mm.nLeaf) :
    let val := 1 + r + env.mm.nLeaf * b.val
    let p1 := writeBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val) *
      env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem val
    let p2 := writeBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits)
      env.rep.slotBits env.mm.w p1 (1 + b.val)
    MatchStepPost env subIdx r a (some b) s (r + 1) ⟨p2, s.frontier⟩ := by
  have hmul_a := StrideOmega.mul_add_le_of_lt (s := env.mm.subEntryBits) a.isLt
  have hr1 := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwf hv.subEntryBits_le_w
    (lo := env.mm.subTabOff + subIdx * env.mm.uLeaf * env.mm.subEntryBits)
    (hi := env.mm.subTabOff + (subIdx + 1) * env.mm.uLeaf * env.mm.subEntryBits)
    (bitPos := env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val) * env.mm.subEntryBits)
    (width := env.mm.subEntryBits) (val := 1 + r + env.mm.nLeaf * b.val)
    (by
      simp only [Nat.add_mul]
      omega)
    (by
      simp only [Nat.add_mul, Nat.one_mul] at hmul_a ⊢
      omega)
  have hbuf_hi : env.bufOff + r * env.rep.slotBits + env.rep.slotBits ≤ env.bufEndBit := by
    have := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hr
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    wram_omega
  have hr2 := writeBitsAt_region_step env.mm.streamBase env.mm.w (s := ⟨_, s.frontier⟩)
    hv.w_pos hr1.1 hv.slotBits_le_w (lo := env.bufOff) (hi := env.bufEndBit)
    (bitPos := env.bufOff + r * env.rep.slotBits) (width := env.rep.slotBits) (val := 1 + b.val)
    (Nat.le_add_right _ _) hbuf_hi
  have hdisj := matchRoundLoop_subTab_disj_buf hv hsub a
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  have hb_lt : 1 + b.val < 2 ^ env.rep.slotBits :=
    (Nat.lt_succ_of_le (by omega : 1 + b.val ≤ 2 * env.mm.nLeaf)).trans hv.two_nLeaf_lt_slotBits
  refine ⟨rfl, hr2.1, rfl, hr2.2.2.1 hb_lt, fun b' hb' => ?_,
    fun off wid db ds => (hr2.2.2.2.1 off wid (by
      simp only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at db ⊢
      exact db)).trans (hr1.2.2.2.1 off wid (by
      simp only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at ds ⊢
      exact ds rfl))⟩
  rw [← Option.some.inj hb', hr2.2.2.2.1 _ _ (by
    rcases hdisj with h | h
    · left
      exact h.trans (Nat.le_add_right _ _)
    · right
      exact hbuf_hi.trans h)]
  exact hr1.2.2.1 ((by nlinarith [hr, b.isLt] : 1 + r + env.mm.nLeaf * b.val ≤
    env.mm.nLeaf * env.mm.nLeaf).trans_lt hv.subEntry_lt_pow)

/-- Circular-scan index evaluation and `DynamicMatching.roundMatchOpt` correspondence at round
`roundIdx` for active ball `a ∈ A`. -/
theorem scanCircle_at_round {roundIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hrnd : roundIdx < env.mm.uLeaf)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)}
    (hA : ∀ u : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
        if b ∈ B then 1 else 0)
    {a : Fin env.mm.uLeaf} (haA : a ∈ A) :
    let perm := fun z => readBitsAt env.mm.streamBase (env.schemeOff +
      (roundIdx * (env.mm.uLeaf + env.mm.nLeaf) + z) * (env.idBits + 1)) (env.idBits + 1)
      env.mm.w s.mem
    let act := fun z => readBitsAt env.mm.streamBase (env.actOff + z) 1 env.mm.w s.mem
    let pa := (scheme ⟨roundIdx, hrnd⟩ (Fin.castAdd env.mm.nLeaf a)).val
    let nextZ := scanCircleNextIdx ((scanCircleStepPure act perm pa)^[env.mm.uLeaf + env.mm.nLeaf]
      ⟨0, 0, env.mm.uLeaf + env.mm.nLeaf, 0, env.mm.uLeaf + env.mm.nLeaf, 0⟩)
    perm (Fin.castAdd env.mm.nLeaf a).val = pa ∧ pa < env.mm.uLeaf + env.mm.nLeaf ∧
    nextZ < env.mm.uLeaf + env.mm.nLeaf ∧ (if h : env.mm.uLeaf ≤ nextZ ∧
        nextZ < env.mm.uLeaf + env.mm.nLeaf then
      some (⟨nextZ - env.mm.uLeaf, by omega⟩ : Fin env.mm.nLeaf) else none) =
      DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) A B a := by
  intro perm act pa nextZ
  have hperm : ∀ z : Fin (env.mm.uLeaf + env.mm.nLeaf),
      perm z.val = (scheme ⟨roundIdx, hrnd⟩ z).val := fun z => by
    dsimp only [perm]
    rw [show env.schemeOff + (roundIdx * (env.mm.uLeaf + env.mm.nLeaf) + z.val) *
        (env.idBits + 1) = env.schemeOff + roundIdx * ((env.mm.uLeaf + env.mm.nLeaf) *
        (env.idBits + 1)) + z.val * (env.idBits + 1) by ring]
    exact hsch ⟨roundIdx, hrnd⟩ z
  have hnz := (scanCircleStepPure_nextZ_spec (scheme ⟨roundIdx, hrnd⟩) A B a haA act perm
    (round_act_mem_iff A B hA hB) hperm).1
  have hsp := scanCircleStepPure_spec (scheme ⟨roundIdx, hrnd⟩) A B a haA act perm
    (round_act_mem_iff A B hA hB) hperm
  refine ⟨hperm (Fin.castAdd _ a), (scheme ⟨roundIdx, hrnd⟩ (Fin.castAdd _ a)).isLt, hnz, ?_⟩
  change (if h : env.mm.uLeaf ≤ nextZ then _ else _) = _ at hsp
  by_cases hge : env.mm.uLeaf ≤ nextZ
  · rw [dite_eq_left hge] at hsp
    rwa [dite_eq_left ⟨hge, hnz⟩]
  · rw [dite_eq_right hge] at hsp
    rwa [dite_eq_right fun h => hge h.1]

private theorem matchRoundHeadProg_ft_one {subIdx roundIdx r pa : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} {a : Fin env.mm.uLeaf}
    (hr_el : Memory.FramedTriple env.mm.w s (readBitsAtGenProg ⟨env.mm.streamBase,
      env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits, env.idBits, env.mm.w⟩)
      2 ∅ fun res t => res = a.val ∧ t = s)
    (hr_act : Memory.FramedTriple env.mm.w s (readBitsAtGenProg ⟨env.mm.streamBase,
      env.actOff + a.val, 1, env.mm.w⟩) 2 ∅ fun res t => res = 1 ∧ t = s)
    (hr_pa : Memory.FramedTriple env.mm.w s (readBitsAtGenProg ⟨env.mm.streamBase, env.schemeOff +
      (roundIdx * (env.mm.uLeaf + env.mm.nLeaf) + a.val) * (env.idBits + 1), env.idBits + 1,
      env.mm.w⟩) 2 ∅ fun res t => res = pa ∧ t = s)
    (hpa_lt : pa < env.mm.uLeaf + env.mm.nLeaf) :
    Memory.FramedTriple env.mm.w s (matchRoundHeadProg ((env.toRoundStepEnv, subIdx, roundIdx), r))
      6 ∅ fun res t => res = (1, a.val, pa) ∧ t = s := by
  unfold matchRoundHeadProg
  dsimp only [MinimapBaseSubEnv.toRoundStepEnv]
  framed_triple [hr_el, hr_act, hr_pa, hpa_lt]

private theorem matchRoundHeadProg_ft_zero {subIdx roundIdx r : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} {a : Fin env.mm.uLeaf}
    (hr_el : Memory.FramedTriple env.mm.w s (readBitsAtGenProg ⟨env.mm.streamBase,
      env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits, env.idBits, env.mm.w⟩)
      2 ∅ fun res t => res = a.val ∧ t = s)
    (hr_act : Memory.FramedTriple env.mm.w s (readBitsAtGenProg ⟨env.mm.streamBase,
      env.actOff + a.val, 1, env.mm.w⟩) 2 ∅ fun res t => res = 0 ∧ t = s) :
    Memory.FramedTriple env.mm.w s (matchRoundHeadProg ((env.toRoundStepEnv, subIdx, roundIdx), r))
      6 ∅ fun res t => res = (0, a.val, 0) ∧ t = s := by
  unfold matchRoundHeadProg
  dsimp only [MinimapBaseSubEnv.toRoundStepEnv]
  framed_triple [hr_el, hr_act, (by decide : (0 : ℕ) ≠ 1)]

private theorem matchRoundStepProg_ft_writeBoth {X subIdx r : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hr : r < env.mm.nLeaf) (a : Fin env.mm.uLeaf)
    (b : Fin env.mm.nLeaf) :
    Memory.FramedTriple env.mm.w s (do
        writeBitsAtGenProg (⟨env.mm.streamBase, env.mm.subTabOff +
            (subIdx * env.mm.uLeaf + a.val) * env.mm.subEntryBits,
            env.mm.subEntryBits, env.mm.w⟩, 1 + r + env.mm.nLeaf * b.val)
        writeBitsAtGenProg (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits,
            env.rep.slotBits, env.mm.w⟩, 1 + b.val)
        pure (r + 1)) 8 env.writeRegion (MatchStepPost env subIdx r a (some b) s) := by
  have hws := matchRoundStepProg_ft_writeSub hv hwf hsub hr a b
  have hw1 := writeBitsAt_base_ft hv hwf hv.subEntryBits_le_w (hv.subTab_entry_lt hsub a.isLt)
    (bitPos := env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val) * env.mm.subEntryBits)
    (width := env.mm.subEntryBits) (val := 1 + r + env.mm.nLeaf * b.val)
  have hw2 := writeBitsAt_base_ft (s := ⟨writeBitsAt env.mm.streamBase (env.mm.subTabOff +
      (subIdx * env.mm.uLeaf + a.val) * env.mm.subEntryBits) env.mm.subEntryBits env.mm.w
      s.mem (1 + r + env.mm.nLeaf * b.val), s.frontier⟩) hv (hwf.writeBitsAt hv.subEntryBits_le_w _)
    hv.slotBits_le_w (hv.buf_entry_lt hr) (bitPos := env.bufOff + r * env.rep.slotBits)
    (width := env.rep.slotBits) (val := 1 + b.val)
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hw1 hw2
  framed_triple [hw1, hw2]

private theorem matchRoundStepProg_ft_zeroBuf {X subIdx r : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hr : r < env.mm.nLeaf) {a : Fin env.mm.uLeaf} {rm : Option (Fin env.mm.nLeaf)}
    (hrm : rm = none) :
    Memory.FramedTriple env.mm.w s (do
      writeBitsAtGenProg (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits,
        env.rep.slotBits, env.mm.w⟩, 0)
      pure (r + 1)) 4 env.writeRegion (MatchStepPost env subIdx r a rm s) := by
  have hrb := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwf hv.slotBits_le_w
    (lo := env.bufOff) (hi := env.bufEndBit) (bitPos := env.bufOff + r * env.rep.slotBits)
    (width := env.rep.slotBits) (val := 0) (Nat.le_add_right _ _) (by
      have := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hr
      dsimp only [MinimapBaseSubEnv.bufEndBit, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
      omega)
  have hft := writeBitsAt_base_ft hv hwf hv.slotBits_le_w (hv.buf_entry_lt hr)
    (bitPos := env.bufOff + r * env.rep.slotBits) (width := env.rep.slotBits) (val := 0)
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hft
  framed_triple [hft]
  exact ⟨rfl, hrb.1, rfl, hrm ▸ hrb.2.2.1 (Nat.pow_pos two_pos),
    fun _ hb => absurd hb (by simp [hrm]), fun off wid db _ => hrb.2.2.2.1 off wid (by
      simp only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at db ⊢
      exact db)⟩

private theorem matchRoundStepProg_ft_active {X subIdx roundIdx r : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (hr : r < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : SchemeRep env scheme s.mem) {A : Finset (Fin env.mm.uLeaf)}
    {B : Finset (Fin env.mm.nLeaf)} (hA : ActARep env A s.mem) (hB : ActBRep env B s.mem)
    (haA : (let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
      S.val.orderEmbOfFin S.property ⟨r, hr⟩) ∈ A) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let a := S.val.orderEmbOfFin S.property ⟨r, hr⟩
    Memory.FramedTriple env.mm.w s (matchRoundStepProg ((env, subIdx, roundIdx), r))
      (4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) env.writeRegion (MatchStepPost env subIdx r a
        (DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) A B a) s) := by
  intro si S a
  set rm := DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) A B a
  obtain ⟨hpa_eq, hpa_lt, hnz_lt, hspec⟩ := scanCircle_at_round hrnd hsch hA hB (a := a) haA
  set nextZ := scanCircleNextIdx
    ((scanCircleStepPure (fun z => readBitsAt env.mm.streamBase (env.actOff + z) 1 env.mm.w s.mem)
      (fun z => readBitsAt env.mm.streamBase (env.schemeOff + (roundIdx *
        (env.mm.uLeaf + env.mm.nLeaf) + z) * (env.idBits + 1)) (env.idBits + 1) env.mm.w s.mem)
      (scheme ⟨roundIdx, hrnd⟩ (Fin.castAdd env.mm.nLeaf a)).val)^[env.mm.uLeaf + env.mm.nLeaf]
      ⟨0, 0, env.mm.uLeaf + env.mm.nLeaf, 0, env.mm.uLeaf + env.mm.nLeaf, 0⟩)
  have hr_head := matchRoundHeadProg_ft_one
    (readBitsAt_base_ft_val hv (hv.elem_entry_lt hsub hr) (helem si ⟨r, hr⟩))
    (readBitsAt_base_ft_val hv (env.act_entry_lt (a.isLt.trans_le (Nat.le_add_right _ _)))
      ((hA a).trans (ite_eq_left haA)))
    (readBitsAt_base_ft_val hv
      (env.scheme_entry_lt hrnd (a.isLt.trans_le (Nat.le_add_right _ _))) hpa_eq) hpa_lt
  have hsc := scanCircleNextProg_ft hv.toScanValid hrnd hpa_lt
  change (if h : _ then _ else _) = rm at hspec
  unfold matchRoundStepProg matchRoundHeadBase scanCircleNextBase
    matchRoundFinishBase matchRoundFinishProg matchRoundZeroBufBase matchRoundZeroBufProg
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.actOff,
    MinimapBaseSubEnv.schemeOff, MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.bufOff]
    at hnz_lt hspec ⊢
  framed_triple [hr_head, hsc]
  · rename_i hge'
    have hge1 : env.mm.uLeaf ≤ nextZ := hge'.1
    set b : Fin env.mm.nLeaf := ⟨nextZ - env.mm.uLeaf, Nat.sub_lt_left_of_lt_add hge1 hnz_lt⟩
    have hrm_eq : rm = some b := ((dite_eq_left hge').symm.trans hspec).symm
    have hwb := matchRoundStepProg_ft_writeBoth hv hwf hsub hr a b
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.actOff,
      MinimapBaseSubEnv.schemeOff, MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.bufOff] at hwb
    exact (hrm_eq ▸ hwb).mono le_rfl fun _ _ => id
  · rename_i hneg
    have hrm_eq : rm = none := ((dite_eq_right hneg).symm.trans hspec).symm
    have hzb := matchRoundStepProg_ft_zeroBuf (subIdx := subIdx) (a := a) hv hwf hr hrm_eq
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.bufOff] at hzb
    exact hzb.mono le_rfl fun _ _ => id
  · omega

private theorem matchRoundStepProg_ft {X subIdx roundIdx r : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (hr : r < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : SchemeRep env scheme s.mem) {A : Finset (Fin env.mm.uLeaf)}
    {B : Finset (Fin env.mm.nLeaf)} (hA : ActARep env A s.mem) (hB : ActBRep env B s.mem) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let a := S.val.orderEmbOfFin S.property ⟨r, hr⟩
    Memory.FramedTriple env.mm.w s (matchRoundStepProg ((env, subIdx, roundIdx), r))
      (4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) env.writeRegion (MatchStepPost env subIdx r a
        (DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) A B a) s) := by
  intro si S a
  by_cases haA : a ∈ A
  · exact matchRoundStepProg_ft_active hv hwf hsub hrnd hr helem hsch hA hB haA
  · have hact0 : readBitsAt env.mm.streamBase (env.actOff + a.val) 1 env.mm.w s.mem = 0 := by
      rw [hA a, ite_eq_right haA]
    have hr_head := matchRoundHeadProg_ft_zero (roundIdx := roundIdx)
      (readBitsAt_base_ft_val hv (hv.elem_entry_lt hsub hr) (helem si ⟨r, hr⟩))
      (readBitsAt_base_ft_val hv (env.act_entry_lt (a.isLt.trans_le (Nat.le_add_right _ _))) hact0)
    have hzb := matchRoundStepProg_ft_zeroBuf (subIdx := subIdx) (a := a) hv hwf hr
      (DynamicMatching.roundMatchOpt_eq_none_of_not_mem (scheme ⟨roundIdx, hrnd⟩) A B haA)
    unfold matchRoundStepProg matchRoundHeadBase matchRoundZeroBufBase matchRoundZeroBufProg
    framed_triple [hr_head, (by decide : (0 : ℕ) ≠ 1), hzb]

/-- Preserve `ElemTabRep` across memory updates disjoint from `[elemOff, elemEndBit)`. -/
theorem preserve_elem_of_disj {X fr : ℕ} {env : MinimapBaseSubEnv} {s t : Memory.State}
    (hv : env.Valid X fr) (helem : ElemTabRep env.scan.elem s.mem)
    (hdisj : ∀ off width, env.elemOff ≤ off → off + width ≤ env.scan.elem.elemEndBit →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem := fun si r => by
  have hsi : si.val < env.scan.elem.base.chooseUn := by
    rw [hv.chooseUn_eq]
    exact si.isLt
  obtain ⟨_, hhi, hend⟩ := env.scan.elem.elemEntry_bounds hsi r.isLt
  exact (hdisj _ _ (Nat.le_add_right _ _) (hhi.trans hend)).trans (helem si r)

/-- Preserve round permutation slices across updates disjoint from `[schemeOff, schemeEndBit)`. -/
theorem MinimapBaseSubEnv.preserve_scheme_of_disj (env : MinimapBaseSubEnv)
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    (hdisj : ∀ off width, env.schemeOff ≤ off → off + width ≤ env.scan.schemeEndBit →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) t.mem := fun i z => by
  have hi := i.isLt
  have hz := z.isLt
  have h1 := StrideOmega.mul_add_le_of_lt (s := env.mm.uLeaf + env.mm.nLeaf) hi
  have h2 := StrideOmega.mul_add_le_of_lt (s := env.idBits + 1)
    (by omega : i.val * (env.mm.uLeaf + env.mm.nLeaf) + z.val <
      env.mm.uLeaf * (env.mm.uLeaf + env.mm.nLeaf))
  dsimp only [MinimapBaseSubEnv.mm, MinimapScanEnv.schemeEndBit] at h2 hdisj ⊢
  rw [show env.schemeOff + i.val * ((env.scan.elem.base.ctx.env.uLeaf +
      env.scan.elem.base.ctx.env.nLeaf) * (env.idBits + 1)) +
      z.val * (env.idBits + 1) = env.schemeOff +
      (i.val * (env.scan.elem.base.ctx.env.uLeaf + env.scan.elem.base.ctx.env.nLeaf) + z.val) *
      (env.idBits + 1) by ring]
  refine (hdisj _ _ (Nat.le_add_right _ _) (by wram_omega)).trans ?_
  convert hsch i z using 2
  ring

/-- One step of `matchRoundStepProg` preserves `Memory.WellFormed` and `ElemTabRep`. -/
theorem clientState_matchRoundStep_wf_elem {X subIdx roundIdx r : ℕ}
    {env : MinimapBaseSubEnv} {s : Memory.State} (hv : env.Valid X s.frontier)
    (hwf : Memory.WellFormed env.mm.w s) (hsub : subIdx < env.chooseUn)
    (hr : r < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem) :
    let t := (Memory.spec 0).clientState s (matchRoundStepProg ((env, subIdx, roundIdx), r))
    Memory.WellFormed env.mm.w t ∧ ElemTabRep env.scan.elem t.mem := by
  dsimp only [matchRoundStepProg, matchRoundHeadBase, scanCircleNextBase,
    matchRoundFinishBase, matchRoundFinishProg, matchRoundZeroBufBase, matchRoundZeroBufProg]
  rw [StateTransitionSpec.clientState_bind, clientState_matchRoundHeadProg]
  have ha_lt : ((Memory.spec 0).clientResult s (matchRoundHeadProg
      ((env.toRoundStepEnv, subIdx, roundIdx), r))).2.1 < env.mm.uLeaf := by
    change ((Memory.spec 0).clientResult s
      (matchRoundHeadBase ((env, subIdx, roundIdx), r))).2.1 < env.mm.uLeaf
    rw [matchRoundHead_result]
    dsimp only
    split_ifs
    all_goals exact hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _
  have hm_buf := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hr
  have hbuf_hi : env.bufOff + r * env.rep.slotBits + env.rep.slotBits ≤ env.bufEndBit := by
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hm_buf ⊢
    wram_omega
  have hw_elem : ∀ (m0 : ℕ → ℕ), ElemTabRep env.scan.elem m0 →
      ∀ {lo hi off width val : ℕ},
      BitPackedArray.DisjointIntervals lo hi env.elemOff env.scan.elem.elemEndBit →
      lo ≤ off → off + width ≤ hi →
      ElemTabRep env.scan.elem (writeBitsAt env.mm.streamBase off width env.mm.w m0 val) :=
    fun m0 he {_ _ _ _ _} hd hlo hhi =>
      preserve_elem_of_disj (s := ⟨m0, 0⟩)
        (t := ⟨writeBitsAt env.mm.streamBase _ _ env.mm.w m0 _, 0⟩) hv he fun _ _ _ _ =>
        readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by
          dsimp only [BitPackedArray.DisjointIntervals] at hd
          omega) _ _
  have hwf_zb : ∀ s0, Memory.WellFormed env.mm.w s0 → ElemTabRep env.scan.elem s0.mem →
      let t := (Memory.spec 0).clientState s0 (matchRoundZeroBufProg (env.toRoundStepEnv, r))
      Memory.WellFormed env.mm.w t ∧ ElemTabRep env.scan.elem t.mem := fun s0 hs0 he0 => by
    dsimp only [matchRoundZeroBufProg]
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
      clientState_writeBitsAtGenProg]
    exact ⟨hs0.writeBitsAt hv.slotBits_le_w _, hw_elem s0.mem he0
      (Or.symm hv.elem_buf_disjoint) (Nat.le_add_right _ _) hbuf_hi⟩
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_scanCircleNextProg]
    split_ifs
    · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_pure, clientState_writeBitsAtGenProg,
        clientState_writeBitsAtGenProg]
      have htab := hv.subTab_entry_in_tables hsub ha_lt
      exact ⟨(hwf.writeBitsAt hv.subEntryBits_le_w _).writeBitsAt hv.slotBits_le_w _,
        hw_elem _ (hw_elem s.mem helem hv.tables_elem_disjoint htab.1 htab.2)
          (Or.symm hv.elem_buf_disjoint) (Nat.le_add_right _ _) hbuf_hi⟩
    · exact hwf_zb s hwf helem
  · exact hwf_zb s hwf helem

private theorem matchRound_preserve_ctx {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn)
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)}
    (helem : ElemTabRep env.scan.elem s.mem) (hsch : SchemeRep env scheme s.mem)
    (hA : ActARep env A s.mem) (hB : ActBRep env B s.mem)
    (hdisj : ∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      (off + width ≤ env.mm.subTabOff + subIdx * env.mm.uLeaf * env.mm.subEntryBits ∨
        env.mm.subTabOff + (subIdx + 1) * env.mm.uLeaf * env.mm.subEntryBits ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem ∧ SchemeRep env scheme t.mem ∧
      ActARep env A t.mem ∧ ActBRep env B t.mem := by
  have hsub_disj : ∀ off width, (off + width ≤ env.mm.mmTabBitOff ∨
        mmTablesEndOff env.mm env.rep ≤ off) →
      (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem := fun o w dt db =>
    hdisj o w db (by
      have hsub_hi := hv.toScanValid.subTab_hi_le_tables hsub
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at dt ⊢
      wram_omega [hsub_hi])
  refine ⟨preserve_elem_of_disj hv helem fun o w _ _ => hsub_disj o w
      (by wram_omega [hv.tables_elem_disjoint]) (by wram_omega [hv.elem_buf_disjoint]),
    env.preserve_scheme_of_disj hsch fun o w hlo hhi => by
      have hst := hv.scheme_tables_disjoint
      have hsb := hv.scheme_buf_disjoint
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hst hsb hlo hhi hsub_disj
      exact hsub_disj o w (by wram_omega) (by wram_omega),
    fun u => by
      have hu := u.isLt
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hu hsub_disj ⊢
      exact (hsub_disj _ _ (by wram_omega [hv.tables_act_disjoint])
        (by wram_omega [hv.act_buf_disjoint])).trans (hA u), fun b => by
      have hb := b.isLt
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hb hsub_disj ⊢
      exact (hsub_disj _ _ (by wram_omega [hv.tables_act_disjoint])
        (by wram_omega [hv.act_buf_disjoint])).trans (hB b)⟩

private abbrev SubTabLoopCell {uLeaf nLeaf : ℕ} (scheme : DynamicMatching.Scheme uLeaf nLeaf)
    (S : { S : Finset (Fin uLeaf) // S.card = nLeaf })
    (st : Finset (Fin uLeaf) × Finset (Fin nLeaf))
    (π : DynamicMatching.RoundPerm uLeaf nLeaf) (k : ℕ) (u : Fin uLeaf) : ℕ :=
  if hu : u ∈ S.val then
    if u ∈ st.1 ∧ (¬((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val < k ∨
        (DynamicMatching.roundMatchOpt π st.1 st.2 u).isNone) then 0
    else 1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
      nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val
  else 0

private def MatchRoundLoopInv (env : MinimapBaseSubEnv)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf)
    (s : Memory.State) (subIdx roundIdx : ℕ) (hsub : subIdx < env.mm.uLeaf.choose env.mm.nLeaf)
    (hrnd : roundIdx < env.mm.uLeaf) (k r : ℕ) (t : Memory.State) : Prop :=
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hsub⟩
  let st := DynamicMatching.stateAt scheme S.val Finset.univ roundIdx
  let π := scheme ⟨roundIdx, hrnd⟩
  r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
  (∀ j : Fin env.mm.nLeaf, j.val < k → readBitsAt env.mm.streamBase
      (env.bufOff + j.val * env.rep.slotBits) env.rep.slotBits env.mm.w t.mem =
      match DynamicMatching.roundMatchOpt π st.1 st.2 (S.val.orderEmbOfFin S.property j) with
      | none => 0 | some b => 1 + b.val) ∧
  (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.mm.subTabOff +
        (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits) env.mm.subEntryBits env.mm.w t.mem =
      SubTabLoopCell scheme S st π k u) ∧
  (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
    (off + width ≤ env.mm.subTabOff + subIdx * env.mm.uLeaf * env.mm.subEntryBits ∨
      env.mm.subTabOff + (subIdx + 1) * env.mm.uLeaf * env.mm.subEntryBits ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem)

private theorem matchRoundLoop_step_disj_buf {X fr subIdx k : ℕ} {env : MinimapBaseSubEnv}
    (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn) (hk : k < env.mm.nLeaf)
    (u : Fin env.mm.uLeaf) : env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
        env.mm.subEntryBits + env.mm.subEntryBits ≤ env.bufOff + k * env.rep.slotBits ∨
    env.bufOff + (k + 1) * env.rep.slotBits ≤ env.mm.subTabOff +
      (subIdx * env.mm.uLeaf + u.val) * env.mm.subEntryBits := by
  have hbuf_hi : env.bufOff + (k + 1) * env.rep.slotBits ≤ env.bufEndBit := by
    have := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hk
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    rw [Nat.add_mul, Nat.one_mul]
    wram_omega
  exact (matchRoundLoop_subTab_disj_buf hv hsub u).elim
    (fun h => .inl (h.trans (Nat.le_add_right _ _))) (fun h => .inr (hbuf_hi.trans h))

private theorem strided_cell_le {base off w i j : ℕ} (h : i < j) :
    base + (off + i) * w + w ≤ base + (off + j) * w := by
  calc base + (off + i) * w + w
      = base + ((off + i) * w + 1 * w) := by rw [Nat.add_assoc, Nat.one_mul]
    _ = base + (off + i + 1) * w := by rw [← Nat.add_mul]
    _ ≤ base + (off + j) * w := Nat.add_le_add_left (Nat.mul_le_mul_right w (by omega)) base

private theorem matchRoundLoop_step_sub {X subIdx roundIdx k : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {s t t' : Memory.State} (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn)
    (hrnd : roundIdx < env.mm.uLeaf) (hk : k < env.mm.nLeaf)
    (hinv : MatchRoundLoopInv env scheme s subIdx roundIdx (hv.chooseUn_eq ▸ hsub) hrnd k k t)
    (hsub' : SubTabWriteAt env scheme hv hsub hrnd hk t'.mem)
    (hbp : StepDisjFrom env scheme hv hsub hrnd hk t t') (u : Fin env.mm.uLeaf) :
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w t'.mem = SubTabLoopCell scheme S
      (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx) (scheme ⟨roundIdx, hrnd⟩)
      (k + 1) u := by
  set S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
    ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
  have huS := S.val.orderEmbOfFin_mem S.property ⟨k, hk⟩
  have hak_rank : ((S.val.orderIsoOfFin S.property).symm ⟨_, huS⟩).val = k :=
    congrArg Fin.val ((S.val.orderIsoOfFin S.property).symm_apply_apply ⟨k, hk⟩)
  by_cases hu : u = S.val.orderEmbOfFin S.property ⟨k, hk⟩
  · subst hu
    cases hrm : DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩)
        (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).1
        (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).2
        (S.val.orderEmbOfFin S.property ⟨k, hk⟩) with
    | none =>
      have hrm' := hrm
      dsimp only [S] at hrm'
      rw [hbp _ _ (matchRoundLoop_step_disj_buf hv hsub hk _)
          (fun hm => by simp only [hrm', Option.isSome_none, Bool.false_eq_true] at hm),
        hinv.2.2.2.2.1 _]
      dsimp only [SubTabLoopCell, S] at hrm huS ⊢
      simp only [huS, ↓reduceDIte, hrm, Option.isNone_none, or_true, and_true]
    | some b =>
      have hmb := DynamicMatching.matching_apply scheme S.val S.property.le ⟨_, huS⟩
      rw [DynamicMatching.matchOpt_eq_matchOptOn,
        DynamicMatching.matchOptOn_eq_some_of_roundMatchOpt
          scheme S.val Finset.univ hrnd hrm] at hmb
      dsimp only [SubTabLoopCell, S] at hrm hmb huS hak_rank ⊢
      simp only [huS, ↓reduceDIte, hrm, Option.isNone_some, Bool.false_eq_true, false_or,
        Nat.lt_succ_self k, not_true_eq_false, and_false, ↓reduceIte, hak_rank]
      have hsb := hsub' b hrm
      dsimp only [MinimapBaseSubEnv.mm, S] at hsb
      exact (congrArg Fin.val (Option.some.inj hmb)).symm ▸ hsb
  · rw [hbp _ _ (matchRoundLoop_step_disj_buf hv hsub hk u) (fun _ =>
        (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hu)).elim (fun h => Or.inl (strided_cell_le h))
          (fun h => Or.inr (by
            have h' := strided_cell_le (base := env.mm.subTabOff) (off := subIdx * env.mm.uLeaf)
              (w := env.mm.subEntryBits) h
            rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
            exact h'))),
      hinv.2.2.2.2.1 u]
    by_cases huS' : u ∈ S.val
    · have hne_rk : ((S.val.orderIsoOfFin S.property).symm ⟨u, huS'⟩).val ≠ k := fun heq => hu
        (congrArg Subtype.val ((S.val.orderIsoOfFin S.property).symm.injective
          (Fin.ext (heq.trans hak_rank.symm))))
      dsimp only [SubTabLoopCell, S] at huS' hne_rk ⊢
      simp only [huS', ↓reduceDIte, Nat.lt_succ_iff_lt_or_eq, hne_rk, or_false]
    · dsimp only [SubTabLoopCell, S] at huS' ⊢
      simp only [huS', ↓reduceDIte]

private theorem matchRoundLoop_end_sub {uLeaf nLeaf roundIdx : ℕ}
    (scheme : DynamicMatching.Scheme uLeaf nLeaf) (hrnd : roundIdx < uLeaf)
    (S : { S : Finset (Fin uLeaf) // S.card = nLeaf }) (u : Fin uLeaf) :
    SubTabLoopCell scheme S (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx)
      (scheme ⟨roundIdx, hrnd⟩) nLeaf u =
    if hu : u ∈ S.val \ (DynamicMatching.roundStep (scheme ⟨roundIdx, hrnd⟩)
        (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx)).1 then
      1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, (mem_sdiff.mp hu).1⟩).val +
        nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, (mem_sdiff.mp hu).1⟩).val
    else 0 := by
  set st := DynamicMatching.stateAt scheme S.val Finset.univ roundIdx
  set π := scheme ⟨roundIdx, hrnd⟩
  dsimp only [SubTabLoopCell]
  by_cases huS : u ∈ S.val
  · have hmem : (u ∈ S.val \ (DynamicMatching.roundStep π st).1) ↔
        ¬(u ∈ st.1 ∧ (DynamicMatching.roundMatchOpt π st.1 st.2 u).isNone) := by
      simp only [st, DynamicMatching.roundStep_fst π, mem_sdiff, mem_filter, huS, true_and]
    by_cases huA : u ∈ st.1 ∧ (DynamicMatching.roundMatchOpt π st.1 st.2 u).isNone
    · rw [dite_eq_left huS, dite_eq_right (hmem.not.mpr (not_not.mpr huA)),
        ite_eq_left ⟨huA.1, .inr huA.2⟩]
    · rw [dite_eq_left huS, dite_eq_left (hmem.mpr huA), ite_eq_right fun ⟨h1, h2⟩ =>
        h2.elim (absurd ((S.val.orderIsoOfFin S.property).symm ⟨u, huS⟩).isLt) fun h => huA ⟨h1, h⟩]
  · rw [dite_eq_right huS, dite_eq_right fun h => huS (mem_sdiff.mp h).1]

private theorem matchRoundLoop_init {X subIdx roundIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (hsubA : ∀ u : Fin env.mm.uLeaf,
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      let A := (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).1
      readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem = if hu : u ∈ S.val \ A then
        1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, (mem_sdiff.mp hu).1⟩).val + env.mm.nLeaf *
          (DynamicMatching.matching scheme S.val S.property.le ⟨u, (mem_sdiff.mp hu).1⟩).val
        else 0) :
    MatchRoundLoopInv env scheme s subIdx roundIdx (hv.chooseUn_eq ▸ hsub) hrnd 0 0 s := by
  refine ⟨rfl, hwf, rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun u => ?_, fun _ _ _ _ => rfl⟩
  rw [hsubA u]
  dsimp only [SubTabLoopCell]
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
    ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
  by_cases huS : u ∈ S.val
  · by_cases hu1 : u ∈ (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).1
    · rw [dite_eq_right fun h => (mem_sdiff.mp h).2 hu1, dite_eq_left huS,
        ite_eq_left ⟨hu1, .inl (Nat.not_lt_zero _)⟩]
    · rw [dite_eq_left (mem_sdiff.mpr ⟨huS, hu1⟩), dite_eq_left huS, ite_eq_right fun h => hu1 h.1]
  · rw [dite_eq_right fun h => huS (mem_sdiff.mp h).1, dite_eq_right huS]

private theorem matchRoundLoop_step {X subIdx roundIdx k r : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (hk : k < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : SchemeRep env scheme s.mem)
    (A_eq : ActARep env (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv env.mm.uLeaf
      env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val Finset.univ roundIdx).1 s.mem)
    (B_eq : ActBRep env (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv env.mm.uLeaf
      env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val Finset.univ roundIdx).2 s.mem)
    (hinv : MatchRoundLoopInv env scheme s subIdx roundIdx (hv.chooseUn_eq ▸ hsub) hrnd k r t) :
    MatchRoundStepPre env.mm.w ((env, subIdx, roundIdx), r) t ∧ Memory.FramedTriple env.mm.w t
      (matchRoundStepProg ((env, subIdx, roundIdx), r)) (4 * (env.mm.uLeaf + env.mm.nLeaf) + 16)
      env.writeRegion (MatchRoundLoopInv env scheme s subIdx roundIdx (hv.chooseUn_eq ▸ hsub)
        hrnd (k + 1)) := by
  have hinv' := hinv
  obtain ⟨hr_eq, hwft, hfrt, hbuft, _, hdisjt⟩ := hinv
  subst r
  have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
  obtain ⟨helem_t, hsch_t, hA_t, hB_t⟩ :=
    matchRound_preserve_ctx hv hsub helem hsch A_eq B_eq hdisjt
  have hst := matchRoundStepProg_ft hv_t hwft hsub hrnd hk helem_t hsch_t hA_t hB_t
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
    ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
  have hb := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hk
  have hlt := (S.val.orderEmbOfFin S.property ⟨k, hk⟩).isLt
  have hdb := matchRoundLoop_subTab_disj_buf hv hsub (S.val.orderEmbOfFin S.property ⟨k, hk⟩)
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, S] at hb hlt hdb
  simp only [Nat.add_mul] at hdb
  refine ⟨⟨X, rfl, hv_t, hsub, hrnd, hk⟩, hst.mono le_rfl fun _ t' ⟨hr', hwft', hfrt', hbuf',
      hsub', hbp⟩ => ⟨hr', hwft', hfrt'.trans hfrt, fun j hj => ?_,
    matchRoundLoop_step_sub hv hsub hrnd hk hinv' hsub' hbp, fun off wid db ds => by
      refine (hbp off wid ?_ ?_).trans (hdisjt off wid db ds)
      · dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at db ⊢
        simp only [Nat.add_mul, Nat.one_mul] at ⊢
        wram_omega
      · have ds' := ds
        have hm := StrideOmega.mul_add_le_of_lt
          (s := env.scan.elem.base.ctx.env.subEntryBits) hlt
        dsimp only [MinimapBaseSubEnv.mm, S] at ds' ⊢
        simp only [Nat.add_mul, Nat.one_mul] at ds' ⊢
        omega⟩⟩
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hjlt
  · exact (Fin.ext heq : j = ⟨k, hk⟩) ▸ hbuf'
  · have hdis := strided_cell_le (base := env.bufOff) (off := 0) (w := env.rep.slotBits) hjlt
    have hjm := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) (hjlt.trans hk)
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hdis hjm
    simp only [Nat.zero_add] at hdis
    rw [hbp _ _ (Or.inl hdis) (fun _ => by
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, S] at hdb hjm ⊢
      simp only [Nat.add_mul, Nat.one_mul] at ⊢
      wram_omega)]
    exact hbuft j hjlt

/-- `Memory.FramedTriple` specification for `matchRoundLoopProg` in round `roundIdx`, populating
`buf[0..nLeaf)` and `subTab[subIdx]` for newly matched active balls. -/
theorem matchRoundLoopProg_ft {X subIdx roundIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem) (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice
      env.mm.streamBase (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) *
        (env.idBits + 1))) (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    (A_eq : ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1
        env.mm.w s.mem = if u ∈ (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv
          env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val
          Finset.univ roundIdx).1 then 1 else 0)
    (B_eq : ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val)
        1 env.mm.w s.mem = if b ∈ (DynamicMatching.stateAt scheme ((Cslib.BitString.subsetEquiv
          env.mm.uLeaf env.mm.nLeaf).symm ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val
          Finset.univ roundIdx).2 then 1 else 0)
    (hsubA : ∀ u : Fin env.mm.uLeaf,
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      let A := (DynamicMatching.stateAt scheme S.val Finset.univ roundIdx).1
      readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + u.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem = if hu : u ∈ S.val \ A then
        1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, (mem_sdiff.mp hu).1⟩).val + env.mm.nLeaf *
          (DynamicMatching.matching scheme S.val S.property.le ⟨u, (mem_sdiff.mp hu).1⟩).val
        else 0) :
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let st := DynamicMatching.stateAt scheme S.val Finset.univ roundIdx
    let π := scheme ⟨roundIdx, hrnd⟩
    let A' := (DynamicMatching.roundStep π st).1
    iterationSafe matchRoundStepProg MatchRoundStepPre env.mm.w (env, subIdx, roundIdx)
      env.mm.nLeaf 0 s ∧ Memory.FramedTriple env.mm.w s (matchRoundLoopProg
        (((env, subIdx, roundIdx), 0), env.mm.nLeaf)) ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) *
        env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧ (∀ r : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.bufOff + r.val * env.rep.slotBits) env.rep.slotBits
          env.mm.w s'.mem = match DynamicMatching.roundMatchOpt π st.1 st.2
            (S.val.orderEmbOfFin S.property r) with | none => 0 | some b => 1 + b.val) ∧
      (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx *
          env.mm.uLeaf + u.val) * env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s'.mem =
        if hu : u ∈ S.val \ A' then 1 + ((S.val.orderIsoOfFin S.property).symm ⟨u,
          (mem_sdiff.mp hu).1⟩).val + env.mm.nLeaf * (DynamicMatching.matching scheme S.val
          S.property.le ⟨u, (mem_sdiff.mp hu).1⟩).val else 0) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        (off + width ≤ env.mm.subTabOff + subIdx * env.mm.uLeaf * env.mm.subEntryBits ∨
          env.mm.subTabOff + (subIdx + 1) * env.mm.uLeaf * env.mm.subEntryBits ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) :=
  Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := matchRoundStepProg)
    (safe := MatchRoundStepPre) (d := (env, subIdx, roundIdx)) (n := env.mm.nLeaf) (a₀ := 0)
    (c := 4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) (S := env.writeRegion)
    (MatchRoundLoopInv env scheme s subIdx roundIdx (hv.chooseUn_eq ▸ hsub) hrnd)
    (matchRoundLoop_init hv hwf hsub hrnd hsubA)
    (fun _ hk _ _ hinv _ => matchRoundLoop_step hv hsub hrnd hk helem hsch A_eq B_eq hinv)
    (fun _ _ ⟨_, hwft, hfrt, hbuft, hsubt, hdisjt⟩ _ => ⟨hwft, hfrt, fun r => hbuft r r.isLt,
      fun u => (hsubt u).trans (matchRoundLoop_end_sub scheme hrnd _ u), hdisjt⟩)

/-! ### 3. Active-bitmask commit loop (`commitRoundLoopProg`) -/

private def commitRoundCoreProg : (RoundStepEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((re, subIdx), r) => do
    let a ← readBitsAtGenProg
      ⟨re.streamBase, re.elemOff + (subIdx * re.nLeaf + r) * re.idBits, re.idBits, re.w⟩
    let m ← readBitsAtGenProg ⟨re.streamBase, re.bufOff + r * re.slotBits, re.slotBits, re.w⟩
    if 0 < m ∧ m ≤ re.nLeaf then do
      writeBitsAtGenProg (⟨re.streamBase, re.actOff + a, 1, re.w⟩, 0)
      writeBitsAtGenProg (⟨re.streamBase, re.actOff + re.uLeaf + (m - 1), 1, re.w⟩, 0)
      pure (r + 1)
    else pure (r + 1)

private def CommitRoundCorePre (w : ℕ) : (RoundStepEnv × ℕ) × ℕ → Memory.State → Prop
  | ((re, subIdx), r), s =>
    ∃ (env : MinimapBaseSubEnv) (X : ℕ), env.toRoundStepEnv = re ∧ env.mm.w = w ∧
      env.Valid X s.frontier ∧ subIdx < env.chooseUn ∧ r < env.mm.nLeaf

private theorem realizes_commitRoundCore :
    Realizes .exact commitRoundCoreProg WordEncoding.encode WordEncoding.encode
      CommitRoundCorePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨re, subIdx⟩, r⟩
    obtain ⟨env, X, hre, hew, hv, hsub, hr⟩ := h
    subst hre hew
    obtain ⟨hw1, h0w, _, _, _, _, _, _, h2sb, hsb_w, _, hw_pow, _, _, _, _⟩ := hv.roundFacts
    have hu2 : 2 * env.mm.uLeaf ≤ 2 ^ env.mm.w := by
      rw [hv.uLeaf_eq, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right two_pos hv.idBits_succ_le_w
    have := Nat.le_mul_of_pos_right (subIdx * env.mm.nLeaf + r) hv.idBits_pos
    have := Nat.le_mul_of_pos_right r (Nat.lt_of_lt_of_le Nat.zero_lt_two h2sb)
    have hbuf_end := (hv.buf_entry_lt hr).trans_le env.writeEndBit_le_endBit
    have hel_bd := hv.elem_entry_lt hsub hr
    have ha_lt : readBitsAt env.mm.streamBase (env.elemOff + (subIdx * env.mm.nLeaf + r) *
        env.idBits) env.idBits env.mm.w s.mem < env.mm.uLeaf :=
      hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _
    have ha_bd := env.act_entry_lt (ha_lt.trans_le (Nat.le_add_right _ _))
    have ha_u := env.act_entry_lt (Nat.lt_add_of_pos_right hv.nLeaf_pos)
    set m := readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits)
      env.rep.slotBits env.mm.w s.mem
    have h_act_m : ∀ hm : 0 < m ∧ m ≤ env.mm.nLeaf, env.actOff + env.mm.uLeaf + (m - 1) <
        env.endBit := fun hm => by
      have := env.act_entry_lt
        (by wram_omega : env.mm.uLeaf + (m - 1) < env.mm.uLeaf + env.mm.nLeaf)
      wram_omega
    repeat rw [clientState_readBitsAtGenProg] at *
    simp only [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.toRoundStepEnv, MinimapBaseSubEnv.mm,
      MinimapBaseSubEnv.rep, MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.elemOff,
      MinimapBaseSubEnv.actOff, MinimapBaseSubEnv.bufOff, m] at *
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, Nat.le_of_succ_le hv.idBits_succ_le_w, hel_bd,
          hv.baseFrontier_le⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, hsb_w, hbuf_end, hv.baseFrontier_le⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, hv.w_pos, ha_bd, hv.baseFrontier_le⟩
      | (rw [clientState_writeBitsAtGenProg] at *
         exact ⟨env.endBit, rfl, hv.w_pos, hv.w_pos, h_act_m ⟨by omega, by omega⟩,
           hv.baseFrontier_le⟩)
      | (have := h_act_m ⟨by omega, by omega⟩
         omega)
      | omega

/-- Word-RAM step committing round match `buf[r]` out of the active ball/bin bitmasks `act`. -/
def commitRoundStepProg : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, subIdx), r) => commitRoundCoreProg ((env.toRoundStepEnv, subIdx), r)

/-- Safety precondition for `commitRoundStepProg` at machine word width `w`. -/
@[expose] def CommitRoundStepPre (w : ℕ) : (MinimapBaseSubEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, subIdx), r), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ subIdx < env.chooseUn ∧ r < env.mm.nLeaf

private theorem realizes_commitRoundStep :
    Realizes .exact commitRoundStepProg WordEncoding.encode WordEncoding.encode
      CommitRoundStepPre (fun _ _ => 0) :=
  (realizes_pullbackWords
    (fun d : (MinimapBaseSubEnv × ℕ) × ℕ => ((d.1.1.toRoundStepEnv, d.1.2), d.2))
    (reindexLeftIx (reindexLeftIx roundStepEnvIdx)) realizes_commitRoundCore
    (encode_reindexLeft (fun d : MinimapBaseSubEnv × ℕ => (d.1.toRoundStepEnv, d.2))
      encode_toRoundStep_1)
    fun _ ⟨⟨_, _⟩, _⟩ _ ⟨X, hw, hv, hs, hr⟩ =>
      ⟨_, X, rfl, hw, hv, hs, hr⟩).congr fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Bounded loop running `fuel` steps of `commitRoundStepProg` from index `r₀`. -/
@[expose] def commitRoundLoopProg : ((MinimapBaseSubEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((es, r₀), fuel) => iterate commitRoundStepProg es fuel r₀

/-- Uniform `Realizes .exact` certificate for `commitRoundLoopProg`. -/
theorem realizes_commitRoundLoop :
    Realizes .exact commitRoundLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((es, r₀), fuel) s =>
        iterationSafe commitRoundStepProg CommitRoundStepPre w es fuel r₀ s) (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_commitRoundStep
    fun ⟨⟨env, subIdx⟩, _⟩ _ => by
      dsimp only [commitRoundStepProg, commitRoundCoreProg]
      rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
      omega

/-- `commitRoundStepProg` preserves the memory frontier. -/
theorem frontier_commitRoundStep {d a t} :
    ((Memory.spec 0).clientState t (commitRoundStepProg (d, a))).frontier = t.frontier := by
  rcases d with ⟨env, subIdx⟩
  dsimp only [commitRoundStepProg, commitRoundCoreProg]
  rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
    StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg,
      StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg,
      StateTransitionSpec.clientState_pure]
  · rw [StateTransitionSpec.clientState_pure]

/-- `commitRoundStepProg` always returns `k + 1`. -/
theorem clientResult_commitRoundStep (d : MinimapBaseSubEnv × ℕ) (k : ℕ)
    (t : Memory.State) :
    (Memory.spec 0).clientResult t (commitRoundStepProg (d, k)) = k + 1 := by
  rcases d with ⟨env, subIdx⟩
  dsimp only [commitRoundStepProg, commitRoundCoreProg]
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind]
  split_ifs
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]
  · exact StateTransitionSpec.clientResult_pure _ _

/-- One step of `commitRoundStepProg` preserves `Memory.WellFormed` and `ElemTabRep`. -/
theorem clientState_commitRoundStep_wf_elem {X subIdx r : ℕ}
    {env : MinimapBaseSubEnv} {s : Memory.State} (hv : env.Valid X s.frontier)
    (hwf : Memory.WellFormed env.mm.w s) (helem : ElemTabRep env.scan.elem s.mem) :
    let t := (Memory.spec 0).clientState s (commitRoundStepProg ((env, subIdx), r))
    Memory.WellFormed env.mm.w t ∧ ElemTabRep env.scan.elem t.mem := by
  dsimp only [commitRoundStepProg, commitRoundCoreProg, MinimapBaseSubEnv.toRoundStepEnv]
  rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
    clientResult_readBitsAtGenProg, StateTransitionSpec.clientState_bind,
    clientState_readBitsAtGenProg]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure, clientState_writeBitsAtGenProg,
      clientState_writeBitsAtGenProg]
    have h1w : 1 ≤ env.mm.w := Nat.le_trans (by decide) hv.six_le_w
    have ha_lt : readBitsAt env.mm.streamBase
        (env.elemOff + (subIdx * env.mm.nLeaf + r) * env.idBits) env.idBits env.mm.w s.mem <
        env.mm.uLeaf :=
      hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _
    refine ⟨(hwf.writeBitsAt h1w _).writeBitsAt h1w _, preserve_elem_of_disj hv helem
      fun o w _ _ => ?_⟩
    have := hv.elem_act_disjoint
    dsimp only [MinimapBaseSubEnv.mm] at *
    rw [readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by wram_omega),
      readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by wram_omega)]
  · rw [StateTransitionSpec.clientState_pure]
    exact ⟨hwf, helem⟩

private abbrev CommitStepPost (env : MinimapBaseSubEnv) (r : ℕ) (a : Fin env.mm.uLeaf)
    (rm : Option (Fin env.mm.nLeaf)) (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop :=
  res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
  (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
    if u = a ∧ rm.isSome then 0
    else readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem) ∧
  (∀ b' : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b'.val) 1
      env.mm.w s'.mem =
    if rm = some b' then 0
    else readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b'.val) 1 env.mm.w s.mem) ∧
  (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem)

private theorem commitRoundStepProg_ft_some {X subIdx r : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (a : Fin env.mm.uLeaf) (b : Fin env.mm.nLeaf)
    (hr_el : Memory.FramedTriple env.mm.w s (readBitsAtGenProg ⟨env.mm.streamBase, env.elemOff +
      (subIdx * env.mm.nLeaf + r) * env.idBits, env.idBits, env.mm.w⟩) 2 ∅
      fun res t => res = a.val ∧ t = s)
    (hr_buf : Memory.FramedTriple env.mm.w s (readBitsAtGenProg ⟨env.mm.streamBase,
      env.bufOff + r * env.rep.slotBits, env.rep.slotBits, env.mm.w⟩) 2 ∅
      fun res t => res = 1 + b.val ∧ t = s) :
    Memory.FramedTriple env.mm.w s (commitRoundStepProg ((env, subIdx), r))
      12 env.writeRegion (CommitStepPost env r a (some b) s) := by
  have := a.isLt
  have hhi_act : env.actOff + env.mm.uLeaf + env.mm.nLeaf ≤ env.writeEndBit := by
    have := env.actEndBit_le_writeEnd
    dsimp only [MinimapBaseSubEnv.mm] at *
    wram_omega
  have h1w : 1 ≤ env.mm.w := Nat.le_trans (by decide) hv.six_le_w
  have hr1 := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwf h1w
    (lo := env.actOff) (hi := env.actOff + env.mm.uLeaf + env.mm.nLeaf)
    (Nat.le_add_right _ _) (by omega) (bitPos := env.actOff + a.val) (width := 1) (val := 0)
  let s1 : Memory.State :=
    ⟨writeBitsAt env.mm.streamBase (env.actOff + a.val) 1 env.mm.w s.mem 0, s.frontier⟩
  have hr2 := writeBitsAt_region_step env.mm.streamBase env.mm.w (s := s1) hv.w_pos hr1.1 h1w
    (lo := env.actOff + env.mm.uLeaf) (hi := env.actOff + env.mm.uLeaf + env.mm.nLeaf)
    (Nat.le_add_right _ _) (by omega)
    (bitPos := env.actOff + env.mm.uLeaf + b.val) (width := 1) (val := 0)
  have hge : 0 < 1 + b.val ∧ 1 + b.val ≤ env.mm.nLeaf := ⟨by omega, by omega⟩
  have hw1 := writeBitsAt_base_ft hv hwf h1w (by omega)
    (bitPos := env.actOff + a.val) (width := 1) (val := 0)
  have hw2 : Memory.FramedTriple env.mm.w s1 (writeBitsAtGenProg (⟨env.mm.streamBase,
      env.actOff + env.mm.uLeaf + (1 + b.val - 1), 1, env.mm.w⟩, 0)) 4 env.writeRegion fun r t =>
      r = () ∧ t = ⟨writeBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
        env.mm.w s1.mem 0, s1.frontier⟩ := by
    rw [Nat.add_sub_cancel_left]
    exact writeBitsAt_base_ft (s := s1) hv hr1.1 h1w (by omega)
      (bitPos := env.actOff + env.mm.uLeaf + b.val) (width := 1) (val := 0)
  unfold commitRoundStepProg commitRoundCoreProg
  dsimp only [MinimapBaseSubEnv.toRoundStepEnv]
  framed_triple [hr_el, hr_buf, hge, hw1, hw2]
  refine ⟨rfl, hr2.1, rfl, fun u => ?_, fun b' => ?_, fun off wid hd => ?_⟩
  · rw [hr2.2.2.2.1 (env.actOff + u.val) 1
      (Or.inl (Nat.le_trans (Nat.add_le_add_left u.isLt _) (Nat.le_add_right _ _)))]
    by_cases hu : u = a
    · subst hu
      rw [ite_eq_left ⟨rfl, Option.isSome_some⟩]
      exact hr1.2.2.1 (Nat.pow_pos two_pos)
    · have hne : a.val ≠ u.val := Fin.val_ne_of_ne (Ne.symm hu)
      rw [ite_eq_right (by simp [hu]),
        hr1.2.2.2.1 _ _ (if _ : a.val < u.val then Or.inr (by omega) else Or.inl (by omega))]
  · by_cases hb' : b = b'
    · exact hb' ▸ (ite_eq_left rfl).symm ▸ hr2.2.2.1 (Nat.pow_pos two_pos)
    · have hne : b.val ≠ b'.val := Fin.val_ne_of_ne hb'
      rw [ite_eq_right (fun h => hb' (Option.some.inj h)),
        hr2.2.2.2.1 _ _ (if _ : b.val < b'.val then Or.inr (by omega) else Or.inl (by omega)),
        hr1.2.2.2.1 _ _ (Or.inr (by omega))]
  · dsimp only [MinimapScanEnv.actEndBit] at hd
    rw [← Nat.add_assoc] at hd
    exact (hr2.2.2.2.2 off wid (hd.imp (fun h => by omega) (fun h => by omega))).trans
      (hr1.2.2.2.2 off wid hd)

private theorem commitRoundStepProg_ft {X subIdx r : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hr : r < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem)
    (rm : Option (Fin env.mm.nLeaf))
    (hbuf : readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits)
      env.rep.slotBits env.mm.w s.mem = match rm with | none => 0 | some b => 1 + b.val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let a := S.val.orderEmbOfFin S.property ⟨r, hr⟩
    Memory.FramedTriple env.mm.w s (commitRoundStepProg ((env, subIdx), r))
      12 env.writeRegion (CommitStepPost env r a rm s) := by
  intro si S a
  have hr_el := readBitsAt_base_ft_val hv (hv.elem_entry_lt hsub hr) (helem si ⟨r, hr⟩)
  have hr_buf := readBitsAt_base_ft_val hv
    ((hv.buf_entry_lt hr).trans_le env.writeEndBit_le_endBit) hbuf
  cases rm with
  | none =>
    have hneg : ¬(0 < 0 ∧ 0 ≤ env.mm.nLeaf) := by omega
    unfold commitRoundStepProg commitRoundCoreProg
    dsimp only [MinimapBaseSubEnv.toRoundStepEnv]
    framed_triple [hr_el, hr_buf, hneg]
    exact ⟨rfl, hwf, rfl, fun _ => by simp, fun _ => by simp, fun _ _ _ => rfl⟩
  | some b => exact commitRoundStepProg_ft_some hv hwf a b hr_el hr_buf

private theorem commitRoundLoop_preserve {X k : ℕ} {env : MinimapBaseSubEnv}
    {s t : Memory.State} (hv : env.Valid X s.frontier) (hk : k < env.mm.nLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    {rm : Fin env.mm.nLeaf → Option (Fin env.mm.nLeaf)} (hbuf : BufRmRep env rm s.mem)
    (hdisj : ∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem ∧ readBitsAt env.mm.streamBase
      (env.bufOff + k * env.rep.slotBits) env.rep.slotBits env.mm.w t.mem =
      match rm ⟨k, hk⟩ with | none => 0 | some b => 1 + b.val := by
  have := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hk
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  exact ⟨preserve_elem_of_disj hv helem fun o w hlo hhi =>
      hdisj o w (by wram_omega [hv.elem_act_disjoint]),
    (hdisj _ _ (by wram_omega [hv.act_buf_disjoint])).trans (hbuf ⟨k, hk⟩)⟩

private abbrev CommitLoopInv (env : MinimapBaseSubEnv) (s : Memory.State)
    (A : Finset (Fin env.mm.uLeaf)) (B : Finset (Fin env.mm.nLeaf))
    (S : { S : Finset (Fin env.mm.uLeaf) // S.card = env.mm.nLeaf })
    (rm : Fin env.mm.nLeaf → Option (Fin env.mm.nLeaf))
    (k r : ℕ) (t : Memory.State) : Prop :=
  r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
  (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w t.mem =
    if u ∈ A ∧ ∀ j : Fin env.mm.nLeaf, j.val < k →
      S.val.orderEmbOfFin S.property j = u → (rm j).isNone then 1 else 0) ∧
  (∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
      env.mm.w t.mem =
    if b ∈ B ∧ ∀ j : Fin env.mm.nLeaf, j.val < k → rm j ≠ some b then 1 else 0) ∧
  (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem)

private theorem forall_fin_lt_succ {n k : ℕ} (hk : k < n) (P : Fin n → Prop) :
    (∀ j : Fin n, j.val < k + 1 → P j) ↔ (∀ j : Fin n, j.val < k → P j) ∧ P ⟨k, hk⟩ :=
  ⟨fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩,
   fun ⟨h1, h2⟩ j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h1 j) fun heq =>
     (Fin.ext heq : j = ⟨k, hk⟩) ▸ h2⟩

private theorem commitRoundLoop_step {X subIdx k : ℕ} {env : MinimapBaseSubEnv}
    {s t : Memory.State} (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn)
    (hk : k < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem)
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)}
    {rm : Fin env.mm.nLeaf → Option (Fin env.mm.nLeaf)} (hbuf : BufRmRep env rm s.mem)
    (hinv : CommitLoopInv env s A B ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩) rm k k t) :
    CommitRoundStepPre env.mm.w ((env, subIdx), k) t ∧
    Memory.FramedTriple env.mm.w t (commitRoundStepProg ((env, subIdx), k)) 12 env.writeRegion
      (CommitLoopInv env s A B ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩) rm (k + 1)) := by
  obtain ⟨_, hwft, hfrt, hAt, hBt, hdisjt⟩ := hinv
  have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
  obtain ⟨helem_t, hbuf_t⟩ := commitRoundLoop_preserve hv hk helem hbuf hdisjt
  have hst := commitRoundStepProg_ft hv_t hwft hsub hk helem_t (rm ⟨k, hk⟩) hbuf_t
  set S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
    ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
  refine ⟨⟨X, rfl, hv_t, hsub, hk⟩, hst.mono le_rfl fun _ t' ⟨hr', hwft', hfrt', hAu, hBb, hoff⟩ =>
    ⟨hr', hwft', hfrt'.trans hfrt, fun u => ?_, fun b => ?_, fun o w h =>
      (hoff o w h).trans (hdisjt o w h)⟩⟩
  · rw [hAu u, hAt u]
    dsimp only [S] at *
    by_cases hu : u = S.val.orderEmbOfFin S.property ⟨k, hk⟩
    · subst hu
      cases hrm : rm ⟨k, hk⟩ with
      | none =>
        simp only [Option.isSome_none, and_false, Bool.false_eq_true, ↓reduceIte]
        exact if_congr
          (by simp only [forall_fin_lt_succ hk, hrm, Option.isNone_none, implies_true, and_true])
          rfl rfl
      | some b =>
        rw [ite_eq_left ⟨rfl, rfl⟩]
        symm
        refine ite_eq_right fun h => absurd ((congrArg Option.isNone hrm).symm.trans
          (h.2 ⟨k, hk⟩ (Nat.lt_succ_self k) rfl)) Bool.false_ne_true
    · rw [ite_eq_right fun h => hu h.1]
      have hne : S.val.orderEmbOfFin S.property ⟨k, hk⟩ ≠ u := Ne.symm hu
      dsimp only [S] at hne
      exact if_congr
        (by simp only [forall_fin_lt_succ hk, hne, IsEmpty.forall_iff, and_true]) rfl rfl
  · rw [hBb b, hBt b]
    by_cases hrm : rm ⟨k, hk⟩ = some b
    · rw [ite_eq_left hrm, ite_eq_right fun h => h.2 ⟨k, hk⟩ (Nat.lt_succ_self k) hrm]
    · rw [ite_eq_right hrm]
      exact if_congr
        (by simp only [forall_fin_lt_succ hk, ne_eq, hrm, not_false_eq_true, and_true]) rfl rfl

/-- `Memory.FramedTriple` specification for `commitRoundLoopProg`, updating active-item bitmask
`act` to `(DynamicMatching.roundStep π (A, B))` within `12 * nLeaf` cost and `env.writeRegion`. -/
theorem commitRoundLoopProg_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem)
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)}
    (π : DynamicMatching.RoundPerm env.mm.uLeaf env.mm.nLeaf)
    (hA : ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1
        env.mm.w s.mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
        env.mm.w s.mem = if b ∈ B then 1 else 0)
    (hbuf : ∀ r : Fin env.mm.nLeaf,
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      readBitsAt env.mm.streamBase (env.bufOff + r.val * env.rep.slotBits) env.rep.slotBits
        env.mm.w s.mem = match DynamicMatching.roundMatchOpt π A B
          (S.val.orderEmbOfFin S.property r) with | none => 0 | some b => 1 + b.val)
    (hA_sub : A ⊆ ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val) :
    let st' := DynamicMatching.roundStep π (A, B)
    iterationSafe commitRoundStepProg CommitRoundStepPre env.mm.w (env, subIdx) env.mm.nLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (commitRoundLoopProg (((env, subIdx), 0), env.mm.nLeaf))
      (12 * env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧ (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
          if u ∈ st'.1 then 1 else 0) ∧ (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s'.mem =
          if b ∈ st'.2 then 1 else 0) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) :=
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
    ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
  let rm (j : Fin env.mm.nLeaf) :=
    DynamicMatching.roundMatchOpt π A B (S.val.orderEmbOfFin S.property j)
  have hbij : ∀ x (hx : x ∈ A), ∃ j : Fin env.mm.nLeaf, S.val.orderEmbOfFin S.property j = x :=
    fun x hx => ⟨(S.val.orderIsoOfFin S.property).symm ⟨x, hA_sub hx⟩,
      congrArg Subtype.val ((S.val.orderIsoOfFin S.property).apply_symm_apply ⟨x, hA_sub hx⟩)⟩
  Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := commitRoundStepProg)
    (safe := CommitRoundStepPre) (d := (env, subIdx)) (n := env.mm.nLeaf) (a₀ := 0) (c := 12)
    (S := env.writeRegion) (CommitLoopInv env s A B S rm)
    ⟨rfl, hwf, rfl, fun u => by simp [hA u], fun b => by simp [hB b], fun _ _ _ => rfl⟩
    (fun _ hk _ _ hinv _ => by
      rcases hinv.1 with rfl
      exact commitRoundLoop_step hv hsub hk helem hbuf hinv)
    (fun _ t ⟨_, hwft, hfrt, hAt, hBt, hdisjt⟩ _ => ⟨hwft, hfrt, fun u => by
      rw [hAt u, DynamicMatching.roundStep_fst]
      simp only [mem_filter]
      exact if_congr ⟨fun ⟨ha, h⟩ => ⟨ha, (hbij u ha).elim fun j hj => by
          simpa only [rm, hj] using h j j.isLt hj⟩,
        fun ⟨ha, h⟩ => ⟨ha, fun j _ hj => by simpa only [rm, hj] using h⟩⟩ rfl rfl, fun b => by
      rw [hBt b, DynamicMatching.roundStep_snd]
      simp only [mem_filter]
      exact if_congr ⟨fun ⟨hb, h⟩ => ⟨hb, fun a ha => (hbij a ha).elim fun j hj => hj ▸ h j j.isLt⟩,
        fun ⟨hb, h⟩ => ⟨hb, fun j _ => by
          by_cases ha : S.val.orderEmbOfFin S.property j ∈ A
          · exact h _ ha
          · simp [rm, DynamicMatching.roundMatchOpt_eq_none_of_not_mem _ A B ha]⟩⟩ rfl rfl, hdisjt⟩)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
