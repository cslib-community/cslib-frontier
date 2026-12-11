/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.TransRound
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared `Minimap` Transition Target Building and Relocation Emission on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, §3.4, Lemma 3.7](https://arxiv.org/html/2310.20536v1#S3.SS4)), compiling and
verifying transition-row target construction and emission over `MinimapBaseSubEnv`: building the
per-slot relocation target map from a post-replacement matching (`relocTargetPure`), invoking
`emitRelocGenProg` on row `row` of `relocTab`, and packing `(newSub, newRankX, newSlotX, numOps)`
into `transSub[row]`, `transMeta[row]`, and `relocTab[row]` (`transEmitRowProg`), alongside the
single-row representation invariant `RowTransRep` and its congruence/emission theorems.

The outer transition-table loops over all replacement triples `(subIdx, rOld, xNew)`, top-level
`Minimap` table initialization, and the full dynamic dictionary tree remain open under `#5349`.
The `TransEmitArgs` wrapper, Word-RAM programs, `RowTransRep`, and proofs here are original
formalization infrastructure.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TransEmitArgs`: 5-word
  register-encoded arguments `(subIdx, rOld, row, newSub, newRankX)` for transition-row emission.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.relocTargetPure`: pure
  per-destination relocation target map for one replacement transition.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transEmitRowProg`: Word-RAM
  program compiling and emitting one row of `transSub`, `transMeta`, and `relocTab`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TransEmitRowPre`: safety
  precondition for `transEmitRowProg` at machine word width `w` (independent of
  `Memory.WellFormed`).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RowTransRep`: single-row
  transition and relocation representation invariant for `(subIdx, rOld, xNew)`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_transEmitRow`: uniform
  `Realizes .exact` certificate for `transEmitRowProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transEmitRowProg_ft`:
  `Memory.FramedTriple` specification for `transEmitRowProg` within `env.writeRegion`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RowTransRep.congr`: congruence
  principle showing `RowTransRep` depends only on its row entries in `transSub`, `transMeta`, and
  `relocTab`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.rowTransRep_of_emit`: derives
  `RowTransRep` from emitted `transSub`, `transMeta`, and `relocTab` bits.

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

attribute [local wram_arith] MinimapBaseSubEnv.bufEndBit MinimapBaseSubEnv.writeEndBit
  MinimapBaseSubEnv.endBit MinimapScanEnv.schemeEndBit MinimapScanEnv.actEndBit
  MinimapScanEnv.writeEndBit MinimapScanEnv.endBit MinimapElemEnv.writeEndBit
  MinimapElemEnv.elemEndBit MinimapInitEnv.chooseEndBit MinimapInitEnv.writeEndBit
  mmTablesEndOff mmRelocOff mmTransMetaOff mmLookupEndOff mmSubTabOff DisjointIntervals
  MinimapBaseSubEnv.chooseUn MinimapBaseSubEnv.idBits MinimapBaseSubEnv.elemOff
  MinimapBaseSubEnv.actOff MinimapBaseSubEnv.schemeOff MinimapBaseSubEnv.bufOff
  RelocEmitEnv.bufOff RelocEmitEnv.outOff

/-! ### 1. Argument structure, layout bounds, and preservation helpers -/

/-- Word-RAM arguments for emitting one transition row `(subIdx, rOld, row, newSub, newRankX)`. -/
structure TransEmitArgs where
  /-- Source subset index `subIdx < chooseUn`. -/
  subIdx : ℕ
  /-- Evicted element rank `rOld < nLeaf` in the source subset. -/
  rOld : ℕ
  /-- Target row index `row < chooseUn * nLeaf * uLeaf` in `transSub`, `transMeta`, `relocTab`. -/
  row : ℕ
  /-- Packed `choose`-index `newSub < chooseUn` of replacement subset `S'`. -/
  newSub : ℕ
  /-- Zero-based rank `newRankX < nLeaf` of `xNew` inside `S'`. -/
  newRankX : ℕ
  deriving DecidableEq

/-- Faithful `5`-word encoding of `TransEmitArgs`. -/
word_enc_structure encTransEmitArgs : TransEmitArgs where
  subIdx : wordWords, rOld : wordWords, row : wordWords, newSub : wordWords,
  newRankX : wordWords

instance : WordEncoding TransEmitArgs := ⟨5, encTransEmitArgs⟩

private theorem round_wram_facts {env : MinimapBaseSubEnv} {X fr : ℕ} (hv : env.Valid X fr)
    (row r : ℕ) :
    0 < env.mm.w ∧ env.mm.uLeaf < 2 ^ env.mm.w ∧ env.mm.nLeaf < 2 ^ env.mm.w ∧
    2 ≤ env.rep.slotBits ∧ env.rep.slotBits ≤ env.mm.w ∧ env.endBit < 2 ^ env.mm.w ∧
    env.mm.w < 2 ^ env.mm.w ∧ 0 < env.mm.nLeaf ∧ 2 + 2 * env.mm.w < 2 ^ env.mm.w ∧
    env.writeEndBit ≤ env.endBit ∧ 2 * env.mm.nLeaf + 1 < 2 ^ env.mm.w ∧
    env.chooseUn < 2 ^ env.mm.w ∧ 3 * env.rep.slotBits ≤ env.mm.w ∧ env.rep.subBits ≤ env.mm.w ∧
    env.mm.subEntryBits ≤ env.mm.w ∧ env.idBits + 1 ≤ env.mm.w ∧
    row ≤ row * (2 * env.mm.nLeaf) ∧ row ≤ row * env.rep.subBits ∧
    row ≤ row * (3 * env.rep.slotBits) ∧
    row * (2 * env.mm.nLeaf) + r ≤ (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits) ∧
    row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ≤
      (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits) := by
  obtain ⟨_, _, hul, hnl, _, hcu, _, _, h2s, hsb, hbe, hwp, _, hnp, _, h6w⟩ := hv.roundFacts
  have h2w : ∀ k, 6 ≤ k → 2 + 2 * k < 2 ^ k := fun k hk => by
    induction hk with
    | refl => decide
    | @step m hm ih =>
      have : 2 ≤ 2 ^ m := (by decide : 2 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos hm)
      rw [Nat.pow_succ]
      omega
  exact ⟨hv.w_pos, hul, hnl, h2s, hsb, hbe, hwp, hnp, h2w env.mm.w h6w,
    env.writeEndBit_le_endBit, hv.two_nLeaf_lt_slotBits.trans_le (Nat.pow_le_pow_right two_pos hsb),
    hcu, hv.three_slotBits_le_w, hv.subBits_le_w, hv.subEntryBits_le_w, hv.idBits_succ_le_w,
    Nat.le_mul_of_pos_right row (Nat.mul_pos (by decide : 0 < 2) hnp),
    Nat.le_mul_of_pos_right row hv.toInitValid.subBits_pos,
    Nat.le_mul_of_pos_right row (Nat.mul_pos (by decide : 0 < 3) (by omega)),
    Nat.le_mul_of_pos_right _ (by omega),
    Nat.mul_le_mul_right _ (Nat.le_add_right _ r)⟩

private theorem base_tablesEnd_le_writeEnd (env : MinimapBaseSubEnv) :
    mmTablesEndOff env.mm env.rep ≤ env.writeEndBit :=
  ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (le_max_left _ _))

private theorem subTab_entry_lt {env : MinimapBaseSubEnv} {X fr subIdx u : ℕ}
    (hv : env.Valid X fr) (hsub : subIdx < env.chooseUn) (hu : u < env.mm.uLeaf) :
    env.mm.subTabOff + (subIdx * env.mm.uLeaf + u) * env.mm.subEntryBits < env.endBit :=
  (Nat.lt_add_of_pos_right hv.toScanValid.subEntryBits_pos).trans_le
    ((hv.subTab_entry_in_tables hsub hu).2.trans
      ((base_tablesEnd_le_writeEnd env).trans env.writeEndBit_le_endBit))

private theorem reloc_entry_bd {env : MinimapBaseSubEnv} {X fr row r : ℕ}
    (hv : env.Valid X fr) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (hr : r < 2 * env.mm.nLeaf) :
    env.mm.mmTabBitOff ≤
      env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits) ∧
    env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits) +
      (2 + 2 * env.rep.slotBits) ≤ mmTablesEndOff env.mm env.rep ∧
    env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits) <
      env.endBit := by
  have hrl := reloc_row_lt hv hrow
  have h1 := StrideOmega.mul_add_le_of_lt (s := 2 + 2 * env.rep.slotBits) hr
  have h2s := hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos
  have htb := (base_tablesEnd_le_writeEnd env).trans env.writeEndBit_le_endBit
  have hro := hv.relocOff_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [Nat.add_mul]
  exact ⟨by wram_omega, by wram_omega, by wram_omega⟩

private theorem buf_preserve_elem {X : ℕ} {env : MinimapBaseSubEnv} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (helem : ElemTabRep env.scan.elem s.mem)
    (hd : ∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem :=
  preserve_elem_of_disj hv helem fun _ _ hlo hhi => hd _ _ (by
    have hdis := hv.elem_buf_disjoint
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    wram_omega)

private theorem buf_preserve_tables {X : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hd : ∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    MinimapTablesRep env.mm X scheme t.mem :=
  htab.congr fun o w hlo hhi => hd o w (by
    have hdis := hv.tables_buf_disjoint
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    wram_omega)

private theorem buf_preserve_reloc {X subIdx rOld xNew row : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s t : Memory.State}
    (hv : env.Valid X s.frontier) (hsub : subIdx < env.chooseUn)
    (hro : rOld < env.mm.nLeaf) (hx : xNew < env.mm.uLeaf)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (hxNew :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      ⟨xNew, hx⟩ ∉ S.val.erase (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩))
    (hrel : ∀ r : Fin env.mm.nLeaf,
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S' := insert ⟨xNew, hx⟩ (S.val.erase (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩))
      readBitsAt env.mm.streamBase (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) *
        (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w s.mem =
        (DynamicMatching.matching scheme S'
          (sPrime_card_eq S.property ⟨rOld, hro⟩ hxNew).le
          (sPrimeElemEquiv S ⟨rOld, hro⟩ hxNew r)).val)
    (hd : ∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ∀ r : Fin env.mm.nLeaf,
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S' := insert ⟨xNew, hx⟩ (S.val.erase (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩))
      readBitsAt env.mm.streamBase (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) *
        (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w t.mem =
        (DynamicMatching.matching scheme S'
          (sPrime_card_eq S.property ⟨rOld, hro⟩ hxNew).le
          (sPrimeElemEquiv S ⟨rOld, hro⟩ hxNew r)).val := fun r => by
  have ⟨hlo, hhi, _⟩ := reloc_entry_bd hv hrow (by omega : r.val < 2 * env.mm.nLeaf)
  have hdis := hv.tables_buf_disjoint
  have h2s := hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [hd _ _ (by wram_omega)]
  exact hrel r

private theorem metaVal_lt_pow {n sb rk sl ops : ℕ}
    (hrk : rk < 2 * n + 1) (hsl : sl < 2 * n + 1) (hops : ops ≤ 2 * n)
    (hm : 2 * n + 1 < 2 ^ sb) :
    rk + (2 * n + 1) * (sl + (2 * n + 1) * ops) < 2 ^ (3 * sb) := by
  have hpow : (2 * n + 1) ^ 3 < 2 ^ (3 * sb) := by
    rw [show 3 * sb = sb * 3 from by omega, Nat.pow_mul]
    exact Nat.pow_lt_pow_left hm (by omega)
  have hcube : (2 * n + 1) ^ 3 = (2 * n + 1) * ((2 * n + 1) * (2 * n + 1)) := by ring
  nlinarith

private theorem transSub_entry_le_writeEnd {env : MinimapBaseSubEnv} {X fr row : ℕ}
    (hv : env.Valid X fr) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    env.rep.transSubOff + row * env.rep.subBits + env.rep.subBits ≤ env.writeEndBit :=
  (transSub_entry_lt hv hrow).trans (by wram_omega [base_tablesEnd_le_writeEnd env])

private theorem transMeta_entry_le_writeEnd {env : MinimapBaseSubEnv} {X fr row : ℕ}
    (hv : env.Valid X fr) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    env.rep.transMetaOff + row * (3 * env.rep.slotBits) + 3 * env.rep.slotBits ≤
      env.writeEndBit :=
  (transMeta_entry_lt hv hrow).trans (by wram_omega [base_tablesEnd_le_writeEnd env])

private theorem base_write_step {env : MinimapBaseSubEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    {bitPos width val : ℕ} (hkw : width ≤ env.mm.w) (hpos : bitPos + width ≤ env.writeEndBit)
    (hwpos : 0 < width) :
    let t := ⟨writeBitsAt env.mm.streamBase bitPos width env.mm.w s.mem val, s.frontier⟩
    Memory.WellFormed env.mm.w t ∧
    (val < 2 ^ width → readBitsAt env.mm.streamBase bitPos width env.mm.w t.mem = val) ∧
    (∀ off w', (off + w' ≤ bitPos ∨ bitPos + width ≤ off) →
      readBitsAt env.mm.streamBase off w' env.mm.w t.mem =
        readBitsAt env.mm.streamBase off w' env.mm.w s.mem) ∧
    Memory.FramedTriple env.mm.w s
      (writeBitsAtGenProg (⟨env.mm.streamBase, bitPos, width, env.mm.w⟩, val)) 4 env.writeRegion
      fun r s' => r = () ∧ s' = t := by
  have hs := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwf hkw le_rfl hpos
    (val := val)
  exact ⟨hs.1, hs.2.2.1, hs.2.2.2.1,
    writeBitsAt_base_ft hv hwf hkw ((Nat.lt_add_of_pos_right hwpos).trans_le hpos)⟩

/-! ### 2. Relocation target buffer construction (`buildTargetLoopProg`) -/

private def buildTargetStepProg : (MinimapBaseSubEnv × TransEmitArgs) × ℕ → Memory.Prog ℕ
  | ((env, args), r) => do
    let a ← readBitsAtGenProg ⟨env.mm.streamBase,
      env.elemOff + (args.subIdx * env.mm.nLeaf + r) * env.idBits, env.idBits, env.mm.w⟩
    if r = args.rOld then pure (r + 1)
    else do
      let oldEntry ← readBitsAtGenProg ⟨env.mm.streamBase,
        env.mm.subTabOff + (args.subIdx * env.mm.uLeaf + a) * env.mm.subEntryBits,
        env.mm.subEntryBits, env.mm.w⟩
      let newSlot ← readBitsAtGenProg ⟨env.mm.streamBase,
        env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits),
        env.rep.slotBits, env.mm.w⟩
      let oldSlot := (oldEntry - 1) / env.mm.nLeaf
      if newSlot ≠ oldSlot then do
        writeBitsAtGenProg (⟨env.mm.streamBase,
          env.bufOff + newSlot * env.rep.slotBits, env.rep.slotBits, env.mm.w⟩, 1 + oldSlot)
        pure (r + 1)
      else pure (r + 1)

private def BuildTargetStepPre (w : ℕ) :
    (MinimapBaseSubEnv × TransEmitArgs) × ℕ → Memory.State → Prop
  | ((env, args), r), s =>
    ∃ (X : ℕ) (hv : env.Valid X s.frontier) (_ : env.mm.w = w) (hsub : args.subIdx < env.chooseUn),
      args.rOld < env.mm.nLeaf ∧ args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf ∧
      r < env.mm.nLeaf ∧ ElemTabRep env.scan.elem s.mem ∧
      (∀ (a : Fin env.mm.uLeaf),
        let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
          ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
        a ∈ S.val →
        1 ≤ readBitsAt env.mm.streamBase (env.mm.subTabOff + (args.subIdx * env.mm.uLeaf + a.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem ∧
        readBitsAt env.mm.streamBase (env.mm.subTabOff + (args.subIdx * env.mm.uLeaf + a.val) *
          env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem ≤ env.mm.nLeaf * env.mm.nLeaf) ∧
      readBitsAt env.mm.streamBase (env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + r) *
        (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w s.mem < env.mm.nLeaf

private theorem realizes_buildTargetStep :
    Realizes .exact buildTargetStepProg WordEncoding.encode WordEncoding.encode
      BuildTargetStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, args⟩, r⟩
    obtain ⟨X, hv, hew, hsub, hro, hrow, hr, helem, hsub_bd, hrel_bd⟩ := h
    subst hew
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let ak := S.val.orderEmbOfFin S.property ⟨r, hr⟩
    have hsub_ak := hsub_bd ak (S.val.orderEmbOfFin_mem S.property ⟨r, hr⟩)
    have hdiv_lt : (readBitsAt env.mm.streamBase (env.mm.subTabOff + (args.subIdx * env.mm.uLeaf +
        ak.val) * env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem - 1) / env.mm.nLeaf <
        env.mm.nLeaf := (Nat.div_lt_iff_lt_mul hv.nLeaf_pos).mpr (by
      dsimp only [MinimapBaseSubEnv.mm] at hsub_ak ⊢
      omega)
    obtain ⟨h1w, a, b, c, hsb, d, e, f, g, h, i, j, k, l, hse, m, _, _, _, n, _⟩ :=
      round_wram_facts hv args.row r
    have := hv.elem_entry_lt hsub hr
    have := subTab_entry_lt hv hsub ak.isLt
    have := (reloc_entry_bd hv hrow (by omega : r < 2 * env.mm.nLeaf)).2.2
    have := Nat.le_mul_of_pos_right (args.subIdx * env.mm.nLeaf + r) hv.idBits_pos
    have := Nat.le_mul_of_pos_right (args.subIdx * env.mm.uLeaf + ak.val)
      hv.toScanValid.subEntryBits_pos
    have := Nat.le_mul_of_pos_right (readBitsAt env.mm.streamBase (env.rep.relocOff + (args.row *
      (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w s.mem)
      (by omega : 0 < env.rep.slotBits)
    have := hv.buf_entry_lt hrel_bd
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    try rw [helem si ⟨r, hr⟩] at *
    clear helem hsub_bd
    dsimp only [si, S, ak, BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
      MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.elemOff,
      MinimapBaseSubEnv.bufOff] at *
    first
      | exact ⟨env.endBit, rfl, h1w, by omega, hv.elem_entry_lt hsub hr, hv.baseFrontier_le⟩
      | exact ⟨env.endBit, rfl, h1w, hse, subTab_entry_lt hv hsub ak.isLt, hv.baseFrontier_le⟩
      | exact ⟨env.endBit, rfl, h1w, hsb, (reloc_entry_bd hv hrow (by omega : r < 2 *
          env.mm.nLeaf)).2.2, hv.baseFrontier_le⟩
      | exact ⟨env.writeEndBit, rfl, h1w, hsb, hv.buf_entry_lt hrel_bd, hv.frontier_writeEnd⟩
      | omega

private def buildTargetLoopProg : ((MinimapBaseSubEnv × TransEmitArgs) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d, r₀), fuel) => iterate buildTargetStepProg d fuel r₀

private theorem realizes_buildTargetLoop :
    Realizes .exact buildTargetLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((d, r₀), fuel) s =>
        iterationSafe buildTargetStepProg BuildTargetStepPre w d fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_buildTargetStep
    fun _ _ => by
    prog_cost [buildTargetStepProg, memoryCost_readBitsAtGenProg, memoryCost_writeBitsAtGenProg]

private noncomputable def matchingEquiv {U' n' : ℕ} (scheme : DynamicMatching.Scheme U' n')
    (A : Finset (Fin U')) (hA : A.card = n') : A ≃ Fin n' :=
  Equiv.ofBijective (DynamicMatching.matching scheme A hA.le)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(DynamicMatching.matching scheme A hA.le).injective, by simp [hA]⟩)

open Classical in
/-- Pure per-destination relocation target map for replacing position `rOld` of `S` with `xNew`
under `scheme`. Active destination slots needing movement receive `1 + oldSlot` and others receive
`0`. -/
noncomputable def relocTargetPure {U' n' : ℕ}
    (scheme : DynamicMatching.Scheme U' n') (S : { T : Finset (Fin U') // T.card = n' })
    (rOld : Fin n') {xNew : Fin U'}
    (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) (b' : ℕ) : ℕ :=
  if hb' : b' < n' then
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let hS' := sPrime_card_eq S.property rOld hxNew
    let a := (matchingEquiv scheme S' hS').symm ⟨b', hb'⟩
    if ha : a.val ∈ S.val.erase (S.val.orderEmbOfFin S.property rOld) then
      let b := (DynamicMatching.matching scheme S.val S.property.le
        ⟨a.val, mem_of_mem_erase ha⟩).val
      if b' = b then 0 else 1 + b
    else 0
  else 0

private theorem relocTargetPure_eq_slot {U' n' : ℕ} (scheme : DynamicMatching.Scheme U' n')
    (S : { T : Finset (Fin U') // T.card = n' }) (rOld : Fin n') {xNew : Fin U'}
    (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    {a : Fin U'} (ha_er : a ∈ S.val.erase (S.val.orderEmbOfFin S.property rOld)) :
    let hS' := sPrime_card_eq S.property rOld hxNew
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let b' := (DynamicMatching.matching scheme S' hS'.le ⟨a, mem_insert_of_mem ha_er⟩).val
    let b := (DynamicMatching.matching scheme S.val S.property.le ⟨a, mem_of_mem_erase ha_er⟩).val
    relocTargetPure scheme S rOld hxNew b' = if b' = b then 0 else 1 + b := by
  intro hS' S' b' b
  have hb'_lt : b' < n' := Fin.isLt _
  have hsym : (matchingEquiv scheme S' hS').symm ⟨b', hb'_lt⟩ =
      ⟨a, mem_insert_of_mem ha_er⟩ := by
    apply (matchingEquiv scheme S' hS').injective
    simp only [Equiv.apply_symm_apply]
    rfl
  have ha_eq : ((matchingEquiv scheme S' hS').symm ⟨b', hb'_lt⟩ : Fin U') = a :=
    congrArg (Subtype.val : ↥S' → Fin U') hsym
  dsimp only [relocTargetPure]
  rw [dite_eq_left hb'_lt, dite_eq_left_of_eq_true (eq_true (ha_eq.symm ▸ ha_er))]
  have hsub : (⟨((matchingEquiv scheme S' hS').symm ⟨b', hb'_lt⟩ : Fin U'),
      mem_of_mem_erase (ha_eq.symm ▸ ha_er)⟩ : ↥S.val) = ⟨a, mem_of_mem_erase ha_er⟩ :=
    Subtype.ext ha_eq
  rw [hsub]

private theorem subTab_slot_val {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hsub : subIdx < env.chooseUn) (a : Fin env.mm.uLeaf)
    (ha : a ∈ ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩).val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let rk := ((S.val.orderIsoOfFin S.property).symm ⟨a, ha⟩).val
    let b := (DynamicMatching.matching scheme S.val S.property.le ⟨a, ha⟩).val
    readBitsAt env.mm.streamBase (env.mm.subTabOff + (subIdx * env.mm.uLeaf + a.val) *
      env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem = 1 + rk + env.mm.nLeaf * b ∧
      rk < env.mm.nLeaf ∧ b < env.mm.nLeaf := by
  intro si S rk b
  have h1 := htab.subTab_eq si a
  dsimp only [si, S] at h1 ⊢
  rw [dite_eq_left ha] at h1
  exact ⟨h1, Fin.isLt _, Fin.isLt _⟩

private theorem buildTargetStepProg_ft {X r : ℕ} {env : MinimapBaseSubEnv} {args : TransEmitArgs}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : args.subIdx < env.chooseUn) (hro_eq : args.rOld = rOld.val)
    (hrow : args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) (hr : r < env.mm.nLeaf)
    (helem : ElemTabRep env.scan.elem s.mem) (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hxNew :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hrel :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
      let hS' := sPrime_card_eq S.property rOld hxNew
      readBitsAt env.mm.streamBase (env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + r) *
        (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w s.mem =
        (DynamicMatching.matching scheme S' hS'.le (sPrimeElemEquiv S rOld hxNew ⟨r, hr⟩)).val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let hS' := sPrime_card_eq S.property rOld hxNew
    let bNew := (DynamicMatching.matching scheme S' hS'.le
      (sPrimeElemEquiv S rOld hxNew ⟨r, hr⟩)).val
    let bOld := (DynamicMatching.matching scheme S.val S.property.le
      ⟨S.val.orderEmbOfFin S.property ⟨r, hr⟩, S.val.orderEmbOfFin_mem S.property ⟨r, hr⟩⟩).val
    Memory.FramedTriple env.mm.w s (buildTargetStepProg ((env, args), r))
      10 env.writeRegion fun res s' =>
      res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ dst < env.mm.nLeaf, readBitsAt env.mm.streamBase (env.bufOff + dst * env.rep.slotBits)
        env.rep.slotBits env.mm.w s'.mem =
        if r ≠ rOld.val ∧ bNew ≠ bOld ∧ dst = bNew then 1 + bOld
        else readBitsAt env.mm.streamBase (env.bufOff + dst * env.rep.slotBits)
          env.rep.slotBits env.mm.w s.mem) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S S' hS' bNew bOld
  let ak := S.val.orderEmbOfFin S.property ⟨r, hr⟩
  have hr_el := (readBitsAt_base_ft hv (hv.elem_entry_lt hsub hr) (width := env.idBits)).mono
    le_rfl fun _ _ h => And.intro (h.1.trans (helem si ⟨r, hr⟩)) h.2
  unfold buildTargetStepProg
  by_cases hro : r = rOld.val
  · simp only [ite_eq_left (hro_eq ▸ hro)]
    framed_triple [hr_el]
    exact ⟨rfl, hwf, rfl, fun dst _ => by simp [hro], fun _ _ _ => rfl⟩
  · simp only [ite_eq_right (show r ≠ args.rOld from hro_eq ▸ hro)]
    have hsub_eq : readBitsAt env.mm.streamBase (env.mm.subTabOff + (args.subIdx * env.mm.uLeaf +
        ak.val) * env.mm.subEntryBits) env.mm.subEntryBits env.mm.w s.mem =
        1 + r + env.mm.nLeaf * bOld := by
      have h1 := (subTab_slot_val hv htab hsub ak (S.val.orderEmbOfFin_mem S.property ⟨r, hr⟩)).1
      exact (congrArg (fun x => _ = 1 + x + env.mm.nLeaf * bOld) (congrArg Fin.val
        ((S.val.orderIsoOfFin S.property).symm_apply_apply ⟨r, hr⟩))).mp h1
    have hdiv : (1 + r + env.mm.nLeaf * bOld - 1) / env.mm.nLeaf = bOld := by
      rw [show 1 + r + env.mm.nLeaf * bOld - 1 = env.mm.nLeaf * bOld + r from by omega]
      stride_omega
    have hr_sub := (readBitsAt_base_ft hv (subTab_entry_lt hv hsub ak.isLt)
      (width := env.mm.subEntryBits)).mono le_rfl fun _ _ h => And.intro (h.1.trans hsub_eq) h.2
    have hr_new : Memory.FramedTriple env.mm.w s _ 2 ∅ (fun res t => res = bNew ∧ t = s) :=
      (readBitsAt_base_ft hv (reloc_entry_bd hv hrow (by omega)).2.2
        (width := env.rep.slotBits)).mono le_rfl fun _ _ h => And.intro (h.1.trans hrel) h.2
    by_cases hne : bNew ≠ bOld
    · have hbuf_lt : env.bufOff + bNew * env.rep.slotBits + env.rep.slotBits ≤ env.bufEndBit := by
        have hbn : bNew < env.mm.nLeaf := Fin.isLt _
        have := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hbn
        dsimp only [bNew, MinimapBaseSubEnv.bufEndBit, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep]
          at *
        omega
      obtain ⟨hwf_ws, hwr_ws, hdp_ws, _⟩ := base_write_step hv hwf hv.slotBits_le_w
        (hbuf_lt.trans env.bufEndBit_le_writeEnd) (lt_of_lt_of_le (by decide)
          (hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos))
        (bitPos := env.bufOff + bNew * env.rep.slotBits) (val := 1 + bOld)
      framed_triple [hdiv, ite_eq_left hne]
      refine ⟨rfl, hwf_ws, rfl, fun dst _ => ?_, fun _ _ h => hdp_ws _ _
        (h.imp (le_trans · (Nat.le_add_right _ _)) (le_trans hbuf_lt ·))⟩
      by_cases hdb : dst = bNew
      · rw [ite_eq_left ⟨hro, hne, hdb⟩, hdb]
        exact hwr_ws ((Nat.add_comm 1 (2 * env.mm.nLeaf) ▸ Nat.add_lt_add_left
          ((Fin.isLt _).trans_le (Nat.le_mul_of_pos_left _ two_pos)) 1).trans
          hv.two_nLeaf_lt_slotBits)
      · rw [ite_eq_right (fun h => hdb h.2.2)]
        have h1 {a b : ℕ} (h : a < b) := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) h
        exact hdp_ws _ _ (((Nat.lt_or_gt_of_ne hdb).imp h1 h1).imp
          (fun _ => by omega) (fun _ => by omega))
    · framed_triple [hdiv, ite_eq_right hne]
      exact ⟨rfl, hwf, rfl, fun _ _ => by simp [hne], fun _ _ _ => rfl⟩

private theorem relocTarget_buf_step {uLeaf nLeaf : ℕ}
    (scheme : DynamicMatching.Scheme uLeaf nLeaf)
    (S : {A : Finset (Fin uLeaf) // A.card = nLeaf})
    (rOld : Fin nLeaf) {xNew : Fin uLeaf}
    (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    {k : ℕ} (hk : k < nLeaf) {dst : ℕ} (hdst : dst < nLeaf) :
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let hS' := sPrime_card_eq S.property rOld hxNew
    let bNew := (DynamicMatching.matching scheme S' hS'.le
      (sPrimeElemEquiv S rOld hxNew ⟨k, hk⟩)).val
    let bOld := (DynamicMatching.matching scheme S.val S.property.le
      ⟨S.val.orderEmbOfFin S.property ⟨k, hk⟩,
        S.val.orderEmbOfFin_mem S.property ⟨k, hk⟩⟩).val
    let r_idx := (sPrimeElemEquiv S rOld hxNew).symm
      ((matchingEquiv scheme S' hS').symm ⟨dst, hdst⟩)
    let prev := if r_idx.val < k then relocTargetPure scheme S rOld hxNew dst else 0
    (if k ≠ rOld.val ∧ bNew ≠ bOld ∧ dst = bNew then 1 + bOld else prev) =
      if r_idx.val < k + 1 then relocTargetPure scheme S rOld hxNew dst else 0 := by
  intro S' hS' bNew bOld r_idx prev
  have hr_eq : r_idx = ⟨k, hk⟩ ↔ dst = bNew :=
    (Equiv.symm_apply_eq _).trans ((Equiv.symm_apply_eq _).trans Fin.ext_iff)
  by_cases hdeq : dst = bNew
  · have hrk : r_idx = ⟨k, hk⟩ := hr_eq.mpr hdeq
    simp only [prev, hrk, lt_self_iff_false, Nat.lt_succ_self, ↓reduceIte]
    by_cases hro : k = rOld.val
    · rw [ite_eq_right (fun h => h.1 hro), relocTargetPure, dite_eq_left hdst,
        dite_eq_right_of_eq_false (eq_false fun hm => hxNew (by
          rw [congrArg Subtype.val ((Equiv.symm_apply_eq _).mp hrk)] at hm
          simpa [sPrimeElemEquiv_apply_val, hro] using hm))]
    · have hk_er : S.val.orderEmbOfFin S.property ⟨k, hk⟩ ∈ S.val.erase _ := mem_erase.mpr ⟨fun h =>
        hro (congrArg Fin.val ((S.val.orderEmbOfFin S.property).injective h)),
        S.val.orderEmbOfFin_mem S.property ⟨k, hk⟩⟩
      have hdx : bNew = (DynamicMatching.matching scheme S' hS'.le ⟨_, mem_insert_of_mem hk_er⟩).val
        := congrArg Fin.val (congrArg _ (Subtype.ext (by
          simp [sPrimeElemEquiv_apply_val, Fin.ext_iff, hro])))
      rw [hdeq, show relocTargetPure scheme S rOld hxNew bNew = if bNew = bOld then 0 else 1 + bOld
        from by conv_lhs => rw [hdx, relocTargetPure_eq_slot scheme S rOld hxNew hk_er, ← hdx]]
      by_cases hb : bNew = bOld <;> simp [hro, hb]
  · rw [ite_eq_right (fun h => hdeq h.2.2)]
    simp only [prev, Nat.lt_succ_iff_lt_or_eq,
      show r_idx.val ≠ k from fun h => hdeq (hr_eq.mp (Fin.ext h)), or_false]

private theorem buildTargetLoopProg_ft {X : ℕ} {env : MinimapBaseSubEnv} {args : TransEmitArgs}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : args.subIdx < env.chooseUn) (hro_eq : args.rOld = rOld.val)
    (hrow : args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem) (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hxNew :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hbuf0 : ∀ dst < env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.bufOff + dst * env.rep.slotBits) env.rep.slotBits env.mm.w
        s.mem = 0)
    (hrel₀ : ∀ r : Fin env.mm.nLeaf,
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
      let hS' := sPrime_card_eq S.property rOld hxNew
      readBitsAt env.mm.streamBase (env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + r.val) *
        (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w s.mem =
        (DynamicMatching.matching scheme S' hS'.le (sPrimeElemEquiv S rOld hxNew r)).val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    iterationSafe buildTargetStepProg BuildTargetStepPre env.mm.w
      (env, args) env.mm.nLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s
      (buildTargetLoopProg (((env, args), 0), env.mm.nLeaf))
      (10 * env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ dst < env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.bufOff + dst * env.rep.slotBits)
          env.rep.slotBits env.mm.w s'.mem = relocTargetPure scheme S rOld hxNew dst) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S
  refine Memory.FramedTriple.iterate (d := (env, args)) (n := env.mm.nLeaf) (a₀ := 0) (c := 10)
    (fun k r t => r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ (dst : ℕ) (hdst : dst < env.mm.nLeaf), readBitsAt env.mm.streamBase (env.bufOff + dst *
        env.rep.slotBits) env.rep.slotBits env.mm.w t.mem = if ((sPrimeElemEquiv S rOld hxNew).symm
          ((matchingEquiv scheme _ (sPrime_card_eq _ rOld hxNew)).symm ⟨dst, hdst⟩)).val < k
          then relocTargetPure scheme S rOld hxNew dst else 0) ∧ ∀ off w', (off + w' ≤ env.bufOff ∨
        env.bufEndBit ≤ off) → readBitsAt env.mm.streamBase off w' env.mm.w t.mem =
        readBitsAt env.mm.streamBase off w' env.mm.w s.mem)
    ⟨rfl, hwf, rfl, fun dst hdst => by simp [hbuf0 dst hdst], fun _ _ _ => rfl⟩
    (fun k hk r t ⟨hr, hwft, hfrt, hbt, hdt⟩ _ => by
      subst r
      have hel := buf_preserve_elem hv helem hdt
      have htb := buf_preserve_tables hv htab hdt
      have hrl := buf_preserve_reloc hv hsub rOld.isLt xNew.isLt hrow hxNew hrel₀ hdt ⟨k, hk⟩
      refine ⟨⟨X, hfrt.symm ▸ hv, rfl, hsub, hro_eq ▸ rOld.isLt, hrow, hk, hel, fun a ha => ?_,
          hrl.trans_lt (Fin.isLt _)⟩, (buildTargetStepProg_ft (hfrt.symm ▸ hv) hwft hsub hro_eq
          hrow hk hel htb hxNew hrl).mono le_rfl fun _ t' ⟨hr', hwft', hfrt', hbuf', hdt'⟩ =>
          ⟨hr', hwft', hfrt'.trans hfrt, fun dst hdst => (hbuf' dst hdst).trans (hbt dst hdst ▸
          relocTarget_buf_step scheme S rOld hxNew hk hdst), fun o w h => (hdt' o w h).trans
          (hdt o w h)⟩⟩
      obtain ⟨h1, _, hm_lt⟩ := subTab_slot_val (hfrt.symm ▸ hv) htb hsub a ha
      have hmul := StrideOmega.mul_add_le_of_lt (s := env.mm.nLeaf) hm_lt
      rw [h1, Nat.mul_comm env.mm.nLeaf]
      exact ⟨by omega, by omega⟩)
    fun _ t ⟨_, hwft, hfrt, hbt, hdt⟩ _ =>
      ⟨hwft, hfrt, fun dst hdst => by simpa [Fin.isLt] using hbt dst hdst, hdt⟩

private theorem relocTarget_props {U' n' : ℕ} (scheme : DynamicMatching.Scheme U' n')
    (S : { T : Finset (Fin U') // T.card = n' }) (rOld : Fin n') {xNew : Fin U'}
    (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) :
    (∀ dst < n', relocTargetPure scheme S rOld hxNew dst ≤ n') ∧
    ((Finset.range n').filter fun b => relocTargetPure scheme S rOld hxNew b ≠ 0).card ≤
      4 * DynamicMatching.rounds scheme S.val + 6 := by
  let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
  let hS' := sPrime_card_eq S.property rOld hxNew
  refine ⟨fun dst _ => ?_, ?_⟩
  · dsimp only [relocTargetPure]
    split_ifs <;> omega
  · refine (Finset.card_le_card_of_injOn (fun (b : ℕ) => if hb : b < n' then
        (((matchingEquiv scheme S' hS').symm ⟨b, hb⟩) : Fin U') else xNew)
      (fun b hb => by
        obtain ⟨hbr, hbn⟩ := mem_filter.mp hb
        have hbl := mem_range.mp hbr
        dsimp only [relocTargetPure] at hbn
        simp only [hbl, ↓reduceDIte] at hbn
        split_ifs at hbn with ha hbeq
        · exact absurd rfl hbn
        · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          dsimp only
          rw [dite_eq_left hbl,
            DynamicMatching.matching_apply scheme S' hS'.le ⟨_, mem_insert_of_mem ha⟩,
            DynamicMatching.matching_apply scheme S.val S.property.le ⟨_, mem_of_mem_erase ha⟩]
          intro hcon
          apply hbeq
          have hveq : (DynamicMatching.matching scheme S' hS'.le
              ⟨((matchingEquiv scheme S' hS').symm ⟨b, hbl⟩).val, mem_insert_of_mem ha⟩).val =
              (DynamicMatching.matching scheme S.val S.property.le
                ⟨((matchingEquiv scheme S' hS').symm ⟨b, hbl⟩).val,
                  mem_of_mem_erase ha⟩).val := congrArg Fin.val (Option.some.inj hcon.symm)
          have hsub_app : DynamicMatching.matching scheme S' hS'.le
              ⟨((matchingEquiv scheme S' hS').symm ⟨b, hbl⟩).val, mem_insert_of_mem ha⟩ =
              ⟨b, hbl⟩ := (matchingEquiv scheme S' hS').apply_symm_apply ⟨b, hbl⟩
          rw [hsub_app] at hveq
          exact hveq
        · exact absurd rfl hbn)
      (fun d₁ hd₁ d₂ hd₂ heq => by
        have h1 : d₁ < n' := mem_range.mp (mem_filter.mp hd₁).1
        have h2 : d₂ < n' := mem_range.mp (mem_filter.mp hd₂).1
        dsimp only at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        exact congrArg Fin.val ((matchingEquiv scheme S' hS').symm.injective
          (Subtype.ext heq)))).trans
      (DynamicMatching.relocDist_replace_le scheme
        (S.val.orderEmbOfFin S.property rOld) xNew S.property.le hS'.le)

/-! ### 3. Single-row transition emission (`transEmitRowProg` and `RowTransRep`) -/

/-- Word-RAM program compiling relocation micro-instructions into `relocTab[args.row]` and writing
`args.newSub` and packed metadata `args.newRankX + M * (newSlotX + M * numOps)` into
`transSub[args.row]` and `transMeta[args.row]`. -/
def transEmitRowProg : MinimapBaseSubEnv × TransEmitArgs → Memory.Prog Unit
  | (env, args) => do
    let newSlotX ← readBitsAtGenProg ⟨env.mm.streamBase,
      env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + args.rOld) * (2 + 2 * env.rep.slotBits),
      env.rep.slotBits, env.mm.w⟩
    let _ ← transClearBufProg env
    let _ ← buildTargetLoopProg (((env, args), 0), env.mm.nLeaf)
    let numOps ← emitRelocGenProg (rowRelocEnv env args.row)
    writeBitsAtGenProg (⟨env.mm.streamBase,
      env.rep.transSubOff + args.row * env.rep.subBits, env.rep.subBits, env.mm.w⟩, args.newSub)
    writeBitsAtGenProg (⟨env.mm.streamBase,
      env.rep.transMetaOff + args.row * (3 * env.rep.slotBits), 3 * env.rep.slotBits, env.mm.w⟩,
      args.newRankX + (2 * env.mm.nLeaf + 1) * (newSlotX + (2 * env.mm.nLeaf + 1) * numOps))
    pure ()

/-- Safety precondition for `transEmitRowProg` at machine word width `w` (independent of
`Memory.WellFormed`). -/
@[expose] def TransEmitRowPre (w : ℕ) : MinimapBaseSubEnv × TransEmitArgs → Memory.State → Prop
  | (env, args), s =>
    ∃ (X : ℕ) (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf)
      (hsub : args.subIdx < env.chooseUn) (hro : args.rOld < env.mm.nLeaf) (hx : Fin env.mm.uLeaf)
      (hv : env.Valid X s.frontier), env.mm.w = w ∧
      args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf ∧
      args.newSub < env.chooseUn ∧ args.newRankX < env.mm.nLeaf ∧
      ElemTabRep env.scan.elem s.mem ∧ MinimapTablesRep env.mm X scheme s.mem ∧
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      ∃ hxNew : hx ∉ S.val.erase (S.val.orderEmbOfFin S.property ⟨args.rOld, hro⟩),
        ∀ r : Fin env.mm.nLeaf,
          readBitsAt env.mm.streamBase (env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + r.val) *
            (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w s.mem =
            (DynamicMatching.matching scheme (insert hx (S.val.erase _))
              (sPrime_card_eq S.property ⟨args.rOld, hro⟩ hxNew).le
              (sPrimeElemEquiv S ⟨args.rOld, hro⟩ hxNew r)).val

/-- Uniform `Realizes .exact` certificate for `transEmitRowProg`. -/
theorem realizes_transEmitRow :
    Realizes .exact transEmitRowProg WordEncoding.encode WordEncoding.encode
      TransEmitRowPre (fun _ _ => 0) := by
  have h0 : Realizes .exact transEmitRowProg WordEncoding.encode WordEncoding.encode
      (fun w d s => TransEmitRowPre w d s ∧ Memory.WellFormed w s) (fun _ _ => 0) := by
    realize [realizes_readBitsAtGen, realizes_transClearBuf, realizes_buildTargetLoop,
      realizes_emitRelocGen, realizes_writeBitsAtGen]
    all_goals
      clear hwords
      rcases d with ⟨env, args⟩
      obtain ⟨⟨X, scheme, hsub, hro, hx, hv, hew, hrow, _, _, helem, htab, hxNew, hrel⟩, hwf⟩ := h
      subst hew
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      obtain ⟨_, t1, _, hs1, _, _, hwf1, hfr1, hbuf1, hd1⟩ :=
        (transClearBufProg_ft hv hwf).exists_eq
      obtain ⟨hbt_pre, hbt_ft⟩ := buildTargetLoopProg_ft (hfr1.symm ▸ hv) hwf1 hsub rfl hrow
        (buf_preserve_elem hv helem hd1) (buf_preserve_tables hv htab hd1) hxNew hbuf1
        (buf_preserve_reloc hv hsub hro hx.isLt hrow hxNew hrel hd1)
      obtain ⟨_, t2, _, hs2, _, _, hwf2, hfr2, hbuf2, _⟩ := hbt_ft.exists_eq
      have hprop := relocTarget_props scheme S ⟨args.rOld, hro⟩ hxNew
      have hv2 := rowRelocEnv_valid (hfr2.symm ▸ hfr1.symm ▸ hv) hrow
      obtain ⟨w3, t3, he_ops, hs3, _, _, he_eq, _, _, _, hfr3, _, _⟩ :=
        (emitRelocGenProg_framedTriple hv2 hwf2 hbuf2 hprop.1).exists_eq
      dsimp only [rowRelocEnv] at he_ops hs3
      have hrl_bd := (reloc_entry_bd hv hrow (by omega : args.rOld < 2 * env.mm.nLeaf)).2.2
      have hts_bd := transSub_entry_le_writeEnd hv hrow
      have htm_bd := transMeta_entry_le_writeEnd hv hrow
      have hm_pow := (metaVal_lt_pow (by omega : args.newRankX < 2 * env.mm.nLeaf + 1)
        (((hrel ⟨args.rOld, hro⟩).trans_lt (Fin.isLt _)).trans (by omega)) (emitRelocPure_len_le
          (target := relocTargetPure scheme S ⟨args.rOld, hro⟩ hxNew))
        hv.two_nLeaf_lt_slotBits).trans_le (Nat.pow_le_pow_right two_pos hv.three_slotBits_le_w)
      have hsm := (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * env.mm.nLeaf + 1)).trans_lt
        ((Nat.le_add_left _ args.newRankX).trans_lt hm_pow)
      obtain ⟨h1w, _, _, _, hsb, _, _, hnp, _, _, _, _, h3s, hsub_w, _, _, _, _, _, _, _⟩ :=
        round_wram_facts hv args.row args.rOld
      repeat first
        | rw [clientState_readBitsAtGenProg] | rw [clientResult_readBitsAtGenProg]
        | rw [hs1] | rw [hs2] | rw [he_ops] | rw [he_eq]
        | rw [clientState_writeBitsAtGenProg] | rw [hs3]
      dsimp only [BitAccessPre, Fits]
      repeat first | rw [hfr3] | rw [hfr2] | rw [hfr1]
      first
        | exact ⟨env.endBit, rfl, h1w, hsb, hrl_bd, hv.baseFrontier_le⟩
        | exact ⟨X, rfl, hv⟩ | exact hbt_pre
        | exact ⟨env.writeEndBit, _, rfl, hv2, hwf2, hbuf2, hprop.1⟩
        | exact ⟨env.writeEndBit, rfl, h1w, hsub_w, (Nat.lt_add_of_pos_right
            hv.toInitValid.subBits_pos).trans_le hts_bd, hv.frontier_writeEnd⟩
        | exact ⟨env.writeEndBit, rfl, h1w, h3s, (Nat.lt_add_of_pos_right (by omega)).trans_le
            htm_bd, hv.frontier_writeEnd⟩
        | exact hm_pow | exact hsm
        | (clear hbt_pre hm_pow hsm hs1 hs2 hs3 he_ops he_eq
           dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.chooseUn] at *
           wram_omega)
  exact h0.consequence_valid fun _ _ _ _ hwf _ hpre => ⟨hpre, hwf⟩

private theorem reloc_slot_disj_entry {off₀ off end_ width row t : ℕ} {env : MinimapBaseSubEnv}
    (hd : DisjointIntervals off₀ end_
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits) +
        (2 + 2 * env.rep.slotBits)))
    (hlo : off₀ ≤ off) (hle : off + width ≤ end_) :
    env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits) +
        (2 + 2 * env.rep.slotBits) ≤ off ∨
      off + width ≤ env.rep.relocOff +
        (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits) := by
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hd ⊢
  exact hd.elim (fun h => Or.inr (hle.trans h)) (fun h => Or.inl (h.trans hlo))

/-- `Memory.FramedTriple` specification for `transEmitRowProg`, compiling relocation instructions
into `relocTab[args.row]` and packing `args.newSub` and `args.newRankX` into `transSub[args.row]`
and `transMeta[args.row]` within `env.writeRegion`. -/
theorem transEmitRowProg_ft {X : ℕ} {env : MinimapBaseSubEnv} {args : TransEmitArgs}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : args.subIdx < env.chooseUn) (hro_eq : args.rOld = rOld.val)
    (hrow : args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem) (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hxNew :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hns :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      let hS' := sPrime_card_eq S.property rOld hxNew
      args.newSub = (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf
        ⟨insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld)), hS'⟩).val)
    (hnrx :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
      let hS' := sPrime_card_eq S.property rOld hxNew
      args.newRankX = ((S'.orderIsoOfFin hS').symm ⟨xNew, mem_insert_self _ _⟩).val)
    (hrel :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
      let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
      let hS' := sPrime_card_eq S.property rOld hxNew
      ∀ r : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.rep.relocOff +
        (args.row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits)) env.rep.slotBits
        env.mm.w s.mem =
        (DynamicMatching.matching scheme S' hS'.le (sPrimeElemEquiv S rOld hxNew r)).val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let hS' := sPrime_card_eq S.property rOld hxNew
    let target := relocTargetPure scheme S rOld hxNew
    let out := emitRelocPure env.mm.nLeaf target
    Memory.FramedTriple env.mm.w s (transEmitRowProg (env, args))
      (10 + 14 * env.mm.nLeaf + emitRelocCost env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      readBitsAt env.mm.streamBase (env.rep.transSubOff + args.row * env.rep.subBits)
        env.rep.subBits env.mm.w s'.mem = args.newSub ∧
      readBitsAt env.mm.streamBase (env.rep.transMetaOff + args.row * (3 * env.rep.slotBits))
        (3 * env.rep.slotBits) env.mm.w s'.mem =
        args.newRankX + (2 * env.mm.nLeaf + 1) *
          ((DynamicMatching.matching scheme S' hS'.le ⟨xNew, mem_insert_self _ _⟩).val +
            (2 * env.mm.nLeaf + 1) * out.1) ∧
      out.1 ≤ 2 * env.mm.nLeaf ∧ out.1 ≤ 8 * DynamicMatching.rounds scheme S.val + 12 ∧
      (∀ t < out.1, (out.2 t / 4) / env.mm.nLeaf < env.mm.nLeaf) ∧
      (∀ t < out.1, readBitsAt env.mm.streamBase (env.rep.relocOff +
        (args.row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
        (2 + 2 * env.rep.slotBits) env.mm.w s'.mem = out.2 t) ∧
      (∀ off width,
        (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        (off + width ≤ env.rep.transSubOff + args.row * env.rep.subBits ∨
          env.rep.transSubOff + (args.row + 1) * env.rep.subBits ≤ off) →
        (off + width ≤ env.rep.transMetaOff + args.row * (3 * env.rep.slotBits) ∨
          env.rep.transMetaOff + (args.row + 1) * (3 * env.rep.slotBits) ≤ off) →
        (off + width ≤ env.rep.relocOff + args.row * (2 * env.mm.nLeaf) *
            (2 + 2 * env.rep.slotBits) ∨
          env.rep.relocOff + (args.row + 1) * (2 * env.mm.nLeaf) *
            (2 + 2 * env.rep.slotBits) ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S S' hS' target out
  let sx := DynamicMatching.matching scheme S' hS'.le ⟨xNew, mem_insert_self _ _⟩
  have hsx_eq : readBitsAt env.mm.streamBase (env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) +
      args.rOld) * (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w s.mem = sx.val := by
    rw [hro_eq, hrel rOld, show sPrimeElemEquiv S rOld hxNew rOld = ⟨xNew, mem_insert_self _ _⟩ from
      Subtype.ext (by simp [sPrimeElemEquiv_apply_val])]
  have hr0_ft := (readBitsAt_base_ft hv (reloc_entry_bd hv hrow
    (by omega : args.rOld < 2 * env.mm.nLeaf)).2.2 (width := env.rep.slotBits)).mono le_rfl
    fun _ _ h => And.intro (h.1.trans hsx_eq) h.2
  obtain ⟨_, t1, _, _, hclr_eq, _, hwf1, hfr1, hbuf1, hd1⟩ :=
    (transClearBufProg_ft hv hwf).exists_eq
  obtain ⟨_, t2, _, _, hbt_eq, _, hwf2, hfr2, hbuf2, hd2⟩ := (buildTargetLoopProg_ft
    (hfr1.symm ▸ hv) hwf1 hsub hro_eq hrow (buf_preserve_elem hv helem hd1)
    (buf_preserve_tables hv htab hd1) hxNew hbuf1
    (buf_preserve_reloc hv hsub rOld.isLt xNew.isLt hrow hxNew hrel hd1)).2.exists_eq
  have hprop := relocTarget_props scheme S rOld hxNew
  obtain ⟨_, t3, _, _, hemit_eq, _, hno, hcard, h2n, hwf3, hfr3, hout3, hd3⟩ :=
    (emitRelocGenProg_framedTriple (rowRelocEnv_valid (hfr2.symm ▸ hfr1.symm ▸ hv) hrow)
      hwf2 hbuf2 hprop.1).exists_eq
  dsimp only [rowRelocEnv] at hno hcard h2n hout3 hd3
  subst hno
  dsimp only [rowRelocEnv] at hemit_eq
  have hv3 : env.Valid X t3.frontier := hfr3.symm ▸ hfr2.symm ▸ hfr1.symm ▸ hv
  have hts_ws := base_write_step hv3 hwf3 hv.subBits_le_w (transSub_entry_le_writeEnd hv3 hrow)
    hv.toInitValid.subBits_pos (bitPos := env.rep.transSubOff + args.row * env.rep.subBits)
    (val := args.newSub)
  have htm_ws := base_write_step hv3 hts_ws.1 hv.three_slotBits_le_w
    (transMeta_entry_le_writeEnd hv3 hrow) (Nat.mul_pos (by decide : 0 < 3) (lt_of_lt_of_le
      (by decide : 0 < 2) (hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos)))
    (s := ⟨writeBitsAt env.mm.streamBase (env.rep.transSubOff + args.row * env.rep.subBits)
      env.rep.subBits env.mm.w t3.mem args.newSub, t3.frontier⟩)
    (bitPos := env.rep.transMetaOff + args.row * (3 * env.rep.slotBits))
    (val := args.newRankX + (2 * env.mm.nLeaf + 1) * (sx.val + (2 * env.mm.nLeaf + 1) * out.1))
  have ⟨hwr1, hwr2⟩ := And.intro hts_ws.2.2.2 htm_ws.2.2.2
  have hmeta_lt := metaVal_lt_pow (n := env.mm.nLeaf)
    ((hnrx ▸ Fin.isLt _).trans (by omega : env.mm.nLeaf < 2 * env.mm.nLeaf + 1))
    ((Fin.isLt sx).trans (by omega : env.mm.nLeaf < 2 * env.mm.nLeaf + 1))
    (emitRelocPure_len_le (target := target)) hv.two_nLeaf_lt_slotBits
  unfold transEmitRowProg
  dsimp only
  framed_walk
  refine ⟨htm_ws.1, hfr3.trans (hfr2.trans hfr1), ?_, htm_ws.2.1 hmeta_lt, h2n,
    hcard.trans ((Nat.mul_le_mul_left 2 hprop.2).trans_eq (by ring)), fun t ht => ?_,
    fun t ht => ?_, fun o w hb hs hm hr => ?_⟩
  · rw [htm_ws.2.2.1 _ _ (Or.inl ((transSub_entry_lt hv hrow).trans
      (hv.transMetaOff_eq ▸ Nat.le_add_right _ _)))]
    exact hts_ws.2.1 (hns ▸ (Fin.isLt _).trans (hv.chooseUn_eq ▸ hv.toInitValid.chooseUn_lt_pow))
  · have := emitRelocPure_code_lt hprop.1 ht
    rw [Nat.div_lt_iff_lt_mul hv.nLeaf_pos, Nat.div_lt_iff_lt_mul (by decide : 0 < 4)]
    nlinarith
  · rw [htm_ws.2.2.1 _ _ (reloc_slot_disj_entry (transMeta_disj_reloc hv) (Nat.le_add_right _ _)
        (transMeta_entry_lt hv hrow)),
      hts_ws.2.2.1 _ _ (reloc_slot_disj_entry (transSub_disj_reloc hv) (Nat.le_add_right _ _)
        (transSub_entry_lt hv hrow))]
    simpa only [Nat.add_mul, Nat.add_assoc] using hout3 t ht
  · rw [htm_ws.2.2.1 o w (by simpa only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] using hm),
      hts_ws.2.2.1 o w (by simpa only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] using hs),
      hd3 o w hb (hr.imp id fun h => by
        simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using h),
      hd2 o w hb, hd1 o w hb]

/-- Single-row transition and relocation representation invariant for replacement `(subIdx, rOld,
xNew)` in `transSub`, `transMeta`, and `relocTab`. -/
@[expose] def RowTransRep (env : MinimapBaseSubEnv)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf)
    (subIdx : Fin (env.mm.uLeaf.choose env.mm.nLeaf)) (rOld : Fin env.mm.nLeaf)
    (xNew : Fin env.mm.uLeaf)
    (hxNew : let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (mem : ℕ → ℕ) : Prop :=
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
  let xOld := S.val.orderEmbOfFin S.property rOld
  let S' := insert xNew (S.val.erase xOld)
  let hS' := sPrime_card_eq S.property rOld hxNew
  let row := (subIdx.val * env.mm.nLeaf + rOld.val) * env.mm.uLeaf + xNew.val
  let M := 2 * env.mm.nLeaf + 1
  let metaVal := readBitsAt env.mm.streamBase
    (env.rep.transMetaOff + row * (3 * env.rep.slotBits)) (3 * env.rep.slotBits) env.mm.w mem
  let numOps := metaVal / (M * M)
  let code := fun t => readBitsAt env.mm.streamBase
    (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
    (2 + 2 * env.rep.slotBits) env.mm.w mem
  readBitsAt env.mm.streamBase (env.rep.transSubOff + row * env.rep.subBits) env.rep.subBits
    env.mm.w mem = (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf ⟨S', hS'⟩).val ∧
  metaVal % M = ((S'.orderIsoOfFin hS').symm ⟨xNew, mem_insert_self _ _⟩).val ∧
  (metaVal / M) % M =
    (DynamicMatching.matching scheme S' hS'.le ⟨xNew, mem_insert_self _ _⟩).val ∧
  numOps ≤ 2 * env.mm.nLeaf ∧
  numOps ≤ 8 * DynamicMatching.rounds scheme S.val + 12 ∧
  (∀ t < numOps, (code t / 4) / env.mm.nLeaf < env.mm.nLeaf) ∧
  (∀ (slots₀ : ℕ → ℕ) (reg₀ : ℕ) (a : Fin env.mm.uLeaf) (ha_er : a ∈ S.val.erase xOld),
    (evalRelocOps env.mm.nLeaf code numOps 0 (slots₀, reg₀)).1
      (DynamicMatching.matching scheme S' hS'.le ⟨a, mem_insert_of_mem ha_er⟩).val =
    slots₀ (DynamicMatching.matching scheme S.val S.property.le ⟨a, mem_of_mem_erase ha_er⟩).val)

/-- `RowTransRep` depends only on the `transSub`, `transMeta`, and `relocTab` bits of row
`(subIdx, rOld, xNew)`. -/
theorem RowTransRep.congr {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {subIdx : Fin (env.mm.uLeaf.choose env.mm.nLeaf)} {rOld : Fin env.mm.nLeaf}
    {xNew : Fin env.mm.uLeaf}
    {hxNew : let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)}
    {mem₁ mem₂ : ℕ → ℕ} (h : RowTransRep env scheme subIdx rOld xNew hxNew mem₁)
    (heq : let row := (subIdx.val * env.mm.nLeaf + rOld.val) * env.mm.uLeaf + xNew.val
      readBitsAt env.mm.streamBase (env.rep.transSubOff + row * env.rep.subBits)
        env.rep.subBits env.mm.w mem₂ =
        readBitsAt env.mm.streamBase (env.rep.transSubOff + row * env.rep.subBits)
          env.rep.subBits env.mm.w mem₁ ∧
      readBitsAt env.mm.streamBase (env.rep.transMetaOff + row * (3 * env.rep.slotBits))
        (3 * env.rep.slotBits) env.mm.w mem₂ =
        readBitsAt env.mm.streamBase (env.rep.transMetaOff + row * (3 * env.rep.slotBits))
          (3 * env.rep.slotBits) env.mm.w mem₁ ∧
      ∀ t < 2 * env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) *
          (2 + 2 * env.rep.slotBits)) (2 + 2 * env.rep.slotBits) env.mm.w mem₂ =
        readBitsAt env.mm.streamBase (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) *
          (2 + 2 * env.rep.slotBits)) (2 + 2 * env.rep.slotBits) env.mm.w mem₁) :
    RowTransRep env scheme subIdx rOld xNew hxNew mem₂ := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rcases heq with ⟨hs, hm, hr⟩
  dsimp only [RowTransRep] at h1 h2 h3 h4 h5 h6 h7 ⊢
  have hce : ∀ t < (readBitsAt env.mm.streamBase (env.rep.transMetaOff + ((subIdx.val *
      env.mm.nLeaf + rOld.val) * env.mm.uLeaf + xNew.val) * (3 * env.rep.slotBits))
      (3 * env.rep.slotBits) env.mm.w mem₂) / ((2 * env.mm.nLeaf + 1) * (2 * env.mm.nLeaf + 1)),
      readBitsAt env.mm.streamBase (env.rep.relocOff + (((subIdx.val * env.mm.nLeaf + rOld.val) *
        env.mm.uLeaf + xNew.val) * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
        (2 + 2 * env.rep.slotBits) env.mm.w mem₂ =
      readBitsAt env.mm.streamBase (env.rep.relocOff + (((subIdx.val * env.mm.nLeaf + rOld.val) *
        env.mm.uLeaf + xNew.val) * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
        (2 + 2 * env.rep.slotBits) env.mm.w mem₁ := fun t ht =>
    hr t (ht.trans_le (hm ▸ h4))
  rw [hm]
  refine ⟨hs.trans h1, h2, h3, h4, h5, fun t ht => ?_, fun slots₀ reg₀ a ha => ?_⟩
  · rw [hce t (hm ▸ ht)]
    exact h6 t ht
  · rw [evalRelocOps_congr_code _ 0 (slots₀, reg₀) fun t ht => by
      simpa only [Nat.zero_add] using hce t (hm ▸ ht)]
    exact h7 slots₀ reg₀ a ha

/-- Derives `RowTransRep` from emitted `transSub`, `transMeta`, and `relocTab` entries matching
the pure `relocTargetPure` / `emitRelocPure` specification. -/
theorem rowTransRep_of_emit {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {subIdx : Fin (env.mm.uLeaf.choose env.mm.nLeaf)} {rOld : Fin env.mm.nLeaf}
    {xNew : Fin env.mm.uLeaf} {mem : ℕ → ℕ}
    (hxNew :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (htsub :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
      let hS' := sPrime_card_eq S.property rOld hxNew
      let row := transRow env subIdx.val rOld.val xNew.val
      readBitsAt env.mm.streamBase (env.rep.transSubOff + row * env.rep.subBits) env.rep.subBits
        env.mm.w mem = (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf
          ⟨insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld)), hS'⟩).val)
    (htmeta :
      let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
      let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
      let hS' := sPrime_card_eq S.property rOld hxNew
      let row := transRow env subIdx.val rOld.val xNew.val
      let out := emitRelocPure env.mm.nLeaf (relocTargetPure scheme S rOld hxNew)
      readBitsAt env.mm.streamBase (env.rep.transMetaOff + row * (3 * env.rep.slotBits))
        (3 * env.rep.slotBits) env.mm.w mem =
        ((S'.orderIsoOfFin hS').symm ⟨xNew, mem_insert_self _ _⟩).val + (2 * env.mm.nLeaf + 1) *
          ((DynamicMatching.matching scheme S' hS'.le ⟨xNew, mem_insert_self _ _⟩).val +
            (2 * env.mm.nLeaf + 1) * out.1))
    (hcode : ∀ t < (emitRelocPure env.mm.nLeaf (relocTargetPure scheme
      ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx) rOld hxNew)).1,
      readBitsAt env.mm.streamBase (env.rep.relocOff +
        (transRow env subIdx.val rOld.val xNew.val * (2 * env.mm.nLeaf) + t) *
          (2 + 2 * env.rep.slotBits)) (2 + 2 * env.rep.slotBits) env.mm.w mem =
        (emitRelocPure env.mm.nLeaf (relocTargetPure scheme
          ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx)
          rOld hxNew)).2 t) :
    RowTransRep env scheme subIdx rOld xNew hxNew mem := by
  let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm subIdx
  let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
  let hS' := sPrime_card_eq S.property rOld hxNew
  let M := 2 * env.mm.nLeaf + 1
  let rk := ((S'.orderIsoOfFin hS').symm ⟨xNew, mem_insert_self _ _⟩).val
  let sl := (DynamicMatching.matching scheme S' hS'.le ⟨xNew, mem_insert_self _ _⟩).val
  let out := emitRelocPure env.mm.nLeaf (relocTargetPure scheme S rOld hxNew)
  have hrk : rk < M := (Fin.isLt _).trans (by omega)
  have hsl : sl < M := (Fin.isLt _).trans (by omega)
  have hmod1 : (rk + M * (sl + M * out.1)) % M = rk := by stride_omega
  have hdiv1 : (rk + M * (sl + M * out.1)) / M = sl + M * out.1 := by stride_omega
  have hmod2 : (sl + M * out.1) % M = sl := by stride_omega
  have hdiv2 : (rk + M * (sl + M * out.1)) / (M * M) = out.1 := by
    rw [← Nat.div_div_eq_div_mul, hdiv1]
    stride_omega
  have hprop := relocTarget_props scheme S rOld hxNew
  dsimp only [RowTransRep]
  rw [show readBitsAt env.mm.streamBase (env.rep.transMetaOff + _ * (3 * env.rep.slotBits))
      (3 * env.rep.slotBits) env.mm.w mem = rk + M * (sl + M * out.1) from htmeta,
    hdiv2, hdiv1]
  refine ⟨htsub, hmod1, hmod2, emitRelocPure_len_le,
    emitRelocPure_len_le_card.trans ((Nat.mul_le_mul_left 2 hprop.2).trans_eq (by ring)),
    fun t ht => ?_, fun slots₀ reg₀ a ha => ?_⟩
  · have hlt := emitRelocPure_code_lt hprop.1 ht
    have h2n : out.1 ≤ 2 * env.mm.nLeaf := emitRelocPure_len_le
    rw [hcode t ht, Nat.div_lt_iff_lt_mul (by omega : 0 < env.mm.nLeaf),
      Nat.div_lt_iff_lt_mul (by omega : 0 < 4)]
    nlinarith
  · rw [evalRelocOps_congr_code _ 0 (slots₀, reg₀) fun t ht => by
      simpa only [Nat.zero_add] using hcode t ht]
    let b' := (DynamicMatching.matching scheme S' hS'.le ⟨a, mem_insert_of_mem ha⟩).val
    let b := (DynamicMatching.matching scheme S.val S.property.le ⟨a, mem_of_mem_erase ha⟩).val
    have htar := relocTargetPure_eq_slot scheme S rOld hxNew ha
    by_cases hbb : b' = b
    · have hz : relocTargetPure scheme S rOld hxNew b' = 0 := by
        dsimp only [b', b] at hbb ⊢
        rw [htar, ite_eq_left hbb]
      rw [emitRelocPure_spec_zero hprop.1 slots₀ reg₀ b' (Fin.isLt _) hz, hbb]
    · have hp : 0 < relocTargetPure scheme S rOld hxNew b' := by
        dsimp only [b', b] at hbb ⊢
        rw [htar, ite_eq_right hbb]
        omega
      have hsub_eq : relocTargetPure scheme S rOld hxNew b' - 1 = b := by
        dsimp only [b', b] at hbb ⊢
        rw [htar, ite_eq_right hbb]
        omega
      rw [emitRelocPure_spec hprop.1 slots₀ reg₀ b' (Fin.isLt _) hp, hsub_eq]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
