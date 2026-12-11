/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.TransSetupMatch
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RelocCompile
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Shared `Minimap` Transition Commit and Multi-Round Matching on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, §3.4, Lemma 3.7](https://arxiv.org/html/2310.20536v1#S3.SS4)), compiling and
verifying Word-RAM transition-row indexing and round matching/commit over `MinimapBaseSubEnv`:
transition-row indexing (`transRow`, `rowRelocEnv`) with slice bounds and disjointness
(`transSub_entry_lt`, `transMeta_entry_lt`, `reloc_row_lt`, `rowRelocEnv_valid`,
`transSub_disj_reloc`, `transMeta_disj_reloc`) and the multi-round transition matching loop
(`transRunRoundStepProg`, `transRunRoundLoopProg`) consumed by the downstream transition-table
emitter (`MinimapInit.TransEmit` / `TransBuild`) under `#5349`, staging `slotBits`-wide
`DynamicMatching.matching` target slot indices in the low `slotBits` bits of the first `nLeaf`
entries of `relocTab[row]` before downstream `emitRelocGenProg (rowRelocEnv env row)` overwrites row
`row` with `(2 + 2 * slotBits)`-bit relocation instructions. Target-array construction and
relocation/transition-table initialization remain open under `#5349`. The `TransRowArgs` wrapper,
`MinimapBaseSubEnv` / `RelocEmitEnv` bridges, and Word-RAM realizations here are original
intermediate formalization infrastructure.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TransRowArgs`: 4-word
  register-encoded replacement and relocation target row descriptor (`replace`, `row`).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transRow`: linearized row index
  `(subIdx * nLeaf + rOld) * uLeaf + xNew` for transition tables.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.rowRelocEnv`: `RelocEmitEnv`
  descriptor targeting row `row` of `relocTab`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transRunRoundStepProg`,
  `TransRunRoundStepPre`, `transRunRoundLoopProg`: multi-round post-replacement matching/commit
  step, precondition, and bounded loop staging `slotBits`-wide target slot indices in `relocTab`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transRow_lt`,
  `base_tablesEnd_le_writeEnd`, `transSub_entry_lt`, `transMeta_entry_lt`, `reloc_row_lt`,
  `reloc_entry_bd`, `two_add_two_mul_lt_pow`, `writeBitsAt_base_step`, `rowRelocEnv_valid`,
  `transSub_disj_reloc`, `transMeta_disj_reloc`: layout bounds, `RelocEmitEnv.Valid` witness, and
  pairwise slice disjointness for transition-row slices.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.memoryCost_transRunRoundStep_pos`,
  `frontier_transRunRoundStep`, `clientResult_transRunRoundStep`: step cost positivity, frontier
  preservation, and step return-index lemmas for `transRunRoundStepProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_transRunRoundLoop`,
  `transRunRoundLoopProg_ft`: uniform `Realizes .exact` and `Memory.FramedTriple` correctness
  staging `DynamicMatching.matching` target slot indices in row `row` of `relocTab`.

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

/-! ### 1. Transition row indexing, `RelocEmitEnv` slices, and layout disjointness -/

/-- Row-commit and multi-round matching arguments bundling replacement parameters `replace` and
target relocation row `row`. -/
structure TransRowArgs where
  /-- Post-replacement parameters `(subIdx, rOld, xNew)`. -/
  replace : TransReplaceArgs
  /-- Target row index `row < chooseUn * nLeaf * uLeaf` in `relocTab`. -/
  row : ℕ
  deriving DecidableEq

/-- Faithful 4-word encoding of `TransRowArgs`. -/
word_enc_structure encTransRowArgs : TransRowArgs where
  replace : encTransReplaceArgs, row : wordWords

instance : WordEncoding TransRowArgs := ⟨4, encTransRowArgs⟩

/-- Linearized transition row index `(subIdx * nLeaf + rOld) * uLeaf + xNew`. -/
abbrev transRow (env : MinimapBaseSubEnv) (subIdx rOld xNew : ℕ) : ℕ :=
  (subIdx * env.mm.nLeaf + rOld) * env.mm.uLeaf + xNew

/-- A transition row index lies strictly below `chooseUn * nLeaf * uLeaf`. -/
theorem transRow_lt {subIdx rOld xNew : ℕ} {env : MinimapBaseSubEnv}
    (hsub : subIdx < env.chooseUn) (hr : rOld < env.mm.nLeaf) (hx : xNew < env.mm.uLeaf) :
    transRow env subIdx rOld xNew < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf := by
  have h1 := StrideOmega.mul_add_le_of_lt (s := env.mm.nLeaf) hsub
  have h2 := StrideOmega.mul_add_le_of_lt (s := env.mm.uLeaf)
    (by omega : subIdx * env.mm.nLeaf + rOld < env.chooseUn * env.mm.nLeaf)
  dsimp only [transRow]
  wram_omega

/-- Specialization of `RelocEmitEnv` targeting row `row` of `relocTab`. -/
abbrev rowRelocEnv (env : MinimapBaseSubEnv) (row : ℕ) : RelocEmitEnv where
  w := env.mm.w
  streamBase := env.mm.streamBase
  nLeaf := env.mm.nLeaf
  slotBits := env.rep.slotBits
  bufOff := env.bufOff
  outOff := env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits)

/-- Shared lookup and transition tables end within `env.writeEndBit`. -/
theorem base_tablesEnd_le_writeEnd (env : MinimapBaseSubEnv) :
    mmTablesEndOff env.mm env.rep ≤ env.writeEndBit :=
  ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- For every machine word width `w ≥ 6`, `2 + 2 * w < 2 ^ w`. -/
theorem two_add_two_mul_lt_pow {w : ℕ} (hw : 6 ≤ w) : 2 + 2 * w < 2 ^ w := by
  induction hw with
  | refl => decide
  | @step m hm ih =>
    have : 2 ≤ 2 ^ m := (by decide : 2 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos hm)
    rw [Nat.pow_succ]
    omega

private theorem reloc_lo_ge_tables {X fr : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr) :
    env.mm.mmTabBitOff ≤ env.rep.relocOff := by
  have h1 := hv.relocOff_eq
  have h2 := hv.transMetaOff_eq
  have h3 := hv.transSubOff_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  wram_omega

/-- Entry `row` of `transSub` fits strictly within `[transSubOff, mmTransMetaOff)`. -/
theorem transSub_entry_lt {X fr row : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    env.rep.transSubOff + row * env.rep.subBits + env.rep.subBits ≤
      mmTransMetaOff env.mm env.rep := by
  have hrow' : row < (env.mm.uLeaf.choose env.mm.nLeaf) * env.mm.nLeaf * env.mm.uLeaf :=
    hv.chooseUn_eq ▸ hrow
  have h1 := StrideOmega.mul_add_le_of_lt (s := env.rep.subBits) hrow'
  have hsub := hv.transSubOff_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [hsub]
  wram_omega

/-- Entry `row` of `transMeta` fits strictly within `[transMetaOff, mmRelocOff)`. -/
theorem transMeta_entry_lt {X fr row : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    env.rep.transMetaOff + row * (3 * env.rep.slotBits) + 3 * env.rep.slotBits ≤
      mmRelocOff env.mm env.rep := by
  have hrow' : row < (env.mm.uLeaf.choose env.mm.nLeaf) * env.mm.nLeaf * env.mm.uLeaf :=
    hv.chooseUn_eq ▸ hrow
  have h1 := StrideOmega.mul_add_le_of_lt (s := 3 * env.rep.slotBits) hrow'
  have hm := hv.transMetaOff_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [hm]
  wram_omega

/-- Row `row` of `relocTab` fits strictly within `[relocOff, mmTablesEndOff)`. -/
theorem reloc_row_lt {X fr row : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
      2 * env.mm.nLeaf * (2 + 2 * env.rep.slotBits) ≤ mmTablesEndOff env.mm env.rep := by
  have hrow' : row < (env.mm.uLeaf.choose env.mm.nLeaf) * env.mm.nLeaf * env.mm.uLeaf :=
    hv.chooseUn_eq ▸ hrow
  have h1 := StrideOmega.mul_add_le_of_lt (s := 2 * env.mm.nLeaf) hrow'
  have h2 := Nat.mul_le_mul_right (2 + 2 * env.rep.slotBits) h1
  have hr := hv.relocOff_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [hr]
  simp only [Nat.add_mul] at h2
  wram_omega

/-- `rowRelocEnv env row` satisfies `RelocEmitEnv.Valid env.writeEndBit fr` when `row` is in
range. -/
theorem rowRelocEnv_valid {X fr row : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) :
    (rowRelocEnv env row).Valid env.writeEndBit fr := by
  have hrl := reloc_row_lt hv hrow
  have hrb := hrl.trans (base_tablesEnd_le_writeEnd env)
  have hlo := reloc_lo_ge_tables hv
  have hdisj := hv.tables_buf_disjoint
  have h2s := hv.two_le_slotBits hv.nLeaf_pos
  have h3s := hv.three_slotBits_le_w
  have h2n := hv.two_nLeaf_lt_slotBits
  refine ⟨hv.nLeaf_pos, ?_, ?_, le_max_right _ _, hrb, ?_,
    Nat.lt_of_le_of_lt env.writeEndBit_le_endBit hv.baseEndBit_fits, hv.frontier_writeEnd⟩
  · exact (Nat.le_mul_of_pos_left env.mm.nLeaf (by decide : 0 < 2)).trans_lt
      (Nat.lt_of_succ_lt h2n)
  · have hle : 2 + 2 * env.rep.slotBits ≤ 3 * env.rep.slotBits := by
      have : 2 ≤ env.rep.slotBits := h2s
      omega
    exact hle.trans h3s
  · dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    exact hdisj.elim (fun h => Or.inr (by wram_omega)) (fun h => Or.inl (by wram_omega))

/-- Slice `transSub` is disjoint from every relocation micro-instruction `t` in row `row`. -/
theorem transSub_disj_reloc {X fr row t : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr) :
    DisjointIntervals env.rep.transSubOff (mmTransMetaOff env.mm env.rep)
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits) +
        (2 + 2 * env.rep.slotBits)) := by
  have hm := hv.transMetaOff_eq
  have hr := hv.relocOff_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  exact Or.inl (by wram_omega)

/-- Slice `transMeta` is disjoint from every relocation micro-instruction `t` in row `row`. -/
theorem transMeta_disj_reloc {X fr row t : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr) :
    DisjointIntervals env.rep.transMetaOff (mmRelocOff env.mm env.rep)
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits))
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + t) * (2 + 2 * env.rep.slotBits) +
        (2 + 2 * env.rep.slotBits)) := by
  have hr := hv.relocOff_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  exact Or.inl (by wram_omega)

/-! ### 2. Round-commit loop (`transCommitStepProg` / `transCommitLoopProg`) -/

/-- Entry `(row, j)` of `relocTab` lies within `[mmTabBitOff, mmTablesEndOff]` and strictly
below `env.endBit`. -/
theorem reloc_entry_bd {X fr row j : ℕ} {env : MinimapBaseSubEnv} (hv : env.Valid X fr)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) (hj : j < 2 * env.mm.nLeaf) :
    env.mm.mmTabBitOff ≤ env.rep.relocOff +
      (row * (2 * env.mm.nLeaf) + j) * (2 + 2 * env.rep.slotBits) ∧
    env.rep.relocOff + (row * (2 * env.mm.nLeaf) + j) * (2 + 2 * env.rep.slotBits) +
      (2 + 2 * env.rep.slotBits) ≤ mmTablesEndOff env.mm env.rep ∧
    env.rep.relocOff + (row * (2 * env.mm.nLeaf) + j) * (2 + 2 * env.rep.slotBits) <
      env.endBit := by
  have hm := StrideOmega.mul_add_le_of_lt (s := 2 + 2 * env.rep.slotBits) hj
  have hrl := reloc_row_lt hv hrow
  have hro := hv.relocOff_eq
  have h2s := hv.two_le_slotBits hv.nLeaf_pos
  have htb := (base_tablesEnd_le_writeEnd env).trans env.writeEndBit_le_endBit
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
  rw [Nat.add_mul]
  exact ⟨by wram_omega, by wram_omega, by wram_omega⟩

private theorem reloc_entry_disj_act {X fr row j : ℕ} {env : MinimapBaseSubEnv}
    (hv : env.Valid X fr) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (hj : j < 2 * env.mm.nLeaf) :
    env.rep.relocOff + (row * (2 * env.mm.nLeaf) + j) * (2 + 2 * env.rep.slotBits) +
      env.rep.slotBits ≤ env.actOff ∨
    env.scan.actEndBit ≤
      env.rep.relocOff + (row * (2 * env.mm.nLeaf) + j) * (2 + 2 * env.rep.slotBits) := by
  obtain ⟨hlo, hhi, _⟩ := reloc_entry_bd hv hrow hj
  exact hv.tables_act_disjoint.imp
    (fun h => (Nat.add_le_add_left (by omega : env.rep.slotBits ≤ 2 + 2 * env.rep.slotBits) _).trans
      (hhi.trans h))
    (fun h => h.trans hlo)

private theorem trans_reloc_pos_lt {env : MinimapBaseSubEnv} {X fr row r : ℕ}
    (hv : env.Valid X fr) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (hr : r < env.mm.nLeaf) :
    env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits) <
      env.writeEndBit := by
  obtain ⟨_, hr_hi, _⟩ := reloc_entry_bd hv hrow (by omega : r < 2 * env.mm.nLeaf)
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega : 0 < 2 + 2 * env.rep.slotBits))
    (hr_hi.trans (base_tablesEnd_le_writeEnd env))

private def transCommitStepProg : (MinimapBaseSubEnv × TransRowArgs) × ℕ → Memory.Prog ℕ := fun x =>
  match x with
  | ((env, args), r) => do
    let a ← readTransElemProg ((env, args.replace), r)
    let v ← readBitsAtGenProg ⟨env.mm.streamBase,
      env.bufOff + r * env.rep.slotBits, env.rep.slotBits, env.mm.w⟩
    if 0 < v ∧ v ≤ env.mm.nLeaf then do
      writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + a, 1, env.mm.w⟩, 0)
      writeBitsAtGenProg
        (⟨env.mm.streamBase, env.actOff + env.mm.uLeaf + (v - 1), 1, env.mm.w⟩, 0)
      writeBitsAtGenProg (⟨env.mm.streamBase,
        env.rep.relocOff + (args.row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits),
        env.rep.slotBits, env.mm.w⟩, v - 1)
      pure (r + 1)
    else pure (r + 1)

private def TransCommitStepPre (w : ℕ) :
    (MinimapBaseSubEnv × TransRowArgs) × ℕ → Memory.State → Prop
  | ((env, args), r), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ args.replace.subIdx < env.chooseUn ∧
      args.replace.xNew < env.mm.uLeaf ∧ args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf ∧
      r < env.mm.nLeaf

private theorem realizes_transCommitStep :
    Realizes .exact transCommitStepProg WordEncoding.encode WordEncoding.encode
      TransCommitStepPre (fun _ _ => 0) := by
  realize [realizes_readTransElem, realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, ⟨⟨subIdx, rOld, xNew⟩, row⟩⟩, r⟩
    obtain ⟨X, hew, hv, hsub, hx, hrow, hr⟩ := h
    subst hew
    have ha_lt := clientResult_readTransElem_lt (args := ⟨subIdx, rOld, xNew⟩) (r := r) hv hx
    have hfr_el : ((Memory.spec 0).clientState s
        (readTransElemProg ((env, ⟨subIdx, rOld, xNew⟩), r))).frontier = s.frontier :=
      congrArg Memory.State.frontier (clientState_readTransElem _ _)
    obtain ⟨_, _, hul_w, hnl_w, _, hcu_w, _, _, h2s, hsb_w, hbe_fits, hw_pow, _, hnp, _, _⟩ :=
      hv.roundFacts
    have hact_end : env.actOff + (env.mm.uLeaf + env.mm.nLeaf) ≤ env.writeEndBit :=
      env.actEndBit_le_writeEnd
    have hwe_le := env.writeEndBit_le_endBit
    have hr_bd := trans_reloc_pos_lt hv hrow hr
    have hbuf_end := (hv.buf_entry_lt hr).trans_le hwe_le
    have hact1 := (Nat.add_lt_add_left (ha_lt.trans_le (Nat.le_add_right _ _))
      env.actOff).trans_le hact_end
    have hmul_row := Nat.le_mul_of_pos_right row (Nat.mul_pos (by decide : 0 < 2) hnp)
    have hmul_rel := Nat.le_mul_of_pos_right (row * (2 * env.mm.nLeaf) + r)
      (Nat.add_pos_left (by decide : 0 < 2) (2 * env.rep.slotBits))
    have hmul_buf := Nat.le_mul_of_pos_right r (Nat.lt_of_lt_of_le (by decide) h2s)
    have h2w : 2 + 2 * env.mm.w < 2 ^ env.mm.w := two_add_two_mul_lt_pow hv.six_le_w
    have hlt_pow := hv.two_nLeaf_lt_slotBits.trans_le (Nat.pow_le_pow_right two_pos hsb_w)
    have hwe_fits : env.writeEndBit < 2 ^ env.mm.w := hwe_le.trans_lt hbe_fits
    have hfr_we := hv.frontier_writeEnd
    have := hmem.frontier_fits
    repeat
      first | rw [clientState_readBitsAtGenProg] at * | rw [clientState_writeBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
      MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.bufOff, MinimapBaseSubEnv.actOff] at *
    rw [hfr_el] at *
    first
      | exact ⟨X, rfl, hv, hsub, hr, hx⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, hsb_w, hbuf_end, hv.baseFrontier_le⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, by omega, hact1, hfr_we⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, by omega, by omega, hfr_we⟩
      | exact hbuf_end.trans hbe_fits
      | exact hact1.trans hwe_fits
      | exact hr_bd.trans hwe_fits
      | omega

private def transCommitLoopProg :
    ((MinimapBaseSubEnv × TransRowArgs) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d, r₀), fuel) => iterate transCommitStepProg d fuel r₀

private theorem realizes_transCommitLoop :
    Realizes .exact transCommitLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((d, r₀), fuel) s =>
        iterationSafe transCommitStepProg TransCommitStepPre w d fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_transCommitStep
    fun _ _ => by
      prog_cost [transCommitStepProg, clientState_readTransElem, memoryCost_readBitsAtGenProg]

private theorem frontier_transCommitStep {d a t} :
    ((Memory.spec 0).clientState t (transCommitStepProg (d, a))).frontier = t.frontier := by
  rcases d with ⟨env, args⟩
  dsimp only [transCommitStepProg]
  rw [StateTransitionSpec.clientState_bind, clientState_readTransElem,
    StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg,
      StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg,
      StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg,
      StateTransitionSpec.clientState_pure]
  · rw [StateTransitionSpec.clientState_pure]

private theorem clientResult_transCommitStep (d : MinimapBaseSubEnv × TransRowArgs)
    (k : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (transCommitStepProg (d, k)) = k + 1 := by
  rcases d with ⟨env, args⟩
  dsimp only [transCommitStepProg]
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind]
  split_ifs
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  · exact StateTransitionSpec.clientResult_pure _ _

private abbrev CommitStepPost (env : MinimapBaseSubEnv) (row r : ℕ) (a : Fin env.mm.uLeaf)
    (rm : Option (Fin env.mm.nLeaf)) (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop :=
  res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
  (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
    if u = a ∧ rm.isSome then 0
    else readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem) ∧
  (∀ b' : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b'.val) 1
      env.mm.w s'.mem =
    if rm = some b' then 0
    else readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b'.val) 1 env.mm.w s.mem) ∧
  (readBitsAt env.mm.streamBase
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits))
      env.rep.slotBits env.mm.w s'.mem =
    match rm with
    | some b => b.val
    | none => readBitsAt env.mm.streamBase
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits))
      env.rep.slotBits env.mm.w s.mem) ∧
  (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    (off + width ≤ env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) *
        (2 + 2 * env.rep.slotBits) ∨
      env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r) * (2 + 2 * env.rep.slotBits) +
        env.rep.slotBits ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s.mem)

private theorem reloc_row_disj_tables {X row m off width : ℕ} {env : MinimapBaseSubEnv}
    {fr : ℕ} (hv : env.Valid X fr)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) (hm_le : m ≤ 2 * env.mm.nLeaf)
    (hm : off + width ≤ env.mm.mmTabBitOff ∨ mmTablesEndOff env.mm env.rep ≤ off) :
    off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
      env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
        m * (2 + 2 * env.rep.slotBits) ≤ off := by
  have hrb := reloc_row_lt hv hrow
  have hlo := reloc_lo_ge_tables hv
  exact hm.imp (fun h => h.trans (hlo.trans (Nat.le_add_right _ _)))
    (fun h => (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm_le) _).trans (hrb.trans h))

private theorem elemTab_preserve_of_reloc {X row m : ℕ} {env : MinimapBaseSubEnv}
    {s t : Memory.State} (hv : env.Valid X s.frontier)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf) (hm_le : m ≤ 2 * env.mm.nLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hdisj : ∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
      (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
      (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
        env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
          m * (2 + 2 * env.rep.slotBits) ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ElemTabRep env.scan.elem t.mem :=
  preserve_elem_of_disj hv helem fun o w _ _ =>
    hdisj o w (by wram_omega [hv.elem_act_disjoint]) (by wram_omega [hv.elem_buf_disjoint])
      (reloc_row_disj_tables hv hrow hm_le (off := o) (width := w)
        (by wram_omega [hv.tables_elem_disjoint]))

/-- Single-write memory step and `Memory.FramedTriple` at `pos < env.writeEndBit`. -/
theorem writeBitsAt_base_step {X pos width val : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hwf : Memory.WellFormed env.mm.w s) (hv : env.Valid X s.frontier)
    (hwid : width ≤ env.mm.w) (hlt : pos < env.writeEndBit) :
    let s' : Memory.State :=
      ⟨writeBitsAt env.mm.streamBase pos width env.mm.w s.mem val, s.frontier⟩
    Memory.WellFormed env.mm.w s' ∧
    (val < 2 ^ width → readBitsAt env.mm.streamBase pos width env.mm.w s'.mem = val) ∧
    (∀ off w', (off + w' ≤ pos ∨ pos + width ≤ off) →
      readBitsAt env.mm.streamBase off w' env.mm.w s'.mem =
        readBitsAt env.mm.streamBase off w' env.mm.w s.mem) ∧
    Memory.FramedTriple env.mm.w s (writeBitsAtGenProg (⟨env.mm.streamBase, pos, width, env.mm.w⟩,
      val)) 4 env.writeRegion fun res t => res = () ∧ t = s' := by
  have hr := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwf hwid
    (lo := pos) (hi := pos + width) le_rfl le_rfl (val := val)
  exact ⟨hr.1, fun hval => hr.2.2.1 hval, fun off w' h => hr.2.2.2.1 off w' h,
    writeBitsAt_base_ft hv hwf hwid hlt⟩

private theorem commitStep_ft {X subIdx r row : ℕ} {env : MinimapBaseSubEnv}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hr : r < env.mm.nLeaf)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (rm : Option (Fin env.mm.nLeaf))
    (hbuf : readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits) env.rep.slotBits
      env.mm.w s.mem = match rm with | none => 0 | some b => 1 + b.val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let a := (sPrimeElemEquiv S rOld hxNew ⟨r, hr⟩).val
    Memory.FramedTriple env.mm.w s
      (transCommitStepProg ((env, ⟨⟨subIdx, rOld.val, xNew.val⟩, row⟩), r))
      16 env.writeRegion (CommitStepPost env row r a rm s) := by
  intro si S a
  have hr_el := (readTransElemProg_ft (args := (⟨subIdx, rOld.val, xNew.val⟩ : TransReplaceArgs))
    hv hsub hr helem).mono le_rfl (fun v s' h => (And.intro (h.1.trans (by simp only [a, S, si,
      sPrimeElemEquiv_apply_val, apply_ite Fin.val, Fin.ext_iff])) h.2 : v = a.val ∧ s' = s))
  have hr_buf := (readBitsAt_base_ft hv ((hv.buf_entry_lt hr).trans_le env.writeEndBit_le_endBit)
    (width := env.rep.slotBits)).mono le_rfl fun _ _ h => And.intro (h.1.trans hbuf) h.2
  unfold transCommitStepProg
  cases rm with
  | none =>
    dsimp only at hr_buf
    framed_triple [hr_el, hr_buf, (by omega : ¬(0 < (0 : ℕ) ∧ 0 ≤ env.mm.nLeaf))]
    · exact ⟨rfl, hwf, rfl, fun _ => by simp, fun _ => by simp, rfl, fun _ _ _ _ => rfl⟩
    · exact (by decide : 2 + (2 + max 0 0) ≤ 16)
  | some b =>
    dsimp only [CommitStepPost, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    have hdisj := reloc_entry_disj_act hv hrow (by omega : r < 2 * env.mm.nLeaf)
    have hb_lt_slot : b.val < 2 ^ env.rep.slotBits := b.isLt.trans ((Nat.le_mul_of_pos_left
      env.mm.nLeaf (by decide : 0 < 2)).trans_lt (Nat.lt_of_succ_lt hv.two_nLeaf_lt_slotBits))
    let uL := env.scan.elem.base.ctx.env.uLeaf
    have ha' : a.val < uL := a.isLt
    have hb' : b.val < env.scan.elem.base.ctx.env.nLeaf := b.isLt
    obtain ⟨hwf1, hv1, hp1, hf1⟩ := writeBitsAt_base_step (pos := env.actOff + a.val) (val := 0)
      hwf hv hv.w_pos (by wram_omega [env.actEndBit_le_writeEnd, ha'])
    obtain ⟨hwf2, hv2, hp2, hf2⟩ := writeBitsAt_base_step (val := 0) (pos := env.actOff + uL +
      (1 + b.val - 1)) hwf1 hv hv.w_pos (by wram_omega [env.actEndBit_le_writeEnd, hb'])
    obtain ⟨hwf3, hv3, hp3, hf3⟩ := writeBitsAt_base_step (val := 1 + b.val - 1) hwf2 hv
      hv.slotBits_le_w (trans_reloc_pos_lt hv hrow hr)
    framed_triple [hr_el, hr_buf,
      ⟨Nat.add_pos_left Nat.zero_lt_one b.val, Nat.add_comm 1 b.val ▸ b.isLt⟩, hf1, hf2, hf3]
    simp only [Nat.add_sub_cancel_left] at hwf3 hp2 hp3 hv2 hv3 ⊢
    refine ⟨rfl, hwf3, rfl, fun u => ?_, fun b' => ?_, hv3 hb_lt_slot, fun o w ha hrw =>
      (hp3 o w hrw).trans ((hp2 o w (by wram_omega [hb'])).trans (hp1 o w (by wram_omega [ha'])))⟩
    · have hu_lt : u.val < uL := u.isLt
      rw [hp3 _ _ (by wram_omega [hdisj, hu_lt]), hp2 _ _ (Or.inl (by omega))]
      by_cases hu : u = a
      · rw [hu, ite_eq_left ⟨rfl, rfl⟩]
        exact hv1 (Nat.pow_pos two_pos)
      · have := Fin.val_ne_of_ne hu
        rw [ite_eq_right (mt And.left hu)]
        exact hp1 (env.actOff + u.val) 1 (by omega)
    · have hb'_lt : b'.val < env.scan.elem.base.ctx.env.nLeaf := b'.isLt
      rw [hp3 (env.actOff + uL + b'.val) 1 (by wram_omega [hdisj, hb'_lt])]
      by_cases hbb : b' = b
      · rw [hbb, ite_eq_left rfl]
        exact hv2 (Nat.pow_pos two_pos)
      · have := Fin.val_ne_of_ne hbb
        rw [ite_eq_right fun h => hbb (Option.some.inj h).symm]
        exact (hp2 (env.actOff + uL + b'.val) 1 (by omega)).trans (hp1 _ 1 (Or.inr (by omega)))

private theorem act_mask_step {n k : ℕ} {A P : Prop} {Q : Fin n → Prop}
    [Decidable A] [Decidable P] [Decidable (∀ j : Fin n, j.val < k → Q j)]
    [Decidable (∀ j : Fin n, j.val < k + 1 → Q j)] (hk : k < n) (hP : ¬P ↔ Q ⟨k, hk⟩) :
    (if P then 0 else if A ∧ ∀ j : Fin n, j.val < k → Q j then 1 else 0) =
      if A ∧ ∀ j : Fin n, j.val < k + 1 → Q j then 1 else 0 := by
  by_cases h : P
  · exact (ite_eq_left h).trans (ite_eq_right fun ⟨_, hq⟩ =>
      absurd (hq ⟨k, hk⟩ (Nat.lt_succ_self k)) (mt hP.mpr (not_not_intro h))).symm
  · exact (ite_eq_right h).trans (if_congr (and_congr_right fun _ =>
      ⟨fun hq j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hq j)
        fun e => (Fin.ext e : j = ⟨k, hk⟩) ▸ hP.mp h,
      fun hq j hj => hq j (Nat.lt_succ_of_lt hj)⟩) rfl rfl)

private abbrev TransCommitLoopInv (env : MinimapBaseSubEnv) (row : ℕ) (s₀ : Memory.State)
    (π : DynamicMatching.RoundPerm env.mm.uLeaf env.mm.nLeaf)
    (A : Finset (Fin env.mm.uLeaf)) (B : Finset (Fin env.mm.nLeaf))
    (f : Fin env.mm.nLeaf → Fin env.mm.uLeaf) (k r : ℕ) (t : Memory.State) : Prop :=
  r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s₀.frontier ∧
  (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w t.mem =
    if u ∈ A ∧ ∀ j : Fin env.mm.nLeaf, j.val < k → f j = u →
      (DynamicMatching.roundMatchOpt π A B (f j)).isNone then 1 else 0) ∧
  (∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
      env.mm.w t.mem =
    if b ∈ B ∧ ∀ j : Fin env.mm.nLeaf, j.val < k →
      DynamicMatching.roundMatchOpt π A B (f j) ≠ some b then 1 else 0) ∧
  (∀ (j : Fin env.mm.nLeaf), j.val < k →
    readBitsAt env.mm.streamBase
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + j.val) * (2 + 2 * env.rep.slotBits))
      env.rep.slotBits env.mm.w t.mem =
    match DynamicMatching.roundMatchOpt π A B (f j) with
    | some b => b.val
    | none => readBitsAt env.mm.streamBase
      (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + j.val) * (2 + 2 * env.rep.slotBits))
      env.rep.slotBits env.mm.w s₀.mem) ∧
  (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
      env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
        k * (2 + 2 * env.rep.slotBits) ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s₀.mem)

private theorem transCommitLoopProg_ft {X subIdx row : ℕ} {env : MinimapBaseSubEnv}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf}
    {π : DynamicMatching.RoundPerm env.mm.uLeaf env.mm.nLeaf}
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hA_sub : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      A ⊆ insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld)))
    (hA : ∀ u : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
        if b ∈ B then 1 else 0)
    (hbuf : ∀ r : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.bufOff + r.val * env.rep.slotBits) env.rep.slotBits
        env.mm.w s.mem =
        let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
          ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
        match DynamicMatching.roundMatchOpt π A B (sPrimeElemEquiv S rOld hxNew r).val with
        | none => 0 | some b => 1 + b.val) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let f := sPrimeElemEquiv S rOld hxNew
    let st' := DynamicMatching.roundStep π (A, B)
    let args : TransRowArgs := ⟨⟨subIdx, rOld.val, xNew.val⟩, row⟩
    iterationSafe transCommitStepProg TransCommitStepPre env.mm.w (env, args) env.mm.nLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (transCommitLoopProg (((env, args), 0), env.mm.nLeaf))
      (16 * env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
          if u ∈ st'.1 then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s'.mem =
          if b ∈ st'.2 then 1 else 0) ∧
      (∀ (r : Fin env.mm.nLeaf),
        readBitsAt env.mm.streamBase
          (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits))
          env.rep.slotBits env.mm.w s'.mem =
          match DynamicMatching.roundMatchOpt π A B (f r).val with
          | some b => b.val
          | none => readBitsAt env.mm.streamBase
            (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits))
            env.rep.slotBits env.mm.w s.mem) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
          env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
            env.mm.nLeaf * (2 + 2 * env.rep.slotBits) ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S f st' args
  refine Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := transCommitStepProg)
    (safe := TransCommitStepPre) (d := (env, args)) (n := env.mm.nLeaf) (a₀ := 0) (c := 16)
    (S := env.writeRegion) (TransCommitLoopInv env row s π A B fun j => (f j).val)
    ⟨rfl, hwf, rfl, by simp [hA], by simp [hB], fun _ _ => by omega, fun _ _ _ _ => rfl⟩
    (fun _ hk k t ⟨rfl, hwft, hfrt, hAt, hBt, hrel, hdisj⟩ _ => by
      let sb := env.scan.elem.base.ctx.layout.slotBits
      have hmk := StrideOmega.mul_add_le_of_lt (b := env.scan.elem.base.ctx.env.nLeaf) (s := sb) hk
      have hbuf_k := (hdisj (env.bufOff + k * sb) sb (by wram_omega [hv.act_buf_disjoint, hmk])
        (reloc_row_disj_tables hv hrow (m := k) (by omega) (off := env.bufOff + k * sb)
          (width := sb) (by wram_omega [hv.tables_buf_disjoint, hmk]))).trans (hbuf ⟨k, hk⟩)
      have hst := commitStep_ft (hfrt.symm ▸ hv) hwft hsub hk hrow (elemTab_preserve_of_reloc
        hv hrow (m := k) (by omega) helem fun o w ha _ hr => hdisj o w ha hr) hxNew _ hbuf_k
      refine ⟨⟨X, rfl, hfrt.symm ▸ hv, hsub, xNew.isLt, hrow, hk⟩, hst.mono le_rfl fun _ t'
        ⟨hr', hwft', hfrt', hA', hB', hrel', hdt'⟩ => ⟨hr', hwft', hfrt'.trans hfrt, fun u => ?_,
          fun b => ?_, fun j hjk => ?_, fun off wid ha hrw => ?_⟩⟩
      · rw [hA' u, hAt u]
        exact act_mask_step hk ⟨fun hn hfj => by simpa [f, S, si, Option.not_isSome_iff_eq_none,
            hfj.symm] using hn, fun hq ⟨h1, h2⟩ => Option.isSome_iff_ne_none.mp h2
            (Option.isNone_iff_eq_none.mp (hq h1.symm))⟩
      · rw [hB' b, hBt b]
        exact act_mask_step hk Iff.rfl
      · have hda := reloc_entry_disj_act hv hrow (by omega : j.val < 2 * env.mm.nLeaf)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
        · exact (hdt' _ _ hda (Or.inl (by stride_omega))).trans (hrel j hlt)
        · obtain rfl : j = ⟨k, hk⟩ := Fin.ext heq
          dsimp only [f, S, si] at hrel' ⊢
          cases hrm : DynamicMatching.roundMatchOpt π A B _
          · simp only [hrm] at hrel' ⊢
            exact hrel'.trans (hdisj _ _ hda (Or.inr
              (Nat.add_mul (row * (2 * env.mm.nLeaf)) k _ ▸ Nat.le_of_eq (Nat.add_assoc _ _ _))))
          · simpa [hrm] using hrel'
      · refine (hdt' off wid ha ?_).trans (hdisj off wid ha (hrw.imp id (Nat.le_trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _))))
        simp only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at hrw ⊢
        exact hrw.imp (fun h => h.trans (Nat.le_add_right _ _)) (fun h => by omega))
    (fun _ t ⟨_, hwft, hfrt, hAt, hBt, hrel, hdt⟩ _ => by
      have g : ∀ a ∈ A, ∃ j : Fin env.mm.nLeaf, (f j).val = a := fun a ha =>
        ⟨f.symm ⟨a, hA_sub ha⟩, congrArg Subtype.val (f.apply_symm_apply ⟨a, hA_sub ha⟩)⟩
      refine ⟨hwft, hfrt, fun u => (hAt u).trans (by
        simp only [st', DynamicMatching.roundStep_fst, mem_filter]
        exact if_congr ⟨fun ⟨ha, h⟩ => ⟨ha, (g u ha).elim fun j hj => hj ▸ h j j.isLt hj⟩,
          fun ⟨ha, h⟩ => ⟨ha, fun j _ hj => hj.symm ▸ h⟩⟩ rfl rfl),
        fun b => (hBt b).trans (by
          simp only [st', DynamicMatching.roundStep_snd, mem_filter]
          exact if_congr ⟨fun p => ⟨p.1, fun a ha => (g a ha).elim fun j e => e ▸ p.2 j j.isLt⟩,
            fun ⟨hb, h⟩ => ⟨hb, fun j _ => if ha : (f j).val ∈ A then h _ ha else by
              simp [DynamicMatching.roundMatchOpt_eq_none_of_not_mem _ A B ha]⟩⟩ rfl rfl),
        fun r => hrel r r.isLt, hdt⟩)

/-! ### 3. Multi-round transition matching loop (`transRunRoundLoopProg`) -/

/-- Single matching/commit round for post-replacement subset `args.replace` into row `args.row`
of `relocTab`. -/
def transRunRoundStepProg : (MinimapBaseSubEnv × TransRowArgs) × ℕ → Memory.Prog ℕ
  | ((env, args), roundIdx) =>
    if env.mm.nLeaf = 0 then do
      let _ ← readBitsAtGenProg ⟨env.mm.streamBase, env.actOff, 1, env.mm.w⟩
      pure (roundIdx + 1)
    else do
      let _ ← transMatchLoopProg (((env, ⟨args.replace, roundIdx⟩), 0), env.mm.nLeaf)
      let _ ← transCommitLoopProg (((env, args), 0), env.mm.nLeaf)
      pure (roundIdx + 1)

/-- Safety precondition for `transRunRoundStepProg` at machine word width `w`. -/
@[expose] def TransRunRoundStepPre (w : ℕ) :
    (MinimapBaseSubEnv × TransRowArgs) × ℕ → Memory.State → Prop
  | ((env, args), roundIdx), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ args.replace.subIdx < env.chooseUn ∧
      args.replace.xNew < env.mm.uLeaf ∧ args.row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf ∧
      roundIdx < env.mm.uLeaf

private theorem realizes_transRunRoundStep :
    Realizes .exact transRunRoundStepProg WordEncoding.encode WordEncoding.encode
      TransRunRoundStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_transMatchLoop, realizes_transCommitLoop]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, ⟨⟨subIdx, rOld, xNew⟩, row⟩⟩, roundIdx⟩
    obtain ⟨X, hew, hv, hsub, hx, hrow, hrnd⟩ := h
    subst hew
    obtain ⟨hw1, _, hul_w, hnl_w, hun_w, hcu_w, _, _, _, _, _, _, _, hnp, _, _⟩ := hv.roundFacts
    have hm_fr : ((Memory.spec 0).clientState s (transMatchLoopProg
        (((env, ⟨⟨subIdx, rOld, xNew⟩, roundIdx⟩), 0), env.mm.nLeaf))).frontier = s.frontier :=
      iterate_invariant_of transMatchStepProg _ (fun _ _ t => t.frontier = s.frontier)
        (fun _ _ _ ht => frontier_transMatchStep.trans ht) rfl
    have hm_safe : iterationSafe transMatchStepProg TransMatchStepPre env.mm.w
        (env, ⟨⟨subIdx, rOld, xNew⟩, roundIdx⟩) env.mm.nLeaf 0 s :=
      iterationSafe_of_invariant (fun k a t => a = k ∧ env.Valid X t.frontier) ⟨rfl, hv⟩
        fun k hk a t ⟨heq, hvt⟩ => by
          subst a
          exact ⟨⟨X, rfl, hvt, hsub, hx, hrnd, hk⟩, clientResult_transMatchStep _ _ _,
            frontier_transMatchStep.symm ▸ hvt⟩
    have hc_safe : iterationSafe transCommitStepProg TransCommitStepPre env.mm.w
        (env, ⟨⟨subIdx, rOld, xNew⟩, row⟩) env.mm.nLeaf 0 ((Memory.spec 0).clientState s
          (transMatchLoopProg (((env, ⟨⟨subIdx, rOld, xNew⟩, roundIdx⟩), 0), env.mm.nLeaf))) :=
      iterationSafe_of_invariant (fun k a t => a = k ∧ env.Valid X t.frontier)
        ⟨rfl, hm_fr.symm ▸ hv⟩ fun k hk a t ⟨heq, hvt⟩ => by
          subst a
          exact ⟨⟨X, rfl, hvt, hsub, hx, hrow, hk⟩, clientResult_transCommitStep _ _ _,
            frontier_transCommitStep.symm ▸ hvt⟩
    dsimp only [Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.chooseUn] at *
    first
      | exact hm_safe
      | exact hc_safe
      | exact False.elim (by omega)
      | wram_omega

/-- Bounded multi-round matching/commit loop staging `slotBits`-wide target slot indices in the
low `slotBits` bits of the first `nLeaf` entries of `relocTab[row]` across `fuel` scheme rounds. -/
@[expose] def transRunRoundLoopProg :
    ((MinimapBaseSubEnv × TransRowArgs) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d, r₀), fuel) => iterate transRunRoundStepProg d fuel r₀

/-- `transRunRoundStepProg` executes at least one memory step. -/
theorem memoryCost_transRunRoundStep_pos (d : MinimapBaseSubEnv × TransRowArgs)
    (r : ℕ) (s : Memory.State) : 1 ≤ memoryCost (transRunRoundStepProg (d, r)) s := by
  rcases d with ⟨env, ⟨replace, _⟩⟩
  dsimp only [transRunRoundStepProg]
  have := memoryCost_transMatchStep_pos (env, ⟨replace, r⟩) 0 s
  split_ifs with h0
  · prog_cost [memoryCost_readBitsAtGenProg]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    prog_cost [transMatchLoopProg, hk, iterate]

/-- Uniform `Realizes .exact` certificate for `transRunRoundLoopProg`. -/
theorem realizes_transRunRoundLoop :
    Realizes .exact transRunRoundLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((d, r₀), fuel) s =>
        iterationSafe transRunRoundStepProg TransRunRoundStepPre w d fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_transRunRoundStep
    fun _ _ => memoryCost_transRunRoundStep_pos _ _ _

/-- `transRunRoundStepProg` preserves the memory frontier. -/
theorem frontier_transRunRoundStep {d a t} :
    ((Memory.spec 0).clientState t (transRunRoundStepProg (d, a))).frontier = t.frontier := by
  rcases d with ⟨env, args⟩
  dsimp only [transRunRoundStepProg]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
      StateTransitionSpec.clientState_pure]
  · have hm : ∀ s', ((Memory.spec 0).clientState s'
        (transMatchLoopProg (((env, ⟨args.replace, a⟩), 0), env.mm.nLeaf))).frontier =
          s'.frontier := fun s' =>
        iterate_invariant_of transMatchStepProg _ (fun _ _ u => u.frontier = s'.frontier)
          (fun _ _ _ hu => frontier_transMatchStep.trans hu) rfl
    have hc : ∀ s', ((Memory.spec 0).clientState s'
        (transCommitLoopProg (((env, args), 0), env.mm.nLeaf))).frontier = s'.frontier :=
      fun s' => iterate_invariant_of transCommitStepProg _
        (fun _ _ u => u.frontier = s'.frontier)
        (fun _ _ _ hu => frontier_transCommitStep.trans hu) rfl
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure, hc, hm]

/-- `transRunRoundStepProg` always returns `k + 1`. -/
theorem clientResult_transRunRoundStep (d : MinimapBaseSubEnv × TransRowArgs)
    (k : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (transRunRoundStepProg (d, k)) = k + 1 := by
  rcases d with ⟨env, args⟩
  dsimp only [transRunRoundStepProg]
  split_ifs
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]

private theorem transRunRoundStepProg_ft {X subIdx row roundIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : ∀ (i : Fin env.mm.uLeaf), IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hA_sub : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      (DynamicMatching.stateAt scheme (insert xNew
        (S.val.erase (S.val.orderEmbOfFin S.property rOld))) Finset.univ roundIdx).1 ⊆
      insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld)))
    (hA : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w
        s.mem = if u ∈ (DynamicMatching.stateAt scheme (insert xNew
          (S.val.erase (S.val.orderEmbOfFin S.property rOld))) Finset.univ roundIdx).1
        then 1 else 0)
    (hB : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase
        (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
        if b ∈ (DynamicMatching.stateAt scheme (insert xNew
          (S.val.erase (S.val.orderEmbOfFin S.property rOld))) Finset.univ roundIdx).2
        then 1 else 0) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let f := sPrimeElemEquiv S rOld hxNew
    let st := DynamicMatching.stateAt scheme S' Finset.univ roundIdx
    let st' := DynamicMatching.stateAt scheme S' Finset.univ (roundIdx + 1)
    Memory.FramedTriple env.mm.w s
      (transRunRoundStepProg ((env, ⟨⟨subIdx, rOld.val, xNew.val⟩, row⟩), roundIdx))
      ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 16 * env.mm.nLeaf)
      env.writeRegion fun res s' =>
      res = roundIdx + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      st'.1 ⊆ S' ∧
      (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w
        s'.mem = if u ∈ st'.1 then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
        env.mm.w s'.mem = if b ∈ st'.2 then 1 else 0) ∧
      (∀ (r : Fin env.mm.nLeaf),
        readBitsAt env.mm.streamBase
          (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits))
          env.rep.slotBits env.mm.w s'.mem =
          match DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) st.1 st.2 (f r).val with
          | some b => b.val
          | none => readBitsAt env.mm.streamBase
            (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits))
            env.rep.slotBits env.mm.w s.mem) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
          env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
            env.mm.nLeaf * (2 + 2 * env.rep.slotBits) ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S S' f st st'
  have hne0 : env.mm.nLeaf ≠ 0 := Nat.ne_of_gt hv.nLeaf_pos
  obtain ⟨_, t1, _, _, hhm, _, hwf1, hfr1, hbuf1, hd1⟩ :=
    (transMatchLoopProg_ft hv hwf hsub hrnd helem hsch hxNew st.1 st.2 hA hB).2.exists_eq
  have hv1 : env.Valid X t1.frontier := hfr1.symm ▸ hv
  have he1 : ElemTabRep env.scan.elem t1.mem :=
    preserve_elem_of_disj hv helem fun o w _ _ => hd1 o w (by wram_omega [hv.elem_buf_disjoint])
  have hA1 : ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1
      env.mm.w t1.mem = if u ∈ st.1 then 1 else 0 := fun u =>
    have hu : u.val < env.scan.elem.base.ctx.env.uLeaf := u.isLt
    (hd1 _ _ (by wram_omega [hv.act_buf_disjoint])).trans (hA u)
  have hB1 : ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase
      (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w t1.mem = if b ∈ st.2 then 1 else 0 :=
    fun b =>
    have hb : b.val < env.scan.elem.base.ctx.env.nLeaf := b.isLt
    (hd1 (env.actOff + env.scan.elem.base.ctx.env.uLeaf + b.val) 1
      (by wram_omega [hv.act_buf_disjoint])).trans (hB b)
  obtain ⟨_, t2, _, _, hcm, _, hwf2, hfr2, hA2, hB2, hrel2, hd2⟩ :=
    (transCommitLoopProg_ft hv1 hwf1 hsub hrow he1 hxNew hA_sub hA1 hB1 hbuf1).2.exists_eq
  unfold transRunRoundStepProg
  dsimp only
  rw [ite_eq_right hne0]
  dsimp only [MinimapBaseSubEnv.mm] at hhm hcm ⊢
  framed_walk
  have hstep : st' = DynamicMatching.roundStep (scheme ⟨roundIdx, hrnd⟩) (st.1, st.2) :=
    DynamicMatching.stateAt_succ_of_lt scheme S' Finset.univ hrnd
  have hsub' : st'.1 ⊆ S' :=
    hstep ▸ DynamicMatching.roundStep_fst _ _ _ ▸ (filter_subset _ _).trans hA_sub
  refine ⟨rfl, hwf2, hfr2.trans hfr1, hsub', fun u => hstep ▸ hA2 u, fun b => hstep ▸ hB2 b,
    fun r => (hrel2 r).trans ?_, fun o w ha hb hr => (hd2 o w ha hr).trans (hd1 o w hb)⟩
  cases DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) st.1 st.2 (f r).val with
  | some _ => rfl
  | none =>
    obtain ⟨hlo, hhi, _⟩ := reloc_entry_bd hv hrow
      (Nat.lt_of_lt_of_le r.isLt (Nat.le_mul_of_pos_left _ (by decide)))
    have htb := hv.tables_buf_disjoint
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hlo hhi htb ⊢
    exact hd1 _ _ (by wram_omega)

private abbrev TransRunRoundInv (env : MinimapBaseSubEnv) (row : ℕ) (s₀ : Memory.State)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf)
    (S' : { T : Finset (Fin env.mm.uLeaf) // T.card = env.mm.nLeaf })
    (f : Fin env.mm.nLeaf → ↥S'.val) (k r : ℕ) (t : Memory.State) : Prop :=
  r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s₀.frontier ∧
  (DynamicMatching.stateAt scheme S'.val Finset.univ k).1 ⊆ S'.val ∧
  (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w t.mem =
    if u ∈ (DynamicMatching.stateAt scheme S'.val Finset.univ k).1 then 1 else 0) ∧
  (∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1
      env.mm.w t.mem =
    if b ∈ (DynamicMatching.stateAt scheme S'.val Finset.univ k).2 then 1 else 0) ∧
  (∀ r : Fin env.mm.nLeaf, (f r).val ∉ (DynamicMatching.stateAt scheme S'.val Finset.univ k).1 →
    readBitsAt env.mm.streamBase (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) *
      (2 + 2 * env.rep.slotBits)) env.rep.slotBits env.mm.w t.mem =
      (DynamicMatching.matching scheme S'.val S'.property.le (f r)).val) ∧
  (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
    (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
    (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
      env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
        env.mm.nLeaf * (2 + 2 * env.rep.slotBits) ≤ off) →
    readBitsAt env.mm.streamBase off width env.mm.w t.mem =
      readBitsAt env.mm.streamBase off width env.mm.w s₀.mem)

/-- `Memory.FramedTriple` specification for `transRunRoundLoopProg`, staging the full-scheme
`slotBits`-wide `DynamicMatching.matching` target slot indices of `S' = (S \ {xOld}) ∪ {xNew}` in
the low `slotBits` bits of the first `nLeaf` entries of `relocTab[row]` (before downstream
`emitRelocGenProg (rowRelocEnv env row)` overwrites row `row` with `(2 + 2 * slotBits)`-bit
relocation instructions) in cost `((4 * (uLeaf + nLeaf) + 16) * nLeaf + 16 * nLeaf) * uLeaf`
within `env.writeRegion`. -/
theorem transRunRoundLoopProg_ft {X subIdx row : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrow : row < env.chooseUn * env.mm.nLeaf * env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : ∀ (i : Fin env.mm.uLeaf), IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (hA0 : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      ∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w
        s.mem = if u ∈ insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
        then 1 else 0)
    (hB0 : ∀ b : Fin env.mm.nLeaf, readBitsAt env.mm.streamBase
      (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem = 1) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let hS' := sPrime_card_eq S.property rOld hxNew
    let S' := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    let f := sPrimeElemEquiv S rOld hxNew
    let args : TransRowArgs := ⟨⟨subIdx, rOld.val, xNew.val⟩, row⟩
    iterationSafe transRunRoundStepProg TransRunRoundStepPre env.mm.w (env, args) env.mm.uLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (transRunRoundLoopProg (((env, args), 0), env.mm.uLeaf))
      (((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 16 * env.mm.nLeaf) *
        env.mm.uLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ r : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase
          (env.rep.relocOff + (row * (2 * env.mm.nLeaf) + r.val) * (2 + 2 * env.rep.slotBits))
          env.rep.slotBits env.mm.w s'.mem =
          (DynamicMatching.matching scheme S' hS'.le (f r)).val) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        (off + width ≤ env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) ∨
          env.rep.relocOff + row * (2 * env.mm.nLeaf) * (2 + 2 * env.rep.slotBits) +
            env.mm.nLeaf * (2 + 2 * env.rep.slotBits) ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S hS' S' f args
  dsimp only [transRunRoundLoopProg]
  refine Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := transRunRoundStepProg)
    (safe := TransRunRoundStepPre) (d := (env, args)) (n := env.mm.uLeaf) (a₀ := 0)
    (c := (4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf + 16 * env.mm.nLeaf)
    (S := env.writeRegion) (TransRunRoundInv env row s scheme ⟨S', hS'⟩ f)
    ⟨rfl, hwf, rfl, by simp [DynamicMatching.stateAt_zero],
      fun u => (DynamicMatching.stateAt_zero scheme S' Finset.univ).symm ▸ hA0 u,
      fun b => by simp [DynamicMatching.stateAt_zero, hB0 b],
      fun r hr => absurd (f r).property (by
        simp only [DynamicMatching.stateAt_zero] at hr
        exact hr),
      fun _ _ _ _ _ => rfl⟩
    (fun k hk r t ⟨hr, hwft, hfrt, hsubA, hAt, hBt, hrel, hdt⟩ _ => by
      subst r
      have hvt : env.Valid X t.frontier := hfrt.symm ▸ hv
      have hdisj_tbl : ∀ o w, (o + w ≤ env.actOff ∨ env.scan.actEndBit ≤ o) →
          (o + w ≤ env.bufOff ∨ env.bufEndBit ≤ o) →
          (o + w ≤ env.mm.mmTabBitOff ∨ mmTablesEndOff env.mm env.rep ≤ o) →
          readBitsAt env.mm.streamBase o w env.mm.w t.mem =
            readBitsAt env.mm.streamBase o w env.mm.w s.mem := fun o w ha hb hm =>
        hdt o w ha hb (reloc_row_disj_tables hv hrow (Nat.le_mul_of_pos_left _ (by decide)) hm)
      have he_t := elemTab_preserve_of_reloc hv hrow (Nat.le_mul_of_pos_left _ (by decide)) helem
        hdt
      have hs_t := env.preserve_scheme_of_disj hsch fun o w _ _ => hdisj_tbl o w
        (by wram_omega [hv.scheme_act_disjoint]) (by wram_omega [hv.scheme_buf_disjoint])
        (by wram_omega [hv.scheme_tables_disjoint])
      have hst := transRunRoundStepProg_ft hvt hwft hsub hk hrow he_t hs_t hxNew hsubA hAt hBt
      refine ⟨⟨X, rfl, hvt, hsub, xNew.isLt, hrow, hk⟩, hst.mono le_rfl
        fun res t' ⟨hr', hwft', hfrt', hsub', hA', hB', hrel', hdt'⟩ =>
          ⟨hr', hwft', hfrt'.trans hfrt, hsub', hA', hB', fun r hrk => ?_, fun o w ha hb hrw =>
            (hdt' o w ha hb hrw).trans (hdt o w ha hb hrw)⟩⟩
      rw [hrel' r]
      by_cases hmem : (f r).val ∈ (DynamicMatching.stateAt scheme S' Finset.univ k).1
      · cases hb : DynamicMatching.roundMatchOpt (scheme ⟨k, hk⟩)
            (DynamicMatching.stateAt scheme S' Finset.univ k).1
            (DynamicMatching.stateAt scheme S' Finset.univ k).2 (f r).val with
        | none =>
          rw [DynamicMatching.stateAt_succ_of_lt scheme S' Finset.univ hk,
            DynamicMatching.roundStep_fst, mem_filter] at hrk
          exact absurd ⟨hmem, by simp [hb]⟩ hrk
        | some b =>
          have hma := DynamicMatching.matchOpt_eq_matchOptOn scheme S' ▸
            DynamicMatching.matchOptOn_eq_some_of_roundMatchOpt scheme S' Finset.univ hk hb
          exact congrArg Fin.val (Option.some.inj (hma.symm.trans
            (DynamicMatching.matching_apply scheme S' hS'.le (f r))))
      · rw [DynamicMatching.roundMatchOpt_eq_none_of_not_mem _ _ _ hmem]
        exact hrel r hmem)
    (fun _ t ⟨_, hwft, hfrt, _, _, _, hrel, hdt⟩ _ => ⟨hwft, hfrt, fun r => hrel r (by
      rw [DynamicMatching.stateAt_balls_eq_empty scheme ((Finset.card_univ.trans
        (Fintype.card_fin _)).symm ▸ hS'.le) (by simpa using Finset.card_le_univ S')]
      exact notMem_empty _), hdt⟩)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
