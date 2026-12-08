/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.ElemTab
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Shared `Minimap` Active-Set Initialization and Circle-Scan Subroutines on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, §3.4, Lemma 3.7](https://arxiv.org/html/2310.20536v1#S3.SS4)), compiling
and verifying Stage 4a (`ScanAct`) of `MinimapInit` over `MinimapScanEnv`: clearing a `subTab` row
and active bitmask (`clearSubActLoopProg`), marking active bins (`setActBinsLoopProg`) and active
subset elements from `ElemTabRep` (`setActBallsLoopProg`), and scanning a sampled `RoundPerm`
circle in sorted order (`scanCircleNextProg`). The remaining `MinimapInit` round-matching stages
and the full dynamic dictionary tree remain open under `#5349`; the `WordEncoding` wrapper,
validity bundle, and Word-RAM realizations here are original formalization infrastructure.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapScanEnv`: 20-word layout
  descriptor extending `MinimapElemEnv` with `schemeOff` and `actOff`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.encMinimapScanEnv`: faithful
  20-word embedding for `WordEncoding MinimapScanEnv`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapScanEnv.schemeEndBit`,
  `MinimapScanEnv.actEndBit`, `MinimapScanEnv.writeEndBit`, `MinimapScanEnv.endBit`,
  `MinimapScanEnv.writeRegion`: slice end-bit bounds and conservative writable word footprint.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapScanEnv.Valid`: parameter,
  bit-width, and slice-disjointness validity predicate extending `MinimapElemEnv.Valid`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ScanCircleState`,
  `scanCircleStepPure`, `scanCircleNextIdx`, `scanCircleNextProg`, `ScanCircleNextPre`:
  6-field circle-scan accumulator state, pure step, successor extractor, Word-RAM program, and
  precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.clearSubActProg`, `ClearSubActPre`:
  parameter-free `subTab` row and active-ball bitmask clear program and precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.setActBinsProg`, `SetActBinsPre`:
  parameter-free active-bin bitmask initialization program and precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.setActBallsProg`, `SetActBallsPre`:
  parameter-free active-ball bitmask population program and precondition.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapScanEnv.Valid`
  (`subTab_hi_le_tables`): places `subTab[subIdx]` within `[mmTabBitOff, mmTablesEndOff)`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.scanCircleStepPure_nextZ_spec`,
  `scanCircleStepPure_spec`, `round_act_mem_iff`: pure circle-scan correctness matching
  `DynamicMatching.roundMatchOpt`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_scanCircleNext`,
  `scanCircleNextProg_ft`, `clientState_scanCircleNextProg`: uniform `Realizes .exact`,
  `Memory.FramedTriple`, and read-only state certificates for `scanCircleNextProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_clearSubAct`,
  `clearSubActProg_ft`: realization and framed triple for clearing `subTab[subIdx]` and
  `act[0..U')`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_setActBins`,
  `setActBinsProg_ft`: realization and framed triple for setting active bins `act[U'..U'+n')`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_setActBalls`,
  `setActBallsProg_ft`: realization and framed triple for setting active balls `act[0..U')` from
  `ElemTabRep`.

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
open Cslib.Tactic

/-! ### 1. Environment wrapper, validity, and shared bitstream step helpers -/

/-- Runtime descriptor extending `MinimapElemEnv` with pre-sampled scheme offset `schemeOff` and
scratch active-item bitmask offset `actOff` for Stage 4a (`ScanAct`). -/
structure MinimapScanEnv where
  /-- Element-table initialization environment (`18` words). -/
  elem : MinimapElemEnv
  /-- Bit offset of `uLeaf` pre-sampled `RoundPerm uLeaf nLeaf` tables (`idBits + 1` bits). -/
  schemeOff : ℕ
  /-- Bit offset of scratch `uLeaf + nLeaf` active-item bitmask (`1` bit/entry). -/
  actOff : ℕ
  deriving DecidableEq

/-- Faithful 20-word encoding of `MinimapScanEnv`. -/
word_enc_structure encMinimapScanEnv : MinimapScanEnv where
  elem : encMinimapElemEnv, schemeOff : wordWords, actOff : wordWords

instance : WordEncoding MinimapScanEnv := ⟨20, encMinimapScanEnv⟩

/-- End bit offset of the sampled `DynamicMatching.Scheme` slice. -/
@[expose] def MinimapScanEnv.schemeEndBit (env : MinimapScanEnv) : ℕ :=
  env.schemeOff +
    env.elem.base.ctx.env.uLeaf *
      (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) * (env.elem.idBits + 1)

/-- End bit offset of the scratch active-item bitmask `actTab`. -/
@[expose] def MinimapScanEnv.actEndBit (env : MinimapScanEnv) : ℕ :=
  env.actOff + (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf)

/-- Conservative upper bit bound (`max env.elem.writeEndBit env.actEndBit`) covering Stage 4a
(`ScanAct`) and `subTab` initialization; a superset of the bits actually modified in `subTab` and
`[actOff, actEndBit)`. -/
@[expose] def MinimapScanEnv.writeEndBit (env : MinimapScanEnv) : ℕ :=
  max env.elem.writeEndBit env.actEndBit

/-- Highest bit offset touched (read or written, including `schemeSlice`) during Stage 4a. -/
@[expose] def MinimapScanEnv.endBit (env : MinimapScanEnv) : ℕ :=
  max env.schemeEndBit env.writeEndBit

/-- Conservative word footprint (`Set.Ico streamBase (streamBase + packedWords writeEndBit 1 w)`)
covering Stage 4a (`ScanAct`) and `subTab` initialization (a superset of the words actually written
in `subTab` and `[actOff, actEndBit)`). Bit-level `readBitsAt` invariance holds on any bit
interval disjoint from those written bits; word-level disjointness of `writeRegion` from
`schemeSlice` additionally requires `packedWords env.writeEndBit 1 w * w ≤ env.schemeOff`. -/
@[expose] def MinimapScanEnv.writeRegion (env : MinimapScanEnv) : Set ℕ :=
  Set.Ico env.elem.base.ctx.env.streamBase
    (env.elem.base.ctx.env.streamBase + packedWords env.writeEndBit 1 env.elem.base.ctx.env.w)

/-- Layout, parameter, bit-width, and slice-disjointness validity predicate extending
`MinimapElemEnv.Valid` for `ScanAct` and `subTab` initialization. -/
structure MinimapScanEnv.Valid (env : MinimapScanEnv) (X : ℕ) (frontier : ℕ) : Prop extends
    toElemValid : env.elem.Valid X frontier where
  /-- Key-ID universe `uLeaf` is `2 ^ idBits`. -/
  uLeaf_eq : env.elem.base.ctx.env.uLeaf = 2 ^ env.elem.idBits
  /-- `subTab` entry values `≤ nLeaf * nLeaf` fit strictly in `subEntryBits` bits. -/
  subEntry_lt_pow :
    env.elem.base.ctx.env.nLeaf * env.elem.base.ctx.env.nLeaf <
      2 ^ env.elem.base.ctx.env.subEntryBits
  /-- Sampled permutation entry width `idBits + 1` fits in a machine word. -/
  idBits_succ_le_w : env.elem.idBits + 1 ≤ env.elem.base.ctx.env.w
  /-- Lookup/transition/relocation tables and scratch `actTab` occupy disjoint bit intervals. -/
  tables_act_disjoint :
    DisjointIntervals env.elem.base.ctx.env.mmTabBitOff
      (mmTablesEndOff env.elem.base.ctx.env env.elem.base.ctx.layout) env.actOff env.actEndBit
  /-- Scratch `elemTab` and scratch `actTab` occupy disjoint bit intervals. -/
  elem_act_disjoint :
    DisjointIntervals env.elem.elemOff env.elem.elemEndBit env.actOff env.actEndBit
  /-- Total bit length (including `schemeSlice`) fits in a machine word. -/
  scanEndBit_fits : Fits env.elem.base.ctx.env.w env.endBit
  /-- Allocated bitstream words (including `schemeSlice`) lie strictly below `frontier`. -/
  scanFrontier_le :
    env.elem.base.ctx.env.streamBase + packedWords env.endBit 1 env.elem.base.ctx.env.w ≤ frontier

private theorem MinimapScanEnv.actEndBit_le_writeEndBit (env : MinimapScanEnv) :
    env.actEndBit ≤ env.writeEndBit :=
  le_max_right _ _

private theorem MinimapScanEnv.elemEndBit_le_writeEndBit (env : MinimapScanEnv) :
    env.elem.elemEndBit ≤ env.writeEndBit :=
  (le_max_right _ _).trans (le_max_left _ _)

private theorem MinimapScanEnv.schemeEndBit_le_endBit (env : MinimapScanEnv) :
    env.schemeEndBit ≤ env.endBit :=
  le_max_left _ _

private theorem MinimapScanEnv.writeEndBit_le_endBit (env : MinimapScanEnv) :
    env.writeEndBit ≤ env.endBit :=
  le_max_right _ _

private theorem MinimapScanEnv.Valid.subEntryBits_pos {env : MinimapScanEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 1 ≤ env.elem.base.ctx.env.subEntryBits := by
  by_contra h0
  have heq : env.elem.base.ctx.env.subEntryBits = 0 := by omega
  have hlt := hv.subEntry_lt_pow
  rw [heq, pow_zero] at hlt
  have := hv.nLeaf_pos
  nlinarith

private theorem MinimapScanEnv.Valid.frontier_writeEnd {env : MinimapScanEnv} {X fr : ℕ}
    (hv : env.Valid X fr) :
    env.elem.base.ctx.env.streamBase + packedWords env.writeEndBit 1 env.elem.base.ctx.env.w ≤
      fr := by
  have hpw := BitPackedArray.packedWords_mono (w := env.elem.base.ctx.env.w)
    env.writeEndBit_le_endBit (le_refl 1)
  exact (Nat.add_le_add_left hpw _).trans hv.scanFrontier_le

/-- Row `subIdx < chooseUn` of `subTab` lies within `[mmTabBitOff, mmTablesEndOff)`. -/
theorem MinimapScanEnv.Valid.subTab_hi_le_tables {env : MinimapScanEnv} {X fr subIdx : ℕ}
    (hv : env.Valid X fr) (hsub : subIdx < env.elem.base.chooseUn) :
    env.elem.base.ctx.env.mmTabBitOff ≤
      env.elem.base.ctx.env.subTabOff +
        subIdx * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ∧
    env.elem.base.ctx.env.subTabOff +
      (subIdx + 1) * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ≤
      mmTablesEndOff env.elem.base.ctx.env env.elem.base.ctx.layout := by
  have h1 := Nat.mul_le_mul_right
    (env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits) hsub
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at h1
  have h2 : mmSubTabOff env.elem.base.ctx.env +
      env.elem.base.chooseUn * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ≤
      mmTablesEndOff env.elem.base.ctx.env env.elem.base.ctx.layout := by
    dsimp only [mmTablesEndOff, mmRelocOff, mmTransMetaOff, mmLookupEndOff]
    rw [hv.chooseUn_eq]
    omega
  have := hv.subTabOff_eq
  dsimp only [mmSubTabOff] at *
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at *
  exact ⟨by omega, by omega⟩

private theorem MinimapScanEnv.Valid.subTab_writeEnd {env : MinimapScanEnv} {X fr subIdx : ℕ}
    (hv : env.Valid X fr) (hsub : subIdx < env.elem.base.chooseUn) :
    env.elem.base.ctx.env.subTabOff +
      (subIdx + 1) * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ≤
      env.writeEndBit := by
  have hhi := (hv.subTab_hi_le_tables hsub).2
  have htbl := le_max_left (mmTablesEndOff env.elem.base.ctx.env env.elem.base.ctx.layout)
    env.elem.base.chooseEndBit
  have hwe := le_max_left env.elem.base.writeEndBit env.elem.elemEndBit
  have hw2 := le_max_left env.elem.writeEndBit env.actEndBit
  dsimp only [MinimapScanEnv.writeEndBit, MinimapElemEnv.writeEndBit,
    MinimapInitEnv.writeEndBit] at *
  omega

private theorem readBitsAt_scan_ft {env : MinimapScanEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) {bitPos width : ℕ} (hpos : bitPos < env.endBit) :
    Memory.FramedTriple env.elem.base.ctx.env.w s
      (readBitsAtGenProg
        ⟨env.elem.base.ctx.env.streamBase, bitPos, width, env.elem.base.ctx.env.w⟩)
      2 ∅ fun r t =>
      r = readBitsAt env.elem.base.ctx.env.streamBase bitPos width env.elem.base.ctx.env.w s.mem ∧
      t = s :=
  readBitsAtGenProg_framedTriple rfl hv.w_pos hpos hv.scanFrontier_le

private theorem writeBitsAt_region_step (env : MinimapScanEnv) {s : Memory.State}
    (hw : 0 < env.elem.base.ctx.env.w) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s)
    {lo hi bitPos width val : ℕ} (hkw : width ≤ env.elem.base.ctx.env.w)
    (hlo : lo ≤ bitPos) (hhi : bitPos + width ≤ hi) :
    let base := env.elem.base.ctx.env.streamBase
    let w := env.elem.base.ctx.env.w
    let t : Memory.State :=
      { mem := writeBitsAt base bitPos width w s.mem val, frontier := s.frontier }
    Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
    (val < 2 ^ width → readBitsAt base bitPos width w t.mem = val) ∧
    (∀ bp len, (bp + len ≤ bitPos ∨ bitPos + width ≤ bp) →
      readBitsAt base bp len w t.mem = readBitsAt base bp len w s.mem) ∧
    (∀ bp len, (bp + len ≤ lo ∨ hi ≤ bp) →
      readBitsAt base bp len w t.mem = readBitsAt base bp len w s.mem) :=
  ⟨hwf.writeBitsAt hkw val, rfl,
    fun hval => readBitsAt_writeBitsAt_self _ _ _ _ _ hval,
    fun _ _ h => readBitsAt_writeBitsAt_of_disjoint hw (by omega) s.mem val,
    fun _ _ h => readBitsAt_writeBitsAt_of_disjoint hw (by omega) s.mem val⟩

private theorem writeBitsAt_scan_ft {env : MinimapScanEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s)
    {bitPos width val : ℕ} (hkw : width ≤ env.elem.base.ctx.env.w)
    (hpos : bitPos < env.writeEndBit) :
    Memory.FramedTriple env.elem.base.ctx.env.w s
      (writeBitsAtGenProg
        (⟨env.elem.base.ctx.env.streamBase, bitPos, width, env.elem.base.ctx.env.w⟩, val))
      4 env.writeRegion fun r t =>
      r = () ∧ t =
        { mem := writeBitsAt env.elem.base.ctx.env.streamBase bitPos width
            env.elem.base.ctx.env.w s.mem val
          frontier := s.frontier } :=
  writeBitsAtGenProg_framedTriple_unit hkw hpos hwf hv.frontier_writeEnd

/-! ### 2. Pure and Word-RAM circular successor scan (`scanCircleNextProg`) -/

/-- Six-word accumulator state for the circular successor scan on `[0, N)`. -/
structure ScanCircleState where
  /-- Current item index `z` (`0 ≤ z ≤ N`). -/
  z : ℕ
  /-- Flag `1` iff at least one active item `z₀ < z` satisfies `perm z₀ > pa`. -/
  fg : ℕ
  /-- Minimum `perm z₀` among active items with `perm z₀ > pa` (initialized to `N`). -/
  mgp : ℕ
  /-- Item index `z₀` achieving `mgp`. -/
  mgz : ℕ
  /-- Global minimum `perm z₀` among all active items (initialized to `N`). -/
  map_ : ℕ
  /-- Item index `z₀` achieving `map_`. -/
  maz : ℕ
  deriving DecidableEq

private word_enc_structure encScanCircleState : ScanCircleState where
  z : wordWords, fg : wordWords, mgp : wordWords,
  mgz : wordWords, map_ : wordWords, maz : wordWords

private instance : WordEncoding ScanCircleState := ⟨6, encScanCircleState⟩

/-- Extracts the next clockwise item index `mgz` (when `fg = 1`) or `maz` from
`ScanCircleState`. -/
abbrev scanCircleNextIdx (out : ScanCircleState) : ℕ :=
  if out.fg = 1 then out.mgz else out.maz

private structure ScanCircleEnv where
  w : ℕ
  streamBase : ℕ
  uLeaf : ℕ
  nLeaf : ℕ
  idBits : ℕ
  schemeOff : ℕ
  actOff : ℕ
  deriving DecidableEq

private word_enc_structure encScanCircleEnv : ScanCircleEnv where
  w : wordWords, streamBase : wordWords, uLeaf : wordWords, nLeaf : wordWords,
  idBits : wordWords, schemeOff : wordWords, actOff : wordWords

private instance : WordEncoding ScanCircleEnv := ⟨7, encScanCircleEnv⟩

private abbrev MinimapScanEnv.toScanCircleEnv (env : MinimapScanEnv) : ScanCircleEnv :=
  ⟨env.elem.base.ctx.env.w, env.elem.base.ctx.env.streamBase, env.elem.base.ctx.env.uLeaf,
    env.elem.base.ctx.env.nLeaf, env.elem.idBits, env.schemeOff, env.actOff⟩

/-- Pure accumulator step tracking both the minimal active element with `perm z > pa` and the
global minimal active element on `[0, N)`. -/
@[expose] def scanCircleStepPure (act perm : ℕ → ℕ) (pa : ℕ) :
    ScanCircleState → ScanCircleState
  | ⟨z, fg, mgp, mgz, map_, maz⟩ =>
    if act z = 1 then
      let pz := perm z
      let fg' := if pa < pz ∧ pz < mgp then 1 else fg
      let mgp' := if pa < pz ∧ pz < mgp then pz else mgp
      let mgz' := if pa < pz ∧ pz < mgp then z else mgz
      let map' := if pz < map_ then pz else map_
      let maz' := if pz < map_ then z else maz
      ⟨z + 1, fg', mgp', mgz', map', maz'⟩
    else
      ⟨z + 1, fg, mgp, mgz, map_, maz⟩

private def ScanCirclePureInv (act perm : ℕ → ℕ) (pa N k : ℕ) : ScanCircleState → Prop
  | ⟨z, fg, mgp, mgz, map_, maz⟩ =>
    z = k ∧
    ((fg = 0 ∧ mgp = N ∧ ∀ z₀ < k, act z₀ = 1 → perm z₀ ≤ pa) ∨
      (fg = 1 ∧ mgz < k ∧ act mgz = 1 ∧ perm mgz = mgp ∧ pa < mgp ∧ mgp < N ∧
        ∀ z₀ < k, act z₀ = 1 → pa < perm z₀ → mgp ≤ perm z₀)) ∧
    (((∀ z₀ < k, act z₀ ≠ 1) ∧ map_ = N) ∨
      (maz < k ∧ act maz = 1 ∧ perm maz = map_ ∧ map_ < N ∧
        ∀ z₀ < k, act z₀ = 1 → map_ ≤ perm z₀))

private theorem scanCircleGt_step {act perm : ℕ → ℕ} {pa N k fg mgp mgz : ℕ}
    (hk : k < N) (hperm : ∀ z₀ < N, perm z₀ < N) (ha : act k = 1)
    (hgt : (fg = 0 ∧ mgp = N ∧ ∀ z₀ < k, act z₀ = 1 → perm z₀ ≤ pa) ∨
      (fg = 1 ∧ mgz < k ∧ act mgz = 1 ∧ perm mgz = mgp ∧ pa < mgp ∧ mgp < N ∧
        ∀ z₀ < k, act z₀ = 1 → pa < perm z₀ → mgp ≤ perm z₀)) :
    let fg' := if pa < perm k ∧ perm k < mgp then 1 else fg
    let mgp' := if pa < perm k ∧ perm k < mgp then perm k else mgp
    let mgz' := if pa < perm k ∧ perm k < mgp then k else mgz
    (fg' = 0 ∧ mgp' = N ∧ ∀ z₀ < k + 1, act z₀ = 1 → perm z₀ ≤ pa) ∨
    (fg' = 1 ∧ mgz' < k + 1 ∧ act mgz' = 1 ∧ perm mgz' = mgp' ∧ pa < mgp' ∧
      mgp' < N ∧ ∀ z₀ < k + 1, act z₀ = 1 → pa < perm z₀ → mgp' ≤ perm z₀) := by
  intro fg' mgp' mgz'
  dsimp only [fg', mgp', mgz']
  have hpk := hperm k hk
  by_cases hc : pa < perm k ∧ perm k < mgp
  · simp only [hc]
    refine .inr ⟨rfl, Nat.lt_succ_self k, ha, rfl, hc.1, hpk, fun z₀ hz₀ ha₀ hgt0 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hz₀ with hlt | rfl
    · rcases hgt with ⟨_, rfl, hle⟩ | ⟨_, _, _, _, _, _, hmin⟩
      · exact absurd hgt0 (not_lt_of_ge (hle z₀ hlt ha₀))
      · exact hc.2.le.trans (hmin z₀ hlt ha₀ hgt0)
    · exact le_rfl
  · simp only [hc, ↓reduceIte]
    rcases hgt with ⟨rfl, rfl, hle⟩ | ⟨rfl, hmgz, hamgz, hpm, hpa, hmgp, hmin⟩
    · refine .inl ⟨rfl, rfl, fun z₀ hz₀ ha₀ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz₀ with hlt | rfl
      · exact hle z₀ hlt ha₀
      · omega
    · refine .inr ⟨rfl, Nat.lt_succ_of_lt hmgz, hamgz, hpm, hpa, hmgp, fun z₀ hz₀ ha₀ hgt0 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz₀ with hlt | rfl
      · exact hmin z₀ hlt ha₀ hgt0
      · omega

private theorem scanCircleAll_step {act perm : ℕ → ℕ} {N k map_ maz : ℕ}
    (hk : k < N) (hperm : ∀ z₀ < N, perm z₀ < N) (ha : act k = 1)
    (hall : ((∀ z₀ < k, act z₀ ≠ 1) ∧ map_ = N) ∨
      (maz < k ∧ act maz = 1 ∧ perm maz = map_ ∧ map_ < N ∧
        ∀ z₀ < k, act z₀ = 1 → map_ ≤ perm z₀)) :
    let map' := if perm k < map_ then perm k else map_
    let maz' := if perm k < map_ then k else maz
    ((∀ z₀ < k + 1, act z₀ ≠ 1) ∧ map' = N) ∨
    (maz' < k + 1 ∧ act maz' = 1 ∧ perm maz' = map' ∧ map' < N ∧
      ∀ z₀ < k + 1, act z₀ = 1 → map' ≤ perm z₀) := by
  intro map' maz'
  dsimp only [map', maz']
  by_cases hc : perm k < map_
  · simp only [hc, ↓reduceIte]
    refine .inr ⟨Nat.lt_succ_self k, ha, trivial, hperm k hk, fun z₀ hz₀ ha₀ => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hz₀ with hlt | rfl
    · rcases hall with ⟨hnone, _⟩ | ⟨_, _, _, _, hmin⟩
      · exact absurd ha₀ (hnone z₀ hlt)
      · exact hc.le.trans (hmin z₀ hlt ha₀)
    · exact le_rfl
  · simp only [hc, ↓reduceIte]
    rcases hall with ⟨_, rfl⟩ | ⟨hmaz, hamaz, hpm, hmap, hmin⟩
    · have := hperm k hk
      omega
    · refine .inr ⟨Nat.lt_succ_of_lt hmaz, hamaz, hpm, hmap, fun z₀ hz₀ ha₀ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz₀ with hlt | rfl
      · exact hmin z₀ hlt ha₀
      · omega

private theorem scanCirclePureInv_step {act perm : ℕ → ℕ} {pa N k : ℕ}
    (hk : k < N) (hperm : ∀ z₀ < N, perm z₀ < N)
    {st : ScanCircleState} (hinv : ScanCirclePureInv act perm pa N k st) :
    ScanCirclePureInv act perm pa N (k + 1) (scanCircleStepPure act perm pa st) := by
  rcases st with ⟨z, fg, mgp, mgz, map_, maz⟩
  obtain ⟨hz, hgt, hall⟩ := hinv
  subst z
  dsimp only [scanCircleStepPure]
  by_cases ha : act k = 1
  · simp only [ha, ↓reduceIte, ScanCirclePureInv]
    exact ⟨trivial, scanCircleGt_step hk hperm ha hgt, scanCircleAll_step hk hperm ha hall⟩
  · simp only [ha, ↓reduceIte, ScanCirclePureInv]
    refine ⟨trivial, ?_, ?_⟩
    · rcases hgt with ⟨rfl, rfl, hle⟩ | ⟨rfl, hmgz, hamgz, hpm, hpa, hmgp, hmin⟩
      · exact .inl ⟨rfl, rfl, fun z₀ hz₀ ha₀ =>
          (Nat.lt_succ_iff_lt_or_eq.mp hz₀).elim (fun hlt => hle z₀ hlt ha₀)
            fun heq => absurd (heq ▸ ha₀) ha⟩
      · exact .inr ⟨rfl, Nat.lt_succ_of_lt hmgz, hamgz, hpm, hpa, hmgp,
          fun z₀ hz₀ ha₀ => (Nat.lt_succ_iff_lt_or_eq.mp hz₀).elim
            (fun hlt => hmin z₀ hlt ha₀) fun heq => absurd (heq ▸ ha₀) ha⟩
    · rcases hall with ⟨hnone, rfl⟩ | ⟨hmaz, hamaz, hpm, hmap, hmin⟩
      · exact .inl ⟨fun z₀ hz₀ => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hz₀ with h | rfl
          · exact hnone z₀ h
          · exact ha, rfl⟩
      · exact .inr ⟨Nat.lt_succ_of_lt hmaz, hamaz, hpm, hmap, fun z₀ hz₀ ha₀ =>
          (Nat.lt_succ_iff_lt_or_eq.mp hz₀).elim (fun hlt => hmin z₀ hlt ha₀)
            fun heq => absurd (heq ▸ ha₀) ha⟩

private theorem scanCirclePureInv_iter (act perm : ℕ → ℕ) (pa N : ℕ)
    (hperm : ∀ z₀ < N, perm z₀ < N) :
    ∀ k ≤ N, ScanCirclePureInv act perm pa N k
      ((scanCircleStepPure act perm pa)^[k] ⟨0, 0, N, 0, N, 0⟩)
  | 0, _ => by simp [ScanCirclePureInv]
  | k + 1, hk => by
    rw [Function.iterate_succ_apply']
    exact scanCirclePureInv_step hk hperm (scanCirclePureInv_iter act perm pa N hperm k (by omega))

private theorem scanCircle_mem_iff {U' n' : ℕ} (A : Finset (Fin U')) (B : Finset (Fin n'))
    {act : ℕ → ℕ}
    (hact : ∀ z : Fin (U' + n'), act z.val = 1 ↔
      (if h : z.val < U' then (⟨z.val, h⟩ : Fin U') ∈ A else ⟨z.val - U', by omega⟩ ∈ B))
    (z : Fin (U' + n')) :
    ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) ↔ act z.val = 1 := by
  rw [hact z]
  split_ifs with hz
  · constructor
    · rintro (⟨a', ha', heq⟩ | ⟨b', _, heq⟩)
      · have heq' : a' = ⟨z.val, hz⟩ := Fin.ext (by
          simp only [Fin.ext_iff, Fin.val_castAdd] at heq
          exact heq.symm)
        exact heq' ▸ ha'
      · have := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at this
        omega
    · exact fun h => .inl ⟨⟨z.val, hz⟩, h, Fin.ext rfl⟩
  · constructor
    · rintro (⟨a', _, heq⟩ | ⟨b', hb', heq⟩)
      · have := congrArg Fin.val heq
        simp only [Fin.val_castAdd] at this
        omega
      · have heq' : b' = ⟨z.val - U', by omega⟩ := Fin.ext (by
          dsimp only
          have h := congrArg Fin.val heq
          rw [Fin.val_natAdd] at h
          omega)
        exact heq' ▸ hb'
    · have := z.isLt
      exact fun h => .inr ⟨⟨z.val - U', by omega⟩, h, Fin.ext (by
        simp only [Fin.val_natAdd]
        omega)⟩

/-- Output index `nextZ` from `N = U' + n'` steps of `scanCircleStepPure` is an active element
satisfying the circular-successor minimality condition around `π (Fin.castAdd n' a)`. -/
theorem scanCircleStepPure_nextZ_spec {U' n' : ℕ} (π : DynamicMatching.RoundPerm U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) (a : Fin U') (ha : a ∈ A)
    (act perm : ℕ → ℕ)
    (hact : ∀ z : Fin (U' + n'), act z.val = 1 ↔
      (if h : z.val < U' then (⟨z.val, h⟩ : Fin U') ∈ A else ⟨z.val - U', by omega⟩ ∈ B))
    (hperm : ∀ z : Fin (U' + n'), perm z.val = (π z).val) :
    let N := U' + n'
    let pa := (π (Fin.castAdd n' a)).val
    let out := (scanCircleStepPure act perm pa)^[N] ⟨0, 0, N, 0, N, 0⟩
    let nextZ := scanCircleNextIdx out
    ∃ hlt : nextZ < N,
      let nz : Fin (U' + n') := ⟨nextZ, hlt⟩
      ((∃ a' ∈ A, nz = Fin.castAdd n' a') ∨ (∃ b' ∈ B, nz = Fin.natAdd U' b')) ∧
      ((π (Fin.castAdd n' a) < π nz ∧
          ∀ z : Fin (U' + n'),
            ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) →
            π (Fin.castAdd n' a) < π z → π nz ≤ π z) ∨
        ((∀ z : Fin (U' + n'),
            ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) →
            π z ≤ π (Fin.castAdd n' a)) ∧
          ∀ z : Fin (U' + n'),
            ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) →
            π nz ≤ π z)) := by
  intro N pa out nextZ
  have hinv := scanCirclePureInv_iter act perm pa N
    (fun z₀ hz₀ => by
      rw [hperm ⟨z₀, hz₀⟩]
      exact (π ⟨z₀, hz₀⟩).isLt) N le_rfl
  change ScanCirclePureInv act perm pa N N out at hinv
  rcases h_out : out with ⟨z, fg, mgp, mgz, map_, maz⟩
  rw [h_out] at hinv
  obtain ⟨_, hgt, hall⟩ := hinv
  have ha1 : act a.val = 1 := (hact (Fin.castAdd n' a)).mpr (by simp [a.isLt, ha])
  have hall' : maz < N ∧ act maz = 1 ∧ perm maz = map_ ∧
      ∀ z₀ < N, act z₀ = 1 → map_ ≤ perm z₀ := by
    rcases hall with ⟨hnone, _⟩ | ⟨hmaz, hamaz, hpm, _, hmin⟩
    · exact absurd ha1 (hnone a.val (Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)))
    · exact ⟨hmaz, hamaz, hpm, hmin⟩
  have hmem_iff := scanCircle_mem_iff A B hact
  rcases hgt with ⟨hfg, _, hle⟩ | ⟨hfg, hmgz, hamgz, hpm, hpa, _, hmin⟩
  · simp only [nextZ, h_out, hfg]
    refine ⟨hall'.1, (hmem_iff ⟨maz, hall'.1⟩).mpr hall'.2.1,
      .inr ⟨fun w hw => ?_, fun w hw => ?_⟩⟩
    · change (π w).val ≤ pa
      rw [← hperm w]
      exact hle w.val w.isLt ((hmem_iff w).mp hw)
    · change (π ⟨maz, hall'.1⟩).val ≤ (π w).val
      rw [← hperm ⟨maz, hall'.1⟩, ← hperm w, hall'.2.2.1]
      exact hall'.2.2.2 w.val w.isLt ((hmem_iff w).mp hw)
  · simp only [nextZ, h_out, hfg]
    refine ⟨hmgz, (hmem_iff ⟨mgz, hmgz⟩).mpr hamgz, .inl ⟨?_, fun w hw hlt => ?_⟩⟩
    · change pa < (π ⟨mgz, hmgz⟩).val
      rw [← hperm ⟨mgz, hmgz⟩, hpm]
      exact hpa
    · change (π ⟨mgz, hmgz⟩).val ≤ (π w).val
      rw [← hperm ⟨mgz, hmgz⟩, ← hperm w, hpm]
      exact hmin w.val w.isLt ((hmem_iff w).mp hw) (by
        have hlt' : (π (Fin.castAdd n' a)).val < (π w).val := hlt
        rw [← hperm w] at hlt'
        exact hlt')

/-- Exact correspondence between the pure circular-scan successor `nextZ` and
`DynamicMatching.roundMatchOpt π A B a`. -/
theorem scanCircleStepPure_spec {U' n' : ℕ} (π : DynamicMatching.RoundPerm U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) (a : Fin U') (ha : a ∈ A)
    (act perm : ℕ → ℕ)
    (hact : ∀ z : Fin (U' + n'), act z.val = 1 ↔
      (if h : z.val < U' then (⟨z.val, h⟩ : Fin U') ∈ A else ⟨z.val - U', by omega⟩ ∈ B))
    (hperm : ∀ z : Fin (U' + n'), perm z.val = (π z).val) :
    let N := U' + n'
    let pa := (π (Fin.castAdd n' a)).val
    let out := (scanCircleStepPure act perm pa)^[N] ⟨0, 0, N, 0, N, 0⟩
    let nextZ := scanCircleNextIdx out
    (if h : U' ≤ nextZ then some (⟨nextZ - U', by
      have : nextZ < N := (scanCircleStepPure_nextZ_spec π A B a ha act perm hact hperm).1
      omega⟩ : Fin n') else none) = DynamicMatching.roundMatchOpt π A B a := by
  intro N pa out nextZ
  obtain ⟨hlt, hact_nz, hcw⟩ := scanCircleStepPure_nextZ_spec π A B a ha act perm hact hperm
  have hlt' : nextZ < U' + n' := hlt
  set nz : Fin (U' + n') := ⟨nextZ, hlt⟩
  ext b
  simp only [DynamicMatching.roundMatchOpt_eq_some_iff]
  constructor
  · intro hif
    by_cases hge : U' ≤ nextZ
    · simp only [hge, ↓reduceDIte, Option.some.injEq] at hif
      subst b
      have hnz_eq : nz = Fin.natAdd U' ⟨nextZ - U', by omega⟩ := Fin.ext (by
        change nextZ = U' + (nextZ - U')
        omega)
      have hbB : (⟨nextZ - U', by omega⟩ : Fin n') ∈ B := by
        rcases hact_nz with ⟨a', _, heq⟩ | ⟨b', hb', heq⟩
        · have := congrArg Fin.val heq
          simp only [nz, Fin.val_castAdd] at this
          omega
        · have heq' : (⟨nextZ - U', by omega⟩ : Fin n') = b' := Fin.ext (by
            dsimp only
            have h := congrArg Fin.val heq
            dsimp only [nz] at h
            rw [Fin.val_natAdd] at h
            omega)
          exact heq' ▸ hb'
      exact ⟨ha, hbB, hnz_eq ▸ hcw⟩
    · simp only [hge, ↓reduceDIte, reduceCtorEq] at hif
  · rintro ⟨_, hbB, hcw_b⟩
    have hbin_act : (∃ a' ∈ A, Fin.natAdd U' b = Fin.castAdd n' a') ∨
        (∃ b' ∈ B, Fin.natAdd U' b = Fin.natAdd U' b') := .inr ⟨b, hbB, rfl⟩
    have hp_eq : π nz = π (Fin.natAdd U' b) := by
      rcases hcw with ⟨hlt1, hmin1⟩ | ⟨hmax1, hmin1⟩
      · rcases hcw_b with ⟨hlt2, hmin2⟩ | ⟨hmax2, hmin2⟩
        · exact le_antisymm (hmin1 _ hbin_act hlt2) (hmin2 _ hact_nz hlt1)
        · exact absurd hlt1 (not_lt_of_ge (hmax2 nz hact_nz))
      · rcases hcw_b with ⟨hlt2, hmin2⟩ | ⟨hmax2, hmin2⟩
        · exact absurd hlt2 (not_lt_of_ge (hmax1 _ hbin_act))
        · exact le_antisymm (hmin1 _ hbin_act) (hmin2 _ hact_nz)
    have hnz_val := congrArg Fin.val (π.injective hp_eq)
    dsimp only [nz] at hnz_val
    simp only [Fin.val_natAdd] at hnz_val
    change nextZ = U' + b.val at hnz_val
    have hge : U' ≤ nextZ := by omega
    have := b.isLt
    have hsub_b : (⟨nextZ - U', by omega⟩ : Fin n') = b :=
      Fin.ext (by simp only [hnz_val, Nat.add_sub_cancel_left])
    simp only [hge, ↓reduceDIte, hsub_b]

/-- Translates bit-level active ball/bin tables at `actOff` into the Finset membership predicate
required by `scanCircleStepPure_nextZ_spec` and `scanCircleStepPure_spec`. -/
theorem round_act_mem_iff {U' n' : ℕ} (A : Finset (Fin U')) (B : Finset (Fin n'))
    {mem : ℕ → ℕ} {actOff w streamBase : ℕ}
    (hA : ∀ u : Fin U', readBitsAt streamBase (actOff + u.val) 1 w mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin n',
      readBitsAt streamBase (actOff + U' + b.val) 1 w mem = if b ∈ B then 1 else 0)
    (z : Fin (U' + n')) :
    readBitsAt streamBase (actOff + z.val) 1 w mem = 1 ↔
      (if h : z.val < U' then (⟨z.val, h⟩ : Fin U') ∈ A else ⟨z.val - U', by omega⟩ ∈ B) := by
  split_ifs with hz
  · have := hA ⟨z.val, hz⟩
    dsimp only at this
    rw [this]
    split_ifs
    all_goals simp_all
  · have := hB ⟨z.val - U', by omega⟩
    have hadd : actOff + U' + (z.val - U') = actOff + z.val := by omega
    rw [hadd] at this
    rw [this]
    split_ifs
    all_goals simp_all

private def scanCircleStepProg :
    (ScanCircleEnv × (ℕ × ℕ)) × ScanCircleState → Memory.Prog ScanCircleState
  | ((se, roundIdx, pa), ⟨z, fg, mgp, mgz, map_, maz⟩) => do
    let actZ ← readBitsAtGenProg ⟨se.streamBase, se.actOff + z, 1, se.w⟩
    if actZ = 1 then do
      let pz ← readBitsAtGenProg
        ⟨se.streamBase, se.schemeOff + (roundIdx * (se.uLeaf + se.nLeaf) + z) * (se.idBits + 1),
          se.idBits + 1, se.w⟩
      if pa < pz ∧ pz < mgp then
        if pz < map_ then pure ⟨z + 1, 1, pz, z, pz, z⟩
        else pure ⟨z + 1, 1, pz, z, map_, maz⟩
      else
        if pz < map_ then pure ⟨z + 1, fg, mgp, mgz, pz, z⟩
        else pure ⟨z + 1, fg, mgp, mgz, map_, maz⟩
    else pure ⟨z + 1, fg, mgp, mgz, map_, maz⟩

private def ScanCircleStepPre (w : ℕ) :
    (ScanCircleEnv × (ℕ × ℕ)) × ScanCircleState → Memory.State → Prop
  | ((se, roundIdx, pa), ⟨z, fg, mgp, mgz, map_, maz⟩), s =>
    ∃ (env : MinimapScanEnv) (X : ℕ), env.toScanCircleEnv = se ∧
      env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧
      roundIdx < se.uLeaf ∧ pa < se.uLeaf + se.nLeaf ∧ z < se.uLeaf + se.nLeaf ∧
      fg ≤ 1 ∧ mgp ≤ se.uLeaf + se.nLeaf ∧ mgz ≤ se.uLeaf + se.nLeaf ∧
      map_ ≤ se.uLeaf + se.nLeaf ∧ maz ≤ se.uLeaf + se.nLeaf

private theorem realizes_scanCircleStep :
    Realizes .exact scanCircleStepProg WordEncoding.encode WordEncoding.encode
      ScanCircleStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨se, roundIdx, pa⟩, z, fg, mgp, mgz, map_, maz⟩
    obtain ⟨env, X, hse, hew, hv, hrnd, hpa, hz, hfg, hmgp, hmgz, hmap, hmaz⟩ := h
    subst hse hew
    have := hv.scanEndBit_fits
    have := env.actEndBit_le_writeEndBit
    have := env.schemeEndBit_le_endBit
    have := env.writeEndBit_le_endBit
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := Nat.le_mul_of_pos_right
      (roundIdx * (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) + z)
      (Nat.succ_pos env.elem.idBits)
    have ha_bd : env.actOff + z < env.endBit := by
      dsimp only [MinimapScanEnv.actEndBit, MinimapScanEnv.toScanCircleEnv] at *
      omega
    have hp_bd : env.schemeOff +
        (roundIdx * (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) + z) *
          (env.elem.idBits + 1) < env.endBit := by
      have hsr := StrideOmega.mul_add_le_of_lt
        (s := env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) hrnd
      have hi : roundIdx * (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) + z <
          env.elem.base.ctx.env.uLeaf *
            (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) := by
        dsimp only [MinimapScanEnv.toScanCircleEnv] at *
        omega
      have := StrideOmega.mul_add_le_of_lt (s := env.elem.idBits + 1) hi
      dsimp only [MinimapScanEnv.schemeEndBit] at *
      omega
    have hpz_lt : readBitsAt env.elem.base.ctx.env.streamBase
        (env.schemeOff +
          (roundIdx * (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) + z) *
            (env.elem.idBits + 1))
        (env.elem.idBits + 1) env.elem.base.ctx.env.w s.mem <
        2 ^ env.elem.base.ctx.env.w :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hv.idBits_succ_le_w)
    have hw1 : 1 < 2 ^ env.elem.base.ctx.env.w :=
      (by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right two_pos hv.w_pos)
    have := hv.idBits_pos
    have := hv.six_le_w
    have := hv.idBits_succ_le_w
    have hw_pow : env.elem.base.ctx.env.w < 2 ^ env.elem.base.ctx.env.w := Nat.lt_two_pow_self
    repeat rw [clientState_readBitsAtGenProg] at *
    simp only [clientResult_readBitsAtGenProg] at *
    simp only [Nat.succ_eq_add_one] at *
    dsimp only [BitAccessPre, Fits] at *
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, hv.six_le_w.trans' (by omega), ha_bd, hv.scanFrontier_le⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, hv.idBits_succ_le_w, hp_bd, hv.scanFrontier_le⟩
      | omega

private def scanCircleLoopProg :
    ((ScanCircleEnv × (ℕ × ℕ)) × ScanCircleState) × ℕ → Memory.Prog ScanCircleState
  | ((er, st₀), fuel) => iterate scanCircleStepProg er fuel st₀

private theorem realizes_scanCircleLoop :
    Realizes .exact scanCircleLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((er, st₀), fuel) s =>
        iterationSafe scanCircleStepProg ScanCircleStepPre w er fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_scanCircleStep fun _ _ => by
    dsimp only [scanCircleStepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

private theorem scanCircleLoop_step_bd {roundIdx k : ℕ} {env : MinimapScanEnv}
    (hrnd : roundIdx < env.elem.base.ctx.env.uLeaf)
    (hk : k < env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) :
    env.actOff + k < env.endBit ∧
    env.schemeOff +
      (roundIdx * (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) + k) *
        (env.elem.idBits + 1) < env.endBit := by
  have h1 : env.actOff + k < env.endBit := by
    have := env.actEndBit_le_writeEndBit
    have := env.writeEndBit_le_endBit
    dsimp only [MinimapScanEnv.actEndBit] at *
    omega
  have hsr := StrideOmega.mul_add_le_of_lt
    (s := env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) hrnd
  have hi : roundIdx * (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) + k <
      env.elem.base.ctx.env.uLeaf *
        (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) := by
    omega
  have := StrideOmega.mul_add_le_of_lt (s := env.elem.idBits + 1) hi
  have := env.schemeEndBit_le_endBit
  dsimp only [MinimapScanEnv.schemeEndBit] at *
  exact ⟨h1, by omega⟩

private theorem scanCircleLoopProg_ft {X roundIdx pa : ℕ} {env : MinimapScanEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier)
    (hrnd : roundIdx < env.elem.base.ctx.env.uLeaf)
    (hpa : pa < env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) :
    let act := fun z => readBitsAt env.elem.base.ctx.env.streamBase
      (env.actOff + z) 1 env.elem.base.ctx.env.w s.mem
    let perm := fun z => readBitsAt env.elem.base.ctx.env.streamBase
      (env.schemeOff +
        (roundIdx * (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) + z) *
          (env.elem.idBits + 1))
      (env.elem.idBits + 1) env.elem.base.ctx.env.w s.mem
    let N := env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf
    iterationSafe scanCircleStepProg ScanCircleStepPre env.elem.base.ctx.env.w
      (env.toScanCircleEnv, roundIdx, pa) N ⟨0, 0, N, 0, N, 0⟩ s ∧
    Memory.FramedTriple env.elem.base.ctx.env.w s
      (scanCircleLoopProg (((env.toScanCircleEnv, roundIdx, pa), ⟨0, 0, N, 0, N, 0⟩), N))
      (4 * N) ∅ fun out s' =>
      out = (scanCircleStepPure act perm pa)^[N] ⟨0, 0, N, 0, N, 0⟩ ∧ s' = s ∧
      out.mgz ≤ N ∧ out.maz ≤ N := by
  intro act perm N
  dsimp only [scanCircleLoopProg]
  exact Memory.FramedTriple.iterate (w := env.elem.base.ctx.env.w) (s := s)
    (body := scanCircleStepProg) (safe := ScanCircleStepPre)
    (d := (env.toScanCircleEnv, roundIdx, pa)) (n := N)
    (a₀ := ⟨0, 0, N, 0, N, 0⟩) (c := 4) (S := ∅)
    (fun k st t =>
      t = s ∧ st = (scanCircleStepPure act perm pa)^[k] ⟨0, 0, N, 0, N, 0⟩ ∧
      st.z = k ∧ st.fg ≤ 1 ∧ st.mgp ≤ N ∧ st.mgz ≤ N ∧ st.map_ ≤ N ∧ st.maz ≤ N)
    ⟨rfl, rfl, rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _⟩
    (fun k hk st t ⟨ht, hst, hz, hfg, hmgp, hmgz, hmap, hmaz⟩ _ => by
      subst ht hst
      rcases h_eq : (scanCircleStepPure act perm pa)^[k] ⟨0, 0, N, 0, N, 0⟩ with
        ⟨z, fg, mgp, mgz, map_, maz⟩
      rw [h_eq] at hz hfg hmgp hmgz hmap hmaz
      dsimp only at hz hfg hmgp hmgz hmap hmaz
      subst z
      obtain ⟨ha_bd, hp_bd⟩ := scanCircleLoop_step_bd hrnd hk
      have ha := readBitsAt_scan_ft hv ha_bd (width := 1)
      have hp := readBitsAt_scan_ft hv hp_bd (width := env.elem.idBits + 1)
      refine ⟨⟨env, X, rfl, rfl, hv, hrnd, hpa, by omega, hfg, hmgp, hmgz, hmap, hmaz⟩, ?_⟩
      unfold scanCircleStepProg
      have hpost :
          (if act k = 1 then
            if pa < perm k ∧ perm k < mgp then
              if perm k < map_ then ⟨k + 1, 1, perm k, k, perm k, k⟩
              else ⟨k + 1, 1, perm k, k, map_, maz⟩
            else
              if perm k < map_ then ⟨k + 1, fg, mgp, mgz, perm k, k⟩
              else ⟨k + 1, fg, mgp, mgz, map_, maz⟩
          else ⟨k + 1, fg, mgp, mgz, map_, maz⟩) =
            (scanCircleStepPure act perm pa)^[k + 1] ⟨0, 0, N, 0, N, 0⟩ := by
        rw [Function.iterate_succ_apply', h_eq]
        dsimp only [scanCircleStepPure]
        split_ifs
        all_goals rfl
      framed_triple [ha, hp]
      all_goals
        simp only [act, perm] at hpost ⊢
        split_ifs at hpost ⊢
        exact ⟨trivial, hpost, trivial, by omega, by omega, by omega, by omega, by omega⟩)
    (fun _ t ⟨ht, hst, _, _, _, hmgz, _, hmaz⟩ _ => ⟨hst, ht, hmgz, hmaz⟩)

private theorem clientState_scanCircleStep {d a s} :
    (Memory.spec 0).clientState s (scanCircleStepProg (d, a)) = s := by
  rcases d with ⟨env, roundIdx, pa⟩
  rcases a with ⟨z, fg, mgp, mgz, map_, maz⟩
  dsimp only [scanCircleStepProg]
  rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
    split_ifs
    all_goals rfl
  · rfl

private theorem clientState_scanCircleLoop {d a₀ n s} :
    (Memory.spec 0).clientState s (scanCircleLoopProg ((d, a₀), n)) = s :=
  clientState_iterate_eq_of scanCircleStepProg d (fun _ _ => clientState_scanCircleStep) n a₀ s

/-- Word-RAM program returning the circular successor `nextZ` after `pa` on the active elements of
`act[0..U'+n')` in round `roundIdx`. -/
def scanCircleNextProg : MinimapScanEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (env, roundIdx, pa) => do
    let n := env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf
    let out ← scanCircleLoopProg
      (((env.toScanCircleEnv, roundIdx, pa), ⟨0, 0, n, 0, n, 0⟩), n)
    if out.fg = 1 then pure out.mgz else pure out.maz

/-- Safety precondition for `scanCircleNextProg` at machine word width `w`. -/
@[expose] def ScanCircleNextPre (w : ℕ) : MinimapScanEnv × (ℕ × ℕ) → Memory.State → Prop
  | (env, roundIdx, pa), s =>
    ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧
      roundIdx < env.elem.base.ctx.env.uLeaf ∧
      pa < env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf

/-- Uniform `Realizes .exact` certificate for `scanCircleNextProg`. -/
theorem realizes_scanCircleNext :
    Realizes .exact scanCircleNextProg WordEncoding.encode WordEncoding.encode
      ScanCircleNextPre (fun _ _ => 0) := by
  realize [realizes_scanCircleLoop]
  all_goals
    clear hwords
    rcases d with ⟨env, roundIdx, pa⟩
    dsimp only at *
    obtain ⟨X, hew, hv, hrnd, hpa⟩ := h
    subst hew
    have hft := scanCircleLoopProg_ft hv hrnd hpa
    have := hv.uLeaf_add_nLeaf_lt_pow
    dsimp only [Fits] at *
    first
      | omega
      | exact hft.1

/-- `scanCircleNextProg` leaves memory state unchanged. -/
theorem clientState_scanCircleNextProg {env : MinimapScanEnv} {roundIdx pa : ℕ}
    {s : Memory.State} :
    (Memory.spec 0).clientState s (scanCircleNextProg (env, roundIdx, pa)) = s := by
  dsimp only [scanCircleNextProg]
  rw [StateTransitionSpec.clientState_bind, clientState_scanCircleLoop]
  split_ifs
  all_goals rfl

/-- `Memory.FramedTriple` specification of `scanCircleNextProg`, running in cost at most
`4 * (uLeaf + nLeaf)` with empty modified footprint `∅`. -/
theorem scanCircleNextProg_ft {X roundIdx pa : ℕ} {env : MinimapScanEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier)
    (hrnd : roundIdx < env.elem.base.ctx.env.uLeaf)
    (hpa : pa < env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) :
    let act := fun z => readBitsAt env.elem.base.ctx.env.streamBase
      (env.actOff + z) 1 env.elem.base.ctx.env.w s.mem
    let perm := fun z => readBitsAt env.elem.base.ctx.env.streamBase
      (env.schemeOff +
        (roundIdx * (env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf) + z) *
          (env.elem.idBits + 1))
      (env.elem.idBits + 1) env.elem.base.ctx.env.w s.mem
    let N := env.elem.base.ctx.env.uLeaf + env.elem.base.ctx.env.nLeaf
    let out := (scanCircleStepPure act perm pa)^[N] ⟨0, 0, N, 0, N, 0⟩
    Memory.FramedTriple env.elem.base.ctx.env.w s (scanCircleNextProg (env, roundIdx, pa))
      (4 * N) ∅ fun nz s' =>
      nz = scanCircleNextIdx out ∧ s' = s := by
  intro act perm N out
  have hsc := (scanCircleLoopProg_ft hv hrnd hpa).2
  unfold scanCircleNextProg
  rw [← Nat.add_zero (4 * N)]
  exact Memory.FramedTriple.call hsc Set.Subset.rfl fun r t ⟨hr, ht, _⟩ _ => by
    subst ht hr
    dsimp only [scanCircleNextIdx]
    split_ifs
    all_goals exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-! ### 3. Clearing `subTab[subIdx]` and active balls (`clearSubActProg`) -/

private def clearSubActStepProg : (MinimapScanEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, subIdx), u) => do
    writeBitsAtGenProg
      (⟨env.elem.base.ctx.env.streamBase,
        env.elem.base.ctx.env.subTabOff +
          (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits,
        env.elem.base.ctx.env.subEntryBits, env.elem.base.ctx.env.w⟩, 0)
    writeBitsAtGenProg
      (⟨env.elem.base.ctx.env.streamBase, env.actOff + u, 1, env.elem.base.ctx.env.w⟩, 0)
    pure (u + 1)

private def ClearSubActStepPre (w : ℕ) : (MinimapScanEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, subIdx), u), s =>
    ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧
      subIdx < env.elem.base.chooseUn ∧ u < env.elem.base.ctx.env.uLeaf

private theorem realizes_clearSubActStep :
    Realizes .exact clearSubActStepProg WordEncoding.encode WordEncoding.encode
      ClearSubActStepPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, subIdx⟩, u⟩
    dsimp only at *
    obtain ⟨X, hew, hv, hsub, hu⟩ := h
    subst hew
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := hv.chooseUn_lt_pow_w
    have := hv.subEntryBits_pos
    have := hv.scanEndBit_fits
    have := env.writeEndBit_le_endBit
    have := Nat.le_mul_of_pos_right (subIdx * env.elem.base.ctx.env.uLeaf + u) hv.subEntryBits_pos
    have hst_bd : env.elem.base.ctx.env.subTabOff +
        (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits <
        env.endBit := by
      have hi : subIdx * env.elem.base.ctx.env.uLeaf + u <
          (subIdx + 1) * env.elem.base.ctx.env.uLeaf := by
        rw [Nat.succ_mul]
        omega
      have hmul := StrideOmega.mul_add_le_of_lt (s := env.elem.base.ctx.env.subEntryBits) hi
      have hsub_end := hv.subTab_writeEnd hsub
      omega
    have ha_bd : env.actOff + u < env.endBit := by
      have := env.actEndBit_le_writeEndBit
      have := env.writeEndBit_le_endBit
      have := hv.nLeaf_pos
      dsimp only [MinimapScanEnv.actEndBit] at *
      omega
    try repeat rw [clientState_writeBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits] at *
    have h6 : 1 ≤ env.elem.base.ctx.env.w := by
      have := hv.six_le_w
      omega
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, hv.subEntryBits_le_w, hst_bd, hv.scanFrontier_le⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, h6, ha_bd, hv.scanFrontier_le⟩
      | omega

private def clearSubActLoopProg : ((MinimapScanEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((es, u₀), fuel) => iterate clearSubActStepProg es fuel u₀

private theorem realizes_clearSubActLoop :
    Realizes .exact clearSubActLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((es, u₀), fuel) s =>
        iterationSafe clearSubActStepProg ClearSubActStepPre w es fuel u₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_clearSubActStep fun _ _ => by
    dsimp only [clearSubActStepProg]
    rw [memoryCost_bind', memoryCost_writeBitsAtGenProg, memoryCost_bind',
      memoryCost_writeBitsAtGenProg, memoryCost_pure]
    omega

private theorem clearSubAct_row_act_disjoint {X fr subIdx : ℕ} {env : MinimapScanEnv}
    (hv : env.Valid X fr) (hsub : subIdx < env.elem.base.chooseUn) :
    env.elem.base.ctx.env.subTabOff +
        (subIdx + 1) * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ≤
        env.actOff ∨
      env.actOff + env.elem.base.ctx.env.uLeaf ≤
        env.elem.base.ctx.env.subTabOff +
          subIdx * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits := by
  have hda := hv.tables_act_disjoint
  obtain ⟨htab_lo, htab_hi⟩ := hv.subTab_hi_le_tables hsub
  dsimp only [DisjointIntervals, MinimapScanEnv.actEndBit] at hda
  rcases hda with hle | hle
  · left
    omega
  · right
    omega

private theorem clearSubActStepProg_ft {X subIdx u : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s)
    (hsub : subIdx < env.elem.base.chooseUn) (hu : u < env.elem.base.ctx.env.uLeaf) :
    Memory.FramedTriple env.elem.base.ctx.env.w s (clearSubActStepProg ((env, subIdx), u))
      8 env.writeRegion fun r s' =>
      r = u + 1 ∧ Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      readBitsAt env.elem.base.ctx.env.streamBase
        (env.elem.base.ctx.env.subTabOff +
          (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits)
        env.elem.base.ctx.env.subEntryBits env.elem.base.ctx.env.w s'.mem = 0 ∧
      readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u) 1
        env.elem.base.ctx.env.w s'.mem = 0 ∧
      (∀ bp len, (bp + len ≤ env.elem.base.ctx.env.subTabOff +
            (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits ∨
          env.elem.base.ctx.env.subTabOff +
            (subIdx * env.elem.base.ctx.env.uLeaf + u + 1) *
              env.elem.base.ctx.env.subEntryBits ≤ bp) →
        (bp + len ≤ env.actOff + u ∨ env.actOff + u + 1 ≤ bp) →
        readBitsAt env.elem.base.ctx.env.streamBase bp len env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase bp len env.elem.base.ctx.env.w s.mem) ∧
      (∀ off width,
        (off + width ≤ env.elem.base.ctx.env.subTabOff +
            subIdx * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ∨
          env.elem.base.ctx.env.subTabOff +
            (subIdx + 1) * env.elem.base.ctx.env.uLeaf *
              env.elem.base.ctx.env.subEntryBits ≤ off) →
        (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) := by
  have hhi_sub := hv.subTab_writeEnd hsub
  have := hv.subEntryBits_pos
  have hbd1 := StrideOmega.mul_add_le_of_lt (s := env.elem.base.ctx.env.subEntryBits) hu
  have hlo1 : env.elem.base.ctx.env.subTabOff +
      subIdx * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ≤
      env.elem.base.ctx.env.subTabOff +
        (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits := by
    rw [Nat.add_mul]
    omega
  have hhi1 : env.elem.base.ctx.env.subTabOff +
      (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits +
      env.elem.base.ctx.env.subEntryBits ≤
      env.elem.base.ctx.env.subTabOff +
        (subIdx + 1) * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits := by
    simp only [Nat.add_mul, Nat.one_mul] at hbd1 ⊢
    omega
  have hr1 := writeBitsAt_region_step env hv.w_pos hwf hv.subEntryBits_le_w hlo1 hhi1
    (bitPos := env.elem.base.ctx.env.subTabOff +
      (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits)
    (width := env.elem.base.ctx.env.subEntryBits) (val := 0)
  have hw1 := writeBitsAt_scan_ft hv hwf hv.subEntryBits_le_w (by omega)
    (bitPos := env.elem.base.ctx.env.subTabOff +
      (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits)
    (width := env.elem.base.ctx.env.subEntryBits) (val := 0)
  let s1 : Memory.State := {
    mem := writeBitsAt env.elem.base.ctx.env.streamBase
      (env.elem.base.ctx.env.subTabOff +
        (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits)
      env.elem.base.ctx.env.subEntryBits env.elem.base.ctx.env.w s.mem 0
    frontier := s.frontier }
  have hhi_act : env.actOff + env.elem.base.ctx.env.uLeaf ≤ env.writeEndBit := by
    have := env.actEndBit_le_writeEndBit
    dsimp only [MinimapScanEnv.actEndBit] at *
    omega
  have h1w : 1 ≤ env.elem.base.ctx.env.w := by
    have := hv.six_le_w
    omega
  have hr2 := writeBitsAt_region_step env hv.w_pos hr1.1 h1w
    (Nat.le_add_right _ _) (by omega) (hi := env.actOff + env.elem.base.ctx.env.uLeaf)
    (s := s1) (bitPos := env.actOff + u) (width := 1) (val := 0)
  have hw2 := writeBitsAt_scan_ft (s := s1) hv hr1.1 h1w (by omega)
    (bitPos := env.actOff + u) (width := 1) (val := 0)
  have hrow := clearSubAct_row_act_disjoint hv hsub
  unfold clearSubActStepProg
  framed_triple [hw1, hw2]
  refine ⟨rfl, hr2.1, rfl, ?_, hr2.2.2.1 (Nat.pow_pos two_pos), fun bp len d1 d2 =>
    (hr2.2.2.2.1 bp len d2).trans (hr1.2.2.2.1 bp len (by
      simp only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at d1 ⊢
      exact d1)),
    fun off wid d1 d2 => (hr2.2.2.2.2 off wid d2).trans (hr1.2.2.2.2 off wid d1)⟩
  rw [hr2.2.2.2.1 _ _ (by
    rcases hrow with hle | hle
    · left
      omega
    · right
      omega)]
  exact hr1.2.2.1 (Nat.pow_pos two_pos)

private theorem clearSubAct_sub_prev_ok {X fr subIdx k v : ℕ} {env : MinimapScanEnv}
    (hv : env.Valid X fr) (hsub : subIdx < env.elem.base.chooseUn)
    (hk : k < env.elem.base.ctx.env.uLeaf) (hvlt : v < k) :
    (env.elem.base.ctx.env.subTabOff +
        (subIdx * env.elem.base.ctx.env.uLeaf + v) * env.elem.base.ctx.env.subEntryBits +
        env.elem.base.ctx.env.subEntryBits ≤
        env.elem.base.ctx.env.subTabOff +
          (subIdx * env.elem.base.ctx.env.uLeaf + k) * env.elem.base.ctx.env.subEntryBits ∨
      env.elem.base.ctx.env.subTabOff +
        (subIdx * env.elem.base.ctx.env.uLeaf + k + 1) * env.elem.base.ctx.env.subEntryBits ≤
        env.elem.base.ctx.env.subTabOff +
          (subIdx * env.elem.base.ctx.env.uLeaf + v) * env.elem.base.ctx.env.subEntryBits) ∧
    (env.elem.base.ctx.env.subTabOff +
        (subIdx * env.elem.base.ctx.env.uLeaf + v) * env.elem.base.ctx.env.subEntryBits +
        env.elem.base.ctx.env.subEntryBits ≤ env.actOff + k ∨
      env.actOff + k + 1 ≤
        env.elem.base.ctx.env.subTabOff +
          (subIdx * env.elem.base.ctx.env.uLeaf + v) * env.elem.base.ctx.env.subEntryBits) := by
  have hdis := StrideOmega.mul_add_le_of_lt (s := env.elem.base.ctx.env.subEntryBits) hvlt
  have hv_m := StrideOmega.mul_add_le_of_lt
    (s := env.elem.base.ctx.env.subEntryBits) (hvlt.trans hk)
  have hrow := clearSubAct_row_act_disjoint hv hsub
  refine ⟨by
    rw [Nat.add_mul, Nat.add_mul]
    left
    omega, ?_⟩
  simp only [Nat.add_mul, Nat.one_mul] at hv_m hrow ⊢
  rcases hrow with hle | hle
  · left
    omega
  · right
    omega

private theorem clearSubAct_act_prev_ok {X fr subIdx k v : ℕ} {env : MinimapScanEnv}
    (hv : env.Valid X fr) (hsub : subIdx < env.elem.base.chooseUn)
    (hk : k < env.elem.base.ctx.env.uLeaf) (hvlt : v < k) :
    (env.actOff + v + 1 ≤
        env.elem.base.ctx.env.subTabOff +
          (subIdx * env.elem.base.ctx.env.uLeaf + k) * env.elem.base.ctx.env.subEntryBits ∨
      env.elem.base.ctx.env.subTabOff +
        (subIdx * env.elem.base.ctx.env.uLeaf + k + 1) * env.elem.base.ctx.env.subEntryBits ≤
        env.actOff + v) ∧
    (env.actOff + v + 1 ≤ env.actOff + k ∨ env.actOff + k + 1 ≤ env.actOff + v) := by
  have hbd1 := StrideOmega.mul_add_le_of_lt (s := env.elem.base.ctx.env.subEntryBits) hk
  have hrow := clearSubAct_row_act_disjoint hv hsub
  refine ⟨?_, Or.inl (by omega)⟩
  simp only [Nat.add_mul, Nat.one_mul] at hbd1 hrow ⊢
  rcases hrow with hle | hle
  · right
    omega
  · left
    omega

private theorem clearSubActLoopProg_ft {X subIdx : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s)
    (hsub : subIdx < env.elem.base.chooseUn) :
    iterationSafe clearSubActStepProg ClearSubActStepPre env.elem.base.ctx.env.w (env, subIdx)
      env.elem.base.ctx.env.uLeaf 0 s ∧
    Memory.FramedTriple env.elem.base.ctx.env.w s
      (clearSubActLoopProg (((env, subIdx), 0), env.elem.base.ctx.env.uLeaf))
      (8 * env.elem.base.ctx.env.uLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u < env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase
          (env.elem.base.ctx.env.subTabOff +
            (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits)
          env.elem.base.ctx.env.subEntryBits env.elem.base.ctx.env.w s'.mem = 0) ∧
      (∀ u < env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u) 1
          env.elem.base.ctx.env.w s'.mem = 0) ∧
      (∀ off width,
        (off + width ≤ env.elem.base.ctx.env.subTabOff +
            subIdx * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ∨
          env.elem.base.ctx.env.subTabOff +
            (subIdx + 1) * env.elem.base.ctx.env.uLeaf *
              env.elem.base.ctx.env.subEntryBits ≤ off) →
        (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) := by
  dsimp only [clearSubActLoopProg]
  exact Memory.FramedTriple.iterate (w := env.elem.base.ctx.env.w) (s := s)
    (body := clearSubActStepProg) (safe := ClearSubActStepPre) (d := (env, subIdx))
    (n := env.elem.base.ctx.env.uLeaf) (a₀ := 0) (c := 8) (S := env.writeRegion)
    (fun k u t =>
      u = k ∧ Memory.WellFormed env.elem.base.ctx.env.w t ∧ t.frontier = s.frontier ∧
      (∀ v < k, readBitsAt env.elem.base.ctx.env.streamBase
        (env.elem.base.ctx.env.subTabOff +
          (subIdx * env.elem.base.ctx.env.uLeaf + v) * env.elem.base.ctx.env.subEntryBits)
        env.elem.base.ctx.env.subEntryBits env.elem.base.ctx.env.w t.mem = 0) ∧
      (∀ v < k, readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + v) 1
        env.elem.base.ctx.env.w t.mem = 0) ∧
      (∀ off width,
        (off + width ≤ env.elem.base.ctx.env.subTabOff +
            subIdx * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ∨
          env.elem.base.ctx.env.subTabOff +
            (subIdx + 1) * env.elem.base.ctx.env.uLeaf *
              env.elem.base.ctx.env.subEntryBits ≤ off) →
        (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w t.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem))
    ⟨rfl, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    (fun k hk u t ⟨hu, hwft, hfrt, hsub_t, hact_t, hdisjt⟩ _ => by
      subst u
      have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
      have hst := clearSubActStepProg_ft hv_t hwft hsub hk
      refine ⟨⟨X, rfl, hv_t, hsub, hk⟩, hst.mono le_rfl fun _ t' ⟨hr, hwft', hfrt', hs0, ha0, hbp,
          hoff⟩ => ⟨hr, hwft', hfrt'.trans hfrt, fun v hv_lt => ?_, fun v hv_lt => ?_,
        fun off wid d1 d2 => (hoff off wid d1 d2).trans (hdisjt off wid d1 d2)⟩⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hv_lt) with heq | hvlt
        · rw [heq]
          exact hs0
        · have hok := clearSubAct_sub_prev_ok hv hsub hk hvlt
          rw [hbp _ _ hok.1 hok.2]
          exact hsub_t v hvlt
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hv_lt) with heq | hvlt
        · rw [heq]
          exact ha0
        · have hok := clearSubAct_act_prev_ok hv hsub hk hvlt
          rw [hbp _ _ hok.1 hok.2]
          exact hact_t v hvlt)
    (fun _ t ⟨_, hwft, hfrt, hsub_t, hact_t, hdisjt⟩ _ => ⟨hwft, hfrt, hsub_t, hact_t, hdisjt⟩)

/-- Parameter-free Word-RAM program clearing `subTab[subIdx]` and `act[0..uLeaf)`. -/
def clearSubActProg : MinimapScanEnv × ℕ → Memory.Prog Unit
  | (env, subIdx) => do
    let _ ← clearSubActLoopProg (((env, subIdx), 0), env.elem.base.ctx.env.uLeaf)
    pure ()

/-- Safety precondition for `clearSubActProg` at machine word width `w`. -/
@[expose] def ClearSubActPre (w : ℕ) : MinimapScanEnv × ℕ → Memory.State → Prop
  | (env, subIdx), s =>
    ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
      subIdx < env.elem.base.chooseUn

/-- Uniform parameter-free `Realizes .exact` certificate for `clearSubActProg`. -/
theorem realizes_clearSubAct :
    Realizes .exact clearSubActProg WordEncoding.encode WordEncoding.encode
      ClearSubActPre (fun _ _ => 0) := by
  realize [realizes_clearSubActLoop]
  clear hwords
  rcases d with ⟨env, subIdx⟩
  dsimp only at *
  obtain ⟨X, hew, hv, hwf, hsub⟩ := h
  subst hew
  exact (clearSubActLoopProg_ft hv hwf hsub).1

/-- `Memory.FramedTriple` specification for `clearSubActProg`, zeroing `subTab[subIdx]` and
`act[0..uLeaf)` within `8 * uLeaf` cost and `env.writeRegion`. -/
theorem clearSubActProg_ft {X subIdx : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s)
    (hsub : subIdx < env.elem.base.chooseUn) :
    Memory.FramedTriple env.elem.base.ctx.env.w s (clearSubActProg (env, subIdx))
      (8 * env.elem.base.ctx.env.uLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u < env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase
          (env.elem.base.ctx.env.subTabOff +
            (subIdx * env.elem.base.ctx.env.uLeaf + u) * env.elem.base.ctx.env.subEntryBits)
          env.elem.base.ctx.env.subEntryBits env.elem.base.ctx.env.w s'.mem = 0) ∧
      (∀ u < env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u) 1
          env.elem.base.ctx.env.w s'.mem = 0) ∧
      (∀ off width,
        (off + width ≤ env.elem.base.ctx.env.subTabOff +
            subIdx * env.elem.base.ctx.env.uLeaf * env.elem.base.ctx.env.subEntryBits ∨
          env.elem.base.ctx.env.subTabOff +
            (subIdx + 1) * env.elem.base.ctx.env.uLeaf *
              env.elem.base.ctx.env.subEntryBits ≤ off) →
        (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) := by
  have hlp := (clearSubActLoopProg_ft hv hwf hsub).2
  unfold clearSubActProg
  exact Memory.FramedTriple.call (c₂ := 0) hlp Set.Subset.rfl
    fun _ _ h _ => Memory.FramedTriple.pure h

/-! ### 4. Marking active bins (`setActBinsProg`) and active balls (`setActBallsProg`) -/

private def setActBinsStepProg : MinimapScanEnv × ℕ → Memory.Prog ℕ
  | (env, b) => do
    writeBitsAtGenProg
      (⟨env.elem.base.ctx.env.streamBase, env.actOff + env.elem.base.ctx.env.uLeaf + b, 1,
        env.elem.base.ctx.env.w⟩, 1)
    pure (b + 1)

private def SetActBinsStepPre (w : ℕ) : MinimapScanEnv × ℕ → Memory.State → Prop
  | (env, b), s => ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧
      b < env.elem.base.ctx.env.nLeaf

private theorem realizes_setActBinsStep :
    Realizes .exact setActBinsStepProg WordEncoding.encode WordEncoding.encode
      SetActBinsStepPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, b⟩
    dsimp only at *
    obtain ⟨X, hew, hv, hb⟩ := h
    subst hew
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := hv.scanEndBit_fits
    have := env.writeEndBit_le_endBit
    have ha_bd : env.actOff + env.elem.base.ctx.env.uLeaf + b < env.endBit := by
      have := env.actEndBit_le_writeEndBit
      dsimp only [MinimapScanEnv.actEndBit] at *
      omega
    have h6 : 1 ≤ env.elem.base.ctx.env.w := by
      have := hv.six_le_w
      omega
    dsimp only [BitAccessPre, Fits] at *
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, h6, ha_bd, hv.scanFrontier_le⟩
      | omega

private def setActBinsLoopProg : (MinimapScanEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, b₀), fuel) => iterate setActBinsStepProg env fuel b₀

private theorem realizes_setActBinsLoop :
    Realizes .exact setActBinsLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((env, b₀), fuel) s =>
        iterationSafe setActBinsStepProg SetActBinsStepPre w env fuel b₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_setActBinsStep fun _ _ => by
    dsimp only [setActBinsStepProg]
    rw [memoryCost_bind', memoryCost_writeBitsAtGenProg, memoryCost_pure]
    omega

private theorem setActBinsLoopProg_ft {X : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s) :
    iterationSafe setActBinsStepProg SetActBinsStepPre env.elem.base.ctx.env.w env
      env.elem.base.ctx.env.nLeaf 0 s ∧
    Memory.FramedTriple env.elem.base.ctx.env.w s
      (setActBinsLoopProg ((env, 0), env.elem.base.ctx.env.nLeaf))
      (4 * env.elem.base.ctx.env.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ b < env.elem.base.ctx.env.nLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + env.elem.base.ctx.env.uLeaf + b)
          1 env.elem.base.ctx.env.w s'.mem = 1) ∧
      (∀ off width,
        (off + width ≤ env.actOff + env.elem.base.ctx.env.uLeaf ∨ env.actEndBit ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) := by
  dsimp only [setActBinsLoopProg]
  exact Memory.FramedTriple.iterate (w := env.elem.base.ctx.env.w) (s := s)
    (body := setActBinsStepProg) (safe := SetActBinsStepPre) (d := env)
    (n := env.elem.base.ctx.env.nLeaf) (a₀ := 0) (c := 4) (S := env.writeRegion)
    (fun k b t =>
      b = k ∧ Memory.WellFormed env.elem.base.ctx.env.w t ∧ t.frontier = s.frontier ∧
      (∀ j < k,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + env.elem.base.ctx.env.uLeaf + j)
          1 env.elem.base.ctx.env.w t.mem = 1) ∧
      (∀ off width,
        (off + width ≤ env.actOff + env.elem.base.ctx.env.uLeaf ∨ env.actEndBit ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w t.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem))
    ⟨rfl, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk b t ⟨hb, hwft, hfrt, hbt, hdisjt⟩ _ => by
      subst b
      have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
      have h1w : 1 ≤ env.elem.base.ctx.env.w := by
        have := hv.six_le_w
        omega
      have hact_bd : env.actOff + env.elem.base.ctx.env.uLeaf + k + 1 ≤ env.actEndBit := by
        dsimp only [MinimapScanEnv.actEndBit]
        omega
      have hact_we : env.actOff + env.elem.base.ctx.env.uLeaf + k < env.writeEndBit := by
        have := env.actEndBit_le_writeEndBit
        dsimp only [MinimapScanEnv.actEndBit] at *
        omega
      have hr := writeBitsAt_region_step env hv.w_pos hwft h1w (Nat.le_add_right _ _) hact_bd
        (bitPos := env.actOff + env.elem.base.ctx.env.uLeaf + k) (width := 1) (val := 1)
      have hw := writeBitsAt_scan_ft hv_t hwft h1w hact_we
        (bitPos := env.actOff + env.elem.base.ctx.env.uLeaf + k) (width := 1) (val := 1)
      refine ⟨⟨X, rfl, hv_t, hk⟩, ?_⟩
      unfold setActBinsStepProg
      framed_triple [hw]
      refine ⟨rfl, hr.1, hfrt, fun j hj => ?_, fun off wid hd =>
        (hr.2.2.2.2 off wid hd).trans (hdisjt off wid hd)⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjlt
      · exact hr.2.2.1 (by decide)
      · refine (hr.2.2.2.1 _ _ (by
          left
          omega)).trans (hbt j hjlt))
    (fun _ t ⟨_, hwft, hfrt, hbt, hdisjt⟩ _ => ⟨hwft, hfrt, hbt, hdisjt⟩)

/-- Parameter-free Word-RAM program setting all active-bin bits `act[uLeaf..uLeaf+nLeaf)` to `1`. -/
def setActBinsProg (env : MinimapScanEnv) : Memory.Prog Unit := do
  let _ ← setActBinsLoopProg ((env, 0), env.elem.base.ctx.env.nLeaf)
  pure ()

/-- Safety precondition for `setActBinsProg` at machine word width `w`. -/
@[expose] def SetActBinsPre (w : ℕ) (env : MinimapScanEnv) (s : Memory.State) : Prop :=
  ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s

/-- Uniform parameter-free `Realizes .exact` certificate for `setActBinsProg`. -/
theorem realizes_setActBins :
    Realizes .exact setActBinsProg WordEncoding.encode WordEncoding.encode
      SetActBinsPre (fun _ _ => 0) := by
  realize [realizes_setActBinsLoop]
  clear hwords
  dsimp only at *
  obtain ⟨X, hew, hv, hwf⟩ := h
  subst hew
  exact (setActBinsLoopProg_ft hv hwf).1

/-- `Memory.FramedTriple` specification for `setActBinsProg`, setting `act[uLeaf..uLeaf+nLeaf)`
to `1` within `4 * nLeaf` cost and `env.writeRegion`. -/
theorem setActBinsProg_ft {X : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s) :
    Memory.FramedTriple env.elem.base.ctx.env.w s (setActBinsProg env)
      (4 * env.elem.base.ctx.env.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ b < env.elem.base.ctx.env.nLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + env.elem.base.ctx.env.uLeaf + b)
          1 env.elem.base.ctx.env.w s'.mem = 1) ∧
      (∀ off width,
        (off + width ≤ env.actOff + env.elem.base.ctx.env.uLeaf ∨ env.actEndBit ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) := by
  have hlp := (setActBinsLoopProg_ft hv hwf).2
  unfold setActBinsProg
  exact Memory.FramedTriple.call (c₂ := 0) hlp Set.Subset.rfl
    fun _ _ h _ => Memory.FramedTriple.pure h

private def setActBallsStepProg : (MinimapScanEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, subIdx), r) => do
    let a ← readBitsAtGenProg
      ⟨env.elem.base.ctx.env.streamBase,
        env.elem.elemOff + (subIdx * env.elem.base.ctx.env.nLeaf + r) * env.elem.idBits,
        env.elem.idBits, env.elem.base.ctx.env.w⟩
    writeBitsAtGenProg
      (⟨env.elem.base.ctx.env.streamBase, env.actOff + a, 1, env.elem.base.ctx.env.w⟩, 1)
    pure (r + 1)

private def SetActBallsStepPre (w : ℕ) : (MinimapScanEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, subIdx), r), s =>
    ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧
      subIdx < env.elem.base.chooseUn ∧ r < env.elem.base.ctx.env.nLeaf

private theorem elemTab_bit_lt_endBit {X fr subIdx r : ℕ} {env : MinimapScanEnv}
    (hv : env.Valid X fr) (hsub : subIdx < env.elem.base.chooseUn)
    (hr : r < env.elem.base.ctx.env.nLeaf) :
    env.elem.elemOff + (subIdx * env.elem.base.ctx.env.nLeaf + r) * env.elem.idBits <
      env.endBit := by
  have hsr := StrideOmega.mul_add_le_of_lt (s := env.elem.base.ctx.env.nLeaf) hsub
  have hi : subIdx * env.elem.base.ctx.env.nLeaf + r <
      env.elem.base.chooseUn * env.elem.base.ctx.env.nLeaf := by
    omega
  have := StrideOmega.mul_add_le_of_lt (s := env.elem.idBits) hi
  have := env.elemEndBit_le_writeEndBit
  have := env.writeEndBit_le_endBit
  have := hv.idBits_pos
  dsimp only [MinimapElemEnv.elemEndBit] at *
  omega

private theorem realizes_setActBallsStep :
    Realizes .exact setActBallsStepProg WordEncoding.encode WordEncoding.encode
      SetActBallsStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, subIdx⟩, r⟩
    dsimp only at *
    obtain ⟨X, hew, hv, hsub, hr⟩ := h
    subst hew
    have := hv.chooseUn_lt_pow_w
    have := hv.two_mul_nLeaf_le_uLeaf
    have := hv.nLeaf_pos
    have h6 : 1 ≤ env.elem.base.ctx.env.w := by
      have := hv.six_le_w
      omega
    have hu2 : 2 * env.elem.base.ctx.env.uLeaf ≤ 2 ^ env.elem.base.ctx.env.w := by
      rw [hv.uLeaf_eq, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right two_pos hv.idBits_succ_le_w
    have hel_bd := elemTab_bit_lt_endBit hv hsub hr
    have ha_lt : readBitsAt env.elem.base.ctx.env.streamBase
        (env.elem.elemOff + (subIdx * env.elem.base.ctx.env.nLeaf + r) * env.elem.idBits)
        env.elem.idBits env.elem.base.ctx.env.w s.mem < env.elem.base.ctx.env.uLeaf :=
      hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _
    have ha_bd : env.actOff + readBitsAt env.elem.base.ctx.env.streamBase
        (env.elem.elemOff + (subIdx * env.elem.base.ctx.env.nLeaf + r) * env.elem.idBits)
        env.elem.idBits env.elem.base.ctx.env.w s.mem < env.endBit := by
      have := env.actEndBit_le_writeEndBit
      have := env.writeEndBit_le_endBit
      have := hv.nLeaf_pos
      dsimp only [MinimapScanEnv.actEndBit] at *
      omega
    have := hv.uLeaf_add_nLeaf_lt_pow
    have hfit : env.endBit < 2 ^ env.elem.base.ctx.env.w := hv.scanEndBit_fits
    have hw1 : 1 < 2 ^ env.elem.base.ctx.env.w :=
      (by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right two_pos hv.w_pos)
    have := hv.idBits_pos
    have := Nat.le_mul_of_pos_right
      (subIdx * env.elem.base.ctx.env.nLeaf + r) hv.idBits_pos
    try rw [clientState_readBitsAtGenProg] at *
    try simp only [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits] at *
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, hv.idBits_le_w, hel_bd, hv.scanFrontier_le⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, h6, ha_bd, hv.scanFrontier_le⟩
      | omega

private def setActBallsLoopProg : ((MinimapScanEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((es, r₀), fuel) => iterate setActBallsStepProg es fuel r₀

private theorem realizes_setActBallsLoop :
    Realizes .exact setActBallsLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((es, r₀), fuel) s =>
        iterationSafe setActBallsStepProg SetActBallsStepPre w es fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_setActBallsStep fun _ _ => by
    dsimp only [setActBallsStepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg, memoryCost_bind',
      memoryCost_writeBitsAtGenProg, memoryCost_pure]
    omega

private theorem setActBallsStepProg_ft {X subIdx r : ℕ} {env : MinimapScanEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier)
    (hwf : Memory.WellFormed env.elem.base.ctx.env.w s) (hsub : subIdx < env.elem.base.chooseUn)
    (hr : r < env.elem.base.ctx.env.nLeaf) (helem : ElemTabRep env.elem s.mem) :
    let si : Fin (env.elem.base.ctx.env.uLeaf.choose env.elem.base.ctx.env.nLeaf) :=
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.elem.base.ctx.env.uLeaf
      env.elem.base.ctx.env.nLeaf).symm si
    let ak := S.val.orderEmbOfFin S.property ⟨r, hr⟩
    Memory.FramedTriple env.elem.base.ctx.env.w s (setActBallsStepProg ((env, subIdx), r))
      6 env.writeRegion fun res s' =>
      res = r + 1 ∧ Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + ak.val) 1
        env.elem.base.ctx.env.w s'.mem = 1 ∧
      (∀ bp len, (bp + len ≤ env.actOff + ak.val ∨ env.actOff + ak.val + 1 ≤ bp) →
        readBitsAt env.elem.base.ctx.env.streamBase bp len env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase bp len env.elem.base.ctx.env.w s.mem) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) := by
  intro si S ak
  have hel_bd := elemTab_bit_lt_endBit hv hsub hr
  have ha_eq : readBitsAt env.elem.base.ctx.env.streamBase
      (env.elem.elemOff + (subIdx * env.elem.base.ctx.env.nLeaf + r) * env.elem.idBits)
      env.elem.idBits env.elem.base.ctx.env.w s.mem = ak.val := helem si ⟨r, hr⟩
  have hread := (readBitsAt_scan_ft hv hel_bd (width := env.elem.idBits)).mono le_rfl
    fun _ _ h => And.intro (h.1.trans ha_eq) h.2
  have hhi_act : env.actOff + env.elem.base.ctx.env.uLeaf ≤ env.writeEndBit := by
    have := env.actEndBit_le_writeEndBit
    dsimp only [MinimapScanEnv.actEndBit] at *
    omega
  have h1w : 1 ≤ env.elem.base.ctx.env.w := by
    have := hv.six_le_w
    omega
  have := ak.isLt
  have hstep := writeBitsAt_region_step env hv.w_pos hwf h1w (Nat.le_add_right _ _) (by omega)
    (hi := env.actOff + env.elem.base.ctx.env.uLeaf) (bitPos := env.actOff + ak.val) (width := 1)
    (val := 1)
  have hwr := writeBitsAt_scan_ft hv hwf h1w (by omega)
    (bitPos := env.actOff + ak.val) (width := 1) (val := 1)
  unfold setActBallsStepProg
  framed_triple [hread, hwr]
  exact ⟨rfl, hstep.1, rfl, hstep.2.2.1 (by decide), hstep.2.2.2.1, hstep.2.2.2.2⟩

private theorem elemTabRep_of_act_disjoint {X : ℕ} {env : MinimapScanEnv}
    {s t : Memory.State} (hv : env.Valid X s.frontier) (helem : ElemTabRep env.elem s.mem)
    (hdisj : ∀ off width,
      (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
      readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w t.mem =
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) :
    ElemTabRep env.elem t.mem := fun si' r' => by
  have ha_disj := hv.elem_act_disjoint
  have hsi : si'.val < env.elem.base.chooseUn := by
    rw [hv.chooseUn_eq]
    exact si'.isLt
  have hsr := StrideOmega.mul_add_le_of_lt (s := env.elem.base.ctx.env.nLeaf) hsi
  have hi : si'.val * env.elem.base.ctx.env.nLeaf + r'.val <
      env.elem.base.chooseUn * env.elem.base.ctx.env.nLeaf := by
    omega
  have hmul := StrideOmega.mul_add_le_of_lt (s := env.elem.idBits) hi
  rw [hdisj _ _ (by
    dsimp only [DisjointIntervals, MinimapScanEnv.actEndBit, MinimapElemEnv.elemEndBit] at *
    rcases ha_disj with hle | hle
    · left
      omega
    · right
      omega)]
  exact helem si' r'

private theorem setActBallsLoopProg_ft {X subIdx : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s)
    (hsub : subIdx < env.elem.base.chooseUn) (helem : ElemTabRep env.elem s.mem)
    (hzero : ∀ u < env.elem.base.ctx.env.uLeaf,
      readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u) 1
        env.elem.base.ctx.env.w s.mem = 0) :
    let si : Fin (env.elem.base.ctx.env.uLeaf.choose env.elem.base.ctx.env.nLeaf) :=
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.elem.base.ctx.env.uLeaf
      env.elem.base.ctx.env.nLeaf).symm si
    iterationSafe setActBallsStepProg SetActBallsStepPre env.elem.base.ctx.env.w (env, subIdx)
      env.elem.base.ctx.env.nLeaf 0 s ∧
    Memory.FramedTriple env.elem.base.ctx.env.w s
      (setActBallsLoopProg (((env, subIdx), 0), env.elem.base.ctx.env.nLeaf))
      (6 * env.elem.base.ctx.env.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u.val) 1
          env.elem.base.ctx.env.w s'.mem =
          if u ∈ S.val then 1 else 0) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) := by
  intro si S
  dsimp only [setActBallsLoopProg]
  exact Memory.FramedTriple.iterate (w := env.elem.base.ctx.env.w) (s := s)
    (body := setActBallsStepProg) (safe := SetActBallsStepPre) (d := (env, subIdx))
    (n := env.elem.base.ctx.env.nLeaf) (a₀ := 0) (c := 6) (S := env.writeRegion)
    (fun k r t =>
      r = k ∧ Memory.WellFormed env.elem.base.ctx.env.w t ∧ t.frontier = s.frontier ∧
      (∀ u : Fin env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u.val) 1
          env.elem.base.ctx.env.w t.mem =
          if ∃ j : Fin env.elem.base.ctx.env.nLeaf,
            j.val < k ∧ S.val.orderEmbOfFin S.property j = u
          then 1 else 0) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w t.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem))
    ⟨rfl, hwf, rfl, fun u => by simp [hzero u.val u.isLt], fun _ _ _ => rfl⟩
    (fun k hk r t ⟨hr_eq, hwft, hfrt, hact_t, hdisjt⟩ _ => by
      subst r
      have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
      have helem_t : ElemTabRep env.elem t.mem := elemTabRep_of_act_disjoint hv helem hdisjt
      have hst := setActBallsStepProg_ft hv_t hwft hsub hk helem_t
      refine ⟨⟨X, rfl, hv_t, hsub, hk⟩, hst.mono le_rfl fun _ t' ⟨hr', hwft', hfrt', ha1, hbp,
          hoff⟩ => ⟨hr', hwft', hfrt'.trans hfrt, fun u => ?_, fun off wid hd =>
        (hoff off wid hd).trans (hdisjt off wid hd)⟩⟩
      let ak := S.val.orderEmbOfFin S.property ⟨k, hk⟩
      by_cases hu : u = ak
      · subst hu
        simp only [Nat.lt_succ_iff]
        rw [ite_eq_left ⟨⟨k, hk⟩, le_rfl, rfl⟩]
        exact ha1
      · have hne' : (S.val.orderEmbOfFin S.property ⟨k, hk⟩).val ≠ u.val :=
          Fin.val_ne_of_ne (Ne.symm hu)
        dsimp only [si, S] at hne'
        rw [hbp _ _ (by
          rcases Nat.lt_or_gt_of_ne hne' with h | h
          · right
            omega
          · left
            omega),
          hact_t u]
        congr 1
        ext
        refine ⟨fun ⟨j, hj, heq⟩ => ⟨j, Nat.lt_succ_of_lt hj, heq⟩, fun ⟨j, hj, heq⟩ => ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjk | hjlt
        · exact absurd (heq.symm.trans (congrArg (S.val.orderEmbOfFin S.property)
            (@Fin.ext _ j ⟨k, hk⟩ hjk))) hu
        · exact ⟨j, hjlt, heq⟩)
    (fun _ t ⟨_, hwft, hfrt, hact_t, hdisjt⟩ _ => ⟨hwft, hfrt, fun u => by
      rw [hact_t u]
      have hiff : (∃ j : Fin env.elem.base.ctx.env.nLeaf, j.val < env.elem.base.ctx.env.nLeaf ∧
          S.val.orderEmbOfFin S.property j = u) ↔ u ∈ S.val := by
        refine ⟨fun ⟨j, _, heq⟩ => heq ▸ S.val.orderEmbOfFin_mem S.property j, fun hu => ?_⟩
        let j := (S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩
        refine ⟨j, j.isLt, ?_⟩
        change ((S.val.orderIsoOfFin S.property) j).val = u
        simp [j]
      simp only [hiff], hdisjt⟩)

/-- Parameter-free Word-RAM program marking all active balls of subset `subIdx` from `elemTab`
into `act[0..uLeaf)`. -/
def setActBallsProg : MinimapScanEnv × ℕ → Memory.Prog Unit
  | (env, subIdx) => do
    let _ ← setActBallsLoopProg (((env, subIdx), 0), env.elem.base.ctx.env.nLeaf)
    pure ()

/-- Safety precondition for `setActBallsProg` at machine word width `w`. -/
@[expose] def SetActBallsPre (w : ℕ) : MinimapScanEnv × ℕ → Memory.State → Prop
  | (env, subIdx), s =>
    ∃ X, env.elem.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
      subIdx < env.elem.base.chooseUn ∧ ElemTabRep env.elem s.mem ∧
      ∀ u < env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u) 1 w s.mem = 0

/-- Uniform parameter-free `Realizes .exact` certificate for `setActBallsProg`. -/
theorem realizes_setActBalls :
    Realizes .exact setActBallsProg WordEncoding.encode WordEncoding.encode
      SetActBallsPre (fun _ _ => 0) := by
  realize [realizes_setActBallsLoop]
  clear hwords
  rcases d with ⟨env, subIdx⟩
  dsimp only at *
  obtain ⟨X, hew, hv, hwf, hsub, helem, hzero⟩ := h
  subst hew
  exact (setActBallsLoopProg_ft hv hwf hsub helem hzero).1

/-- `Memory.FramedTriple` specification for `setActBallsProg`, marking exactly the elements of
subset `subIdx` in `act[0..uLeaf)` within `6 * nLeaf` cost and `env.writeRegion`. -/
theorem setActBallsProg_ft {X subIdx : ℕ} {env : MinimapScanEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.elem.base.ctx.env.w s)
    (hsub : subIdx < env.elem.base.chooseUn) (helem : ElemTabRep env.elem s.mem)
    (hzero : ∀ u < env.elem.base.ctx.env.uLeaf,
      readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u) 1
        env.elem.base.ctx.env.w s.mem = 0) :
    let si : Fin (env.elem.base.ctx.env.uLeaf.choose env.elem.base.ctx.env.nLeaf) :=
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.elem.base.ctx.env.uLeaf
      env.elem.base.ctx.env.nLeaf).symm si
    Memory.FramedTriple env.elem.base.ctx.env.w s (setActBallsProg (env, subIdx))
      (6 * env.elem.base.ctx.env.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.elem.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.elem.base.ctx.env.uLeaf,
        readBitsAt env.elem.base.ctx.env.streamBase (env.actOff + u.val) 1
          env.elem.base.ctx.env.w s'.mem =
          if u ∈ S.val then 1 else 0) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.actOff + env.elem.base.ctx.env.uLeaf ≤ off) →
        readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s'.mem =
          readBitsAt env.elem.base.ctx.env.streamBase off width env.elem.base.ctx.env.w s.mem) := by
  have hlp := (setActBallsLoopProg_ft hv hwf hsub helem hzero).2
  unfold setActBallsProg
  exact Memory.FramedTriple.call (c₂ := 0) hlp Set.Subset.rfl
    fun _ _ h _ => Memory.FramedTriple.pure h

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
